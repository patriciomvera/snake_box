import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s30846 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 954857689203769368) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 1135023665873649748) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 140746616209416) (lf 2007267) (lf 2007267))) (node (node (lf 10268778631) (lf 1080971123154092056) (lf 10268778631) (lf 10268778631)) (node (lf 1564823) (lf 1144008873822109724) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 1080973874617516096) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2072701) (lf 122056126218266) (lf 2072701) (lf 2072701))) (node (node (lf 5838725143) (lf 126456924831846) (lf 5838725143) (lf 5838725143)) (node (lf 106115557073053) (lf 963864888861179934) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430972003) (lf 9150621013826612281444) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926889525345) (lf 1062957271447568452) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 999903581552427150) (lf 136352865214584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1026930679425286276) (lf 8412679160297501147176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1639371844329750628) (lf 16577511494) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309861))) (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 7896161310237346398232) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 1135039059036438640) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 140746884644876) (lf 8121131093) (lf 8121131093))) (node (node (lf 17985282052) (lf 1008892087766876188) (lf 17985282052) (lf 17985282052)) (node (lf 12953526453) (lf 7822257242551085383708) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 9372081002112122585152) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180221) (lf 108864268189756) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 1144021519413788718) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 1144024267119116318) (lf 8523358271) (lf 8523358271)) (node (lf 1099008066820260004) (lf 16577003528) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304358772929)) (node (node (lf 125905692565667) (lf 1080981571400237142) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 9298194933431208296488) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399366828) (lf 17181892736) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3473717))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 434227) (lf 9372080980121890029592) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 1144024268192858158) (lf 6510272597) (lf 6510272597)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829))) (node (node (lf 9597722761) (lf 1116999920575774750) (lf 9597722761) (lf 9597722761)) (node (lf 138001394393243) (lf 1144024266984898588) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025097375) (lf 1144039663100477540) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872510601273245884) (lf 13288407110) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51129237069837) (lf 1035935129162006586) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 1135001675372658728) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720617126) (lf 882803942651101196) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619)) (node (node (lf 3154452519) (lf 1117018061242564708) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 864790096044884020) (lf 1925339) (lf 1925339)) (node (lf 131407411994799) (lf 1153029268759904324) (lf 131407411994799) (lf 131407411994799)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460773) (lf 8855193845887406506012) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 9298239976024551850036) (lf 14967087323) (lf 14967087323)) (node (lf 136905708437688) (lf 9445615749340171108366) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295670931) (lf 1116999921246863400) (lf 14295670931) (lf 14295670931)) (node (lf 68723570810909) (lf 9298185919634883772444) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838173) (lf 9298239993616737894484) (lf 8657838173) (lf 8657838173)) (node (lf 9445881518900173848766) (lf 130857722298476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8412580081105698816040) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 1153019920428040206) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211535)) (node (node (lf 7046766601) (lf 1135043458626453624) (lf 7046766601) (lf 7046766601)) (node (lf 16040714439) (lf 1008911881190768704) (lf 16040714439) (lf 16040714439)) (node (lf 70926084186217) (lf 76974940848136) (lf 70926084186217) (lf 70926084186217)) (lf 3293511)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 129754989961356) (lf 6862972505321892069400) (lf 129754989961356) (lf 129754989961356)) (node (lf 14430134419) (lf 1080981569856733270) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 92919001325701) (lf 756690508633669660) (lf 92919001325701) (lf 92919001325701)) (node (lf 2023575) (lf 7895990175650529263644) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 8265096213702441074752) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889492541) (lf 140747824168986) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429659287) (lf 136352529481848) (lf 14429659287) (lf 14429659287)) (node (lf 139100905971885) (lf 1135001674701570078) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 9298240003512342544486) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926621089857) (lf 1071965570348154950) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15235063971) (lf 963886881576763476) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511682) (lf 8412724196293774934056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091627) (lf 852019) (lf 139104396091627) (lf 139104396091627)) (lf 3244331))) (node (node (node (lf 1597579) (lf 3211631) (lf 1597579) (lf 1597579)) (node (lf 130854635823246) (lf 9150548914451132366872) (lf 130854635823246) (lf 130854635823246)) (node (lf 1098999269653364932) (lf 1144052855360962684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 8707601870102859120652) (lf 8389566517) (lf 8389566517))) (node (node (lf 774704907278172292) (lf 1080971123422527516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953526441) (lf 9297996768450533867548) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 1008923977697722454) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653533) (lf 129754989428796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10404369013426501156891) (lf 1008913530995081268) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228243487) (lf 9298239963929923944478) (lf 4228243487) (lf 4228243487)) (node (lf 1099008066820014244) (lf 891811141637423112) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 1026943873429831776) (lf 125905692598437) (lf 125905692598437)) (node (lf 745551) (lf 9298275998224501112872) (lf 745551) (lf 745551)) (node (lf 69826572574767) (lf 882808893070671932) (lf 69826572574767) (lf 69826572574767)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 1482931) (lf 7895918118056491204636) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 9298194936729743179822) (lf 6510272537) (lf 6510272537)) (node (lf 974951) (lf 122055320911886) (lf 974951) (lf 974951))) (node (node (lf 9530605704) (lf 878297596123529256) (lf 9530605704) (lf 9530605704)) (node (lf 1126003273486450842) (lf 9150539909450900865052) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 1117024662405972080) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747966) (lf 122060555403356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1279072875734867980) (lf 1116999922454822970) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8657575997) (lf 900815594260381736) (lf 8657575997) (lf 8657575997)) (node (lf 57731273498665) (lf 1071955127001006092) (lf 57731273498665) (lf 57731273498665)) (lf 3383707)) (node (node (lf 11745435815) (lf 1144039659006836836) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 1135006073687605300) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 120958292394076) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 466967) (lf 783720903631814684) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 1008916280176803898) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 8191345238716696985614) (lf 8389615675) (lf 8389615675))) (node (node (lf 12147957893) (lf 107214464712756) (lf 12147957893) (lf 12147957893)) (node (lf 11658900734477227950108) (lf 9150666010240467468316) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 17248821469) (lf 9371954913417183887446) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841393) (lf 8117414159328276348964) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10551960982613777399830) (lf 1135014321366990912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1008916278968844328) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 846761396367941658) (lf 8255283307) (lf 8255283307)) (lf 3326223)) (node (node (lf 101166412513444) (lf 6862900447727854010392) (lf 101166412513444) (lf 101166412513444)) (node (lf 16040714383) (lf 1144019870012129344) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 78074452492296) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 385063) (lf 8486340027006813945880) (lf 385063) (lf 385063)) (node (lf 5704933445) (lf 1080987067414872160) (lf 5704933445) (lf 5704933445)) (node (lf 2056403) (lf 103363488743436) (lf 2056403) (lf 2056403))) (node (node (lf 13490266249) (lf 783712106397941788) (lf 13490266249) (lf 13490266249)) (node (lf 3825639465) (lf 8855220867485170778140) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 9371954901322555981888) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 108862657576996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 878307492130979886) (lf 14429642887) (lf 14429642887)) (node (lf 9298023808194401697948) (lf 6862999530218191224862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 9372081028500401651824) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 1026937276360065108) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 9298167911833444024360) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 15838576691) (lf 139104396091621) (lf 139104396091621)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834159) (lf 9371954879332323426328) (lf 7583834159) (lf 7583834159)) (node (lf 52232641470535) (lf 9150422825756193669166) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980582645) (lf 882782499758440460) (lf 16980582645) (lf 16980582645))) (node (node (lf 1216014783430647814) (lf 878294296917508126) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711622825) (lf 9298023790048298139676) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 1144031966519083094) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527037) (lf 120959433146436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073885339) (lf 1116999922052169780) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 864785697729937448) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 1071955126732570632) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141303956119745)) (node (node (lf 125906229436549) (lf 1117015862219309152) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 864786797510000686) (lf 876635) (lf 876635)) (node (lf 110621361578709332567638062) (lf 891820490371940420) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 6420223628153316507676) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 8264979113515059462196) (lf 8120868889) (lf 8120868889)) (node (lf 2023655) (lf 140747018862606) (lf 2023655) (lf 2023655))) (node (node (lf 1269907) (lf 109962438205480) (lf 1269907) (lf 1269907)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 1144050658216755320) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887647) (lf 140752253354076) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914386186381) (lf 954870336271843392) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304824) (lf 9150368779262130241576) (lf 106115624304824) (lf 106115624304824)) (node (lf 66528037642341) (lf 16577052686) (lf 66528037642341) (lf 66528037642341)) (lf 3326217)) (node (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 963872586382098490) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762097385646) (lf 129754385449064) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 954846693215076376) (lf 13356032135) (lf 13356032135)) (node (lf 1564857) (lf 109962706780188) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 9150548933142830039098) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 1071934784022577166) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733705035399300) (lf 107215270019136) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 139101174472891) (lf 9372062967922403770396) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 9150621011627589025888) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 882808888037507132) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122606218076303) (lf 123158725681248) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463387459588) (lf 1117002670025932840) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 16577232932) (lf 16040960235) (lf 16040960235)) (lf 3277083)) (node (node (lf 101166412497032) (lf 7822176175558769311768) (lf 101166412497032) (lf 101166412497032)) (node (lf 16175079625) (lf 131954818515056) (lf 16175079625) (lf 16175079625)) (node (lf 17248952557) (lf 103363220307976) (lf 17248952557) (lf 17248952557)) (lf 3162451)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 1008916277895102488) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509879364) (lf 1117018063457157220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1728691) (lf 122055186694156) (lf 1728691) (lf 1728691))) (node (node (lf 1171595) (lf 109964250284060) (lf 1171595) (lf 1171595)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 9298239982621621616704) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768237) (lf 129753378816036) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1261038683667218440) (lf 1035935128356700206) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564735) (lf 900825489194090526) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 806222407751811080) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969585)) (node (node (lf 95119098552483) (lf 1117009268907638868) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 9150611973642008690728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 15973376110) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (node (lf 167133284139054) (lf 9150666008041444212760) (lf 167133284139054) (lf 167133284139054)) (node (lf 1108007568553951382) (lf 1035937877135769646) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 1071933684510949388) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745353871) (lf 109964250300446) (lf 11745353871) (lf 11745353871)) (node (lf 8254890043) (lf 1026930676673052700) (lf 8254890043) (lf 8254890043)) (node (lf 140202833862875) (lf 1144037464077221984) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131196) (lf 130855037943876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 109964250529850) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 1008900885806055464) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 12013633548) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506746634698944)) (node (node (lf 8412526037914533249156) (lf 1035953267949748324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925327) (lf 1080959579624177710) (lf 1925327) (lf 1925327)) (node (lf 132507192058031) (lf 107764152860740) (lf 132507192058031) (lf 132507192058031)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447589) (lf 7822176177757792567324) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 8855301945472603127860) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 9445471634152094990350) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147957907) (lf 1026913083346157608) (lf 12147957907) (lf 12147957907)) (node (lf 68723570860061) (lf 9298167905236374257692) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 8855446078252865290324) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 140752387571806) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832345229) (lf 1026926277485690944) (lf 14832345229) (lf 14832345229)) (node (lf 140750441922744) (lf 8486340035802906968104) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282196226605860044900) (lf 1112497969141694478) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260685)) (node (node (lf 1384489) (lf 1135039056821846128) (lf 1384489) (lf 1384489)) (node (lf 1827023) (lf 1116994973712973882) (lf 1827023) (lf 1827023)) (node (lf 7584211053) (lf 1071986465699643500) (lf 7584211053) (lf 7584211053)) (lf 3162439))) (node (node (node (lf 1188963496369373188) (lf 1008913529116033048) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564851) (lf 1035922482765021212) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 9298239979323086733370) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 103364428267546) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087519223940) (lf 123156846174304) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 139100906021037) (lf 900812295054360606) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007331) (lf 9298276029010826690656) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 891820485338775620) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 855771350710796430) (lf 126457260564582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846282987) (lf 13154803780) (lf 16846282987) (lf 16846282987)) (lf 3359007)) (node (node (lf 163834346553378) (lf 8486258962213521129496) (lf 163834346553378) (lf 163834346553378)) (node (lf 131956429406408) (lf 963886880033259604) (lf 131956429406408) (lf 131956429406408)) (node (lf 1007667) (lf 122054918258696) (lf 1007667) (lf 1007667)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 103365704188044) (lf 1008900884732313624) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698586323) (lf 1144030865128407124) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 6936714436824497684488) (lf 2007251) (lf 2007251))) (node (node (lf 11342520455) (lf 1116976279800709144) (lf 11342520455) (lf 11342520455)) (node (lf 2023615) (lf 6862972507520915324956) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 1117002671636545600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889607277) (lf 10335617050) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10268893331) (lf 131952939196528) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472877) (lf 1008900885134966814) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731139264581) (lf 9150666049822886068324) (lf 57731139264581) (lf 57731139264581)) (node (lf 70926889525313) (lf 1071964470836527172) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1335331) (lf 138551888470140) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8486466136592473571368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639378441600868458) (lf 14764703795) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326245))) (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 104465350049934) (lf 8265096191712208519192) (lf 104465350049934) (lf 104465350049934)) (node (lf 14832804037) (lf 1144046258291196016) (lf 14832804037) (lf 14832804037)) (node (lf 8121131061) (lf 6936714439023520940044) (lf 8121131061) (lf 8121131061))) (node (node (lf 17985404941) (lf 1008913529384468508) (lf 17985404941) (lf 17985404941)) (node (lf 12416622761) (lf 7896044218846057807900) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471708) (lf 1008922878186094676) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067049149) (lf 120958896275516) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 32437673631771) (lf 878304193998700596) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 8855392005370522796062) (lf 4228341807) (lf 4228341807)) (node (lf 1062975421309026468) (lf 806234502379896840) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141304224751857)) (node (node (lf 125906229436579) (lf 1117010368419266646) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512009) (lf 9150666016837537234984) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 882803944261713956) (lf 1957999) (lf 1957999)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 483379) (lf 6420178592157042720796) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 8855446057362144362542) (lf 8120885333) (lf 8120885333)) (node (lf 16443416757) (lf 107761669537806) (lf 16443416757) (lf 16443416757))) (node (node (lf 1171597) (lf 94569275416616) (lf 1171597) (lf 1171597)) (node (lf 855787295844221082) (lf 8265096193911231774748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 1080990367828803686) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 129755660517446) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569883) (lf 1080966174479351866) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581121) (lf 1144008874627416104) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 891811141905858572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 109963243782196) (lf 1794187) (lf 1794187)) (node (lf 140203773485231) (lf 108863664488518) (lf 140203773485231) (lf 140203773485231)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3277185) (lf 10134560903) (lf 10134560903)) (node (lf 16443220149) (lf 9150341751067296202780) (lf 16443220149) (lf 16443220149)) (node (lf 14832853203) (lf 9372026952319524274228) (lf 14832853203) (lf 14832853203)) (node (lf 140754200477880) (lf 8117459183229922230286) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537345157) (lf 1135014319756378152) (lf 10537345157) (lf 10537345157)) (node (lf 11658630518499585720348) (lf 9371972895929856196636) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15101321437) (lf 9372026969911710318676) (lf 15101321437) (lf 15101321437)) (node (lf 9408965512754617893054) (lf 140753327095916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 10335182874) (lf 1925227) (lf 1925227)) (lf 3244303)) (node (node (lf 92919941079177) (lf 1144050657881211000) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 1080969475228827712) (lf 13893165199) (lf 13893165199)) (node (lf 7584194665) (lf 6051162634893771505672) (lf 7584194665) (lf 7584194665)) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 1062952877763625100) (lf 6862999526919656341528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8043744303020015894674) (lf 1117010366875762774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 6936615359831718608908) (lf 2023635) (lf 2023635))) (node (node (lf 110511187370117) (lf 878294296783290396) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653869361316282518) (lf 8264925057125391384604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 8855446067257749012544) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889361469) (lf 891797395594592282) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429642899) (lf 138551552737404) (lf 14429642899) (lf 14429642899)) (node (lf 139100905971869) (lf 1144008873956327454) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162274341) (lf 9298276032309361573990) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 999920070535397468) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15235080355) (lf 1008922874092453972) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 8486511172588747358248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639781) (lf 1466472) (lf 139104127639781) (lf 139104127639781)) (lf 3309867))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 8855446045267516456984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 6862999539014284247086) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 7305757406889440149516) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 1116978478823964700) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 1035945575461994582) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224653501) (lf 130854501072956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10404369013426366930962) (lf 1026919680415924276) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 98415418343432) (lf 1892455) (lf 1892455)) (lf 141304224686273)) (node (node (lf 125906229469349) (lf 1035951072684589152) (lf 125906229469349) (lf 125906229469349)) (node (lf 876623) (lf 9372062974519473537064) (lf 876623) (lf 876623)) (node (lf 69826438324271) (lf 1112496872717058108) (lf 69826438324271) (lf 69826438324271)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 1532083) (lf 8264852999531353325596) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 9298239972726016966702) (lf 8120885273) (lf 8120885273)) (node (lf 974935) (lf 9530310670) (lf 974935) (lf 974935))) (node (node (lf 1204243) (lf 878300894658461736) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 9298113862040845713436) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 1135039060915486832) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 14764802140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10537361549) (lf 1144021520219095098) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705601592) (lf 8264925063722461151272) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642343) (lf 1153019920293822476) (lf 66528037642343) (lf 66528037642343)) (lf 3178761)) (node (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 864793394579767354) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 135804450832476) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 878304192119652376) (lf 11208351879) (lf 11208351879)) (node (lf 516119) (lf 810742501396086812) (lf 516119) (lf 516119)) (node (lf 16846151899) (lf 1144024268998164538) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 990869990327156750) (lf 8523833403) (lf 8523833403))) (node (node (lf 14295441541) (lf 102266125246522) (lf 14295441541) (lf 14295441541)) (node (lf 106115557187765) (lf 9298239962830412316700) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668572) (lf 8855473100950141190230) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841377) (lf 8117450188125295378468) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10551960982613777367054) (lf 1144021520621748288) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1859779) (lf 1026930677478359080) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 98416626303002) (lf 893035) (lf 893035)) (lf 3490073)) (node (node (lf 92919873962120) (lf 6420223625954293252120) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695945) (lf 117661167353942) (lf 1695945) (lf 1695945)) (node (lf 141303419363565) (lf 6936615357632695353352) (lf 141303419363565) (lf 141303419363565)) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 516143) (lf 9150422813661565763608) (lf 516143) (lf 516143)) (node (lf 6241820741) (lf 1117015864433901664) (lf 6241820741) (lf 6241820741)) (node (lf 2056371) (lf 107761535320076) (lf 2056371) (lf 2056371))) (node (node (lf 110512261243017) (lf 878300893853155356) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639449) (lf 9150368772665060474908) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 8855464081656258527296) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 120957285662756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 109962840858670) (lf 1253401) (lf 1253401)) (node (lf 9298023808194401632412) (lf 8264979101420431556638) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307497681061) (lf 9372081032898448162936) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002353)) (node (node (lf 10773132748219717271556) (lf 1035944475614822484) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127007083520135) (lf 9371954888128416448552) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057823917) (lf 15839158380) (lf 132507057823917) (lf 132507057823917)) (lf 3244337))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 7583834153) (lf 8486529178191163850776) (lf 7583834153) (lf 7583834153)) (node (lf 122609976631495) (lf 900825490267832366) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114405) (lf 8707745985290935238668) (lf 16712114405) (lf 16712114405))) (node (node (lf 1216014783430770703) (lf 878300893987373086) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 9371810766343270563868) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186910) (lf 1035951073020133472) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139104664395965) (lf 122058944790596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6862900449933387776138) (lf 1135014320561684532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575583) (lf 109962706878504) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563297027211302) (lf 1153019920025387016) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141303419248833)) (node (node (lf 6641602578041397330052) (lf 1117015865977405536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1486246157188972610) (lf 109962841129006) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192090855) (lf 1112497972765573188) (lf 132507192090855) (lf 132507192090855)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 6862945485923151052828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 8486340042399976734772) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 7231862345302922264590) (lf 2023639) (lf 2023639))) (node (node (lf 1728659) (lf 109964250382376) (lf 1728659) (lf 1728659)) (node (lf 68723839311931) (lf 8412724189696705167388) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 1144052857240010876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887615) (lf 14899019870) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572230797) (lf 963877535526600768) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 9297942731852075089960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129454227497) (lf 806234502782550030) (lf 62129454227497) (lf 62129454227497)) (lf 3178765)) (node (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 1026922981165400122) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 130853897093224) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 954870333587488792) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515687) (lf 954857689472204828) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 8855446063959214129210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 1152999578523205646) (lf 16980598971) (lf 16980598971))) (node (node (lf 954848893111255172) (lf 13423181963) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 103916399665325) (lf 9372080982320913285148) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772459235) (lf 9150666047623862812768) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808577) (lf 8781532987974186729532) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122608365592731) (lf 125357748478052) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459221259480481796) (lf 1135017068535447592) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726115) (lf 12616958003) (lf 15906726115) (lf 15906726115)) (lf 3293467)) (node (node (lf 163831125229602) (lf 7895963151853741735960) (lf 163831125229602) (lf 163831125229602)) (node (lf 1843401) (lf 136352865026168) (lf 1843401) (lf 1843401)) (node (lf 140753663541484) (lf 107761266884616) (lf 140753663541484) (lf 140753663541484)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 7449468943) (lf 1080973871933161496) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785989) (lf 1135032461966671972) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 9396092940) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 8120705081) (lf 7084360458003596869660) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 9372026958916594040896) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768221) (lf 130852890460196) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10268893321) (lf 1080971124630487086) (lf 10268893321) (lf 10268893321)) (node (lf 4362592315) (lf 963880282023968798) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 9127223304) (lf 130307497435301) (lf 130307497435301)) (lf 141304358969569)) (node (node (lf 99517145063587) (lf 1135023667417153620) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 9371972902526925963304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080994218402152620) (lf 16577839214) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375413))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 1369155863667130408) (lf 9298239960631389061144) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108003719927611542) (lf 1080973873409556526) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549845) (lf 84671925010446) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892837519) (lf 1026907585788018718) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124558541550665754) (lf 1035937875927810076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 1035953272043389028) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345000124) (lf 140750642741316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618172539877081226) (lf 1008913531397734458) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 1026915284315570216) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846534) (lf 9396215820) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770504547611443392)) (node (node (lf 8412526040113556504708) (lf 1035953271707844708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695883) (lf 1116988376643207214) (lf 1695883) (lf 1695883)) (node (lf 140203907735759) (lf 135802840219716) (lf 140203907735759) (lf 140203907735759)) (lf 3178813))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 12685090997) (lf 8264898035527627112476) (lf 12685090997) (lf 12685090997)) (node (lf 6376104027) (lf 9298023803242437673012) (lf 6376104027) (lf 6376104027)) (node (lf 140754200477940) (lf 8117450176030667472910) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295441555) (lf 1026927928699289640) (lf 14295441555) (lf 14295441555)) (node (lf 35738221977629) (lf 9371954881531346681884) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 9150593983432754987092) (lf 6510338141) (lf 6510338141)) (node (lf 9445881521099734106334) (lf 15838576744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832607389) (lf 1026927930309902400) (lf 14832607389) (lf 14832607389)) (node (lf 140750441906360) (lf 8855274917277769089064) (lf 140750441906360) (lf 140750441906360)) (node (lf 13282160193960349040680) (lf 98415820996622) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293453)) (node (node (lf 2751766537) (lf 1135039060579942512) (lf 2751766537) (lf 2751766537)) (node (lf 1958095) (lf 1135009372222488634) (lf 1958095) (lf 1958095)) (node (lf 70926084202601) (lf 1112519965682810988) (lf 70926084202601) (lf 70926084202601)) (lf 3211591))) (node (node (node (lf 1188972292462395396) (lf 1026904287253135384) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466535) (lf 1080958479038808092) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 9298276008120105762874) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 107762474844186) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087519273092) (lf 123158389948512) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106115557138605) (lf 8855193846986918133790) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 9372063005305799114848) (lf 15772442787) (lf 15772442787)) (node (lf 70926889590897) (lf 990899677141106756) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 999886538786652302) (lf 131954818244720) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907571875973) (lf 8855392010868080934952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1126030764565946594) (lf 13154312260) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3440927)) (node (node (lf 103915460010125) (lf 8855193843688383250456) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1008922876307046484) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 9127657480) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (node (lf 129754989961380) (lf 1116987275789402136) (lf 129754989961380) (lf 129754989961380)) (node (lf 14295916691) (lf 1008923975818674262) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 846751503716155400) (lf 2007219) (lf 2007219))) (node (node (lf 92919001325703) (lf 1116999920173121560) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368215) (lf 7084333436405832597532) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 1135017070146060352) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727731888189) (lf 129752707727386) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10671562903) (lf 131954482970736) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472861) (lf 1080958479173025822) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971973) (lf 9298240002412830916708) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889394241) (lf 1153029265337155652) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 303139) (lf 139651399639166) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 8855401018067335692328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441399517284) (lf 14765416540) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 9150539907251877609496) (lf 130854635823270) (lf 130854635823270)) (node (lf 16443482325) (lf 1135043457082949752) (lf 16443482325) (lf 16443482325)) (node (lf 8389566565) (lf 7231862344203410636812) (lf 8389566565) (lf 8389566565))) (node (node (lf 147336437276676) (lf 1026906486276390940) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416622745) (lf 8264979100320919928860) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1080980472224153684) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 122058407919676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10404224882845128286226) (lf 878307492533633076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228341791) (lf 8855446048566051340318) (lf 4228341791) (lf 4228341791)) (node (lf 1099004218327990436) (lf 846775145363636232) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 1135024766928781398) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490495625) (lf 9298239969427482083368) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574823) (lf 1062947929356861476) (lf 69826572574823) (lf 69826572574823)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 6862900449926877265948) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 9150593962542034059310) (lf 5839167513) (lf 5839167513)) (node (lf 991351) (lf 108861181181966) (lf 991351) (lf 991351))) (node (node (lf 1171593) (lf 107213927809064) (lf 1171593) (lf 1171593)) (node (lf 1126004373065261234) (lf 8412670146501176623132) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612375) (lf 1117019164847833190) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023726687) (lf 130855172161606) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362592317) (lf 6862972514117985091624) (lf 4362592317) (lf 4362592317)) (node (lf 62129454243941) (lf 98415686778892) (lf 62129454243941) (lf 62129454243941)) (lf 3514795)) (node (node (lf 6912598055) (lf 1135032459752079460) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 954862088592457780) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 1062958375723958342) (lf 140203773452463) (lf 140203773452463)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 878294296514854936) (lf 11208302727) (lf 11208302727)) (node (lf 16443154597) (lf 9297915703657241051164) (lf 16443154597) (lf 16443154597)) (node (lf 16846135515) (lf 8855301948771138011194) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 891790798524825614) (lf 2056315) (lf 2056315))) (node (node (lf 12147990681) (lf 1144021519011135528) (lf 12147990681) (lf 12147990681)) (node (lf 11658900736126696767540) (lf 8855473069064303984668) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 141302345490653) (lf 8855446079352376918102) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 140753461313646) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431759) (lf 1116999922857476160) (lf 52231030431759) (lf 52231030431759)) (node (lf 1614019) (lf 9150449844055423057960) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 12013748250) (lf 7449976939) (lf 7449976939)) (lf 3260687)) (node (node (lf 101716168319113) (lf 1144052856904466556) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 1116998272247857216) (lf 16040845519) (lf 16040845519)) (node (lf 8657969261) (lf 630578721601978376) (lf 8657969261) (lf 8657969261)) (lf 3162443)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 1062952877763625100) (lf 7896044216647034552344) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 1135024765385277526) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 84671790792716) (lf 2023603) (lf 2023603))) (node (node (lf 11342651529) (lf 94568470110236) (lf 11342651529) (lf 11342651529)) (node (lf 1515577) (lf 8412499009715336232988) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9150593972437638709312) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 103365099356196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671546503) (lf 139651064365182) (lf 10671546503) (lf 10671546503)) (node (lf 139100905906333) (lf 900815593589293086) (lf 139100905906333) (lf 139100905906333)) (node (lf 107598678076773038304280612) (lf 9298276037806919712880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926084087873) (lf 1071986461069115496) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1017911383462019235) (lf 1008922877850550356) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12027736546106338197510) (lf 8855446054063609479208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307900350637) (lf 974952) (lf 130307900350637) (lf 130307900350637)) (lf 3326251))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 4362461225) (lf 9150593950447406153752) (lf 4362461225) (lf 4362461225)) (node (lf 5839151127) (lf 8264979110216524578862) (lf 5839151127) (lf 5839151127)) (node (lf 7852564533) (lf 8781496932788888633356) (lf 7852564533) (lf 7852564533))) (node (node (lf 1215997190170861574) (lf 1116999920441557020) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16711688377) (lf 8855301932278463594524) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 1080981571735781462) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 140750105870396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10404369013426501148690) (lf 1035935128759353396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523341855) (lf 783720904437121064) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 135798813687816) (lf 61029942616135) (lf 61029942616135)) (lf 141304224555201)) (node (node (lf 125905424130181) (lf 1080987065200279648) (lf 125905424130181) (lf 125905424130181)) (node (lf 745539) (lf 9372080988917983051816) (lf 745539) (lf 745539)) (node (lf 69826438291503) (lf 103366106349628) (lf 69826438291503) (lf 69826438291503)) (lf 3473719))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 1466531) (lf 9371657643955939688476) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 9298276001523035996206) (lf 8120967253) (lf 8120967253)) (node (lf 2040055) (lf 129751902421006) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 878304193193394216) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 9371900838335818137628) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 1144046260170244208) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985967) (lf 129757136912476) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12684861595) (lf 109964048818240) (lf 12684861595) (lf 12684861595)) (node (lf 141300197744829) (lf 8412499016312405999656) (lf 141300197744829) (lf 141300197744829)) (node (lf 62129454243881) (lf 9529876494) (lf 62129454243881) (lf 62129454243881)) (lf 3211529)) (node (node (lf 15503532199) (lf 1080990367493259366) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 109963646435386) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 1071977664975962163) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178821))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123072213014) (lf 837764099160358940) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 8855392020763685584954) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 9445723835731228196878) (lf 17114833147) (lf 17114833147))) (node (node (lf 14295670937) (lf 107214867365946) (lf 14295670937) (lf 14295670937)) (node (lf 106115557187757) (lf 9372026939125384740892) (lf 106115557187757) (lf 106115557187757)) (node (lf 1859683) (lf 8855464099248444571744) (lf 1859683) (lf 1859683)) (node (lf 70927023841345) (lf 7305793462074738245692) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 87421577519247) (lf 116561655914580) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1035937876733116456) (lf 1613893) (lf 1613893)) (node (lf 909419) (lf 11006271524) (lf 909419) (lf 909419)) (lf 3162395)) (node (node (lf 828755251310133384) (lf 6862945483724127797272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843407) (lf 123158725492832) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 84671522357256) (lf 16175194349) (lf 16175194349)) (lf 3293515)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 385039) (lf 9297996766251510611992) (lf 385039) (lf 385039)) (node (lf 7852499029) (lf 1135030262943416416) (lf 7852499029) (lf 7852499029)) (node (lf 1859795) (lf 108861046964236) (lf 1859795) (lf 1859795))) (node (node (lf 7379454317793297612932) (lf 878307490923020316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120639541) (lf 9297942725255005323292) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 8855473088855513284672) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852565098911132447113276) (lf 122056797306916) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910025) (lf 109964250431534) (lf 1677910025) (lf 1677910025)) (node (lf 9298010295745849426076) (lf 8486340030305348829214) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 135802302988339) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002337)) (node (node (lf 10773348921001831055364) (lf 1080980471888609364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023044231) (lf 8486529186987256873000) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091565) (lf 16577822828) (lf 139104396091565) (lf 139104396091565)) (lf 3260721))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 167130062766120) (lf 8855464059666025971736) (lf 167130062766120) (lf 167130062766120)) (node (lf 122609976533143) (lf 1008916279371497518) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114389) (lf 999876090070286348) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671480967) (lf 878307491057238046) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 963880281889751068) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 1117015866312949856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104127525053) (lf 13154189380) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043492070650799079562) (lf 878307492936286266) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114341567) (lf 954857690277511208) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 806222408020246540) (lf 131407143526599) (lf 131407143526599)) (lf 9482770506747171700960)) (node (node (lf 8412526040113757855906) (lf 1135030264486920288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695939) (lf 1008901985586118702) (lf 1695939) (lf 1695939)) (node (lf 140203907735787) (lf 999906881429028932) (lf 140203907735787) (lf 140203907735787)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1006706695) (lf 1006706695)) (node (lf 11363716799950966136882) (lf 7084306414808068325404) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272724) (lf 9150422829054728552500) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2039929) (lf 8117306060842591354894) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 963877533915988008) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 8855446047466539712540) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918370892693662) (lf 8265105231896812109908) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140204578824415) (lf 129757271130206) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 121508719730843) (lf 1008911878976176192) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231151800) (lf 9371729708147047514152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500738601) (lf 882803942785318926) (lf 66527500738601) (lf 66527500738601)) (lf 3195149)) (node (node (lf 15503581351) (lf 1117024658312331376) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 1035930180420157498) (lf 7449731087) (lf 7449731087)) (node (lf 1974385) (lf 140749501890664) (lf 1974385) (lf 1974385)) (lf 3293509))) (node (node (node (lf 1122313) (lf 963877532842246168) (lf 1122313) (lf 1122313)) (node (lf 1515671) (lf 1008900885000749084) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 9150593969139103825978) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 9445804900524521013262) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087519273106) (lf 13423370412) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 139100906021045) (lf 774711505487986718) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789603) (lf 9298240000213807661152) (lf 15369789603) (lf 15369789603)) (node (lf 70927023743073) (lf 9445615774628938547260) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122606218043535) (lf 125357748936804) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940565910645915652) (lf 1144024267790204968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 12617932860) (lf 16846266603) (lf 16846266603)) (lf 3375389)) (node (node (lf 163834346455074) (lf 8264898033328603856920) (lf 163834346455074) (lf 163834346455074)) (node (lf 1974473) (lf 138551888281724) (lf 1974473) (lf 1974473)) (node (lf 1007715) (lf 108860778528776) (lf 1007715) (lf 1007715)) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 1117002668952191000) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 1117019162968784998) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 129751768203276) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 9297969746852769595420) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 9298276011418640646208) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224768189) (lf 140748495257636) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12416393353) (lf 1116999921649516590) (lf 12416393353) (lf 12416393353)) (node (lf 4362592303) (lf 1008916278297755678) (lf 4362592303) (lf 4362592303)) (node (lf 134705543946405) (lf 12013600776) (lf 134705543946405) (lf 134705543946405)) (lf 141304358969537)) (node (node (lf 125905424130211) (lf 1008923977362178134) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 8855473075661373751336) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399415980) (lf 17180917811) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 167133284139048) (lf 9298275989428408090648) (lf 167133284139048) (lf 167133284139048)) (node (lf 1108007568553853078) (lf 1117002670428586030) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 9445426598155821203470) (lf 16980549813) (lf 16980549813))) (node (node (lf 96217938911367) (lf 1026927928028200990) (lf 96217938911367) (lf 96217938911367)) (node (lf 105016045559963) (lf 1117002669220626460) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 1080989268317175908) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513899808129212) (lf 120959567364166) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 1026922978950807610) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1080958479844114472) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 16577036300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482761497348356702400)) (node (node (lf 8412526040113757855876) (lf 1080989264223535204) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 1135002775152721966) (lf 1794243) (lf 1794243)) (node (lf 140203907735727) (lf 1071964475467087940) (lf 140203907735727) (lf 140203907735727)) (lf 3277117))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 12416622757) (lf 8412471988117571960860) (lf 12416622757) (lf 12416622757)) (node (lf 6241869851) (lf 1144024268595511348) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284664) (lf 882783599270068238) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147990675) (lf 1035935127954047016) (lf 12147990675) (lf 12147990675)) (node (lf 68723839311925) (lf 8855464061865049227292) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 8855473099850629562452) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106302) (lf 15972810856) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121508719730829) (lf 1035935129564659776) (lf 121508719730829) (lf 121508719730829)) (node (lf 1597507) (lf 900825489865179176) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 1062947927880466446) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326221)) (node (node (lf 7046766629) (lf 1144046259834699888) (lf 7046766629) (lf 7046766629)) (node (lf 1695887) (lf 1144016571477246010) (lf 1695887) (lf 1695887)) (node (lf 7584211049) (lf 1153051258992459884) (lf 7584211049) (lf 7584211049)) (lf 3227975))) (node (node (node (lf 1188972293469052934) (lf 1026927927625547800) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1466519) (lf 1116987276057837596) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 963880284305670208) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 108861986488346) (lf 16846119099) (lf 16846119099))) (node (node (lf 2080579607) (lf 125355869429860) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138589) (lf 109962706796574) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 9372081019704308629600) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590881) (lf 8707854102468317904964) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 999903581552459926) (lf 131954818703472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 9150539916047970631720) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 16577495108) (lf 1941613) (lf 1941613)) (lf 3195173)) (node (node (lf 130304812884133) (lf 810742501127651352) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 1026937274816561236) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 129751499767816) (lf 2023669) (lf 2023669)) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (node (lf 129753983254668) (lf 1144008873553674264) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698602707) (lf 1026938374328189014) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 990866691792273416) (lf 2056439) (lf 2056439))) (node (node (lf 110511187370119) (lf 1135014318682636312) (lf 110511187370119) (lf 110511187370119)) (node (lf 2023591) (lf 7822203199355556839452) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 1144024269400817728) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889492573) (lf 130852219371546) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893319) (lf 136350985707640) (lf 10268893319) (lf 10268893319)) (node (lf 103915996946589) (lf 1116987276192055326) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930430971941) (lf 9150666050922397696102) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926621089889) (lf 9445795923012080205892) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11208532131) (lf 139651400097918) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 16577708126) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 8265105198911463276568) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416773) (lf 1144050656337707128) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 738667311682322444) (lf 8389566549) (lf 8389566549))) (node (node (lf 11611119757) (lf 1026927927893983260) (lf 11611119757) (lf 11611119757)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 1144030867007455316) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719037) (lf 12617318460) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10404368998033204142098) (lf 109964250480692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341883) (lf 9298194927933650157598) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 882803942382665736) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224751809)) (node (node (lf 95119098552453) (lf 1026943869671735392) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514207752328) (lf 9372026945722454507560) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856897071) (lf 1071955128611618852) (lf 62129856897071) (lf 62129856897071)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 417811) (lf 900806797361922076) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 9298167915131978907694) (lf 8120967255) (lf 8120967255)) (node (lf 1040503) (lf 120955809267726) (lf 1040503) (lf 1040503))) (node (node (lf 1155209) (lf 783718703467708456) (lf 1155209) (lf 1155209)) (node (lf 9224227824150620029082) (lf 8855392004271011168284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099679) (lf 1144040762612105318) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747998) (lf 140750776959046) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1279072875734867994) (lf 1116994971498381370) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4362575929) (lf 7084333443002902364200) (lf 4362575929) (lf 4362575929)) (node (lf 66527500755045) (lf 1062947927746248716) (lf 66527500755045) (lf 66527500755045)) (lf 3547567)) (node (node (lf 11342766243) (lf 1135032463510175844) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173398139018) (lf 1116991675178090548) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 140203773255855) (lf 1071965574978715718) (lf 140203773255855) (lf 140203773255855)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 107213927677976) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 9371702679952213475356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 9298023806540972556346) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 9445624756539425865742) (lf 8523849851) (lf 8523849851))) (node (node (lf 14295474329) (lf 95669055479854) (lf 14295474329) (lf 14295474329)) (node (lf 11658900736126696767516) (lf 9150620974244193681436) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 17248821471) (lf 9150593984532266614870) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841401) (lf 7305757420083579682852) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10551816850382935736334) (lf 1135012668542779456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630403) (lf 9298023796645367906344) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 16577151002) (lf 7315742819) (lf 7315742819)) (lf 3293455)) (node (node (lf 828755251310133384) (lf 6862891440528599253016) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 1135012670757371968) (lf 14966972559) (lf 14966972559)) (node (lf 8657969257) (lf 5682236760618164142088) (lf 8657969257) (lf 8657969257)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 8264979098121896673304) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 1144031964640034902) (lf 6241820755) (lf 6241820755)) (node (lf 2056419) (lf 90169349013516) (lf 2056419) (lf 2056419))) (node (node (lf 13490135177) (lf 107213927710748) (lf 13490135177) (lf 13490135177)) (node (lf 4362543157) (lf 8486285986010308657180) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 9298167925027583557696) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419804) (lf 107763145932836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429708439) (lf 878304193596047406) (lf 14429708439) (lf 14429708439)) (node (lf 7084401006900703232156) (lf 9297942726354516951070) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678058756990325784612) (lf 9372063014101892137072) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 116061638501487749844697152)) (node (node (lf 1351717) (lf 1026937272601968724) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 9150593959243499175976) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104127639725) (lf 2023528) (lf 139104127639725) (lf 139104127639725)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 7583686697) (lf 9298167903037351002136) (lf 7583686697) (lf 7583686697)) (node (lf 6376054855) (lf 8486340039101441851438) (lf 6376054855) (lf 6376054855)) (node (lf 7852433461) (lf 8117450174931155845132) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014782356905990) (lf 1135014318951071772) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12416524441) (lf 9150449837458353291292) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186958) (lf 1117010368754810966) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664527069) (lf 108864805060676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120407194837147) (lf 1080971125033140276) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 837764099965665320) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 1062947927477813256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141303956250817)) (node (node (lf 125906229502117) (lf 1080987068958376032) (lf 125906229502117) (lf 125906229502117)) (node (lf 876611) (lf 837765199745728558) (lf 876611) (lf 876611)) (node (lf 110620845065368920025317422) (lf 1071960072789655603) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506487))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 1466515) (lf 774711505353768988) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 7084387492795500675124) (lf 6510256153) (lf 6510256153)) (node (lf 2089207) (lf 130851414065166) (lf 2089207) (lf 2089207))) (node (node (lf 1237139) (lf 878307491728326696) (lf 1237139) (lf 1237139)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 1135043458961997944) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985951) (lf 130856648556636) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14832345243) (lf 109964250579008) (lf 14832345243) (lf 14832345243)) (node (lf 141300197728441) (lf 8486285992607378423848) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500754985) (lf 12013649934) (lf 66527500754985) (lf 66527500754985)) (lf 3227913)) (node (node (lf 11745419427) (lf 1117019164512288870) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 954865387127341114) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762365821102) (lf 122057804021854) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 109964250251288) (lf 13355901063) (lf 13355901063)) (node (lf 1515699) (lf 864785696924631068) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 8265105217603160948794) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 1062927584633618446) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295670941) (lf 105564660129856) (lf 14295670941) (lf 14295670941)) (node (lf 106115557187741) (lf 9298275991627431346204) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 8855473106447699329120) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808625) (lf 8117450201319434911804) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 105014032031887) (lf 117661167542358) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459221260487139394) (lf 1080973873006903336) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 876643) (lf 12013830180) (lf 876643) (lf 876643)) (lf 3195163)) (node (node (lf 101166412513416) (lf 7084306412609045069848) (lf 101166412513416) (lf 101166412513416)) (node (lf 1974479) (lf 126457260376166) (lf 1974479) (lf 1974479)) (node (lf 17248952559) (lf 90169080578056) (lf 17248952559) (lf 17248952559)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 909359) (lf 963880281621315608) (lf 909359) (lf 909359)) (node (lf 7852433477) (lf 1144037462198173792) (lf 7852433477) (lf 7852433477)) (node (lf 1859763) (lf 120955675049996) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 109961632899100) (lf 1155211) (lf 1155211)) (node (lf 4362543145) (lf 9371729701549977747484) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 9150666030031676768320) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 11006705700) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3825410057) (lf 1026916381881040942) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808193998979228) (lf 9150422816960100646942) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079493) (lf 806221308240166920) (lf 134706081079493) (lf 134706081079493)) (lf 141304359002305)) (node (node (lf 10773348927598900822020) (lf 1117009265149542484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466157489772093634) (lf 8855464068462118993960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590573) (lf 15972810803) (lf 139104127590573) (lf 139104127590573)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 167133283991592) (lf 8855473066865280729112) (lf 167133283991592) (lf 167133283991592)) (node (lf 1108007568553951430) (lf 1026930677881012270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114357) (lf 1062926485121990668) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222791) (lf 109961767116830) (lf 11745222791) (lf 11745222791)) (node (lf 4094124059) (lf 1008916278163537948) (lf 4094124059) (lf 4094124059)) (node (lf 123710025195735) (lf 1135030264822464608) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131228) (lf 129755526299716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8043618172539944263818) (lf 109963646165050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 963864889532268584) (lf 12819325103) (lf 12819325103)) (node (lf 127008828350631) (lf 9395658764) (lf 127008828350631) (lf 127008828350631)) (lf 9482770506747171700928)) (node (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794255) (lf 1035923583350390830) (lf 1794255) (lf 1794255)) (node (lf 140203907735783) (lf 1112511166905303108) (lf 140203907735783) (lf 140203907735783)) (lf 3440955))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1543577607) (lf 1543577607)) (node (lf 11363716797751741530148) (lf 900812294920142876) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 9297996781644673400884) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658034793) (lf 8781388847497343172622) (lf 8658034793) (lf 8658034793))) (node (node (lf 10537345171) (lf 1008913530189774888) (lf 10537345171) (lf 10537345171)) (node (lf 68723570860085) (lf 9150593952646429409308) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371950412022486253726) (lf 9150548947436481200212) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 140204578824383) (lf 130856782774366) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12684861581) (lf 1008913531800387648) (lf 12684861581) (lf 12684861581)) (node (lf 140750441922748) (lf 6862999535715749363752) (lf 140750441922748) (lf 140750441922748)) (node (lf 66528037642281) (lf 891811142040076302) (lf 66528037642281) (lf 66528037642281)) (lf 3244301)) (node (node (lf 15503515783) (lf 1117024662070427760) (lf 15503515783) (lf 15503515783)) (node (lf 1695943) (lf 1080966176693944378) (lf 1695943) (lf 1695943)) (node (lf 62129856946281) (lf 140754065293416) (lf 62129856946281) (lf 62129856946281)) (lf 3342661))) (node (node (node (lf 9740061028098481635332) (lf 1008889888743620632) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2023609) (lf 1026915283510263836) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 9150620990736868098106) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 90170288537626) (lf 17114816731) (lf 17114816731))) (node (node (lf 954862087250788484) (lf 116559776407636) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 103916399599773) (lf 6862945487022662680606) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772475619) (lf 9372026976508780085344) (lf 15772475619) (lf 15772475619)) (node (lf 70927023743041) (lf 1071960072790016060) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122608365592719) (lf 126457260105830) (lf 122608365592719) (lf 122608365592719)) (node (lf 125908377215173) (lf 7896161319033439420456) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943843) (lf 13153894451) (lf 16040943843) (lf 16040943843)) (lf 3490077)) (node (node (lf 163834346553390) (lf 8412471985918548705304) (lf 163834346553390) (lf 163834346553390)) (node (lf 1974497) (lf 139651399909502) (lf 1974497) (lf 1974497)) (node (lf 1007699) (lf 120955406614536) (lf 1007699) (lf 1007699)) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1144024266716463128) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 1117024660526923888) (lf 14295916741) (lf 14295916741)) (node (lf 8121131109) (lf 130851279847436) (lf 8121131109) (lf 8121131109))) (node (node (lf 147336437276676) (lf 963877533110681628) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120639513) (lf 7084387479601361141788) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 9372062987713613070400) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 107764756545596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101165338640520) (lf 1135014320159031342) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592287) (lf 1080973872335814686) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260036) (lf 9127780360) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304358904001)) (node (node (lf 99517413499043) (lf 1035945575126450262) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 9150620980841263448104) (lf 13490512069) (lf 13490512069)) (node (lf 1135037413930598572) (lf 17181335680) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1135017068938100782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 90169483231246) (lf 16443547861) (lf 16443547861))) (node (node (lf 7600842271574514024582) (lf 1080971123556745246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138001528627387) (lf 1135017067730141212) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862863) (lf 1117018065336205412) (lf 140202833862863) (lf 140202833862863)) (node (lf 9335178535360133824700) (lf 122059079008326) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537051025421) (lf 1026927929907249210) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 1116987276863143976) (lf 17114325167) (lf 17114325167)) (node (lf 1108012517094375590) (lf 806234502648332300) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162371)) (node (node (lf 1368103) (lf 1080989267981631588) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 837768498280611892) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 1112519962998456388) (lf 140203773485287) (lf 140203773485287)) (lf 3309885))) (node (node (node (lf 4764852231) (lf 3473791) (lf 4764852231) (lf 4764852231)) (node (lf 12685058213) (lf 8486258964412544385052) (lf 12685058213) (lf 12685058213)) (node (lf 6376087579) (lf 8855446060660679245876) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 8781532962685419290638) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295474323) (lf 1080971124227833896) (lf 14295474323) (lf 14295474323)) (node (lf 68723839311901) (lf 9150611967044938924060) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838175) (lf 9150666041026793046100) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099733975230) (lf 17180917864) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873420) (lf 1080969473014235200) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 1071955127135223822) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162383)) (node (node (lf 57727112224777) (lf 1135043454868357240) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 109964049088576) (lf 14966972615) (lf 14966972615)) (node (lf 8657969263) (lf 1153052358504087662) (lf 8657969263) (lf 8657969263)) (lf 3260743))) (node (node (node (lf 1188972293469052932) (lf 1035935126880305176) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1564839) (lf 1135001674567352348) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 1008916280579457088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9372081034554964132026) (lf 120956614574106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838675991) (lf 125357413204068) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472885) (lf 954857689606422558) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 8855473108646722584676) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 999906876395864132) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999903581552459918) (lf 136352864755832) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 8265105207707556298792) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68727060930661) (lf 13289021510) (lf 68727060930661) (lf 68727060930661)) (lf 3227941)) (node (node (lf 130303739076749) (lf 837764098891923480) (lf 130303739076749) (lf 130303739076749)) (node (lf 102157552558725185994768402) (lf 1117009267364134996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056437) (lf 130851011411976) (lf 2056437) (lf 2056437)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p30846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f043ae50538f2208e23c2c78510921e3a3ffc84b0ffd4146329843aa09f0adc0fb504d88c21b4427284d28d83026c06886c0a09703442368134a09300cc05050478ca6193c26b50458ca6193c266504384f6185c29e476d813e1d4c3aa884910961db43a68127000e01ea7dcc03300f51dc67dc80f28d4f20ac3b8469d8d3a1a9c30d504180ce0e841cd503f8446174a81ec1dd1efd40ee81980a0a0731a340a28583206f3cb40515035849e093401850339e5a160a818c1db032540be01981e11ef91e5e4068796a05b013c211837ea057070c7874823901a208a26ac2af023d134626a83b709a140a61dc83c1099d3ef62dd85b5078d277e08584388dbf193c19d8fbc8587193c36f426784960bcc13382c3009a067c068803092cf199c32386e90b521b224b1c96712c6277c38189d48fdf06147a9475f8ebe21243a547b38fde0eca3bac2a701e1051e3d988590eea051a813c757204b01ec811c83b0e9d3e463268f908cc719343315021844607542e449d987860eec26990190999215e4ec8856a03f1d8440ec84b103940767df82548cbf0acc32f501b87760fe404b8099011e032280cc09b01320ccc0878178a02f0cd438f83589fb302641988fd88577090c09182baa02b090c15d501381360264808c27504e205e2803c09b0132401a807c7c3201b216442b465d8c9a0ac432e500b88be058c093500985020d623e7c84b0f9d401e199835904ea05e2802cf330ea53ffe1af803b1ffe027a801c401087540061af80a11fff0dc47fec75d0f821f5a7fdc7dd10761d8a7fcc2151c791e7e421879e9fef21643d94ff58392088c13881e89fe7026c04c80971c3238340b18e089fe305046f64fef8c7a03e27f6c64f0b6e07c27f5c1cd0a7d3fa60bf82549fcf193432e4fe58c9a197a0b4c243064a048c322829f01fa05a27f1c6390b221ada7f0c33306b13f7e0e48222935b1934158865e92bf184435d4955867e17323b5c76b135a2754385895e8ed71dac7ef870712a93f7e384870b13593f56154833506a505a60b48f8d84da3e343bd47a586763f523a3c7470f49095612082549fbb193c33686da9fb7026404b80c893b3216441e496792ce1bfc37d895e92cf276438489669fb30d647ebc27304453f5604d824b0cf20b2a7e9c5950d79210642188409fa318e435d417f8f3a20fa0bdc17b050205fa7e7c60f0d6d3f367528fcb856e3a027e4c63d0d751f263a387c89f8f0cd41ac4fc589e2147a40bc833102d3f0e32686331f8209cc32e48358c9a18dc153865c8e931d2441a85fa9f8313c429f4fbf8f8a1e76428879c9f7b19e436f47a78e921e9c136481390b2204a418c83310613eee336861a9f730bf407b476b92c61c344d847458e8a1daa791c24b1e453ede125864f0cf2186a7dac24904cd3ece04b8027002a06e40db83090411395e04c8215042e395a791c6791e453ec62b58582845319b436e4227844e09fc1144faf940a113450046c188ce04d235ec6c10bfe1af27d6c24b0ce60b227d5c6530212100421c4fa98c1e14827d3c24b05853e8e3268fa296fb18ec35f45298c9a2df2291c65103a213e429e435b8a461804294435786b609c41ab4fa58d521cf424d8fa3856218d43304fa1992233dc3848cfa83db0abc08f828503d93e7e64b8d0d0dda343a7cec63f0a3d3e6e39083350dbd3e6615781ee90331f542ad87438e8620627cbcf711ee63e5640f87d190761f427c9c27f06a53e4615686628fef1f3c42587f69f1f012c1c04f8d90861eaa1cdc36707353e2e32682b10cc528a651482810dc13e2632985b5078e101c262867708720a0436f4f878bfe18442144f858212047a7c1c6d109ce173c1e084cc9453193c21c86110db507c60e6854083d707ac13981f0944b0ac43304a2394462894514844114592e1e159866296fb0acc3304a27944e2e1c5c7844116f9289e5138b7f08862de2513c447089a2dda511ca21144e110c5114a21888e11345104f8183aa13c429e49778c66196a468c8d10a9e25da7bfc0391efb02847bdc2371ef31d5442587909eef178c7b84f7590921e127b9c35f0a0a00dc1b9474181421d5c3a087d106e53dc628285809edf0a841aa4f6d8eb23dae41588029ed30d7c285803d06e53d9e31c861a9ecb00d40ef807a8f171d0c3c54f638ae20f1a0cbc03d06be0dcc0cb8f618faa1e0640687809ebf11a430d4f5d8bda15c42cd478790961e1a7adc05f1eb3086c0584f5781623cbe79787869eab11b41e34f5380721dfc0504f5187b617327a7c03d03b63d3602d807a9e9715b410b81f48cbf18c432f4f49807a077428481949e8f0aac1ac4f4590a220da3ecc8490fb13d0e2ec85809e8315ac2c04f3f84da1e6c42c87a69e7b1e1442487529e77017c0584bef8a5a2fba794c3410cda3ca279cc0b1075607d279bc7531e6b21243af4f3390921db2798c76f1e5f212c3b04f2d904620343ad477f832a1d5c135c83b0efd09a6134826b06953cae23b86270d253ca632784c30e2a1b7a793c0d701c600c2792c651039a0a2a791c33b05953c8619d8679058d3c7e1f480be835b06740d680309e3b0aac08f4f1b8c9e1714683c1d50a852e7e78d8d070aa62e7a78dc5450a922e8a78cc54519913c5e0e6853c9e2b1514277850c9e27029c1064f11821210e2787c4ef0a5d069e0cc81a70061) (ReplayFast.packedGroup 6 0x1d4c3c58f351441456e01c8185014a3cf47a5515990b21d843aa80a2a2af1d4c052515580a2146c84251538e7a1cec33686e2a2a31774817514f89e214f28a6c3b90b35452e40b87aaa2933cf40fa514780d20a2a8a2c4010871439e1ea90e6a287078403d90dd06e1450622e812aa247116c891513f8eba027a89ec3710fb21f3289dc50906e544e6258880b0fbd44de31d86baa26b1f643a55133808e03e2898c7d106e144be36884cca25b3cd4057512b8d4e1d9405751298d021612893c6870bca161a892c18503e9448e26d84809eab0f947aa51218c7e148288fc0670061447634385e50b0543b610a90ed0ec202c2876c7870ad6085487687e4a23743741b94f57842a3d5c8335119800a0dc288bc7ad10351ece0fa878d0f6544561e085c8a227154c03d511188260dd2887c21d03e9443622d87b2a217104c1b85109830e00c2883c45d0251441620f861aa207145428e861aa20313c429050ff905a16ba87ec52d071943ee2d790f9905a1f8287bc0d1026943d6019809ea1e7013c2119084a1e300ec1b850ef885e3c3a876c00f03e943ae02a80aea1d30f841cc50e780aa3d6284fc0550161421e10b8bb8a0d30f8c03680bea0cf15ac830c21503ed4136269902b8cf20cec1624f8984363cea7c1c1632016001c0574f198aca086c2d84f0f80be0e2a514c0550ea63cd40584a21816200240fa48639e6a216610a8f3a90a30154427c2150161212e2dd8f8890930d7c843484387ca3e0a41dc3e9213d20e61f29066906f0f9483448338c9240aa415c64f1451209e2298a209023192478745318c9214c2299c6490a6514be324852e86e30d7c1b8437586be0dd21b7c35f06dd0dce1af83728cb3191432c46cb8c8e1b2a363c6470d8d1b2632386c887130d841c4438d86c20e32407c5471e31094e120825284af090412b438b86c20e2a3f9c24b20c11f2e1f2904c8f731f2c3dc45fb908617ea3d4c8430f511f0642187f28f1b1f043c647838f821e0a3b4c7c10ed11f9642587e48efb212c3be47f5901e1fd23bbc80f0eed203641988109013214441b47fb90a2213a3dac8510f691de642c87788f7f20343df47f99056218a3f8c82b0ff51fb641d87f88fbb20ec3ee43ff90920ffa3d6c8490f59004642480108fd7212441347e9909220222fdc8390bf50ffe3f883fe87671fac1d947e78fd20eca3f2c7e707651ebe3f683b28f5b1f941d9426d8f5e09b23d5c7ad04d91ea63d5826c8e7f1ea413640118e7e0042872c09b013205ea79dc3cf1e75438e02283808cbf193432f50438e5e3e424b3c32b12cd3fae3288fea93bf10244ef42298c9e08a27e0c6511f813f5638f8fd49f37193c7cd4b878c9a2e1a4bbc64d12ed28963268a249f0319447c041f18ca207c209bc09b026d04ce04d81328273026c09c413b813604ea1cec36707390e5e1b383969e3f026478f40bf813202fa36dc64f0db50b2e12582ca8593092c16446e38c9e1b8a36ec64f0db904d604d813488170da420540a9812e02a2330c64d0cc1196e326865a8dc3193c370453f8ca214fa683c6511a0d150e32885428a77194429d4f178ca23c5a29ec6510a791506328854087330d9c1cc44fd86d613f21bec36506f90e0e1b2838287030d941c0418d849a0632788c6531e2110de3298436887f194c21f44398ca610e221ec65308790e161b283848c1b183482150e18e4626b27c7c3651f1d437e206849c901720ac40550dd8f9e1d321c2c051084214741c250db87c20f1a862c4652189436621783b307161f9c42587daa1af0edc24e482d901a20b286ac04d036d018e03180650515434e2b285b08ab314b42ac50d186e6433e7ca8580a19b111403c502d86ca40b23a8c7c10ea13d1602d8fb8837b09b42fd8f450f5106d60de80190369432e31c86bea193100c23950c782da0a2a862c4630c35430e005812a8e8300ec3a050c180360f1a85fc78b0ee51ec613687cb0f61418e39c90630e751dbe425876ea17b0aa41a850bb94e618c42268a7c86ff0d941bf50b99c2242de75181411cf142d60f0807ca1671d343aac84b0ea942c60d481eaa15f0da41e350ad86ca01441c04ef58066424a777ceef0d0e3bd2825c09b20953c861258f20a157255c4b586f112c9200e401882b0fa542a6230849ca14f19dc16150a58d1a160a851c03303c202847bc823c8edb00cc3b64bad97522e443788baca1431af41048c20a13f1b4c11085cea13b42740a281431c19427670b813f1cfd426e82884d0858f092c16350998c3641cc1b583c6a12f0d2417347998f821e62845c01321154256200861aa12707847a64837906e17ea844d08902554246023814b211f034407c508d804206da845c0210365422600581f8a10f00ec2828740a10b0d941c2508387ee0fcc640474f80460f1a03fc83b0e9e01f603f800100f942062098ffea0ff0a041a8507986ca41e424d507d8842106c839507b86ca013c1c250798842106c83b443b899a194c087843a858b092c1625077a0e60f1a801c653200541d67d3867ea0e715e42bb861aa0e3014c03c506f85420d42836c1b904ba0a2a835c02d078d41a636c84d2a0cf17bc832c6d10b9d418e31886bea0c319cc162505f86d6186a82ec2ab06a1416e26e8482a09f0eac82750599eea206a82bc365074a40b282ac82105ce1ef641587bc8ebb)) (q (ReplayFast.packedGroup 6 0x4b1e26183410dc148e60ae80a8a25b09fc1ac4e8ba0a248e421c4e6581d6036c0184bc18872209a5dfd10314df01448424a6b977e2f0453582cf14dd2f065df82d105aa2f025f3d2c716e2152c5b64bcb80aa44b403d4bbf94da2efc16d8bca979339945f38bc9059e2f6a732ce6517960b5c5e04e6585a60b745df41079cca058c7454103820e040c01852d380760282968cd5300aa348a899c249049e44ca967c6ad09453e0e7998f3507a63e0a8b0c5eb24f133568d58cd50ec2000c8b051b5807646d271bc10b0061389e29a839c995f389c2858e36943b01540564a198cce4a3434987fb10b5285e50b8caf1432111c50e4caf8896112465a4a179952285c2298caea59b09bc33052cb878217ac2cc52038c46480a34bc62905c2095434b874710a92b962a78ae4a5933fdc42652c78aae1534662500180764002962c3c1076e450e328864f0b91402e02a807a9e6301bc1cd4ce7809a03c266dc0372285335e28285071b4533568d58a239e62402a413ca23104e3354224844519b5335666b844f19cd209e22888270896335287fc04d01ea03cc12490fea587018c04a52c1a5824b0c65e855519914b0e2a98557197d4b065b78b710aa22daa95fc75301414af61ed85ef07f14aee2ec8582a57305842674f6d9eda120295bc45d09054ad60338398a567017c1c65033a0660292958c80309094abe20992ad86e2200c24052ab8ad607e2954c2f501e94a9e02d838aa54b00ec04f52a3906a06ca950c5b9253f075429e529d839207a294dc46d026d3e6e25d8f9b0c223c4294cc031206a073c14552978cde19c41e3432b86561b2294ac013004206ea949c21703ed490601c850724811d061af8740a52319ac80a42c7865e0b1a947c62708fa1a4a946c6670d914a2e75892898d0e3ada943cedb1dbe1a1c76552858dda0c841a552838bfe180c25d843905020b0a940c5b70dc149fe18f834aa4fb3ef436e527ba4f62dc45b6854716d549ee93d85550a9e32ea93dccc50a9232fa93cc5710b3949de33682c2a0b7116c82d527588c20f941e3527380720282926c361249949c6296926f8ab649b63a187e0a4d70d0437152698816466a933c3b9205213341a086dca4cb15c42cc51c18ae247041e351fda3fa43da931c3c10b3549861e0849ca4bf1394897525d808e0564054525b884e441292cc46d24af052c87b525588ce04e2897c3e5225d44b6896874aa4a7050422e848087670ecc928cf6b08fd46662d0859b0cde4662927c5750ae6108420d861a8f071e0c412524da1fa1594909524b8d52126a924c1850329491e1f384cea48b20742c05243806649062c08f2d014148fe79a878ea47b085479a8f751eb248ee0049206a41f0d9c907523987be0e6a868c35f0a0a178c8685237803e025291ac46d0301442e01b910aa46715c42e7504b82e2412a918c3b7017643da908c641242143fe067828a8f5f43fc3d7522f801201ea8ecc20f23b148b6162867b078d48ae2f18f96a45310bc2584f49807a3d227b0cf610329489e01880dd037548963a8807aa44713c430d522188d611a48fb521fa22e160290ec7b1108d486e23583c6a43300f42858374a42f216c364521580be0f3c05752138fba1f9a908c1af1f69483e1f09076a41b086c059520b842a07ca904c215240f15ac0fa5205827246ec09a4f5987aa3d62901c2950cb148061428224a3ff127c24e863b0cde186a19dc67906761b728fec339027147ee3fd8690a3f311c423791f78a22145c30d51f5903a3d0a8f9c1d109f206328f8c50b1e8715947a147f786e21fdc22b4f778ad63dda8f7c45f23db0f443d651eb883a466a8f4c7530fb21d6c3c590fd00123d2a8f3c17502ee0a2a8f2c40920a1478e1168b38a3c3053c8efc0d1027147761e381390cf60b128edc461093547660b080bea3af034c219840aa3ab09c40be51d38ada07d28e8c06900d60a2a8e7c05108e211bc8819084a1fb0f3487e50c782de431a8e6d19b078d472e81584d6a39300840dc51c7a0e63d528d6c36723594716038828aa3870ce416251c186d645aa79bc0af1e6e027a8dfc5711eab026c7aa51bd894204e48ddc3390fe546e6152811ea36f00ec28291b5a33a027a8d9c047015146c610a81851e7146be0ff804901513d267a487810faa44ea8d6c57121b5468e21791a2995710bc2968caaa3570f4c0b180b2a353026c06880f1234f066c01851a581e2190c07947ef83ba1fba8d1c3cd0a5a0e228d0c03b0a12467e050919d9ffa0dca8cdc575233315cc30d5197807646428cac0f101e6190c7da5193871a083c29585cca323218c05048018fba20028c7c797046d4636217838aa21f15b40c2910ea3170a041145179806645e28c4c4ff06e5461e1b283c6a30b185421c518383b201ea8c0c04f0701458e1e99162a2ff034c205517d805606da8bdc51b215945968b28f449e770e347fd8f3aa2f3104c1b887d70eba41228bbc03303b641243ad87570f02408c3e88fb900fa0dc40048113081a03ee0c9825101eb03ec00b80f4a2eb076c859d04921663ee28b9c21722a145c6288851706ee4314250916f8b160f1a8b6c46f0c3545ae2cc90af8d5e1a7c86290af0c3545a619b87f2a2cf459477a4f4f9e9e45968599048a2c7058c057486390c61d4a8b0c7550149457e352861aa2bb1aa42cc4a218eb6) (ReplayFast.packedGroup 6 0x82c4e286ff054e1e9449e831b0f3e1f1c1a5479f813226e44528959004e270410589c50dfe025c1538209040e1e9449e831b10f6245c113818f0c3a0a6c3cf884126fa4e2432c89bd125616e40d283f511a121ee0c7829b045a23640d2937712550a9e10583c5054e1662105c8a512b2025c04c887b12e6081c2ca89bd0462082a4b9c9b9004e270445289590536063c43d81a512564e243ce87c5218624f418d8973137a1c241a54973914a256401389c110f606944dc829b031e24ac9c4879d0f8a430c49e831b06961c2c4b9487b812e236411989bd0b2a3ecc1034027914a256401380991f162364331827304e2088c43d48a5804e22947c889c091770c0407c48a5939224ac4dc8027013602647df830305da0c044e2893d114a19a44d390071fb20fdc45d8917137a048c37d8ff8934f22944e28623052a269c7fac6fd08f61a4c9bd88529f7f009c1ab49c9804e0bec1ab49b9804e0b344dc835712b126e616689c912564d6c4dc88d893930b3c9c149b9812e0b341048233137a16544e282d3127a4d6443dc22d122d009e3729019004e24f447e87a58f4a272486189c5012e082410382cd05da0bcc0c7895912560c8414786291f7d082e7fa8916804f40641058959004e21ec47e497387ee269a43dc09726cd009e10589592032025c0138015004a026447e8209040e0c040dc80c9011a03c2105c20b11f90a9e1fa897284170c6c80c86e5012e082c4de8209040e0b3415387c706960a3c14b938c854f025c80c8207031e082416686e501321e7c42082a713820a6c9c4892b061206944e288d90c3a08b432c89170a9e089c2dc89b8854f025c80c8207031e08241668723138a0a9c46c81a526dd0a9e04b9019040e0824013801503b206e413082a68417406443d820a9fbf18742ab865890f7175415a8097004e005404c8209040e21ec8728307037208c448b833f1fbd21ee04b887b040d4df60c789c521ca0c1c9b7c92b051e18a412950e586860c4411981a511b121ee04b809901920eec7d9871501220fe2105c5d506360d0c80c86e5012e0eec04c89c926fa216c3ce87b50416229416892910246032410388bb21ca139c39c83f901223eca105d019012e082c4d3887b138a0b4c104830712560a3c4c7c62904a921ee18684972715082e1a19019012e136439c830d04164e2c9b7849901ca263c227887aa6fb19ac18d809926fa1b2448b85a3044d4e3646c81a51255406604d83c50be216643558fad127a1aa480c89592717026c04b815f114a0b4485c501981360f142f885990d561aa404b872d0e2e269c4e4815f13b2406445288bb213a12ac75253898c46094a9c3c63d1f694e1639382ad1fc94e0e16e893d218627129c0ce41056e38ea9bfc6310cb54df62d486f70cd60caa9bdc79f04a94d6604d9358a02b19a480a53798dda1b2e33386ca866f0cdc16553778c463efe1298fbf06954dd619b85cea6e720d49b8cf8b03714dbe04b8027002a08240dd50c381360be47d641f79eea3ccc0fb81f30762430a9b6c69326d71fec41f531b867e49da802c45d263640140515019813602640bd83c307764064396871709994da633586caa6cf0bec104536589fe46d29b1c637054f0a9c3305361854e18dc7da5193879e464a9afc30909414d7609f82b705d3029417487bd8f7a1d629adc097034a080a03bd02300ed4d6619b8fa6a6af1ad42ce535586ce0da497453538e223f929a8c7e30ed221629a7c6350a514d367fd90fca17f117415b9323217e4a4a9a5c30106ad48a622d9228a69308dc14b8238a68f05749985345830a3d2a9a1c6b30c354cf623083d926794d060ed823ca5e7015c979533f80da00c299ec4e309a54cee0a580a8a66b439c10d9334a1d70f4c8755339842a4cde4279335a47e08da998c04926614cce0b780d123b94cc60fd80a885cf0d2417352938ada4a4a997c2af03cd4cb602f90fca6570efc0185329892603e2993c6f919054236009908ca61b0084291839aa1f70f34986482f879a43ec986478d8f1a20ba7bdc3d707463d36033839a8ee713c429d43af80b63d3489a90fc875b3dec05142e78d160b9a006c3ad001a0ebc99182b70ee64c963c581f8a6470adc0a1812aa643097c0d9531f829a412a98ec0cf023603da98dc141024d4c6628c85130c354c5e14a8256a62b0f5c1d35313838613bc298531187d201b429a839aa0d7026c23882c120d502be1e780aea61f15ac91552b98ae249d485383c6a327017c79a87d9232602c2787c1b7036a0624130861a86fb0e7c1be40af8fb23cd402f8f0f015e10ac95c530d80b60e32985c1db00f5437e09e90dea61319d493e480386e2200c23f530788024c160878438a6070e7c1bf513f8906201e89f8806a603139c2f883f89edb3db405252ff83c23ee297ec7d106dd4bee35585a0a4971184272924aa38b3db405146c78cce1b1a037c06f23894be60b8813aa5ef04fc7c152f580964212979c0590f4d4bc6609845117f54bbe053820886ab0cd41aa52ed858a04e286dc36721b506f627781bca5d701b41f1839886ab0aac1aa52e982124142973c28104e2047a1f6c3ed073141ae8358138a5cb004c8e452e3805606e2970c04521094b7e1e78f0ea5bb086c11b407f80fe1d5a875c16321d54b6e35a86b30a3d4b660ad80f4a5af124c96ac63b0d6d))) (q (q (ReplayFast.packedGroup 6 0x16124d3c565134d502e2008f1101e1502631f8428a80f00ac67354058aca0f343d6522f806e3da428581db0fae3d843a8922ea8071ccc1ab46e1866a1b82a00c67b05914ffe29c839ca7fb1f3c88553fb82b212729fcc4510abd3e164ef80f901e60a947c253f7831213f22b7cf951f610ae60f981f5057215bc4045055869241529fac6d50cfd4fce0dc802b01f14fc62e2839ca7df03e401581baa3bf052c8ef53ed902e21129f5c809102a20ca9e7d3c10fa941662f19058823b04749e751198f661f3488c53e9860e06e2900c28124014f9e7ba9206a7cb0ccc1808350a7c7142c2828e96a7c30b740bf53df849209340dc53dd84ea07a29edc24f049203da9ecc249049a181430b851f03714f5e020811b019e03ca109c52d254d079613f817c83c707940f1828a84230844109873ea7ab109430d53d3829a04e29e8c4ff1e814f3e12e8ce6a79b1f6487e53cb82b612729e4c56b22494166282856b20b2001486753c790463d0282ccf7720b2481a953c56d254d4b6612f92d8a78b08848344d8387c6360a9e0c8230ad63d043c58781249208bc892535f8ad649243c18584a31b085c2d850558bca1a2482a8582a12342440a5846724ba4d7c8c653bf83f64c829ddc4670941353610b8d4ca73720743c853978f6a1cfa9c9c0d1029a339a6a6cd4d20b247c279cc46d1e714cce2858580a64b47fc1e352a7842e16ba905c33306a147860a58958a3a71fac40d51c18d6643128c4c4672665460e23391e0a2fb018403683a6a223005c8be50b780a6460c84640d5848a04e406a919aa13b027484e90b6a0633ce40af4ffd807605046e6c80708ba05042414daf82e23c7c6cec01f0275365e1e0859c9b071944329806d073935ce20084289adb02947fe83709ad300ec09f82b7264a02926b1c1851ec135360c291d29a2b16641e0849a8f7b0f3495342e988be1eb2172c05b21f9091e124824b06290916127824b027108fe0a08e768023482c6a683dd0f7a091c121824500760d7c050875b0ea61d5c3c587bf1e6600443e88053272e07cc9cd83b10ac6083c05f8161025a0ba48c483dd013208fc1728d631b2d08fe11f8d151ad236bc23385ed2381358e2f6859885cb1aa434082430482367417247bd807602843ab87d11b0603148858d1a85d300ec17480a10eb61e040fe80c51ada40c468d42e9a4160ba46a642e3814a1ef417142e9a3620ba46e683dd0132090c120803b277617c46b1809f0eb61efc6b982e31b3b0d246ce4d738076027c3a98f33048e08fc1218d15277e167c34f86af20be0f1c22c8467025635a26b1cdcd05d24eec2f8835707ba4e4c6b18d731b3a119c1a488f126650ba66e6803b1b064f0404f87570fa2444401d809f0eb61efc1218d7305d20b9c3408d9d0be216829e0c1451ae537366e691b189fe1d026e6cdcd0d6a4f026e6c03b25a61d6c3ab878b0fa20dc42098245272e3d2c2b191b11b994f0e068814d009a097c07c53c18b3e4efe2b19396a77b11c48b653978486091401d939685d3090c120803b028a0ba29ddc243048a00ec2cd8563272d4cce04c86c1029e4cca9dcc01b005e06ca12cc25903694ede3208fb4a76b17fc3078524a767194c087828aa7631aac93b53af85fe06d29d6c6390a493d8601e8f60a35301348d450058282401278cc5d91e3140c601a903082ff0a540bf532388ba4c8a7efc6fb1fbd0036007800ca1df0f3c877513b807a44ea1ffc03522750d8e1b183fe908717bc42148a58a8a229298ec04126394e2614a9388a6f30c849bc52b3879e4aca9b4c32726d14c4e2a49312a62f188c98b530187b24c02713c3e11c4d4eae31a8660a5230c9c94848338a9220ca867d0cf06e54ea61f38177067e02fa9d3c7250cbd4e96025837ea747042480149df8ca6277a9d0c6330cb94e7e2958f7aa73b097c0da539b848609142b681f8a7330d9c1e3539781423cf679e81f8a64b1d6c2b69324a72b04140c05393827e35ca9c8c6a9093d482e01d920b1e7a02829c7c6b52699444627f911092ab25542e4538d89e23c5a990c04d2641437e87890df25494e2e2f8859ca707012c05446c1829e1b02871c3a121c54df61d290e2a06309141209030a6f7178c2c0520b84860914905534d88ce05542504f5b80be0f3c9a68f5a85670acc7f3537787ae0e621efc3df078d0e2e866838aa6df104c8915367882640029adc0d900614d6624583c6a44b103480051ed842e40ba8dec3c720bf0da482f51b18bda166a4dec1e1137a3dca8c6c15901a2119c8de9256a21318d432d50e5a3261d2a83bc3650836122483b50b986c2116c1e587aca043130c16150198d861722803c74b1e6a213a7fcc05b12553f663ec892a9f7f05048e24fb3808a0e841bf4f619ec20dca4e2c1db00aa00d44e24f3981a204ea73cc40d21e127260ed8055138b01ec3a58f350e9a1e1c8d849c1842a3ce24ded2250fad26e62008436934f116c8f649738aca175c2c045d185f245a22e5c5d10772172a0bfd38902fe480a4acc0d1026524f61b38071221124ae1e5918c8b8f170c2e383c6922f39e40b18ea48d2719a434948fd8c5a095246cc09b012e234684e90b8914b07142d3881090f7187c2aa87a5853a19621ddc3c50776026481082268f3f3fdc3cd42a784be06ea105c32f06b1009e47e89b9114a256401389c10536) (ReplayFast.packedGroup 6 0x4fa40db55058b7a540e19f86dcaa0318e47e78526a9ff186482854fda9ee3e7ca7dd4f729f553e6a7e8f9f29ee53e2a7ec6ef0dee1ba464e54fb8e06344aa7bc7090de653daa7cc6ef0dce3262a7bc6ff1a2153d637386f1191d53ce13e861908712f9637786f717c932bea798cae9c4b3adc2838e24a9e714142848e28a47f085491f884ea123108c84854f180ea0322a77c467029e1272a76c5c103aa52229e9c47127a55156a2a934ca4774bd49c1859709413d2e10a923a801f003c7a554eb87460fe2a62c5750772019c7d994c508020e62818d03125350f7e236809b06ce0f7a91cc201247146ce10091b2a9ab025c92e815929a953a679a8f58a797138c9e554e7802601c48a78380a9cb15942ec90a4a98705c4269522388d211ac1e083e50da217ac8b0859b0b921a94911507da0fa530aa71c6ab22c1538627392bca9bf438c8908fb2a9bb138c23086b529b7056c24f53f1898a4fc2a6cc4c90b9d535e0618202a9ab519c24f415182a24cc2a69c1d109f214faa2ac15b01a251548c1513987a610bc89c92dea9a31cbc7f3408b82120e4408f91e50a7e021c04594cf83a200c29f5c2ad0c661cc47f353e18dfe4f8212bc29304ad4bb632d86630c0209cc29e460b8c9213bc9f541e387ea167208ec0d1023a026c30594cd1f0e010c03192ed01da046c14581e3030e06e4018863f20bd4bb60688f87234a4e4c214840325d9182e2fe860aa99b18643028428a997146c9be54c9a992532c64686f719f5532e37a870d193d532638487070dde3242153c04d054d531e2b984fca98b47dc87154c386ca49d28e4c0432392025225fc4bf09720f1aa60c6a922c152fe0a0809ea97b18d47f354bb80da0f8c1cd54b584f609bc0f794b48e9f02641f4874f1e3d52e60028f4aa0cb0f948324d6383ba358aa5bc24d049201340dc54b5849a092402481ff03653dfe0ed8f7ea67f0264126824f06ce4cfaa59c57124e952c63558202a95f3d2c10b87858f0a08daa39c09928e552b602881b8a947085ca5146e38dc61cd2a55c089010a00c2a54c40f0bf548fe91f8234a94f092c1248ab115355296248812f02bd528e10a8d5ea93701440fe949aa943055c054549584de09f4124824f29294f2679793c8a93f108c899549d812e0d940259034a9370934124851b037552660278030a23f09341278367223d44ce0ac9132a9230d9c0339490a8e70184a394ab195620b5c54f424582aa0912a4bc6290d25525608f80f0a927020408f424588ce0912a48c0412069523e07982a501f152368cc86af0b4144a627f912909354f4e06882c127a5522e8a284a0a91313dc29e5487a19e508c00093cd103552160f887730a4606daa41c3b7094152060b880bea48f11b40b892469b3b367405f47df8fbe202c257547f88da05c409a547d82e23ce2a3cc03528f151ee06893d2a49b016c1e6924ca8f3077c1d7526fa4263fe287dc52d0bae077c283926f21f551de3018438a8eb1d0c2af547386ca011481a547180720292a37c8e9032223faa36c109087920ae65c882b195151ae1768138a8d3116c95753ad86d60efc2ce93ad0b3546560829194a8cf1a7c357858f2379376e6ec8ddb0515257e301895e871310bc1c4546388c21394a315465994a286c2288cc8a8571ad4a1554638d5250b29a1c6a326855186300857aa8bb5174723545f883a034c079539984be4e625f3cbe71992330c2a78b6ea73301349cc43b18c7e10a430a852483f30494094800b076207e2a12d4251d0948d691a8138a1bf0c1c07b40af815e138c3a987cd21bd4fbe75481451d994e661b9837109fe10349f7537780ce0e8c9bb4bc3966606445e15365a6ca127a844c2b721114c5698a9399074d02be1ec84e3015d42261d483ab211151760a28e40a8b71a2c82d4ce9885e137c3628ce89ab3355c6ac861aa8b30f0425054358ada50d29b2c13d26c942a627190a8a8af3b340a08e84a1bb4374885545585ea03e2a29c6b50b3d182e30584289fe33fc46fb5451866a173aa27c14d21ed50d601d9434a89b092412681b2a897058490a544983be4922a23cfe51fce18d4250506d809a4f7c010806920d946ee360918323764eeaa0bc249282d51163ec8752a55704fc15b92ab00160492a21c7251069433e2b285050bae433aa20c3d30f5950fe41a81b8a87b3dac24251318c221ada7b8c5e11ee134b66968d2b05151e268988788a877193c2e5540784be501a015c02b003203e2a03d407264102be23080aea87313fc8cf54378c9a193c39d4f978aca175c7cb543587aa0874510ca21014148ee050875b0ea61e2c79a923aa8671d8c3ee90eea47748ec0584d6d8076104c0a28d6ca2af0adc09f81f722ad50c63aa87cf21bd50be27492bca85b00ec24d849f081a04f46b6542b88ce055424f539384be4e4a1c5c05b07154eee0a793baa3b7138c8ed5411a82210e207dc00901f501fe0ed807f24e543363de805b219950a61e0840b20e5509e15b81f69b5f11b46d75425827e3aa2967c15b259d508e2b285d71ee15086343903285d30f2c174541f83c20ebaa0ec36b031200c256ec55515b9506e0ea854090af215c364541985a608e2a0bc2a10515505620992b12215504e15b92928f67002c3d95411880203ca12ec25d01e9358e2848d62a81f1c5c114540d856a460a2c2c3731f2a)) (q (ReplayFast.packedGroup 6 0x21c08f440b881619fc30d52358c9e0cd4a0b4d0181b250740e583670a7d3316198865103aa505a0bccd0102f10e4e2788b6b072614fa407c80f198a15446614cff811e3c725cfc4ff19fe2e7a5c9c6e71725340e52b8555157932fe4558555111132ee65f8cbb0a9632f2680d23502652dae0e88b6a99ff15542a888de973f23844eb855313852e565ca8b9f1a0633fc6804b6d88fa11ec4c64b6b83ae072a568cb6f0a92330a567cacf15a2153465d4ad196d62b3e2a2855316d92936152832f06a1227e44f889d088622b2525c32f058929265248a4b159e12b456d4a4b895612a45684a49949629242538a4caad70e44828535b94ea29fc23b8a72839703a49ad41c78396071a195c66b201a085c1954801a6de200449555698cae1a1c67c45c38782135c81485c3067e139c36e55678af20f1aab2c68720b5558e1cb839909e2075c30d914f08e215e486d52df884e2efa897c3cf25be3cec21583c1225d4fee21193fa815f1184057556188ce2e728cec037233a4122aafc65b12ee18c42cc5539834a54e20e3c1c70061557630f85510cb1556e16a88fcaab319d436d55578bda0fe27b1c09907d23d8aa23c2ad288d47ee311920323f620faaaac50b0a0e3beaaa8cff91d79486e90d8eb4aa6f109c97a4fa98bfe3ea2a6ac4f50319512630a860f08e550f61568660a7c700d4a2452b3a87a2082924c2b71cf548fe75482b71d092cae1b693e324363b6a587cb29161e16a459552398c2a1804214522f820a130c0be4b618a9a15145b04cff8a9a2e625cec367245d2e565ca8cff172e151c5ce4cff8aaa153c67f4b958aae152c2a88b94a437486c74c85091d6d245e48b8e40a45f0f5c1e3521b8a0a141c747439593be00c41ca8111087946ce03a811ea1bb064474b509182ae46ca417c27f04e2079a3bed21b105e3b64023909121ba3b4492e9239018607fc7568e511d3a0f4c02a8215030a076c01a884f247e1d843be878703260b3c0f950ddaaae20bc76c909121ba3a7401a81db07a6015410a884f030a48fc99b87610baa1df43c39249032644940f984ff0ac60b3c2cd82011d5943768d780c3027a055c0a58e511d5a3a2487581630ec21dbca9b9106a123555c771882f1db24244768845b07a601548765091818639441e9805521ba3a740ed922f006a3aec8488e8902c62f2a917c0c31ca2015486e922f1d3943769a38ead1eae0ad48c19536905f367c6d083d9105e3aec0638e0121ba3b4423084e329aa4aca86ec82f1d76031c70090dd0186394401b900b26a3078476f52b39dc6030c72880551dbe26f601b89bca4af11743469414905f20bc90dc0c71c0120be90d8edf073e3b1c92b8ee50ada20ba92bd21b2aa24bd4213841f073e3b1c04b836507b2367c6d09073078e11ac30d9257031213f429580c31ca24d4495955519dbe0e7c763809706ca0f6427f83772aaa554423480d308160f1c2158563105e3b94aa58ee30bc63d0440d87d925be555e0618e50905f1774417555589fe078428b851d1dc63a742f19554aaa313fc0f083651b3e368404b91cd1dc6178caa883c708d62efc74e9555806a554e92487838f063d02aa8cd9f1b42158c839882f1dc947361b291cca4370d941ec8d9f1b42025c9d28f8f083e109c90d91cda442473290dc0971f1e3b7c0f080751b3e368477185e324ae486c2f9954f96de42c45f852579d3a00d406189c91ca1207e40f8f42a45b11b492b91df02e60544916554da2f607fc28d915507ea513e20f8427233146f634f85890d5e46f2826c13d1ffd3ce62368f39289e413290dc3d9009e0d941bf8381083e109c839921b2205552e2b883e5230d55261cf917aaa8f173c2e481d50a7d551602791f7070145c61db9170aa87138caa0c3d907f154fe1108f1e880b10142018138aa7b402c3a687cf07fd54ee2aa819127c154e61519386aa6f0adc744553584920a8c145553389ba3a8aa7bc6f719f9303e1ee83f8980b188c7f4920296071bcc37b8ba29207240c461822f11cd2c065808c05160612b460b4b01981e2c042538b0a981f12a42558c0e9f3f53e47cf94f7193554c61398285023d51d6a3a87e0aa5f01141d080670129380e7018e0583b6078474b4e039c0a077470154f98d8653e2a7ac6f329e9525e16b9496a75b0d949d642e986c20ba278cc3d51e31549e2899526a9a30ab4a6851fd81a247f212bc62f04ad475e23491d6aa2318d46b94fdf853a3f7a8f2c10f2a21042e08591e4a3bb026c8ee517186ca45c27d2d4371f493c3e9ef8f0ea44f013491351ff878247fa889d0230fa2444c1b9552d806e507a7a9c675078d01de0ed803324e63d4c3ab800900ed54ae06891fd023954a636685c89e77017c36883e50b9e1724107852b1e7550161b094049383000400289c0a61700d49855527831214d4a6351178aca445c7a155258c2a1482a91c1ff0b3552be2ee94ae905f14b410b882eaa432554111551f8b92255485353fda1ce4ff43b0551d9f0e44da95dc5652575546e939803927821d6a81ec5dd043640f2887c75b0f16443aa8cc977221241eaa8bc4232a2b013c981520d87aa4832a89c5b91f01544625e91449e0f0a041114f059e0a3c042f38f069e0b17942f18f04aa1f195c2f38cc8aa1b20d4078550b8cae17846645509a65a43e4a83c5d70a5a15941e685aea7d3) (ReplayFast.packedGroup 6 0x562ca0e802f29a6148c045838f2851041e0768cbb01ca030415293870656041cac2863d040a0e4c074819b1f320214049880f113634021c9c0ed2b0a32ec07280c10c7a0a949c3832b020e081467f92c0840b03a40d181ab14be3f04278853d15ca3f141b3889b1a020e4c1bf41078e560d5a060c2a5020e18f406087271fcd0306083832b01d20a949c3863d0182039406c8cbb2b0e0ccc18c9585246a2934076820506ae1b94395861f094a292408f808f0102226c4178f1126aa507430881cb07ae3dec573930d285e1afa30fc2a5023e03a4076808f011a187c1bf95411c6a3bfc2268ffe8c3f2a9442b8ada86571cb41ab420599760394ac2810714fa54e41ab872b2b1d041e0728cbb2b0e0ccc18c9585246a293407682a5040a4844083868f0c6e293c30f883110be2b245538aef15e22b5c23b8a4706562134349485f81da293491a9587066632ec07282a5040a48440838637149e187cac283190d1e217c56c8adb0dce3c744ec8093156d217e0768cbb01ca18dc5268107114203b452692352b0e0ccc65d80e5054a081490881070c6e293c418861f2b0a0c64347885f0cd21bf478e8a59065611345664a598dfa20f442687a51e56023452c4a4f958a2b7c2268ad28c3f187c3158ac8948706940f448318c6e293491a95871976030410281071e3a20c410683570be21cd24eccad714b6299456d485f95962b642268aee906303b4141819f01ca226cac58067033e039407684a3054a4844199882f106213447858e351ada41ec77f4831850603b4a3689d9157920be252946d149118de08382a5040a561c1419235149a03b431b9361033e3f9c397811f0102406cac5468f950e290c5418a97152a2a34545862b0cd212ac37584770d96113442d8a930ff61a3c2bf8a910e5e20d2083c2a5040a48440728cbb2b0e0ccc18c9585246a2934076940306ae1b943988a4f020e2a1c5218a9715262a34548862b10be29443d2883d201a1b2c94684a5095a168c2d28a89151e3c4430a853c820f0a9407683192422293c4188ae3158a2b7c0838a6514ba06944178093157120c615280ed06324844527862510622ba45768a6510be2982532c7a5107a403410b928c90630a9407683192422293c418885f045e299a42fc1a5011a20ba418c57f0b52259c2f4c85f106217a2527caa915e62a545658ae115d62bbc335862b0b521b2442e88410f4a299408f8093157d08160768cbb01ca56145398a69054a081453e844d14ea500c53d822f113f293c447c08d023d08169b082a5111a223c5348205149e066c0e5808503dd08161178a7b0e5e0d5a083c6210c4e2bba060c0e5040a03b41ab81072ae60302083c72b2806128a060c2a5040a561465d908706ae1b9492e9211158603b404b958706660c6491a8a4d158e1394396811f19fe5164a4184a1011a020496085cf08c603041de81cb1da63c44986889f020e10bc55a4ac789462a9456d953910af19ac42b4ac3840a025c07682a509b2128cabe925d270e067ca4981ca840b32ecac383192b0a48d407682a5040a18f40729387235e1af435f86e50e5a1c9c395866524d2215caca8a87158e08bc52c485795b62a2c5618ad715aa296c31085a910ae565e2ab87a4ab2b081407282a5270e46bc35e872b0e4e32ecac29269089a563e5498ae9045e298a934c0e5054a4e1c02495390151291e37e86eb15e1227e0478a46840b48d465d9587050603948dc889f149a025c0478081040a072cac1819f14e10816074809701da00bcac582050151227e07691af26c20204ac79355113d2af6040958a94af295c55e508781ca421a86bc53f24f5340e6818ab8a10f2934ac3833312b132eeac38333149a04f44ac9086901f203c65d5087a1ae0d5c3968733027a561491a80ed054a421c04b9595077e49a405480130032072a934c0ed21ae0d5c396813d2b2a51641df82a5246a56143999087012e561c90895972b060d5c39887332ada02044179268ab2b0a9407692352b0a435c1ab87330e5a421c39895872b2a5664908859925ce33fc04692c11db5565615280ed246a561486b83570e661cb484395952b3304f407480a8ab2b435c1ab84e92b2a565e152921101da293491a958521ae0d5c399872d210e025c39895870506067c0d292692ada562aacac57d0409421e09e88d128b2520c2e7908722ba564e908859ca1af04f4ac383332b0a48d452680ed06ae2564ac488d10946498486b86a90e56173c843c2092af6564caca90871d0d565609f90871c3d564e75590878bb2421aac8cecd1d52050c742558f812e46bcac1558d8312186aac5c26501b203a412481cb283a0ef41df93550815562615280c7023d49a69609268ab0f0a941a85585854a0cc41a85583854a3ed40e5860103195606199817c91570cc40e994169137226c45553ff80e20f849ff48a195422a9c2268aa49137226c22688a0aaff04fc73d557d877a1272abdd4251c3955e609e8958aaef32bc71855759fce55ce9c28731094555c670d8e83027e3a9aab7c64d0c9e1cd2777d56f1dde3aa2ab7c68b0d123bf2a14d4290b9d49a67538e8302863b2a46cc8d9112d2b9e572893d0a792b9629c857107c248d42e74a5f95ce2b9452f854b14c12b962ab8ae495cf298c574854d15cd2aee2ce8d9724d105e6199817894af295c2a78abaaadb)))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c076806301260cac31381791f360c9c1a686fb07063f7c41f87fb0116110c5e84383965e1a4c57a434d8c4e4d8c03b808905f60bac1668bd91816090c334864b07fa2c1c0cd87b70f721f042fd885509da1a542be864104be10641b68526864f0cd426182c327a656020bcc62726c6022417d82eb059a05e45ec8c270dd20c9c50c85a90b4a187a0bcc6fb02f2214c42688411fee40347ef8b43165e199c393819b15e9024e2ea80ed26c6022417d82eb05fe2d046128c0117b60a742ab8621069a30a43778093107a19621a6c08905fe03b417d8c0126c630947cd844318190cae23e8b3517fe2f3c7ef8669107a09967fb808783363f8457f406390ae0e3c42f806308fa021c39080890dca03b49b182fb05d60b3459a8c0317fe2f3c7ef86670c3a0c9c41e883f201a1fec36485d90d21018e04482ff01da018c17d8c0080c7022417d82eb05fe2f6c390806301120bfc17d8c2880c7021c42f838f0e421ccc044834d0dca01dc17d82fd059a0c9c3358093107a20bc364885b0f6a4a440a0832b04ca505c03181c901d2172c0548e1e84cb19043048d3d04be13e2031c08905f61ccc390834d07260a94143811f0112097c06c80e90e421ccc1a680ed00ee190417d82fd05fe0a94124806304ca13e41c185cb1c3d0cae390873301120d3415282490ca23c94195482fa6c6022417f85a90b4a20c40ec882f189a3314685483180ee022417f82a5106231245d081ab039202340f34831849233147928b5281273fdc8068830810f217c1c787210e661b94076936301120bac17f82cd0126021c41e8ff7201a223423e8d11106231e2446cce318da19ac94893690336048425295811645024e686847d19bd021e42f838f0e66022407682ff054a021c446847d16f6024c652488d8e662e940498cca810f022417f80ed0e66223442f838f0e420d3437282a503b2047c3d2854f113211f4652808719b922660ec87210e6602241a686e501da0bfc4178ce0911b188430e8ce090bf1ccc04482fb05fa29ec152808905fe0bac17e82fb26c61b943908a6d14fa29fc540861d0cd20c9c42f883d201a1b244b385a514d2331453c485f94fa565c44f4857854a223a195d41703ae0caa418c08905fe0b34193866b03364a449b486c902421294ac08b0f165233142d28b26905f022417f82a50c42565c3d2854f1996342408f8087810e0caa049c093023d1c9e948936902421294ac041798c4e05e21c7c7270112097c399834d01da01dc32082fb05fa0bfc1529459023e4d5c1c786090a410e3e04482ff05fa0e3c12f80d901d201dc32082a500c61482393c08904be036407487210e660d34076936300ee190417d82a5023e023c046808107260cac5f38dcb00c61a3e1bf852484cb4d5413244f9a1224e0c293440b866a0b0a1c1c33111564a62132c36506d62aec2934205866a1c741ac40858cee3d7a03bc0ed01120bec17e80e90152021467f808905f60bf417f807717ea2ff423e8a7680ef03a4044825f19fe0e0c03b82050d1e081403b808904be32ba042c077010a562470b417981164a3c3338bdc80ef4d8c67f8085040a022417d82fd05d60a9407480d904be223c03b8a7128ae2564a3d8179016a09948f9927b1db501de67f80e90706022412f9363010a081417d82fd05fe29c420587270112098c12f80d901d2027417e82eb054a044c1248dcb1d2e0aecaaa80770136256427c8e070666018a393c08905fe0bf417d820519fe4d8c12f80e9070629c4205808510923ac2205c40b0e4e0fdc96047279d6a00ec05087570fa23a5c595921908fa306a349c66903364b24045468f9c4a55da31bc47b1895187e5dd8cc51839102e9ad861f0816305230fc47d08f62fea27cd47b27a645b2205c47918010e4e1dd89028657022413180d901d20bec17582ff04921944662941703a20994195867f20be240c5b5432b878a4caa132c3c3077a00c20c5cb0b0dce2c22042c0d904ca022417e82ff010a138c78884072915021613282a5010a0a0c2748358810b0994076808905fa0bfc04283350e42138c85384a0810b0224131808905fe0bf4076838f23724b84a419459040a0bec17582a504920cac1b5808501d255d41c9806306620d34040836b006213e42e985f3172a3ad474b8edb0a162ff460c8443180d018e1b58249282e018c0c580308727071c0f440858c1e0dac30a80431e1e02141c7c3c309410cae862840a84cb022417e82ff01da128a042c043010a469a102c08904ca46e404082ff05f608140d8859f0ae6097c0c681ca85773a0c15d8eca84cb0a9404482ff05f6168413f82648577050470d42658be20d62102c3c50b3d06c61df859e81130a94044827f06a1068e1ec84d283370c9415d410789560cb4365408b85b21a4a044d36301ca036465d808b054a07a47cc8089010a024c0cd80c1912e2264018408b8182039465d808b020e0fd4681410781160fd41528641276e06c490881070182039465d80ed06fe295c7e2914f22c20d5a045c1070182039465d80ed054a297c0458641276e068c90881b109e2453c44692791a02147cab6837e811732ec07280c114be0a94960820501163ed4300956d0a7e0d9cac1408b9976039406082052582297c08380d92b0e0a0cac29235149a03b4152956d0115081665f80268117099407482a50492) (ReplayFast.packedGroup 6 0x362c13d8279037e08ac2ea860504de09f439381e100aa1b246ed85f11fce528c1c9472780920d346c5827b04f206fc115860504de34c4697821b09eb17c47f3839387ea1a4a024cd8b010606fc2ea8049072613d4698838f1a2e15942c086959036209479a875d1eb2000405044f583c201543648d49294640ba1c9cd5f1a320e4c69a8179a0923cb47a140499b1606fc2be808304f609e411585d50c2e181413e869502f2012427f851f29465134a4e81fb00a601cc1cf84f51a32161e0f08b4889eb13d46988d2507aa48f47ab881b0f1e50642c344f583c213d234ac1bf0baa062c34a87270a0e369c96886c88e4f06fc2be86050c2e14840c594a316991a562be86050c2e14846af8d191aa6159487d922b1aae17ec6aa434d837e183216ac1bf0baa0d346a48da71b7a142c16a434d84360f542b285af10521d5440e834d1a7e47c46a042d5837e17543358dd9286a3ada041c1bf0c1a09bc13d81ef1ef6076413c822b0baa181404185f10cba0fd416a94a30d2730e45d98c3d0b26151c61b4083837e09bc13d81ef03d209e411586170c0a1a4c28f8365035206fc12794a311ce020c0d646938baa06fc0ec826f04f607bc3068f7b05aa4df439386950d26508ca4388251aae1e6496e4727a6fa09ec13c826f04fa376c6de85050e82031c6a442d59ba6356c16a8dc28d93086c1ea93368d2b355416a8db08d27357416a8dc489f3010c9ef432b869208e216ac05f079e086c99b4265852a30120dfc5ed0656099413d826f05aa06fc6e885ef03de13e40f08dc50d263694061803513923572349cddd04f609e4137824d049201240d9933f03f6088c6ae821506a63aa41a48b468cff3d0480f884e85ab09bc13d832b03de099430b86050bde3f9c6c583f707ea0b540c5852124f63e3c2db8cd717362e245cc86f11a664c3c6e042d584de09e41ac827b03de184c302824d049201240d980a703f61ae46cf824b049219fc6ba8689294e319c16a8c5a8cff0d246ba45fb873e3e3a27cc27b070e09bc3028fe703de185c13d853f0c0a09f406183f500e649eca4e851e8657031c13242fd8b0213fc9be426584ca175417e81d91a72353c10a82370f221e3c3aa87871e6a17ea17ec5d504ca17b41958d93049a092417e8043037213fc69c866b1a9d0bf62ea82650bda0cac6c986050c2e14849be82fd1d2e354c69f8cd70cd50bf62ea82650bda0cac6c986050c2e14849be8d3905fa356c6dc850b0cd50bf60ee82fc869b0284939803b1b450cae2f785ed04ca17541a68d471ba206fc1958d5c869b09bc13d81ef069a13e468b8d190cd73d0430fc81b104a3cd47ba875d0bf7270405044f989f217ec69a44f989f235142fdd049278e1d6a27cc1e109d913d699b8237075649143c844ed842a3d049cd8236869b0e4c1a6838f89fe09ec13c826f04fa34b428385051a460c9c693434d869a3514824875b0ea6208c2b5838e872713fc6ad85070a0a354c1938d54871f3cd42c18681069a375488e86891b9236b41228d6b21d6373c1c1c4e308c2536a1a6c4ff0a0e14141a68327065635021a6cd3f06570854817432780a24f7a132c5ed04c90bae0f090b284cb364c30b860504f609e413785ef1fce099428f82eb018a07bc9ec818b040e2cec59f83f719ae2ce41ac8dd50e162cc2175c0c50036004c302861704ca147c13785ef1fce364c1f4809904f607bc17583f521ae49ec97585b30b720f1c78f84c729e50bf666b820716750bae137827b03de17546958d451b7241242b5875b10464ccca5b8e9684cb09bc13d947303de0994028818b040e0a761fa8b3284cb364c14e856b04c90a761fa838084cb51cc2ea84ff04ca34ac9218d4484cb4cfca398d1d1a72459c6bf41bf8bda34ba0c5ce0504f609e4137827d1a5a0774691417980924f7a06cc21527922162044c4cb0682043c1618611087d020619480fd0f4d01de28b91cc80c73c74044825f0112018c9b180770c820bec07681790316020406c418b91ee23e4226890682f30d941b5852481b301dc06c80e9006213d40768641011e1a3a049c67f20bd018e152888f01120bec17e806319fe29c2043c33106b1018e04482fb05fe018c67f8bf480c7024c9b1808905f6018c1fb8c1e80c7021c049808905f60bac152806317ae2cbc0bc901717b905e604482eb05f623ac476862700ee0b343738667251e214c42087a5179a153c2218bd517a22dac1c88fc080c7021c313847d0126022417d82eb059a0a943348063167a405c5a186e707064a3c4268ff7201a1c9a031c66904861914313847d01120bec166829d00c60c940cd87b70f72215404586e702f248d47cd81bf0f52040460483f117d505e604482fb18460fc45fb406380c6022417d82ff059a0a941328fe10cd2062c585928f259205e2132c063054a3f1a0bcc6690dce4a3c426900d0e4e2c141f88afc810f018c076936301120bec17582cd054a2cd45ff8bcf053a19a41328c030dce05e423a80870f6a216c9b484a509d50996076808905d60bec5e7824326c62ffc3228063059a48d47cd8327037e2fe457f8325033604049cb417981da022417582fb179e19a49b18bff0c3a018c16682a501160994426409380c603b49b1808905f60bac16682a501260cac0bc8b3517fe2f3c7ef861d0df64dac0454179854a022416682eb05f6)) (q (ReplayFast.packedGroup 6 0x49523e7c0d30f9d23ae6a88d831b011f3e026815b04be107407c453987b211a41e3418d831a2abc55986f1155506360c68af10df22b5a0c6c6f30e162b6a01fca19031a39ec4758e3b007e39f43e78e8707b617b42b889d90a7238324ecc03b145114e629c87cf1d0e3d740c68e7b1d0607fc52d47cf91d638ec01f8e7d1eb63a0a01fc8eb1c76063473d8e8306ce0f5c3e78a471d0e23dc6f683a31e9a4ddc98689d9012e00fc1ca4a4791d638ec3e78e8107a6063473d8e83148e37b40f0803700aa401c8054a478ae217b41eb8539031a39ec7418d671aca0e8c7a68535018e383480084131cfe50bc8b58e890bce25ea3e7ce83148e17b42b887cf1bda0e8c9808e892abe543a3e7ca4706ce23ac71d818d1cf63a0c0f0803720161d343aa87cf2092442c7068e7f012e52ca523c8eb1c763a0c74388f71bda0e8c74188eb1c763a1c47b8ded07ae4c0474486571e9a4bb44758e3b1d0e086c1138c3c91ef17740f0933491d7030c741818d1cf638346b18e7707ba026429c8d671aca03146f681e122ca41248008e7d0eae408c7dc8009295e3a1c2f685712a4e45ac2098e7e8a7323ac7068a4711d6383429c88f694b7358c73b453989fe063473d8e8303c200dc29c4a199d0a063473d8e83261e41646f68215143123ae0c691b11cf519ae10a90588a73446c805418d9d0614e4706818d1d0a178c47580c526fa19ac71d48eb91d60e7c6f691810a7238340c68e8520921d6c4118e8314af178c9e848eb8a723834741818d1d0a39f48b38ded018a38ec2f1937d0cd713fc335418d8a7238347418a57018a37b40c691671cf906361b28a5711d63d8c1ee8099073e01c416a92eb262245ecaab84b7031a013c1ca48eb94ae031429c8e0d1bda3a0c74384f51cfa0e7c8bd81eb07ba17740f088eb07362dbc59983f70be216545b48e8916e61bf49768b7094af14e47068e8314ae37b49be94cb09fe1fbc73b4a57a9e214e67418d671aca14e473e8a57074a37b402d80c31c763d6c74383db14b63a142f6857123261d2c7b2954d1ced296e74183cf00b6078452cc5e32671295e52385391cfa031c6f6805b14b2295c2ea83cf2671296652c8e8294af3a0c52b8a5983c223da52bc0c71f1e14e473e8e831bda016caa785e30bba3a14743917b0ae20f6c73b80c31eca439471d453980963a0c1cf93031f1e030c71d80c71bda078429c8a572a9e178c742917b138a39da52bc0551d0607842ea85ef0d923a1a29ccded1d06078474491090cae2dc48588bf280e301c429c839a949f17b42e7448f87d2123a526c45b22460b7c23f4a47818638ea514d193257d28660628e3a8f0b1e149a249d9a86a38324e4c05520161d7c7ac490788b6449c34384dd1207494441048f98bb24cd247bc0c71bd923ae029806d0d9238ea455c56b2149123e24a848f093241e2450c1df2a79227e210907691374df427894de8baf175c92048998a36513c8aa488da1ca01ea42fd4b90141215e01d814108ba4ab2429c75d25a52106027908523ae01da418c241063e3cfc3dc482f867e19b493b82290d7652cc35c47eb853649fa315c335214d17de31582550e8e21543d187f5251e301434b85f70a0a10623e0c25f009a4fca3dcc62905ba094a3a2d0d526c109a631a82b282330a643d1879d0e8a1f1413481188f6f0d0c39b94fd1d59059e07e81668223044471b47b581e603dc12f815e8f4b0f5ca754733892610a2393c24b049e11b497c46938da2418a2c3d4f929fa32822c0c605259913e606394b4871f0f34296805f21fa43e49534083806e439c3b087630f9e408c0418372869b152486e424d945241220dfc3f71971012602480c5037e0e3c1268dd30be2377c13786051fce09e430986dd0c1a09ec69881ef03c20d341f88657167e2eac5c785950dd62eb21a6c34d24f50e3e6c5826f04f609341fa82790be218147f381bf0c1a089410b8692869b164c599424d869a09346a381bf1bb201241c78dc51ba213d40628d2e89eb00cca0f438f809206fc30683f5297509361a68049037e09ec13c8225018a0fd41268d49042e345c13d826f03de161c6a2424d80920fd40df827b018a15ac2ea826f049a34c410b860d03de0e3c69594bb0b0234a440d87eb2a0d093602483f5037e031430986170af60f742ea856b20921d6c411858109fe1e2c3a9809904f609bc12682490c1a07bca5d84f523da370c9a294051d2e116486081b889eb371c8b38dd28727141caa9434d8186012217ec6e712d50b561cf94ba81071524805404984f609e40df822b0c0a09bc13e834d1b16528c041804909ea376a024c083037e0d346c580491ef60e4ca51827b04f208ac302826f05aa3d6c6e28d430be23f9c3499435074a36c216ac0c70091020e2ea81bf01060d346c580491ef60e4ca518727018e15f42ea86170c0a1ccca1182fd0a3e36c427c852d05a90bf62b282fc8e67206c41287eb29d21d74a8380010142350a393c27b04f208ac39384f909fe031c3358d488e4f15f430b86050a42369c0ee850716990e4e1a680491ef6362c041827b04f206fc1158d57294606fc6af852d169e2edc0ee8d5309f213fc2c98d5d2a0e47d44144049869a362c041827b04f206fc11586130c0a09bc02483931aba34642f881e10dba3f9c6b094a316aa1a4c5a883f10de22d2a1c9c049069a) (ReplayFast.packedGroup 6 0x252458b8c7b128e0904149898f0f3617d433b867513d230c40408aef18ed27a638f85bd0bf328a437045f5aa0a1b7461885b718ee020632480808a5f0ab480b447b8e3e2b6417683351e8e0ca48218a1286530cd438f8f4715d61b742db950515b20c0c18082ed059a2b4c1ac828d055214bc1fb86450bea2d5c5888a9918ae30ac6298c5101fa18740e083290a9e11ec37e85f9243a19622fac6230482191412a879b0bea2d6457b8b450103071404045f58c4609543cd82410c8a17d458a8c2f038202022fac62304aa1e6c12086450caa27a40e1808108a630b2297c5b70b46282c4f38a15141228444f681c10a9e0fdc507847b0dfa17d490193ed0a5d2bae56c82ed066a1c7c5698aeb052a0a7c5054aeb87ee2baa23dc45308f62842575cad905da0c0418183350e3e2b4c57582cd15da19942298a0b142a188c7fa4aef94524a02576c45313cd11ee22989ed141628542a786230dfa11ec9b6865895d70fd46344ae7899e0f1c1b3905095cb070c0b44ae3805a006c0784ae19452273c4d5845310fd2b6638f835693d32c5c589845313d12b4e15082fb06a52b36808920a959717240ea85ce9593146c2cd4ac7a9a614fc1b58030958b1074212909895873bf4aaa8eea83eb08547a5856b000a00040fa8f2f109d2afe022837e957b15c41f4914320be43147b148038826200a55dc56b20752ae60fe85a0956f43cc3e79102956b119494b84a09567119425042a784be00ac1534aa58d421ac48aa851b083e56341534a93884e1ada547ccf319ea1bfc645441b88362a368629324950f194c3288396950733ec67e86ff19212a0629a93f6927f431420d9073230d243e13a827103010bf686f80f285c7013c2119454832f4884aa540a986ca390c17184ff152602a417184ff06ca390c0cb8e4d05fa07ec71f803d279e3da217ec0a900365282054c0a906ae0efc1de836b076a00b41b3893f06a209fc1978333066204ec17e93811c9e085c487493f832e393405483651c860d9c72283bf06d60ed4139827104460bf472794871c950bf629f85cd0e3e174a171c3651c86065c72682e31c7e3da43ea803d05fa4f02171c3651c86065c726893f05c607ec5408e08927f006c01780a914fe24fc1a84a7f85420aa40dc493f85fa02a41de802d065e0ccc49f813b27010bf60cb8a8c85c7065c53f8e4c832f0d9472181971c1200ec8cf83651c8613fc54382fd0be206c41718e4b03fa2a0a17ec0a91aa2353c53e82fc950f13fc05483bf1aa2353c2cd859906060bf2541c5091c7d065e1b28e43032e07fc5414197a12202a46a88d4f032e0bf65448356832f2a3c17140a9950e0d9472180a91c7e0bf40cb818504663d820cbc0a91c7e06145528a8705fa0d947218197156a15b472785ed137e24142cb89db05ba39041008ab2956b2a1c1b28e43015238fc01e83730faa1e2c0c28f6105fa08b48924aa586ca390c0548e3f1c9a3da43ea8a87007a4f02543c3651c8602a471f85091c9502a654380a9154a2ace70483652362390a552c1ff035e006c0168d511a9e2a9482f863f014e03e2552c36506d617fc28f4a97a64600fa054c2fd150e13fc1b28e4301522a4e3a08e0881532a4c54b8e4d06ca390c00d80a9027a055c92e814b1c82391c92b803e952f2a3c728834921223902547c3bf1aa2353c544938a950f0bf454382fd151e38247268a9306ca390c9878e4a9527031c6f44a8f951e2a1e6a78d511526390454383491ca12a4e53e81fd03612a1e72583671c8a0efc1b58d511a9e2a242cc85eb1c9e14ec11382170a5a2462153c1fd054d29fe1b28e43150e23fa17ec2fd14fe39341b28e431c9614144ad835b1526382454ac15726612a4e53f8a8f86ca390c7268a819092392a17eca7f06ca0dac5408a8f12b6392c28f82fd0c7217bc1714a8f94fe2a3672683651c862a1e2828e4a950329fc72689610bc6392a53fca7f11e10bf61b38e4506d60bf47274a7f950e29fc54042fd8a760bf2543c3bd06ca0da401483b51aa2353ca338e47150e2544545c63b08512a1e1b284131c8529fe5458a7f150d2a2e1b28e4303fa2a0a543ce0906ca390c1de8029076a35446a78e4104062a1ca338d6d1c8d2a2634c86a520bd2a1e72083651c860efc4b482e30bd6166427f81af124a0b848da4a7f85c60d947218a7f150738fc0c28f491c952a067278227042e244253fc3671c8a006c0ff91611c96521472782fd8a5a2572171ce411ca229fc3458e4706ae0d2454082e305c222540ac8e411ca20d241ab82d7126a0b8412886891c9a0d94721802f0036382401d80a50eae1f4417e8e3f205625ac37486e712c225942c9937085fb0d94721913b1c950b8e7288e4114fe1a2c723834906ae0b8c49a918327010b8e7208e5106920d5c4928a8114fe1a2c72386891c9a0d9472183bd06d60da415a8a831c1200ec171813d0942109441a8fb705f92a0e0ff936120560bf2540ce411ca20d241ab88f085fb0bf44b24a7f9ca239041ab834912d129f635086b120bd29e60ed8035139129de13f827103dd29ce01d86b528721662534c4c7260929960e285ad1021297e2b885ed2abd296e22d94408baf15942eb46958d2a3d0a041d0e70ece20b43b1803300aa15b410e83d50106444c2d748f983b623e2523c669033528a61ec83c69447288c8754a1982aa))) (q (q (ReplayFast.packedGroup 6 0xc62240cad11979009e013897b0aa225fa216c3d308b643b220cc5d90d92086c0008f7c87f7023426a43638cda18c438886b88633126489b42f784e209cc05c890f045612942d186c685e718cc28f42a59f5e113c2298bfe8423247c37f891c83db191c3228baa82ff11b41f394c282334bf43f340eb880610a206dc0fd063e1e9a066c08d03d5022e0378cd1190e0a6c18c808b01b6317406680eb19a60c3424b8865180903ae06680db18ba022c18c8cd1190e4f840c780eb18d60bdc053820281d71bfc9f0818f0cd247ec2be80a7040d033666880db18ba022c18c806f190e03ac066817f0aae33042fa8ccc819b321c1868cd30dfe0bdc63586690636188c120813d09b20a6c3228b7502321e6c3ce87471fee215480a94970d2211742be85e303da33042808749081e033424088050ffa1e5c1b1842d042208da0f6c1a902ae081a08ccc870c460a6c12a40eb863201bc64383f719a2333443e87b681b7022c06d8cd081170c640378cd1190e0a6c3a78cd30c3a1bfc08c8c5d011633343db82f318d60c6c0758659108e1f241a540eb8aae15442a58b751982331c15181ab039a07a2045c6ff0c3a2b0414d808b0cb203ac50f84510896329c65891e516421fac3e18ff7148e31ac1798ead03da09d4273914483db0fec9088cc081d7187415283fb198219040d7859303da4edc29080ed109a0bcc30a8ca71fee31ac39480eb16410fee43d854716ea331c0e68a4281171bfc30e8ac1053620fc42387fb0f9249fc59083fb143e03b4653847d251e022c3328c6b05e6470a1fdc6ff0536211c3e4927f0a622c820f6c1af054a03b49db8ca705e611f40458c6a82333344643874f19a61bfc18c829b180a3344037831915821d3c66981ed199a321c37f861d05360fec59085f7198209542fa8b75083242c450f8075023117d62a78cc72a2617d22fbc25119a2321c037817f16ea106450f853188a2112c3158ca688330abc29843fb99a20c643a78cd3190e1bfc30e829b07f507b664386ff0c3a0a6c0f68b2107f740743f541ed8dfe187414d81ed194e11f412a86970bee1e8c394857d19821fd41fd86030c2a147c1b6841883db1bfc30e829b23ca32c44358fdf2aba480c5ba8cc10a96112c0d48cc7143e0734278938d0a7e07b41f092b48e9f0c646688c8705361d3c666870910fa223c6028c5c911f17e41198b7490fb154443e8639198121f62ab85510a962dd46608cc70352165c880474f87ee01ba394c4510886287c65884bd1e210c666438cd10e522b0418c8cd305a231ac2e88c4105b631742fc822d16e91ca66688c8700de0c6466982cd0536125c432874f01ca31741678c6b0ba219cc62087c5198205fc5ba8729199a557441e8813114a331c0e6887c8e531ca47e9487d855e0a6caae883f0f3a4c5c046818f03cd1f162cb90ca8e9f3344643806f143e1f1463582cf0e9e31723e2c31919a6125c12586730f89219637287090d7a165466647c58632334c1668451194e112c5be863b1962194c200954508510c6616f82dd1582317406dc0e50e9e287a037ccd100de317465c80db197211340768ca680df33446438cb910ca188c14d82550f3a1f1464388650e160a6c93f834b16420c6418e831b188231ac12580b91fae01ba435c29b1fd1219616d8865158121a624c8b7c90cb114c2268a1f01ce329a3a7c0ef08a2329a315d1e5196117e6184953881d70b3418383091582291c66940db88a6287a037c987130a11342298447194e287c65893a30ca6042420080eb01b601bc14594cf1d1505fe62e819119a215542fc817f0e161c2465c83f7199917e6a9d8cd3059e31ac5fb85d10beb08b462045bb85420bec1a84531820a223a297c63329a111ee14b84ef0386064431682530f361e84409880d106614c4286822d0aca0f3486991d30b05102e230849e865303fc3d34201828e40520fdcf5324f905a68e880be81030a4c4c740158652020419a871f15b20c045698015040207ec04b83350e3e0d6415682751e8e0fd41fb83ef081605a436e86110cee19d45734169866a1c7c7a3835904ea0aa4156809707ea0fdc2058169098a285a0b4c5b50b6e12941fb83f51f7a0d941ad8ae124f63a5c23d81691166232c4348ae5126105a60b488e110ca114c46b41698386064445e887d02d2270a23dc88b11260644453440b8e3e18ac20586e10c2219d486d843f142d005619a871f06b20aa41948f4707ea005423d862b08161b8433a85bd1f7a1d3c011801b012a032223dc3350e3e3d1c194835904ea0aa415683f5002a11ec26283f7142d11ee23d83bf261111ee1fb83ef099e28a41b4847a802b007400a80951fb511ee5ce905086530ca419a871f06b2404c13a8f4715b20c04569847b058613245718fbc88f716ec2da86d520d605f2194c3350e3e3d1c56c830115a61b745718328810311ec04083350e3e0d6413a8f4715b20c04176852f0cea17d40c0817d017641aa2fac3350e3e020423d8f4715b20bb426186d5065224ec229886a8a5f0b0c26184cb0a5e283c2238a0c8a5f112c2298c6e88f70cd438f808106b20ab47a38ad905da284c23d82c30986132c63a844918e111ee56c83350e3e02041ac82ad05da252480986771f7a0ca633a8677066a1c7c1ac90130bf1020656c830305da0b3419a871f15a60ca423d852f18aa) (ReplayFast.packedGroup 6 0x2832185c6410a4d0bf6185887d170e0d941b482fd115b18d421442fd803600b417e487d83620dac1b282f3005e006c9b9430b9216224c0d880a90d7a18c435b8673061a22b45918b2711fe1bdc185887d12520fdc497487d8dee0c2c186802f003618c459181bb059a0d94147862d10fa241447690e1118a51bc77582530ad61e6c2c18ff710424a447b592b6964f224c0d886bd061a18c435b866d12192c8e1b583650a3d22b631881b10d6e1af4186866d01521be448648a38c6219b435b4893914622b4591883511252c8e00d802d04a203c44518b871159228e105889501521c2c38488a307ee22a2250c0a9077a006c01688af09421bfc45682692a192c5e22289a0962b275c4ee86e713b52c4e37889d696234b5c07c4b0f85fe3dba585c33128a12c262bf88fe95c30fdc5824a158c7603e2509c0f10556405a49dc4c30dbd14c61b583671425082e1ab835304160c040d880a910fa24ec298487d86ca3ada298c5e1120909865cf887c83670dac1b2802f00360d6c28f82610365082e584835303620d9401183b51e0a082c5858a1506b2021c199853115c2246a50ac36b06ce09cc154853f14292c2e584893a841720d41568fe504160c52584c1b106ca3c14016830305f6006c58483f713b603c40548b871e8e275c19a86e713b92c26016830305f602a400d80f101f209a47a3833516092c1e198822504e60d62582cb05160e26dc37389b4960f1bc437e89e4960b27844f186eb13652bfe13c835892230d9401183b515c2244257ec9650dfa0fdc4ab4af786d60d9c2dc8d0695e72bcc4f286f913692bce38286ed136d2bc6382870b13c114be29789e10e1626d2577c3bf06d60d942ce859903fa290a576c01b005a03da575c83522122b9e5c380f695cb110c4ce47338c761cca571c9e30dda2782570c0bf0cd12b661a08228956302a429786ff0dda4b1c4f14aa9815225a44b286e70dfa25ac963895694fb0d2474f4a4f85060d624c9ca7d06ad2406156820490ff4e84527454f8dfa255a297c6ff0e0a26ca0d8c1b106a70d9475a41b186d60d9c0d8854f0a5e24042ca890906a621fc2aa89791fd6234a43fc54f120216442ca804903620efc1b5802f003600a41da836706a6155443f864f0cda42bc53e8fc90376264c509c5b70a75264e46e809103d521fe02480a914261bcc378899310fe0dac1b386510a7e29f41398f9294270dac1b389d31fd623924c9c36b06ce25747f588ce86a7164402480a906d60d9c4dd86510a7614fc2db8a7d04e609fc4e583530de6256a480c36706d606c42a7852f120217b429d49018152273c4e886fd12f221fe1f889aa8a5f0dac1b3852f0a7e09cc331452f8a9e06c42978595120114be0d880a913a214bc4e986ed1f222572297c1b113a2153c1df887f12ba14bc00a859e90ff02a41b483670e0a26ac5c3910910fe264c222899f142312ec21b454f8152179c2a748e1939e15444dd4531877e0dac1da83670a61153e0d8836b06ce273429f82731422153a3bec77d1426275a0d8c1b1077e557c4704a1f8a8a152446f48e18362153e054854f0bce275a2a7c657015111de327866d20bd06c647084770a9e06c44d683f5143d26464b2854712b5153e47080a90b2a153c32a899107e2287a3dcc28f0f71153e2a781fd0b2a11dc47080a90bda2aa41a48ab11f16287a558cab11f162782558c3f101523e2c4d989650dd63f544f149918a8e26a437e89c68a9f11dc0f588e10a9e024450f454f9f1611de470802f00362ac42ca8ad90a92153c4e18835221206e42a4899112ea271c1de836507e226a424d81dd08ee3baa56cc3f511a52ac647088ff0a922312470c5931562293c2c880a907ea0fdc56c88e311c21bf446b4ad98a9e2602568c47711452ac69d085910b262ac40544ac186ca0d9c6d9852d1b7d19a610b8668842308444884ab19216242447a86fd07e223ea554c36506ce3bb42968ef2949f0dac1b2802f00364a8c521c6330a49287e4ba8547130128564eb89cd1427153c46f4a11877e3f947f386330b31283e4e889cf0dfe2572506c94f13021bfc4c149e993d2276c4eb86ff12c1282e50589b3136a1bec4d74a0b9416276c38389e094171c0437e89d693db27b437b870913c5282650486f70e062792504c9dd0dda276a4f6c96b0dde25924f4c9e912d21bec4b249e98e121c0c4f049858e1226ca49dc3f511e9247e1e781f483f30adc0fc491d8552021a474c981117b111c4b748b390de114c4c048a79ff6427a3bec54b0a9a2382054c77d1c42229c0548e0126a24592054c3651d7600ec06291910151229e1b38ec68a8707342a1488f924a0b5c49a487d937e236c2ab89c290d723c416788e890cb194414182870c9e40fa42ac83501ed21364c68999108f0da41b38453088e21cc9748988900b18e428f47f5912a24d416c89688fd70f9c04c846b2acd1f9e13a90088f6f2ac416782dd15511e8e5f68beb088e2fca153c15b054d1d3e2b883db149d1d1e24d80ef093d1ca602a8cda8d9314ec363c3db0d2f2b2c7e085c88d2312a42558cb08c5711ac98c45f78bee18ac60b86ef182519a610a8e5e8c8f25dc5f3462b8dea1c1c61345f7983e308c3788c108beb1c447f28271045114c613f853f12a914860cb83808a0314fc2a084f70db20f942e742fd81ee0bf49b04319861a)) (q (ReplayFast.packedGroup 6 0x2bdc4c388ff2a0a17fc332867905661974469896d12ea21bc4b7893912f20a5c0e1862701fe192c1fe8243063606f2147c26d01521c0c1b58367141226544df88ff1e36189c4d089cd1f16192c1fe8a1f09de237c41a892f048206443dc879b0f421d2440686830a1909b605487030c660acc1058a09132a220447f8b16820304e40a480a9020209b41088f8b051e28241f88986851f02a438183bf076a0d9c47f893b258e06c433283f3051e3f0c10585cc851f168c4be88d312da25d44b789390b6e189c1fe82430c1625e2136c0a90e0a09b2080c14901521c14080826d95e6066c7c58219843226a4105c20b10fd086627f88d7005e006c41a8531037224a41a689aa84230d941b4863504021284214410187ee052405487031412246c45f88ff1342192c0808211137e4e8411688de842302a43818f8b11be20d414b81c1125e0644418420b8b260bca100c36506d212544564149815214bc1a1887c827302a437f8343003600b409e82df041627a42978ae30272084407891a501e62bc44a4831b040223041a084c325020522100c36506d2048c10084750851084609e80a9041614bc5718139068627a416f86ff06ce0bf4460826d063e03b49d189310862268c120828f131e252432581010f3619e436f87a70ef25414252816b04320842136c2df027a006c01680f913322bc423e89490636048c100420b827a006c016820b04d220d407c420b827a006c016950c8293283c1058649027a02a42978ae302720d0c4f4840d05be1bfc044836b06d211d42128fb71292090c18d843101da221414c82010246230455891e50b7a268c10880ff038a09b43bb9001029110c616f813d003600b449880f1051e263c3cd8ff7148e230417ec341245d082e32480a915c614bc1a189e90dfe0d941b484291f0e190c94195051262268c1088241051e263c18e81c50f361e9c08088c103630d04810415d95e625ac4b486eb12ad051e0d2896b0dea2582044c1470112057409e801b005a03e413480f08337066c4ed870d1369066e3818705135d051e41a8089841602a4044855505f90226287815d027a066c10581b101520dac1b2836712ca24d432282430a9e27a44b487f51d6e14c430e86830d0e1bf45078957028e22d455483410112130c2d185bd12a60b0c10885ff038a147c4ad899109de204477c8eff102a10c4404454f841628444b2450f841602a42a7896512d61b9c4b488f1135a082c2a788f112ca02a44b586e712d2143c0ae813d003600b499448f18152082c2a7896512d61b9c56189688a9f02a410589ed02ba066c1b28ae30a9e1bcc4a589dd05a2012447889250cae3bc2492c36b06ca0da49a192db0ca236ec4e5854713a523c656189ac8a9f02a4571820b0a1e05742a7892511e22612492c15d027a006c01689248a9f057409e81b1003600b449286bc8337057409e820b036202a400d802d0336143c50a854f15c52856054820b0336143c0ae813d0362006c016896512d61b9c4b4854f8ce60bd4588450f8a1e42aa0cdc20b01520dac1b48fb70336285429789650a9e25a250ac15d027a06c400d802d05ea28520cdc15d027a04e47914147926a048c0a3819a95e30dac1b48f2104c63eda09cc3bd005a04e449d813495c72b8c37f86f313c915562aa8a1194222b0e10580a9049218f423b89ed158625ac378895715cf0fdc4b04ac386ca1bcc53e82490c7a11dc184890c9423057409e820b0152006c016836701f203c431d93a3135a124c508870b0e12143c4d7864f0cda012482f4a1192a6111c4ab49ad82ba261609e801b005a03e4449c63b06ca0da4214455582ba04f410580a9003600b44b285551126249624980f90152082c492896485eb18f433982f50d7124961b288f114f9224e1b28369151606c435e815d112623c61848908912704f400d802d01f1155609e801b005a143c4d9864f0cda1554024905f0c5b18ec7f742f386d60d9417941a5834a1c3437b89b685fb27a41fb852e82bb057417e889301520d940ad8a7c8c4b15544c289ae8aab1c3438589d68a1f143c4db86f31365143e38586f913c506964ee86f9135d057610588f1034a0bf444981b10a1e0574103450f834a224c0d88f12834b224c0178a11003606949f482cd0416256c2aa89250c5a143c7c589648aab0c1c47841a5841628444ad81b101520d944d689690c4a3adc34488f11586259428781a5119e1554778450f92b6063c1b5802f00360d9c49281b927123fac3d0895d101a151c277850e958726b450882fd077a00bc00d8ac3093618d441a865d03712b0e17e8893003600b424a883515cd26b650882fd1126082c24b849912ae2544105802f003611344b289ad287d28460d8836b06ca2844402820b036202a44b483651d6e1a241b58ef10a3e18cc32b896494230bf4449820b03620ef41b5836515860c345088f9d164e126a561c20b11e10bf644982fd04162b0c4b481b10d7a0c344784ac3841606c4054836515e20d6c4ad928915852bc657880a90d02082c57ecafd13d12c9e1f8894e95e30d940d8836b05e602a40d883651dde00bc00d8f8b27d12846105896103620d9478242fd86ca02a40d8928b05f923fe1b4836714210bf644982fd11fe06c435e830d01522424385870911f60fdc48248ff85fa02a457889b50152082c43ec9e907e2) (q (ReplayFast.packedGroup 6 0x25c41b3844d12da4e8c45e41078df202a4017801b004600b43918983020e0b7c16e80c1124e039443780ef089e25b2083c6f901521c8c4c1810710c21f2442d87fb0cce3cac4b6928505324d3c4374107a6f2041c25284a7117210fc4b7408180c60ed40408139066a1c5c7a383f90092211c23b41398102018c4b8898702121cac05486f1270a2602084c063076a0fe2040c9830202018c04083b50e3e0fe2040c9830202018c4b8854f11d20ed439783f880c70fdc09c82b113020204132829b053e0a544a7886f124e03b4031896d0212110c4b74265930225f44c386ef01520ff416d894f0e5a0aa44c1861d0cb220f48068967122a0cc41a888f50b760bb413242db930225f44c386ef01520ff41b5836906861cdc310883d107e204c3ce82f7059a0c8449c824b0ce60b6c493863d0c360a0c3f942db864224e433982cd130e0efc017801b00460ed401682db018223d424b85d10f8a173c48a89750a8629944bc4321859e249c2fc88f485ef23d42fc89270c460952040c3f712fa04e4158898107fa0bdc37287150e42260c4a7861d0536196441f879d06420a8c157892710de0b7404043fd86d60d9c2a58feb12f10c861fb897d02720ac44c082f70e42253c1fe808d1f32072419043fd856226041fb897d02720bdc390894f05361c5437283fd12da260c30e897d077e0dac1b283671fd625e42a58659107a2114409880d0afe25d431f8f9d0a4a06a42ce457f86ce0dac7f589790afe229478a8915031e4a721fec86f08a22602190c23112290bde0548709129e0aa47e342b18562261c38d810110fe260a158c13905620bdc4c187251fc90bde1fb8139033625f44bc85a50d02040437483fd0e6225d44a7857f0a8a0c842f4928c82730fdc4be88d305ee260409c898302021cc4440413985ee260400d802d274e1c9409c944301ed0bde46983f712fa00bc00d855705ee25d439989830b5202a438486ef129e261c19a8b0f124e06e486e45a992fa1b9438a887b130e16a441e877512f11cce4ba83f712fa155c1df8681020215fc2cc87330e422206119894e8e6725f44c385a90c9625e42d28f0c85ef0bdc1fb897d0152040438486ef1306253c4c386390d970cd423b826f06b10bde1fb897d11a60ef41b4802d06ce1b94399894f0e5a1c844c189871fbe20f48068967122a0cc4273843712de23d436588b901720bdc0bd835127ca51aa365c32d095a1b2a399c8d307ee08cc4be46218cb21884399896c90ff18c443ec47710f309bc9a94875849218f430d4873827e00fa312c953088225420d2c62512ae25943838960828f051c0d2895690db15544269355089a2b92423c63b0c621552418c953094e25aa40ac4ab11c9204613b828306a11fd63fa86f50dde26ca3facb13135d1e8631884768e670d941b4873286ab1c5c1aa47778dde1c1c4db45a986d60d9c325853a8a1b16a428689dc8b5316a42d689cc89571ddc25588b08ef30a1c13d8a888eef1294253843f11a91dd640985a510650c2e1b283690c8610a20d7c1af06151d261df95930b3106ce18083bf0b3a06ca341c9db125e0b744b04495892a238a33cc77d11ba27342ab89ce8c970efc00d802900460ed401683670c5f2b2c56385c886170dac1b2830a8943128444746278c9a193c39b460b8c16275c30589cd0a8e26fa305c8e10a8a152c4e1454386d60d9c2a145a784ea0a140f74555909a1554228844f1365155643c834d1109147e2aa88750a3e21ca2aac5550a3e11244c64555933a113c4c4452f8aaa14bc4ce84531345155643c8885088e21d22a7c3bd06d20ed41b384370a73414408784d2887f0da41b3810f087d14c603a83a68a5f112c22489b28a3f1114220887881ff03fc080896887fb0efc1b5836507fa18cc0d4859d0a3d143e4858b091209099608086e5130224e449382d704c914362d389d289df169448c44a185ba0b4c491449591960b74467447d9c2e1a347084431937e15344dd43fd86d60d9452143738782499a049c3350125051e26c8146869b113442342fd8c5e0952179c3690a71059e18f8166810b193c04242938526556a0dec6f703790ace23093ca852f00ec1b941078dd6041a147c3db2aad09b61d28abe84d3101c534407187c201c2121c335281d0406340810084330f3c79d421184e644b2105c06b20d906f62ea94fa81ab0f0406a419b86d60d9c7f54101837a02a4080819b12121bf447d41bd837a02a4080819b160a0cd4505801b005a4d2c5698a1283370fcc080898101520fdc37d897c8203066c1f98100840b51bc46241018202261c48081bc833706f415680a90202082c102819a8417410c0dec0ff041606f407f83f3129d082e05480ff15f908060b1803e837b255c5c3886d2212113c4a8419b93ba1c044db415d83520d6a049c3bf077a0a0c19780928203040405486c302ba2b8458a415d8dde1ba44f041019f221b0c07f80a912d205743748ae681ff02a41a180ff0d8605741fb8a0881ff02a41a180ff141a03fc054852f06860fc44f440ff81fe02a4080820b0335040607f80a90202066e0cd83f31305052640988328273006c0168269297a08043ba410181fe279429889d1106a3e2c49989c7005e006c47181b9069903fe05487050292040407f8af3033654142ff865d043103fe080813902920844136828f07e2) (ReplayFast.packedGroup 6 0x42c20aec063005e0d9400d802d01f20fcc1fa8eb7005e02241de836506d202a49c8842881530efc31d80938c7e1662040c06307ea15f41a9808113ae24140d780930efa02a209cc3f30e6902a6497802f01121b94901883f0f3a0d941ad818f262d024e1b2815c8103018c1b28367010202441d3408186a614ac031802f077e0d941da8139012602042e482b101520fcc2218dbd09290206017808906ca0da41b380810e2e09f46d885d920a236f43688db5085e0a7a158c06307e60ac42a7830306624174297409386a615f409c806312120d54040890d0b4a0fcc22188fb01260d3209cc3530afa018c1b583650272149c31f832082730d4c031813912124ee41f988fb06160d3209cc063005e02241de83f30e6a1cf419a84a10602127c09c8430894300bc044806307e61cd439e833506ce41741ae857f05ed03fe03183bf077a0d9401480fe892b0694049c02f01120d941b4863b012610a223cd4cd0349110e01783bf06ca0ed48a18dbe86a710fc0178352887f14ac03183f50c150d561b5836500361814a26852685a336ec5444205805e022435583651b5236ac54441ab805e02241df836b06ca0da41da877d0b3a4eb431c86ab035608148a1864b15121c5c7db84431b51081601780890ef2018c5608a8904de17e207fc091262902a6286891b0a1a13bc49040938d36417a017c54b0126051c054802f01fe1cf47d18204853f254c11988d482af0d5450f89cd0aa62372049c063077e024c05481470b3200bc07f83bd06d60d941b48029262a055c1f980c726c61ce4102840d0c6a3edc214849f02b640042f44205828e055c9b18029077e0ef41b28063262a023c5764157815200bc07f806302030fcc39e409380c6024c054802f01fe0efc1de836506d200a41b383f307ea4c5439e808f0c66198413a90510a3d024e1b4863f06ca10a41b58f9d081a02a401780ff077e0ef401483b506ce13a42f883f903c6127c3a386270e7a1ce45778fa5262a029c3308fb7018a400470d826f04e6417c7e086cd0126128434184950a9a2742049c3671c1638ac7ad8e2c805f051c054854b00c60a7c1b2801b005a0d9c185802f05a203c2017c3bf01520a7c23c863f0b32152c185843f0202018c0498735066a103409e8fff0956143c00d802f095606ec2d4834f02ae38a4102890911f602440f384532a62219a2d4c36720ba0d742bfd0030a5d12ae18092ee88f302a414f854b087e04040498735066a193c1de836506d20d9c214849f02b6039c2bf905f0d9e10dc2974093887e04042a5829f01520efc1de836506d2193431a871d012610a424f815b029e15fc83a905e887f0a7c054843f13c218d4a1e443f8152152c4da836906ce11e44d292e9087d11e62a580a9088e26d221fc453110d0c2e1de80ef093e0c2a218c01b005a16ec45d429f853e018c190c3f303490a7e19080a90e3a0ab419a829e87670ecc4cd88af08f226d21d9cb6d15a22272190c54b06410bde00d802d01ee0bdc83743218642018a1aec27520fd0d5621888da86430b6c2a7851e85ef006c016877085b70d941b382d1811e0e9a083c36b06ce182c7f582608153041c03183f3015218ec0d2c36906ce21b442685551366110497489a28153041c03183f307ea02a4158847706d20d9c13e9051077e0ef41b28029034902a605481070537018c1f983bf077a0d9401487170a9e069698a808f0a5d02a6083806307e60fd405481a505b61b2c14d810700c60fd41f980a9034a0b6c31d86b306a90a6e083806307e60fd405482db0c9e19b414d81a505ee006c01686bd11260c1407c4107a70a18c443e8107028f0fd40314107820e02a42a58146820f041c318864d06d60da4966869c820f16a439283b50e460bdc1b18631077a153c2668621144a041c1688ea506ba20c440a8321046627721aec9af12ae08cc46b4321895620c4253823313410b462e88631144a224c2a7832106ba0ecc168823311990ece312895686bb25841688944820f18c42d48725076a289431083bd05ee0d8c2a784cd16461744017835d020e1d121aec2f70d020d74017801b06ce06e421f820508863aa47738ea51dd215ac1e5841308b6136c1d946218c6216a434d86208bd300bc00d81b9041208142218e228b530bdc1b180a90a9616a217bc2f70a970fcc03142f785ee19b40c588790a95062e0c580a905ee193c03183f5034a0b744c9418b85ee19b4327829b06d60da41da87130e2e1c4435486a50d561de454483f91f6e006c0c5808f11264f6a0c5c01b005a008c0148367158e09bc0f786791b5a110c2cb93df0316233446782cf11950bde2f486990d4a0bdc310d2cd0a950bde2f485f105621aac17b86210afe2a22310c811056117e604881ee8bd302a42f4806307ea0b6a2f4c0a90b53018c1fa85a88ba3092c339854a8b534e140a3457f84de0d422a5c64d0c62417a2a1c30306ad110e43588ec86ab0d542aa443f861a4bba1fec3bd076a1b3c26643219116225411988a885ef0a0c13c8a88812709e404942dd84de2bfa16dc7f513c61ddc4ee42b1834a1cec054429f86b203fa14dc36b06d221d2132c08d265d04e61b283692811042690c8f952665041e18392ee810318e423b4063821201240408063020e04e438c87a101fd04e6031813912e1041e4a78971130e041c09cc9811166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd606980d108e51dc6068814d01f11d5604d815f11b11c3e04d80d10061078e2f383490d16138432b82b103c61c3a3a4d5210b991d160ff871e8e6733cc1f98cc889032b3c2404731813647e41d942b18bce0ac2397c42f16fd072e2f38b3c81bb06240268099041650740dc81cb01ba038412e472d94c229742a88a628e57381451347238da2139c269472184fe3f044aa471f8a363d7238ec57103fa2b22185c36706151556344909681ef155407b44fd831213f238dd3d324b64f0a1b5d155084e107c8cd851b06d51c6635a8ab88e2f492c38ac42523d513963e793c327a64f52171c42305c646ea1f2c4230a4e2ada167c3e508c20b3c27286ad0ca641e218bc6b502b607f412f8315062e0cbc1654713a63207f4a2946d98ae217ac2e4469b83fa1a6a2e8c5eb0ba1189e00b92e28aeb15d431346cf8ada4632365c081158d1ace20384368d3b13fc14b469b8bd64bea349c3412a7d1a0e06880f68cf344d43de4673828a516a334c86324e5199e36c85ce89fb15dc27e465988c20f94822907c8c9700dc45046438c3a1a4a12ec25d21fd18d629590188c3b0f9430e462788d60eca312c3e72901188e98f947d08da05c48e5462183fa4e7230ec46b0af20eca305c20b28390a6e04b829a8bd30f942309045012e10a42bc8159158a49822e8c57122b9171e27e90c48b774d1473845a988c20f9c1d945a58296167e06891fd0835160626993b3099915fe97a95372209155600b9236870b0e14961454f845e2ec22a5c1610f963b7a00dc01b0fd514be00d916e8a4f006c55a451f80362a320fdc01b03f5143e00d93588a1b006c514411180360442277c01b105d132600d94aa897f006c91641c78036071a081c01b0205072e00d81ca8957006c7b1439580360e52250c01b237d125600d84be891f006ca5944798036171a23bc01b1cc9110e00d92b8887f006c81a443180364a5a214c01b24e9106e00d91dc87fb006c91343df8036471a1e3c01b1ea90efe00d91a8877b006c7de43b58036212a0d6c01b03590ece00d83c6870b006c79341a78036069a018c01b00610dbe0a0803e86d707f4552859e86d30ad415b9183007d0d9e3aa878710bd0d96a099293281a00fa1aac01b231202ec3604353a5620dba1a6c0810a7d002e10a800a825b50cc42c400b856e117c0b191ab0ec21dbc3c3800b025900362b68217217e117400687b28017002c0f94321a256441a164c67d05910c2e41492a68603504c01f42fb80360e141f4809907020dfc28a848f113e106a17bc65128750b6e19a871724ed0b5e0a28e9e85a3479c0b442cf88c2497a158c34904790a6e816842302b243cc8b8923a852b4c7c01f4267806600dc70942618d32457a12ac21703b61e12115c1b7036a0624321861a840b006c068949883c71fe43ca41d7a0561cea0d9c33f0b8a08a20d7c16307a6050479b41ab8ae6461c91c41a5813611c4907419b8c7e42520c7d3771ef64df4136938d1f5654ba0aec15924ba025c233810d8036034402391df026a47f40c0890f020a04348d2826701e1055e6418c7f088e31f20a3c423215104e61d094c507bd041e00d814f08ce034490291fd0d82011c8ee849f2462130407fc90f232a0602054d38f2375022615b803e8103006c0e881d70061018e00d90a71ea60b0a017c36108b64362016c4c9214d00a61eb839f0732539c1cb4023a87a1ce200dc06307e603fc0408063005e02241b5836506d20d9c1fa801b086e153c82886d104ea14ec3308eb50c66055a00dc06306ca0d9c01483f50102041c07f864d005e006c011802d0a3e04e431a866104de09cc82f8ac701523ae209cc1390b4602043268063005e02241df83bd06ca00a408393150a3e031431a905f0cc20ff41398271055a243c11589110cd2246c11988c882731604040410785b6018a054c02f01120efc1da9528810302040548107005e02242a585f10e79020605481070102081409c895d028e0924125892d059e25020a3c0810272152c4d58107005e022435283bd06ca0ed454484770ca641144e9899f094e36da09cc107005e022435480630ca22a241f981e2815300bc044829b020e018c0178089077e04e438f859d0b320694054818f0cf102a609c83bf020e00bc044871f0b32051c19a864f0afa0dac00d8029004600b41b3819b0a762b1c366827b20be02a40d5815c834b04e41df8107005e022438f8599066a1c8432783bd06d60d941b38db9034a066c29d86cd20be02a424d8efb076606ae0d9905d05ed0696083802f011204e438f8147066a02041b5836913a224b40d282cd05ae41744a08fb701520bda0d2c081139e00bc04486e5020e04e438f8147125a480c41f879d052a274430e8254828f0a841df859d05f61d2209cc063005e02241fa8138820f051c031836b06ca0fcc158808f020e3e742aa41078562031403180c7012200bc1b2836704c2041c77c8e31123e39720c5c5e32145041e0178365020e3c02040c0810316018c1f9830b034902060c58249005e02241b2808103560b420c5c081035e152c0c541e386ca11e20d7c1af03c6029c04081ab027a00bc1b283671df238c41589159018a3972158c36506ce0e9c031429f8066409c87a41e38102018c1df81e2810300bc1b280811d6d06be040815c8357018c1fa843f00c606ac3be818f8122) (ReplayFast.packedGroup 6 0x784467494f9eb623dc6fa494b818e251a4a4ceaf1eb6390a4a3ce1b1c12251c6f08f5b1c2a07844e4951704cd251e7048e1b0b46177410d8f5b1c2a3dec1d190571c26251c70e8227187617c471092ed1289251e82c8e1a928b195c61e494399f626c4461481995b213321bac50903ba20641ba49418ada085c48d493d9c3624ee6b18e0e924f4c34406485d83fe20bc49344e5813613920a9c46702a507160e287a888af104c22b415382a6127a3fac7f510b90f960ad83e49273025c4874935901a00fa1c6c7dd071918de31b8c429267013c073837e922f134c2688469122d19fe10a867f1e81245e2358916925b2a547534811925a2ed20cac811032924c623683b2925f07740c294ae925b478c5f04929a7e211e2493c03f2826424474f43018602390207dc1db261603ec03e49258b1e2f8a491c467029e167a490cdf7121a37c248dc18522924b4a48cc5d71bdd243e30e890f0a3d112e664844b1435079614281e4922f400c5df451f977e440c213851f24b5245631c907a921b050c01f48b98c023f3a33eca87117119ee33d867c9173145c4864841858a19ec45c41ab8aea21040d5925a9223107c21c490f883e475a486d19b0e61169623685a49217492474f475f8072443c050467d8cfa0eca08ec25f03fa4f0c0a6875f023a48e49de82bd0d620c523afc25f0ebd24262369030920b1da4a2549018d1a240c852405d80ba028247fd1a501d603ca47dd3ff13be24f22d8c6c50b6101763ad805d0ea50e4e0ee83928b7716ec74b48f59ef249ca478d2770e5923be60f84d90e161bf42fb8be304863082285c03d0a1523b6894908491bf086c1ea856d06ce28843b088de8dc7236c37148e99c0a2dba02ec797105a3cd402e48e79b0636ca472ce132afe3a7a272c0d1283a1392285c50b279e4862084c5650211075e52581d691c70f2c937407384fa09ec039843e8cff19fc40d800927cd238612f88d691bf00047ac46358c6a12ba46ec413227a43ba0e1c3971e62070a46dc73d066a1cd2225c44b1959236600f80f88eef38143bb4845a34a211246bc9df281603e246ac6032a49234e5dc822d17c5233e93891a281f7044c07d45af87a607d228fd07315011066212841d0a3d070e4ef941080bb17642b2821b07aa1a5420c8f591e323e2490693490b5e070c989805d065a452a12ac5d904a923360ec93e891971afc5be851d210923263788b63270a2e8a436c86d29ee323a462c21706ce414a083c153235e041a461d5590db619dc1d946cf8d8a1b3a3c6cea5027e02943ad878b282516c610b856d268a1e342d8489396c62c0c5d342a5854a224a460ccf7164a12b467246f3983e1bcc5f1472da9921cb4460870b0df2343a460c72d2992326c3788c96917f320466486f3199922f61e0846508c64c642cc48bb999233343738cca826f4ef409b48b9907e3e9c04d83b2916b44248aa466787d208843334875a80221d2459c3b72a3d084e2ee821289cb0914272488b92ee222a37ac7010de921b6381886c908f193c423462387ce188a1b5d49b06d5066e329819a8bf30aa42fc420581360812458c09b2ac511ee2a4847a8f6b01343da48af809246f2364c4f10d91140613f850081b70a6406d489b91363dea25fc09b097d170e595921a85ef0ee42e14287850e0a0c11182f6915b180430786ba915309dc14381ee90ff01bc43f88a5996a31fc379806e81c3038431348a18c4e339a44eccb9196e1b9c65a4895922e08047e5485f91de230c11688e68b9f2c2c2e742bf8ae21a8415f885e91274bc4501488f9d660804721487d99e621f467a462b88d218aa12cc2a904b1222e41a8f8b036921ee380887a910f2eb437586fd17551ece443870d8e1a2ba43858aac8e1b1c343d9488795ae2b543848aaa8cbb20d432e81b4910b33dc67a86ed19152206138866090ff1bc4993487d8dce33da43dc7070e1a327243cc3e1067a4f1243bc877155a29841168a9090ef21dc118822f14a921de5288233150921d681593751f4d21be547886f19f21c24647486f8e061c0437d8c8c8deb1c3437a8ca090db1ba43808c908f6f1edc54c8a9d05a62a6a435c98b1362114443b4867975a2e4c5c748638682018a42fc46b27e9216e0b7953e909b2a0ca7a8cf90dda3232425c9430aa2251a2e7cacb0446173a2a3cc970a8e325219ec341067a173a423c63b1f7521169de81348e5b53247d08cf30de6322a2abc5570e59161e56a8ad70dde2b6a2abc5870aae2b722c3cae90aa62b7a0ded4f90b0e3e7c0de86fb193d1d7e068804d2a5603e214dd49f05350d4e2098352816301541e9900b0ebe02c241fc67d058920f635293bc906340ac9ba82c4905f011c99d4829850a10e49ff4815868249da408c00926151db60a0845d0ed907ce0c281f2901b010438747fb8c6619820f4c0711f5654bc0f4827508711eee0c28f3c85cf0adc0a182e7284e1eea3bbc7771bc91fe69da872105861a5a3fac415295109660fe82588fe700e43f5c45d02823db23e4c46709551f160298fd88f671c1c55747a18ebe43aa190c05f064117ae9b285988a2712ac23285d10bd6144c28c8abc8f3b20ec1054795828a0b9a190d43322c5058e0b183208f0b136c526438987960e223bcd3b50ef11df620383b28ef3512423986030a491dde70281dd1bc51b5636a86cd09d5)) (q (ReplayFast.packedGroup 6 0xb0627185e8826b0f6c1f983f7026a4e920d2c15b0f9e4d0c4a4418187b6026c233814f01a21b048c191fd08360604160939505122b140d280f5277613a417a41ad89c60f6c04d81ac88431f3c9a143d58a0e4f8a0e1c3db009617ec1cf8a872606235431f9121241e5124278814b08423c440e143a188621b6210cc6d109ce0862088c11111350e3e2bc857724b64212126c6870cae333c4bf84311fc5086610c912f07821f8c48284d2843734344ea821c835b18740d2c46701362b14a774135850e227a088c26d083e0e949be804507b64ddc0338a87121e3c444ef81ad012904360ef83db073e54540d28a87083e147a084c3a100ce0f841cc8fb30802483a01ec0ab007a237c467403d807a031c01e8109212209341ea80ab1be20434083800d007d04361268d211a3a168c0888966821300f4063803d049a37f42ec810d1be648f4209881b0212539454a8df0821b37f42ec83d50cfe13fc2fd8966807b086c12683d5015600f408688df1bc2532c2b68e1306be04d401f845d1c3617741c787af273e385209ac24d1bc2168c70d85dd035e0e3c70a410d91be38740868e130bb20f5433f85051c35043670e85d9049a37841ea84f926f9041e41781072122031c08683d90b490436068814b008e043447f92e7272a04d2459c3f70379226623a885d813a233a260c4c107e60fdc65244c199b20fd4651415382b24d1c230925901a212fc90284c102a520fe30b91208b4b42442d2476784da107c1d2937d07ae3dec0c78a870c1a3e04489807689f313fc33f436b87b224c2126c24d015622cc04e93fd119d093627c836b21ce1d843c3824d1c2621741b5896089f30dac8738761103a093470980ab119e01d475b88f929ca2a5474f436b91660dac03a8a790ece13e48bd851b22aa46bc0ff83f501de226445481b48ecf168c6b88d6f1d2e04444ad436b86d6439c3b0881d116602ac12688cf11ee24b4a728eda86d7439c3b3882d0f2e1d8440e80ab049a233c02a8a791d325394216836a8223012c04b85fb07ae0e7c9818029261a107c0888077087104d60a580d1026a20fc8f048b380ea22c605580c8849b0f54126485781463cb44b94807a77a2e723afc46f08e24c64931471d900e448a2c1d4e50d1a4aca1b5c21b0aca176478c8583269208e4942900f26f103ee01a80fa823b0dac08e46d980a2232a34ac36111c504360a5810c8cfb0f2c91441f9827e07e20d2c6110349110e1ed8442879b0f044594213879a084a0efc60503bd041e84881068c9717b438e45ab87b61b6228bc3db2465108654388b086eb108449f402f879600ba086c09b021908ae9ef822a81bb182406e416387a6058a0d2c60703490b461f382d085f7014417d421d88621ada0efc5fd0c0617fc96f411989c22132041cfdd0db619dc24d405d89c255a201ec03d12ba046402e81df06ea3a5c74780831bdd077e02e85a303be06ac10e83d70746019c986903d1da63ad426d841310ae24d210ec039207a3b4c75a88dd1d81077e7498e951d1e136c01d841310ae237401f8e91035f0f5c1d18067124d017602e875f0b463a4c6b78e971d2a116c26d81df1bde015401981af007e013c10e8e9107ae0e7c01493030702100433e421d87aa145a0efce951d2e168c1d2818f26fa09b43258e9080bb077c01c903d00b9077e2d18e931d2e1a5474c8e950aca116c4b48e9107ae063c1cf80291bde4c3402a8033035e00fc027809b0b564c0a08cc03d119e383c70c845b1c360f540ef81191c25077e70c8e1b118e378401a81df043a02c2463ce191c36168c1d2818f26fa09b470a864b8ee6255a2acc4b707650dd60d5903d1d6a4ff46fd41ab9d964684758403d91be25744678e0f1c3606ac7098413007a0dc43e687d9265a38541ba864b1bc10dd670d8e13007a3dec29585dd06e906ae70d8e0f043607742ee81ab14f237820d5ce1b1a7234f41ec85a3074a4df427f8911260214449108e210cae156470a8f7b03564a7c9c688c69223386c70e889b2a123852453c52d28e91f7e08889108b5710044a9451792d21f7c99685ab114d093610d824c8a13145c213907a82330d7c20985090ada04623efc3d5265a10bc3ef496987aa0d84909932c92c329e4747495d88ea233c4ae8961286a3ad24b0c92f12c2257682b951712ba259e6fd8f5b1be91a562e186950072259c02ecd8d1b12017476d49678b861a5401c91a11af635dc02e8eb692bb00cc4ae496582c21b041004961a86a3a3a34ac6951d31257670289c892b73d6c7484957937232aa4a9c11108710ebe01a83ae92a3230c666494b87ae0e7c856805100524c0c28a84010872148e142853d1e61102661d8b49046630ca1c2c52300620e5420484e308c2148c306850d291213dc139827f039a0e148ff494989c6102a2acc55924da4cb247ccdf31d6e23e474741099bde04246fe49478692177c11c456f8bb215bc1b848199032133a452c15700de1be4452482b885e137c41548cf919e385c7658e47018e23dc6fb48cf928e252c4a488cf1296251c92e951712a2390c6f48037219e39340ff892f1c7d254610d88f71be641646fe81ff129f24bc6f748cf9296251c46789499c9637ec8738a790ec23a5c3c383651259233e4a58947119e25244a78e452a5a37a2467c159084643cc85484ff129e39146f48e490bba) (ReplayFast.packedGroup 6 0x385c22d83d31a721d843b187650ffe1fb4405936f08ae12c409e811302c22114100415d81560324057815d05820c821b1d1971d790c867658edb10524b4c0fa856b07461d6c1e988231da64474a708ede85834d9c15fc0af0cd63b320aec89f1c39054e04d875f0a5d04b642c867f266e1d8c2a4838c815f02bc0a9812d08c2138c9fd412d82a600f409680af01563b5c0ae9517007e0c847624153807a04b40578eb9057e056406390a91bfe103401b89c5042a0dc474d87d50f9a4d1c0a9878b1e6a3aac01f904f10a10afe01e812d015e3b5c1e98965018e37fc01b8bcb03c23b72096c0af025a04d60ac80470582031ca4a412d815e025c055812d00960da403a836311be525409a82be86c70da409680af012e40b4879842302b20f6ca8b83f307ea149c9fd926109460d8c35688ca86d304b405780ab02ba00fc063951706d104b605780ab0b5e01d40bd80ab015e057401f85af00aa04b47698edb07a6117c87645af825a02bc2d2c0c71bf50e160638df2825b02bc055812d00ea05741c2817b82f6190446e4385807e01540f083851d663adc1e98a58870b078402a8037137a402c3d08ed4825b02bc09683851bf237d487787e30ed2259490a4385818e02ba096c0ab018e04b40bdc6410d1d04b60638df30cd637f2057c8b1007a05ec2d7803d02f63b7401e817b025a138c2308e1f1b3646840578849285a3a6c7628ee10d521ad402183a300ce4ddc7bd8ee506ae3aac1c28349129904b601e817b1dae169475c818f025a3b122d2c03d02f6387c76b83d300764b4c3a98f350fb243bc76282152356288401f85630b4916be82b8eb882f702ac0bd80c889f3044c206844f10d50da66fa83211bf1036670e8e0f01b238520bdd05702f507de04d8467076505ee0fb85ed110202ac1b4817b09c6123c3fd87a514be13e475a841b1d7513e62f6848f09c615c40558a73015e1f2c3b58ec682f717b401f80ab02f613e475a8eb3111e0c8475783a3285e2c7c2f38eba89f317b42b883db007e13e49698a7313b21d4c75f92f71d4113e6055817b0bda0f6c2b8914307464ddc7bd88c729e614d43a084ff1eba45ac2cc90c3116e225449b436983ee17b444080ab1c360da424787fb14be388420dc6570bce27521b4c1f70bda220401f80ab02f63864100841b07460da220dd42f163e179c7104369912e38620fbc881119e16bc27181f70efa0e8c7bd87a5083608542dc84f883ef4b4c3ab87d11cf24b4c3ad878b0ea60acc854813d03ee2124753836920cd07de01f923f042a07da2d7c8cf11c23adc2d78eb291c3233c44092d30e821d4c2e188e10a0a16bc76948e1808200fc76a83211f063b0c09e942511c24dda467ce1d1c26227e3358e1a912f0c8470a48818156060604d846707b60ecc2b88181113d20a676d891f1d811df675b891f1d5d1d265ef8bf104622eca39bc3a3261a0e5234cc3f3070115fe2b885ed0d8d074e47b815e839f0f6c2b88097076617b48a1829b2892011c0e980732a8e1b543ba857f039e02047e041d38ae20f6c2f69143053613ac284809707660e7ca8a8071083e11cc36a86990a2e088c44081d28d1f0f6c2b880970766011c2f6914302b2118ca4a88290e9214d485784190945074e2e78736839f17242e687490daa074c0e78775006119061ed8571012e0ecc02385ed02b213a4287846509120fcc8d78f85079a166427888cb0d1e43a432088d8857f0a3c1cf85090ae20f6c2f6914321e6108c28890c509361aa446740c18ae20f6c2f6914304f20afc8fb401d803a0094060411ba6ee0e8c4ef811b0872225c3be48f78bda15c47ae830d0b310ec61ed85ed0ae2233c3fc81fd24f10c1e2f6857126ee3dec3d2853509d61aac9c58599060e07f41d8931d28ee1492131c0410bda15c49bb8f7b07461e944ef88d70236451429a84eb04c6097c355868f0b3123ce45e820291c718e4278852491bf15c41ed8097076617b424880a724f123761d3828e8ff7139c36887fb0d561a942b885ed01921b4427383db0f4a551c32186150e76198413a901121351fee2b885ed0b321ce439a82ad0ff50e569bb83951ef5233e34b872124ed07a613683a503d24dda465c69705860f3413f8fc0918f15c42f6935703fa1ad42cc937707463dec03887a5285e14d42928603250610e478385169033119c04d83b30e2a02a207fc57101360f6c1d98471094217b4068814b106203fa25ac3d30bda3cd43f480b3096a083c361851681ff478419e80fe8877118427183d9103210ec8c590028bd317a4064464387b60d5c1ae8acd0bde1b4427394e109a2134c203956b222916fe24a84bb0b7e0e5a2f4c047012e17bc273864302b252542f447cb86ae2b343e5483f808e052ca4a810c86c7011c04b807507b640b421190f32a2e056492e83f507e644cc2518f850a4e42c49fd926108c64b1434b910306c61caa0e1d5150bf620fc0e1489f87b6248a088d4910221070e04b9517038506a6136937d11360e949bb94f31f560444a9781a911e50bd691282b2848b097c07841ad886e51b4a2f418187b6119c122818105ea06b23d7c791046d1326068809b009e1c6c12f93930a2a062426481b88237010408d93d7234a35ca30ecaf9161a08b458c45a58136558221dc4e308c210ec99e44f9922610a220dcf7b0b661e9217ac4e32089))) (q (q (ReplayFast.packedGroup 6 0x15c41ed8097009617b48a1839f0bf60fe42908731039d002e08c8edb015a002c08c8dfb00aa02bc7608ecb085a21642b58ed30ec202c440e911d1dbd046608c812d00163b0c1e7805503c2214410a8763266e1f742f38ff91dc602c476a412d82360462058c5ef0161046e02a81e1042a178c11b87910f1e1e4c3c38f352046270403d4119815a002c6fa805f1bfa0f3c10a85e3025904468b38ebc8213459c76140b187b60862005c043018217ec27f839f001602b405780b1038653846fd8e971db64a1c01a8e0526bd02c602180c1073e002c1ed8a87015a02bc6fd8edb1d96362c02a842d12723b4a005c043073e0f6c5438071015a02bc06080970bf64e9427f863f001623547d491210386185c2bb84f129c2483c1cb89770d6e12dc26285d30156088c19880d902323b8c7008e050161036605782631bed002e02180c10bf60e7c9d2863f09fe025c1ed8a87015a02bc06c80490bde25dc20f8a95107e147c487920f07420d5c01f867709d6002c08c8ee31c02078405840d980860e7c06093a5081a17ec27f809707b62a1c05680af01560fe426c8a95107e0e8406c94e10b7e24e43218977037a367a06cc03f015e002c01f845d01b201546fe8df10ad6178c48040d9807e03640f080b1247e3b54ac8816280173b240058ea281b337f42168df8818322c4056c043015e02b406394cb0182036470d8e970cd23b0206cc0af00860e94056828f0bda15c49be83db0156030434b86d509fe031ca6580d910ca09b42b8810909fe1fbc6b78e910e6208fc8ac41098a2234e492d40c1874a0a3ca6580c70bda09b49be9377083e07a425b84bb235a1d3c1dd80c10ea9036670b8ecb0fde3a4a056c0c700864df427f80ad113603640848ec30cd23a62084c91f2a363a42058c5e309d902b602180af015a386c7658d8b1052044408440ad80860e949be83db015e02b402485ef0162046c088815d1b2a3b0c8ac93ef0992515a0aec04326fa17bc2ea826d081a13fc48f8ec703ea3d0427086870752240a088c043074a0f6c82085b902220854489411b92ee38741268e20816317bc021937d12ee0e941ed80af1c2e3b347688215123e195c75e8c3d0b724102056c04326fa145413684ff074a0f6c05780ab050e0fe405880ad0236059434b86d50c3e295c0ae41658ac615e430f937b02bb364c92d411b874a01140848d93223e178c4bd4109a6fa1454136840d26ee066c08681a90af200fc22e81aa815b0e94055828726fa09b431f84ff008a34e470e85e30cfe2fc44bd83cf034202b470a40b181560a1c9be826d0c7e0e940228d851c2e3b3448f85e31d7a2fc44bd81a1015b04249bb87a5096e0e52021c3db0086025c056815d0ae217b41d9811b1d6a37cc10a8d791afa07844e28e8f03fe46bca91875f027a18ac01f8eb31446000c058415d815e02b4758804301563adc10a8385018e01542168eb302ba2714747415d87b62a5425f8e9f007e190c17385e91d7502b6021815d015a025c1ed8571076611640b282010572271474b42b9808605742d24263938a3a4a056c2630086057406380ad05723a644e28dfc8573104c2858e96815b098c02180c7057237f402a910b042a1f543e6878b1e6a21440568a9507560f4c0b090611daa496491f42b984c6010c0ae80c707b602ac2b582b91bf6442c3ea88230f1644748338a95097e00fc32182b70bd23ab215cc56b08260d7c15c803722161f543e687d70f163cd452d875120160854904906703b228740c182b502c24efc8f08fcc857315ac1af8df9042a0f4c22d8a5b2231098e0ae8165815e3b2a0aec043012e0f6c057811b02ba15c42f69143076611640b284130e5208046b18dee840317b42b881ff235e548c93c813d09fe1a041a941659b0a37dc10a8037138a078474980b12a4618ac764415d82360afc209866b0e5237f208dc0c70087010c75a80431c26046c6f9811d80aa0baa08dc0431c2602bc7588d791afa057408d8eaf2322456401c814502823a3c74f811d007d046e2f6821507464ddc3d2811b260212dc52f8ebb083646b208dc5ed0f4a13649bb842b00ce15c40578eb11af635dc1ed803d1d6613ac1e9845b0dca080405191c519aa046c3ad87530eb21054207803f060e1e2c3f484b51ed6203474f84af02ca120c0c186850572485a100ceb1027a05141318e9e82bb010c70980af1d62085475b877d0bc607d41d193771ef60f4c0ae8eb283571e941e384d9033f3efc01f415d82ba17bc1fb85b91d76138461a415d82ba0f6c4bd85592a8105762d985c11875010e0218e1b015e4d9c765404382ba02ac02180c926ce00ec2f683db0ae2450c0578d8506c606ac10a87411ef61e9474984ff0a6a3d742cc81fd1d46455c01f809b09422e7441e84ea808702bc70b841300861ca46f04043815e385c49e841302ba17b42b883db0156010c70a819f1c3212843fd8a5f1c42138432b85e719e6337c4ea9239092a551a0cfc05f015e385c69c85ed07b615c48a184db08b6200489c813d02c2080487b811d12b211c44184043927a17b41ed8571228602ac1d193770f4a549c02193010976297c71080b38b9e179c45f40438f4a13649bb842b0746019c0218215015e385c2098d391c32277c1e982c1109e46ac0598001007e3fcc3fb8b9d0062044c3af8199033e06848e442c1815e) (ReplayFast.packedGroup 6 0x37cc42980fe876337e422d83d10aca168c1d887e5222e1f6c27f804f07020e7c6fd91a31be90ec61b08df5099a02640144295899a0e5415c80a30eb61d4c4118f4309fe0a546fa93671be60e7c6fd90ad12310a563468df1099a0a54a024395827a412c1b743398aca133419c904b28fa4c7c09e82b520aa37c219cc68706de0ae214ac45d05290cde1e8830a85370f7404c88c2850f538c1d88f5c84ab4b2c25541cf87ba0f6426d842c8337177c7bf417b87ce15d20a8c33705960ce405f40a7974e2e8c3738ba4812f3a5c1ca8ef6808f030c006c0c7014e003404b8571008e10a41904047814e00341ed85710bda450c023841b053605ea053c047085a00341ed80970ae217b48a1857509420bcc1cb819b21220f3c2418875121a161406385ed0ae2025c17983db228615d41cb819b099a076c0f58b2f014e294a023c047001904667028b38808f15c404b83db076617b48a18151094a011c1cb84c52a9a0a6c06383cf0232073c19081eb099a076c26d84150d661cba0a8c4a506da05440068321018e05ea006c00d095d054600684af09b6011c06384cd006e4244241890d28d10036006800506e5052e04b80990ab100360a580c7012e4244417925d06a6147c27c85a3044e085c00682b7079202c45d7414b829624bc1b9414b83fe0f3a0a1c85d08ea031c2be85a3012e050c0a584cd04aa0f3c0a88373090653940f0868d10361f64172841507ae17ec1d08227042e2ef48588b5284ab031c12a84cc829713142e78143029613141af885d012e2a54241828729ca0dac40d89a70859050e01f80c7099a0dcc0a18583a61e13120a1c85d018e133422e8373249a1054a8a85fb081a13fc2df83cf152a120c0a185828b9f35341e745bf806a207a2ddc3f507ee32d22dcd3631f162e1c4bb83f5239110de21b843d0c0609d433045b18bda49922d7d10926fe476a2d4c657190512f604c85a887db058481443ad8bca2aea180c4bd07d9060e051875b0f16481c0c188231e820eb427f88cc8007000c18045a5800616ea0b3c00302cd167e00188ea8b0b000c9c04569800651722b3c0031ab115660018e088a73000c71e416b800605aa290c0031c99147e0018de68a17000c73144f9800637aa276c0031ca513360018de8898b000c72144bf800639aa25ac0031cd912c60018e74895f000c727448380063902235c0031cc1115e0018e5e885b000c724441b800639a220ac0031c89103e0018e6687c3000c73943d3800639721e7c0031c7d0f1e0018e588777000c72a43ab8006396a1d4c0031aa10e5e0018d4e83f3455c8ec81f8872b0f442ef85b085a30a24142828104ea48041684393846208cc4f5438d8bc60e4a1c2c01f002603c2196c0a5079610bc26d845b0ea61d643f490b91ed619f425785670ad2448cab28483065a1fd4946438382e23ce21b9c0031c950da6354836886e3000c728436987720edc2f543638d5a0e0a1a9cdf7018a0c860018e4685d70bac1d943178e0a32e2183c21d08625182175c37305821332164c61108d60b0429c84cc858311ac33a83b2857f37cc2b680fe82e705cc79c42bd9bc238541728e1a8573028c79692ba82c7013c0b1954485631b34aa3428787720f042cf426b97e20fcc608426382b60c5c35a8ab2849b026c403423f8b260fe2111c0031cdd06562ec9032800b07840ca8005295d065610b85dd03c208dca5787930012409201ac1db006a408c135819482c7107c1bf40db81b6058a10cc56b243d08566fe8d211a3a15c43984201813646b4237847101a20f842f6857122860134a939319277a18b42cc41f59db20ac475241c38c563d720d5c36f1d6106a615e833d0265066e98c952282cb07746f740ff86be4432023d091008e20bc0ff80fe82c71f0c93f4029809e0e7c1eb951500524c343ef415d8d6a12348aa8202825b0f6c2f68571023b1a5c3908062823721ac08d899708a621c208dc4f9089a220a075c63b01d5022e04588bf0dee1bbc641410787b617b42b885c912aa4ec206cc6df066e1d3a060c535079902c6a0082c9076502be22e8143282902b62248b84815717943438aba80bf180c898405589c23732021c3f7171d00f65c68f8b19e5002e2828584800700f40018d9b1b32010c00580551c3e017c6ff954d138a3a6a02fc03d0006017c02ac03d000602ac6ff805520921d5c81192ff1db902ae01e80030016010c9be94cb09fe3a6c3f78edc801700f40018043015e3b3c0558eb9015a37fc02a910b0f9a1f5c3a8800b1c3e4c2c74d91af152a041c09e8eab007e0854a134043807a000c0218edc815b00f4001800b00bf031c70f4043807a000c7708043023637fa021c0c7007a000c70f8043023a37fa021c03d00063b8470f800b1d72010c48f8ec4808700f4001826d074a4df40578ecf07ae019c820930d040a3e049c6803f2a5e08540a08933112211da005c0af007a000c9b38ece800702ac1ed8043015a002c2b885ed000603043a28e971bf6362c01a81db00aa04644468ec08097496ca8a400380be27140558043015a002c060805f0e8a02c408c80d9009617b42b883db1d220f3c8c981e110a21d2c805876100061dbc84880ff152e3a32058c9c51add017e06080ad0016010c3a28def03ba02ac68e81191bea017c1e7885926721d8c2f387dd1c0243bc0588df88233)) (q (ReplayFast.packedGroup 6 0x37840148df7097a348468e800b1bfa493c8aa894f1bf5002e0008dff099a030c6f080291bee051c26680011bfe17640618de1118a085c09e82b922b6028c6f7875b00a2060c3c58df105a64a4a000c00b1bc237ec00080bd1bfa15ac6f9803b21a1000600082e3017a37f42f180010ad634842668d1d1bee490481c8def1be2008c6fc802f25a637cc9c9871b2a624b9c7cc851501b900be05e8dfd0ad61d6c3a9882321723ddc9bd8df51be613fc1cf90ac804702f46fe8001099a0f742368171072a036434387231c01000626680c31bc202f46fe80011bde00e41c68dfa800300fc05e8dfd099a0f7404c80011be202c46fd800b1bc221cc0118e010bc617bc6f882b7017a08245eb40238d12178406c400b81861332000c03f099a030c6f0800b01fe37dc7f883391bee117405e8dfd099a030c6f0800102521a1c70085ef000237dc05e8dfd0b46346c68f81df00ba008c1cf8df9065a37d2000c00103be00bc02ec0511bee34842668d1d07020dfc28a840d24b6006c6fc84db238900be6fd8df7017a37f42b5839f1bea00bc6fc80230bde0fc4700865b00b9008e6fd8df7017a37f426683dd0246380427386d100461cd2091c6e50d0e178432b865b043503fe26680c31bc20f7404c8d211a3a03fc01d812281ff03fc6fd416588c2138ca1640ff801602f46fe84cd0186378404c8d1d01fe476c4a484e30cb204f48db8df281ff00fc07f8e0102ca02f46fe84cd0ad6348468e8df905d237d40c2875b10463dc46f9839f05f5061626680c3014237820b2c0bd1bfa13342b583dd0132348468e881b1ee2048e1f28df281ff02f46fe84cd018637842b580991a3a50bc050875b0ea6208c07f8f411bf614146f982cf073e37e41748df4801706146f981230d46059434080bd1bfa15ac0058dfa830b048c3518d211a3a2ada0b2c4cd018637846908d1d00762adc6f94129817a37f42b5903301ff02f407f8dfc824713340618de1017a37f43408ff101b203fe2f18dfa81b340dc7d840bd899a17b42b884ab01b2058405e803f0246030c6f081291be207f4325935724f203fca718df31bee1a046fc8e0109ba3ff2094c4cd0186378401f8459056e21cc09486a71e661d643fe92a51be6455428d840d0b321a0424684851bed048e26680c3017a13341ee85710bda036419e8099024610c4165803f095637840b28df104060adc43994a514d9048e6f78185017a15c42f68599052a0b9c09182bf1bed059626683dd0ae217b406c833d09561aac01680b90a2d02f626683dd0ae217b406c833d094205942cc859b1bf608546f794d703fe041c9d891f30a2e02f410242158bda15c40b2859b099a1f246fb84a1061612aa06cc5ed0ae203640b2859b099a1f246fb84a109560854185c0c303fa37846f8814506160ce68408df2861737dc2668df908e202646908d1d00a2473caa4840d1bea448c3ba925b0ffa1f14a0e42158bda15c406c81650b361664023820305f223dc4ac41ff9ac637ca0b2c4cd095611bc238857d07ba348468e8215263237cc0b28dee81b3133468e80d903fe0b9c06185130a3637846fb8df31fe24202173c4cd095615c42f68d211a3a37bc0c282bf1bee5304232846323ee030c6f98de114e6080a15fcdfb1bde077427f8475008e37847f880390efe51c20ffc4cd07ba02640ff8431057d07fe0ff80d9024637dc70084ff007e133425585710bda0f7404c8d971bf6047483480c3041e37841738df10fde07f46f742bf899a12ac0ff80d9024611cc2038df91c0237dc26e85710bda0f7404c8dfb1196179c43c806309d62302091c5ed099a12ac1e684f11c0215c41ee80991a4234748578465218a22f46fd88cb0c6637bc0f585e710f2077403180a681b307fc01f84cd0ae217b41ee80990b3210c415f8e0101b2048c35a8dfb1be20d5c2f382b706923192091c4cd07ba02642f685710b3210c40ff82bf01b238042cd803f095611cc4af81fd02450afe26682bf0186378215fc03f0bda15c42cc86ab1be20adc26684ab07ba026421881ff22ba11cc2038921219237dc41d82cb0b361a046fc809d03a6080c5518a4514de12a47fe8df283ff00fc2b885ed099a0f7404c84291bee07fc98084e70da2419406185c909a2083c6f08391072a15fc05182550ea61aaca138df083ff03fc266809907ba15d42b885ed0cce0b2c214803f0956348468e8e01057e07fc0fe862b1bc2074c6f88357213a0adc1a48a9e857f37bc14a81239bde17b46fd81eb03ba179c57d8b5b056e048c6f888f714c10a5626680991a4234740cb8df302cb358c6fd40ff899a12ac2f68d211a3a3d74911862b1c0237ec0f58def03ba072a014c16501fe00a46fc4165a6ce37ca07fc4cd072a03fc70083391bfa05941fa917b05290596266809907ba03fc70083391bfa15d42ef8164852b456c6f741659c0213846908d1d02c638046fd865707e61ccc01e88b502c903fe2668395014603fc6fe8dfb26020e7c8f48df480530f440148df325a61d7415f4029899a0f4425285a3013237ec01485dd1bea14b418540ff852a03fa19bc3b11be613342ec80c31bc237e42d18dfb0bae37bc19b894b0a5a37d21d8c4cd018637842ec8df907a215941af803b01fe4b4c81d8df70eb61d4c340882d0f5a11641d886cf1c010ec6274942c81ff37e41e885650762) (ReplayFast.packedGroup 6 0x3c4421c80950f6a4f72091c001023b01cc00691730ab10406039800d082a53c4a8b80011ef60e8c2d180030a7a18042d1822700e600342ac84c503a2085c1b8865b1289031e03a814280e7031c0919517082a01cc063812320ae00048b3837280e7040419085590296031c027951720ae43cc816842302b249740398001026a22641f983f507d606b493084a3216212bc9fd85272286047434b84630e222efc39540c7818e0dca091c1010641031e26281230a42031c1a64135913204d4257419fa5a61562080c101033e048e1b580008203048c2ac80c70a42048c2ac837300020cdc241868d03c2178c0a183db029611d44558263104a0f3c3cc81df0742078c11e8371068617bc5d28ccb144a040219bc5e3152a098c1e74219a24254520cfc33d0247048c9b384c48247148419b847504da4df4206841f084e13fc0cf86e50d0e13841cb83a9224e241c40d8821085a3dd47b583d9090e15a41b784c907be16942f98122833f0dc49be84ff074a11d41cb83a9033e0dcca7084af10ae175c2b4836f09920f3a0cfc26d072e1034216845b09b6086420a818f113604340cf4219885a116c9be84ff06c20f2c10c837286eb13843f5436b86e6160c290436983c2289a1b3ca8707320e6ca79853506e90d36424855884c7141c3c183d4803b007425f41d5837a258c03141d189d217c41b483f880cb12748e084a2803b46841dd400380ca07444068339067a000c190836f2101000e13f81d103aa073400e8065101a010419c833d06e64b4c42491a10eb61d5c29083cf0f161f4414b8263000613fc2c28fa7095e06e416a874f0bda4d8c4258442867b031c2ac4339803a09b4262401d881a00741d280c70672156200ec01d018e1564190902d081a0ce680084c4803b073403280c70ab20744406804106de0254073801d08ed088e1168b6e805300342ac80290961050e06484af000200340a1800504450cde04e80c88433178c10c432fa8aa248a0aec45b02b90cb627492ce864b103438e431f96fa42f439e42b1a8920ac4864430b87ea026498894bb25d64a842d99069098e1432180c27505020a140fd8580859719ec16541bf87ea06fa17bc5bb0e650bbe0b8817f20562422174cbe3160e2ee2173c5f1059d026e04d836a85c710c47b342d58bda0b3e27486a900450a9e04c83dd076508ee22589b928c9077610b82a682d7139c1f983f70c8e1202093c09906d653b43124077808a02641f3859f00ee01b4093836b0c4a53b4a5d83f30705049e06280c3013205ec09382d5073e18340b141278002049c834820f03ba05ac1b7915121023ae20b5c1e1094a34ec70f8d371c261774209910b19b61f543eb805900ae1e5c3a8823b216a0c7c08b8f8d02d507760f0803f0eda387c70985dd2216463c3ea412783c200fc22e806d08ea058405c813903ba0fd4167876d1c3e384c2ee84132216336c3e680071e66049c46886ab042e18da167c03f03c21db470f8e2109c2195c2ee803c83bb02e40b0803f01324baca5d84c70a1a07842b9876d1e2e387c10b8b4882730fcc1804077808a01dc0618e1480ef01dc00091731d8901de0628045801a156415f800b0b3e0e5c20a84c502720dbc9bb84331ef618341ec83a3150e019c02294cb21c609b403b8767271a395c04a81dd01ce222215fc00d26ce15620a0c3d31f1616e497684ed03ba2e2a07ec033297e1d5c81187531e6605040f090b51f721db408b8115000e01648a083251f1a03f215cc6d10bde20e442185cb078a15dc085834c81fb03f40b542a786ce1eba14ac46107b24114854840123fd086e4578924838b19240e242158cf23d12109c8470e7908162b5942083ff2df448a86be830b18c435b4183865e0bbc420415d89b64aba054c53f0b9500a601d840f07c200a414b90f1227613fc20683c7054e3ab40548539027e35a40528009279a1d4a014c40f07c200a43ea414787ba02641e082f70582135a094c25529623d7207fcd830a223e04291853d0c1a41a413f873102f9036625585710bda0264023812d1eba05742cc4017802e421404c843f0bda15c42cc8f5d10b612ac238804724b60344a0e80d8802f17b42b885991eba216c023801700a2036610180bd9eba23dc17c93b1026602e43a740a387ba0264457849a80bb14bc5ca402f981e002a011d2d3285a1d5c1e087d10d3a1662005c00d019100060008dff005e002c6fc8dfb004637cc1cf8df523461f84014c82d0425008e01180011bfe13340618de1005237dc02e86a9005e0fd41f98d211a3a4684a1688bd1bdd0176266802f07ea0fcc0058df9000237fc1ee80991c02230c36285df09be33da01cc155108100be017800b1bf200046ff805d1c021b1401c882b1be900be02e83f7005d017601180011bfe13341ee85f101860fe46f084e9005237da01cc023000237fc26683dd018600e46f085f100520fe42748df68073002c6fc80011bfe38043628dfb099a52ec1ee865709be00bc1fb92ed128500be0008dff1c02177c0058df90d8a13341ee809912a1008e0008dff00160cdc6fe400b800237fc26680c31bc200a46fb84bd0ac6002c6f9803b004637f42ec903b0d020592011c00b1be613340618de1244a13340008dff018637840148df7042e002c6f992d30eb61e5c8ed924b0d6a38044a38df0801700046ff84cd0186)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee09d86f90e0a344a09dcc9d0dd6327a08dd201023504d6001800b07ba138c23082ea815315dc054412784ea4752091c8bb0246334c3778cce82471ba437d8cd0823f21bc43d811f0e0a1bf464b411f90f632643858d0c823b21b4442411b800609d4140816d02d1040601982d7014903de08080f713f2154c5194101946e27ec2a48a3481ef15142a689f681cf1edc16f82e105b2313a064c4db08b600cc89f40c78a3607aa062c44113e502ce0f08e1a8133000c23682a702e20f9c92384d7028e139c19d8d9c812b000c0368127297500e601c80950016000c236809929760fcc23c817e8133000c0368126812b000c01c822108da05c41f38095021604ec98f8840812b002c001803908da05c41f3847909ad00e6001817107ce02fc00f947f018636bc01c84a103060244177820907e60fdc3a44091a63e000a01cc00b000611b4393817107ce138c99e8429248e20dc23c85771b5e00e414a4073894a11d404780730006002c01b8075097a138c01f83e708c2518ca1685890d6a14bc2c792d3200250c43ad8753081a1d343ed878b1e6642a409e80910006002c271846107ce0bac8228433086a16bca4682a504de047a048c0911d8a3aac844838a81230d948668ea0811f0074047800300520244206809502b6252434080c5000200dc17a8e1f0ade387204ad0011c21024600184bd0ac6476c15990a90d023aac7088ea9027a00ec0ca408f8016000c01f83e7003a0b34058808f004f009c001408f800600dc15b82cd012a1a04047813d027e02448544095800600dc271846123b650b4048c40d0186387c3c49292811f002c0018075097a0f9c23084e3208a0db4014820914da2f6c218857b0c2e13cc27d82d117a6170c02683fd037606dc0358a772a6900760058003003a00942478073001a0004061808d9c3a4c3c70d40738016000c04e803f091e0fa41b684290ac6003400082f525a608243ad87530eae1e2c3df8f3320461d0402284ff00ba48acab88ea7056e4aac2aa854a80bb000c01d805d1d51011603a820706b607ac70285c3167500960018025018a00040228ed5261e3b4a02ed0b703f10116969875b0f2e15c42f682d51da6078453981f48053030c00140258006030c70c401d800600740618e16803b00740124027818a0002012cecd10923b2a00ec09d007e0034000919d09fe074c00185ed0ae20034000919d09fe16643408f5d2002103401d83e925a61d6c3a9878b1e6645dc749804d03fa3a8c9ae81f904a22362006c0c50005002e04c80038016000c006841306410036022800a80070dcc0058073001a156400e8027059e0fcc011937f0d6a000c1c3836d074e024404783eb005215c40c080251ffe46d420684ff0aae124408d83b28053002c039800d0ab2007401382cf00060e1c1b683a707e6008c35a835726fe1a7c04883eb00521dac39688c32a0608a4230850100b9009e00e800b00060e1c039800d0ab207441b98027095e00a429685db198607c429d87730c02196c960402780160dcc039800d0ab2074400e83db0ae2297c14781f714e600948da84ff004e143c2cc402580e600342ac8873090500761fb801d07b2118482280730bda089c2f894dd06ae16bc04a802523b61654457885f011a046a012c01d00e617c42f6800b00060e1c0068559081a107421d904d0815007604a801d01660fd41f780c7004a285a063c04100e617c49b18b8722123e2c07b40b380060e1c21e86b313721d1c98e4025804a127c073849a804b002c001838700e617c42f68029095e0f0c4618ce90859007603985f100060e1c9bf801d0ca61acca3689b907de01cc08d88ae803b01cc2f8937f0b2a0fd43d1400b8016131482b80948017002c00e80250989019e1e5842f0fb21fa431a8388804b025403983db0ae2450c001838726fa0e94363828f0daa0e5c0b1401d80160dcc262802500ce007403a83a506a60fe40e784af000614b4659401d800601cc006801d0ab1019e001838700e600342ac877326fa0072012c04f00060e1c01287730d3100960a184af074a000c29685dd1985002e1b9800300e617b42f8800b08ae0eac091846b0a5a195c27083f700e617b401285f1028233c2012c003070e0ce42a0400b80e617b4001800d0ab2002c1d2801d800213d4257400b80e617c4a8c804f0bda000c1c383810ee6164c03985f10bda002c258865717e5002e5f7800386e601cc00680c90016000c82b84c4801702540128073000615c42f6800d0ab210541d1942f14be29cc1ab848306e20d242d44003800612bc005801d09890116039800d008a156200ec01d057e01ca022d0f10fae1d74039800d033d0076005850b07560254039800d0ab200ec2f6857107464ddc03387a5003a011427589df01421d5c3e8829709fe3d742cc8725004e069c9604045874601cc2f687a526ee0f6c2b884e7097612d4aaf80b280170c840398025008a002a04ac00b00e50116039800d0ab20e9413694cb051e103426c804509420f3c3f9803e808b01cc2f6937d0a2209b420f83a5051e532c2b8850903d213ac36386cd0acd0096257800380e6168c0808003004a050c022818f082900962d180c706a5000e0808003023a0d4a001c41507ae04042d1807302860114020873726ee019c7bd83a3035e0094001804100e6003429e86152472) (ReplayFast.packedGroup 6 0x6e001800b0132005c28a851d00a241243ab90230ea61f643ad8823006602740528d8f1b163b0402d8ff900f23b4c08980390036496c30d846905e6034c2b187b509c623b2052d0490eb6208c52b80168133005c27f81791dba459c762808180060e7c9758033002e13fc2f180a10eb640bc411820f26f641a42b18269054d005e00180c3002e4df400090f3009e41ec1c0840d073e0fcc0408003016600cc0f08ec11d963b7402d90490ea61d5c3ac87d920463dac7fc87bd00f23b4c2158449248e494c01f40818006013c1c083f507e60e7c83d80c3002e4df4000808103e2169c80180ad0132385470f85dd0a5a0314677844719d50266001937d000241ec040804f07020e7c00b85a707f602b44548a7703d61034879803301be0264052813d06de0efc068806b02d902669be8001002e43cc0278381073e02b483d808103e2169c06f900303d604c445483f30132036401f93f707da1db2056c00326fa013c1c0839f0186037400040818006013c1c083f5073e41ec87980c3002e4df400083dd015a4d3c04040ad8006013c1c083f5073e41ec87980c3002e4df400083dd015a0206005800301ba2e54328941b0a82534c306827304fe01ac04081690e1e032c0708161007e03dc70a8e0f075e387a07bd00501bd037676091651c3502b6001804f07020fd41f9839f20f643cc061801726fa000432693ab04ea09bc1398271055a400c2a080f701b2026406e8225021604a40a0814b015a2e320a5cb610a8a08c45a641419d2e0aec76e915b1c3504a65c584491705042e4fd839313dd03de09480f7021627ca094c12908922e145c08b830a8a3b0476e82151c3504a65bf8b89171a2e2c2a2810b9d8210bc76940ef888a2dfa06fcecf09ea3af2052c0a50eae408c7a28ebf0e3a3af206cc00300160f74164925a818b229c172406780ce27d205ec44f08922dda033c0c513e1005e014814b01be4df405e85ef257a0e7c06c801700ce03bc09480010216081c59d8b3f0aa22cf2094c00b000603bc06c814b017a4af41cf85ef0052037c9be800100a229bc070810b172a194436580810a7e15dc3ce410b8216386a077c01701b2052c05e92bd073e037c9be81eb0b4e29dc45484d500a229bc07784fd025204c42bc925a826309ec0ac4129800607ac27e92bd0bde0f7415385cd0b92100c10f85f902b2084a077c003257a17bc1ee8feb02fe183c2bb873d054e12341589393063d019e0a580bd257a0e7c9be800100ce016c0f08ec080cf000c0ec801701b2052c05e92bd073e17bc01480df26fa0f74033877700a229bc19390f301c204a4098956f11b603bc70d4131801610c436c8303275d04a600581d90eee0c9c53780510e7a50dc39d84310da6107c001800b0c760384305861a80cf019cab7873d11b60764000818100a229bc19380e1021603be5ca94d314fe03ba085d0490ea61f647698ff91d8103be00580030102451c365406780160004879843103b2019c83d81ff01de0c340da8e0480cf000401981d91c0a014453786d901c202843ab902300f2044c1224017817a00a4094800b00060f7405e825508621a042f78571107612ac96286ab0ba203640a592bd073e00a406f937d000229bc20682b103ae1dd400b8053016a082c09981d9027a0a7c70c8003095611642b883dd00ce03c626d8e1681b3000c0a580bd257a0e7c014936301b209543528711144a16ac09494d32959036600180df029602f495e839f086e4d8c32685ef00524df400083dd21e6013c83d84271f464d3c9d5826f04e609c4156838f054e0ac406893bd08e203c406e812f029a04c4106886917923a947018119166e12a457a40bdaa32000c06f83dd021605040b180d90016000c2b885ed09563d74218907b0eea0c648649137035202f20b1c00300160f74085843121e62a4c83d41418006002c1ee84310296037c036839f06fa0d9c14792d48217000c0a580df0282042c1cf94bb06fa4bac60785b7228a1f9c09d410b8016000c0a085b10052052c06f937d07ba46041fa811f02160844054806302c6081c2fb4163842202a41ac826f02c601445378a7f0312496a054c331066a02a458541819c0a00020bfc1cd0bf105069be800126a216c4014937d02820e7c85681eb040e2cca0a0c0011dbe050471040679c2e386470a848700ce1ff2094c129000505b60f58f992a6a339a0b1c60f0af2551a085c2771152293c085415984de07bc9ef40df81be052e0278698821719443278b95037a375a06fd07b0016000c8c0839f07ba0de405b80df0cb2118413e94ff087e02d426740b78006002c1ee85ef0da20ae405b80b909a613441e0810b0c5d037e00180c301bd050e7ae85ed0ae20c0c2cc411196722d0437e8b3e81bf037c9be9181073e442420680010222388470d8e170cae13840f08b8e822300040888edf0283459c76341118072044401f803306e904460888eca81bf000c005937d007246041cf8379084e107c884801b00020f740ec81eb1152050409e80df03a6071c10e81ef04de0aa41c7861b27ee5074029814b1fda04ec0a1414b80a6047c0a1c29f1c410506001937d0b4e13544548a7703d646041cf801b07ba52541c7861b054e4fdc0e69535070a0fd40a080b90b8a245a0a0c00329b202fa09fc2930f3e4a4209dc84d02761bf4378870b1941)) (q (ReplayFast.packedGroup 6 0x184c13c824b0492093c01881df06860d443568a190dc605f40ad838519ce091c0528207041e174427f821503b600d43c98234842b060401480171a7e0b9c6d141df802e01240008029004e0734137827d236609e430c873d22a61cec5e0826f030209f401391b304f2092c1248017006212640759183070a030c0be80a4839b09bc13e91b30092184c30282790c320b0c7f383590e5a35e46a5922517810006024818109d209e4271826f04fa0d643028fe70492093c0188d9f03aa125c2498000830307340148181027a005c69c8fff1af1073600b8d85082635e20c0c017299a09bc13e8249049e000607a80f923660002054c0a9066606020bdd34d05f228620b8c1df02a103b676693671c39037e2f285e31dbd02be7a28eae812b102404a822319010256117823116b9023e5b18705174902261fa83f30e59020611280a4805f00bc06f802f011211b404082150072012c81580e7039a05c427383f707e621041ab809504e24144301895f1fce06f47104089805e0204815933c805f009c047802f1e42005c4688e171c2200fc709826708ba02bc95786810d1611f426c8e211c3a05ec2f882c70e7100be00b808f02be2344044802f13ce385c01f8e1304ce117420992af154211242298aa32a222a9a017c08f002e0224131815f11a2385c708803f1c26104c0578aa101da00ba131c35d03dd023e23084e3043e071c00b8475094a384469c8e13011e007438a87171c3e476c0518e210bbe085c2c7834905d109560b6858f0369094659f844d1669078e23084e3043e071c00b87150146476c8eb81e30b1e52320f7c2ab236502260448e1083d709cc138822480eb01d40f741e780ea079a020c07503d50006020800080c3018400041bb878206ea126c3b71195091604c87f883ab1b940ea41538b2e054a0e8c04b03a106a61dc81a8847f036412640a984fe02a20cec0990339046e0be80c681cf09f408d402f8d02039a006c00d005d00f601e852283c7162c0f1423d8e22228a0b9c04b02e503ae24680ea84770264585422781322b2a110c0990b9106b602581ac843f012c822421d8132450a10dc01b1c4d0866040929a842b012c8234213803600f41ce4183802e060a106c4f723fd082e02684e483ff549c2b880ba83f70f048bf919a835f00c40d741f98bda49e20fac3130622097c10341f1841e02920f4c15f009a1a0a0f1c4f31009002e005886280070a6c00141df801619ea0ebc00b0595074e1858002828f051c00141d180160c020e7c2a7000505460a88002839b0bbc00141c7897a000a0ddc00b043506de00582e282f7002c0bd80028147028c00141af8706000a0d6c00b058106a60058306834f07e4001419f80160872096c00b025902c600580b0833b002c4944197801623ea0cac00b1185063e00584188307239c0014181a78a000a0bfc693000505e643c800282ef144c00141758f92000a0b8c6230005018e005806282df0d54001416d801614ba0b4c00b0a4d058e00581fa82b3002c179414b801613ba098c727000504a600581c68207002c081410d8956000a085c00b115d0426607800281ff54fc00140f780161252077d4bb00050386005848e81bf51f400140dda5d6000a06ccd830005034e8638002819745f400140c7a0d2000a062d3a90005030e0058478817f002c23b40bd801610c205dc00b22d502e641d8002816f002c1de40b580160ed2059c16f000502b678f8002814b02fc001406b80d6000a034c069000502661f4800280c30184001408182e2000a03cc177000501c60ba800280db02d400140518172000a027c0bb0005012e1f38002807b0f8c001403187ba000a00dc06d0005005e001800d0002006c00b80c300620e7c1bd837707e60fd470d80b31c2a012c70e85e3009e0af47fc8e1f1c3202dc71089770cae00f45d18cdf0b4e13542278a38809f0034000801709fe1f843f187430ea2158403e845108a61302025c00b0006385400080b31c3634e469e851b018e383c02894791c3e065c35984aa8063000c00580c3001a000400d80791a7234f400b80b30132020403694bb25d614d44ef8071009e012c0188fa9033a0684599407180060204061800d0002006c0598017018e01c2040c00301860034000801b0132386470d80171c2a016c7fc87e301021d442f18f651c3a146c70740998016000c061800d0002006c70d80b300f234e469e8017032e538470e89771c42542c32b83f7196a2dc427081eb05f6385a040c00301860034000801b1c3602cc03c801709fe1f843f187430ea2158403e86550cae044c71085ef29c208ea03cc00301860034000801b00cf387c0028e1a80a3289c319852900ce02f40778b788037000c019801709fe006c0288d83073e52ec29584f100f2364c76d81e1205a012ca8a8ecd1f521034824875b0eae1d0c811855b0aba01f42ee84531dc21fac086803e80f3005c28d8e0500ea031c02880718006002c00b851b073e4baca5d806d07ba2ccc2c6823f054e12dc07f89df00e25354027803080a3027400b84ff00a2146c70280dd2092459c03c875680a3006c0848eda8037006c82487572046005c27f8e0501323d140288079806a3a42028c0030afa005c1cf94bb0a6a086200dc003001602640288033013a006c6c1933f0102545c487810d2a2a3b2c15d83251da5) (ReplayFast.packedGroup 6 0x25c086812d08c610e406e4097801a020c9f586e52a8600c400286b5032a048a041c6e52a86001435a85990b4216c41e095592696511c091403b800a537401186e500620fcc01d8195000a50ac00b86b5019601940de897722123452032c7e7160e5604052403b8dca000400b80050d6a15c408681f90b62297c10e83cd117a091408f85352696431431f80648047008c0008017000a1ad404184e905ce3ae42d88177007613fc3f78e8e8107005c00286b51d763b948d885b08047008c00286b5002e3aec0b28ed906be36842b6821700024b4c48d875b0ea63a743c591ef03fa1c6428c9293007e16748cd82b5271e05542024023800a1ad4274802722e600ea00cc10307f500160148001000a006401184e3038e11848ed821f0e29008e00b8eb3003a3862002c023000a13a41ab84a500320fcc0018a5f00c3198c7c581eb0129000e01881d5037a0d0419f80030dae031c2b8810d049a16c2011c00509d2005c23a8ebb0052017406040058032018400b80010052009c01280231afa001475c810d11e607e2030c0190077005c0148eb50046386a012c01700b6384a00cc0970d5e1aa40188017001a0d5c00c80250112032c0a580a515b2038440a40258d524dfa00cc6a900320f04aaf80610b2e1aa400c84611db2124424684670782025c0138357001a00a400080170d5e14c406c90c5004a14dc1c88535010600ec020807504e20abc12e403b80760da4ab8406180321244233846308c20f043548ead012e009c1ab800d0002005c018869f0b36557c03080cb0a6202940a880d9024e29ac98c93b680331aa41ab8031039e05b42c78019012e1aa40e7810d001a009c00080170d5e04d410f919b086614c204bc4e309161aa401881cf02da0d5c2c78019a6fe0062030c0190b16018424581ce80c31abc354814b0032162c39686a90d5e052c3548ed9039e0144231848d16023c4415240199eba025c00c84970932009c03081eb01aa06d407282a480c31aa404b8029229a006424b849914de009c030859b0d5e02940e6800d0a6203640fd810f016653bc08d40b384e246cc1524019812e01848a68f5d0d3e009c00c80b32386029200cc1eb240246cc06a90d5222200640c3822501e6517c141822a81ab072403a406180d6018494a908d054601d2059cf5d0b36453401486af014a02cc013918303ca522403a8b952ae221da059c27701aa049a04bc6a9229a3d740ca80b9012e1cb401381191c0a02cc24c825081671aa4756914d24c6166c24e80b314d609249c382770e2902ce4918fac812f1aa47ae914d0172498c34f8497000200a41f992c1012e03c45358fad058a45a490280b3003e0292078d38704ee2064ab88a70812f3ab404b8ea481730104013403b9492014443b4025a7ee080a00ec09d003a00bc013401d817211d400080311b0e009476a80f1007e007476b810b039e1194231803b0e26250474a403b88ea00c405c80251daa03c400e8ed7007e00ec3c6410b80760f04a1686b50f1903c66c3846702ea07dca15942d1dae3a943548ed906ae177c1a481ba804b009401d8ed7219e3b4a05cc4e30172009476b40b989c6085c7699151004d017601392d30ea61f64799875b0f160274017803b00624004206805d1d963b4c76f84e929de0cb47fc803f1d4e3b0400d81a680bb009c8ce90010822105c969875720461d6c3a1809d005e00ec0188849234207848b390b50a0601ec08b8115089e114402c805d214640bc029855f05ee0c74324936300221e9c3d5873f10121e6c40b866504ae14cc2d185ad24d606fc63140118022364202ec02722ce167c8d08849233a13fc00080310baa177402e80b91dca3b4476381ff1d3902e601392d30eae408c85a811322ce167c8d0919d09fe4004206809d005e00041738ecf1d263af42b895270b623d7402681fd01721a940cb825d047e057a02ec027233a13fc800840d25a61d5c81187531e661d6c3c5809d002e00c47718ecd0b8613a4a77832d007e082402e40c19c4213a470b405383c240bc7dc820f00a6029205dd073039d023603b8b1b094e2c7203bc4ad0d2232a2039c00100621abc2c485910b8e042a033d00100b7019c70a805b005e386401b892b0fc6386c3a8909280cf00dc0178e1b261e387403385ed021a15c469e8e19000200c4039807722ba030405d4077a61e3874086846308ca34f498c893a80e7043422c85710002385c078815d1006358c3408e0f0b6207e4a93851903fa08fc468402f894a00dc01784e300e64b4c3ad87530eae1e5c3ec902322f240048ce840d09fe01dc75e90cd1d9e00e400e407789c6139c76883f307ee1364018801b01de037409c84bb096e02940e7820f0b823b3c2ef819b04d6333411b832b04723a4c0ec8ea30dda1f041868cca80e700bc1f984e709c60fdc26c80371c2e06047108413221600fc3e987d708ba1fc47b5875108fe1a0403980dd1c2a424c70d407389b210ac25d84550caa048a017c0731c3624ec039802f011a01cc70d8d3d006e00040fe81af1c3e507c03b94dd1c2d06be0e1810c811b01cc0464181812200ba039c1af00e504c696987572046212477a8ec280e7400403984a50826007476780051d95000600b81810052009c00081311af201cc69c400184de18143308017009206040008029004e0734137827d2366))) (q (q (ReplayFast.packedGroup 6 0x1bac37e8a39147e0054502404580521b941998019016200b47f082ab0542013c00b81cf017615dc2b881112696081c07a8f9d1141008e1568fe08033006437289768033008c0598019017e0354060810d008a023c64580cb012d023e04780c3045a310c3828c4a808b04340148027002e00c437281cf018615e40d880a5106a0112060c00300321b941e080c101ee13aa060c0230b6202cc00c80bf01aa168c01480310dca023c41a80c119322f8c62c8c93040e0824314819105224b94166801d04a617143cd8149192903062d885a3005200c437280c10e0a30446768c5f040e06443dc92e50f36007440985c5106633ba060c0030b6230848508207059a34143618c6125ca11ec00e85c51a11023e0478b8c817f00a4013801700621b942f685bd0b6a073c41a801d017e0304022d2e5008902fe01886e504e2032c031401d82fe00b405240198166035400e80b307ee006200ec01d07e602fc66586ed199902ce01180270dca0ab40598fe101fe007c00982ad0fce033a06ac0230baa1b9406a80d98ae2557a06ac5e70bca3b6a068c01f002603e2011c02304e21b9433140cfa97a07bc42a40cd804e00a400b85e70bbe3a5c7818e391e9e3c22065c0030052009c00b86e5004a099c017928b00c1008e01886e5016602ec01180cb0baa1bd408e40cb803a00661fa8018818318cc7f340198182321400c8c868183030465b86f919a503063768316817f0fcc8418c850dd2321a011c6e50166198c0f580228177018c0d686dc81670ab41ac40b1910e219a051c0031515027e00180970dca13ac7528eb30d16104c647951d1911025e270800309be3b22046c0032a663a92041c003002e29f41a480779d46019e209806680ab000c00b802f004a099c01f8eb1251606ac02a4073802e00bc75c406f800617f430386b680db2f94379405384ee293a00ec01d023a1c1437c8d10806f2e9c5c686f91191007608e8c9b0dd6326200cc6eb18fd003e5f68bf70de21be43758bf317be4e145fa4003801e053c00c80171d6a00fc01380190006005c75b8029004a41243ab90230ea63ccc007813d006207842f18053053e0584003815b1216049200cc019007e009c01b800f027a00c4001801d003601b40148025013e1d6c3a9878b1e66056c0d38ea880db009c023801d1092003c09e8027006e027c3a98f330eb61e2c00d8019007e00c40ad81a71d4d00760138037001e04f40018029004a027c00e81310ea63b043ec8ff9004d00660a7800f801e00640b786c100da0014013803323060ad401881f70ac6005c6be820b01421eec747406180e63ada00cc00525a61d5c3e89023001e00c4013816f01a200641f9922527860cbc0bd8061019a03a408990b51d2e2f0c14b4061a3064aa49a64019801e001491294ee800b00a4002400f8052009c01280272092000c014800f040e082403b80171afa00a4001800f040e08240138077002e0064024c1e11d6900663ab90230106000c014800f0412081c12f8027006600641c2803102e2339c067875b0f2e01dc02687cf00023d140248493091a073c106806f002e235c1098eae809300c44a48311068656040f88234803300a4001800f040e0134013808d012e01240cc8018809300a4001800f040e013410487cf04be000401881b925ca06240b880490842063c18884e900c2019204bc28904ee46ca046c1130052000c0078207004e068483880be8107000c014800f040e082403b80270066013412f801700620cb496c802b01f2044c081801f216a07bc0b881f50d023c1455d8f0080ef013412f900125a610343ab92d9005603e43e88019052e13fc31340618002109424480ba8093000423084e3043e0692007c0490052005c01880270006099c012803f00de01840078eb704e2096c0eb830f062a0d3c3408073875a3aea037c0270052009400b826700060d8c4a4802f1d761a041d68eb6801f009c0148025002e099c00180611d663adc2b580a108be1a543ad87531d5e1e2c0378eb9001e47ba037c027002e00a41338025000602843ab90231d6a011485a804d032e044c03a940680c3009c014802500064b4c3ab87d1002e099c9cc80448093000c0148017004e0124abd802511ca2124ab84049806201840b48027000602c45368047002e48fc485804914ea128c85d800308ea1ae4372805c80c3009c01880b114da011c00b840d2002242a024c4e907ee037c53d40478052009201dc029002e0114013402387ee0fcc04a4003800617b402485f100460fdc01d8461026a074410f9003014500ee00183f7004600ec32989b90d66028a01dc0030be200ec33185ed006206541fb80270046005c2988061008e285c08291b280c3198c76c8a1723661f9c452404787ee02340df8691164100ee00185ed004609cc2a08275087a09c413b80310be206541fb8017004e14c402481eb00762e1c7a383fb103201bc09380a50c3a008403b807302763b6201dc0030bda17c40138017004614c40188275087a07ac13b83f70092206409380a5003e004c5758a168047000c1fa80030092078c06e80ef0006008c06c85ed0076031c1349307014500ee94f92012309008e1fb80038006011c002c025004d000e01186e50062001435a803b2a86020c001819500c206f2001c6e5000a1ad452f80028107550c37287e70106) (ReplayFast.packedGroup 6 0x364001802d004101d6001809900161b942f6819e809f000c04c800b0dca022402a819f07ee0a3a01bc003007a00a400b802100161b9433686b7009e00da038c2330a9d01b659e8b2d04622cc2027c0030bda009c2508041009d00f6011813d0042002c37285ff0c7618f4318830f007a01b401c86de80db0224007c05507ee003a02ac06d17d2309c3848c22807b04f404c80d102a1008e09e802100160bfc011803d0c7603d415580d10095008e001802900461b9401080270bda15c411d83590552013e70281cb057500f6001802d8dca02640cf800a80471b94029800b05e204f400080170042086401b8063005a18c40118136805b000c0058021002e1b94178813d043200dc04c802d033d00de7ae88e3020d00b600186e5002e002ca8082f1027a086416d81210422014c17f8001059a18ec01b80d3051a0aac0168c2718061144503402d807a00b45008bcf027e2ff201ec9fd178a11445e3403780160bc4abc402d85fa1e6c7fb929113fe11445ec4021804e3814005803d01720084016803700aa00a400b8025009e1b1474d8eb925a61d5c3e883ff1db901565d385951685013e014802503ba3b5a01bc037005a000c37285d509d6042201bc0b900420fd41f98e05006e179c2ef8edc806f00dc005403d800600c4010800b0dca17cc01e83f3033e18c404483030bed00f600186e500c6002c02f80b9005a013c06e803d0871013e37285f300a9012e0188070805b000c02580630dca005c005950100be02e4010802d04e617cc29e804f019a38142e18b96809f005c00586e501de4dfc0518089060a0bfc15580f4809702e40108079005a0004025800b0d421ac403a816d08d2186c278804f0036023c109404f801601d42cb858b0dca25dc027407580161ac4372865b00ea002c35880b9004201e401682730002012c040801b010e16241fa81cf01ba023e26381eb0149021e2cd9199291210cc10940819c0a01d405c80cd167a01d40058589009d01e600b86e50ca217f4304864d00a60224292927b1b1d01d6372800b0a8616542cb808680e31b9403a40638006002c37288b8805b012c016806905020a14038808080ab0334474402d805a018c014809b00a900b6001802d00c7002c37280630b12162c03c8fe5010f000c0148021017202249608091028101e6005804b0dca0c1417f8fe1010e02948d9838480c7026c03140759fc2021c052406380161b947f280210172000c0148017094a38140f68025005e00fc0a08eb11aee03f2027c02101720334702829d0006026c014800b0b362e8c3648ba711261bc41828b8d14c205ac15d4021800602e400586e51fba19b41148243018a540c13f801b003e004c010804f0c021adc2b981cf01ee018c40885f5019a1504a63859111dd018e00b8309061a03ac07c404f8c9e002c3728fdd045209e4014866d009e081c358858f02b2186a027c6e5001608a47ee80c50036193c13c866d0172032c358861b02b216240668e05167901162ef88be805b002c37281a88017002c01682a90dca0d6400c8026805b009c0168029002e002c0ec802520921d5c81180af008a009c0148066808b000c013802d0052002c0ec802522ca3af2016c03100161b9400d8f8b005a010c0bf8063011e074c08f4043832a031405d401984fe09c403a40158dbe1b6c1618133003e05fa005c027002a0064005804500862ea4385870917220fdc5d240438dfe1c0c38280431745011600c8b6516ce1bec37e8b6307ee2d7a005c015003200b4005811f0dca00c401483f5008a065405d833f00f20314063801f00060a0413891b31c0a285c80181730f690116001811f07ea078401686e50bda16f405a8157045a4a1c61f400b80061b9400584eb07e60fdc25d80f7028e0252016c8b302750056022802d015602c41f981a308d20f0426880150dca1f9cab590510442013a058c0ab002a006409140ab802a011405586e5066a00c405d810901ee15c406540ab805a01143728031066a02ec053c0a7002e14c401340a780360674063408f87e612ec06e4015805a009c1fa83f7008a1b943f382110032005405f889c802b0fdc01880190dca0cd491a8015035a541405d80ad21163814088404580321b9405586e1008a00b405586e50dc2009c00c8b07018e023c0668e05014d023e01680310dca02ac1ab808f160e029401081fd264102ae001808f002e00b43728357021a07e42d8934b05da07f44ac8778811f023c01380a18006005c7668eb1261e3b2a047c027005200940138017006602843ab87d1011e442c75b408f806602aa027cb07018d01161fb83f5012e2272016c02d07ee00b4005801907e6048a005c04f0dca130c005402d8dca3f841558019008a023c05980b10dca0ccc02780c10e021bac37e8d0f005a018c05d810d019503060288453189a08bc68640b18666013c37283f5017e00b405840bf817e1bac37e8cd0817f333c3788cd2816701440598cb7188e0fd41178cf4816701440598c45045e0bda059c6e70df602cc0df887c81671bec32286e51fc20a84155808f051a0ccc027805106ae0b3401680b118be310c12081c118220bb463980630646263c265879b06523392058c6e502c5023e0478a2f145a1b9c37d8a0314620054515408f8666013c372808f147a1c1c3788a3b148200b40b1408f8e02)) (q (ReplayFast.packedGroup 6 0x2414c819311fa1e6c979831b063a07ca008c00d002e3ad40018005001a005c0138eb120921d5c8118d771af6001c16681e1216a3ee4089829900b24e4c01f80db0ed9003e00195511d910036001802725a61d5c3e8800f001a0014969875720461d6c3a18033000e0b347cb81e122a242d42ee8011200201ec18e829900ae0d2c3e381c527f1003e0028003004e4b4c3ab87d1000e003c7b983ff233a13fc8858ed11d9a3a4c34d8ece801f000c006d10b1d95001e013801700520094003800d1d6a005c8b98eb8801b00a401292d30eae1f44885800b800a0172003c005004e00a4012800700ce0172003c0030016009c0068029004a005c75881010ea61d5c3ac8f330fd2408c7b58eb50006005c75881451aee35ec08684590b460d141a381e1053e01f4003805700b21ec43d488610ef6004c75980fd001d004e00281450f0a032426d844505a64a34259812b02cd00360148025002e099c00580a1001a3adc3468eb50bc62aea007c039007d0036014802522f20282005c0270052000c00b80771d3d00160068005013a002c041802680171b940068013002a002c1ab8017013d002e001801300321d647b5875720461d6c3c08005004e002c372800d006202f489b8fc9013a1a04339905b027a003c07d8e8c8027000c0098eca802b009c002809d002a006e0018017005e3ac200ac0150bbe000c00c875b0f7e009c00586e5001a1af400b8005013a00bc0398e9f094249243ca4019800a41240134015800a009c00a88f52681005600a80131d2d0056001800d0dca002c01886bd017a44dc7e48357000a027400780150bda12840af8aac802b000c00586e5001a1af401880bd0d7617f489b8fc9000a027400a815f03d2026c23680e707f6095200ac003001a001404e86e5001600c435e80bd1f9244dc00786bb0c620d5c556859507ee00640c640138006002c372800d0d7a22b4018802703c20d5c05e85e71fa21aec318801500260fd40448c9316c6151c78b8feb0366043400d801c802b000c00686e5001600c405e91371f92009c0028033002e02743408a7d069200bc752808d1d46468422d913f001e3a32009c00d0dca009c2f3835703c22d746408003001a1b9400580310d7a02f401380410d7618c41ab85ed0b2a0fdc00c887e801f000c09e88d1009a423a006c00300161b940098021030a003c00f800d0baa0054044808a801b004c0138029004a41243ac8f6b002e099c065800b0d02008c006905b040a3b52011c00300161a0455d8ecc801b000c009800d0052009c012800b0dca008435b863b27860dba00ac003001e004c0138029004a002c34086e5002e099c03080cb00420614186801f102a0054050803f06de1c347fe4021806202f4005400f8006004c00586e5001e18f4010400f800600c40068023252a007c009800b0dca032c00780bd030a00ac044400f8026032c018800b017a000c0068023252a004c00586e5030a003c015c6db02fe49da007c01f001d008e001801300161b9431c80218d6e19bc33881ce803f000c00980630dca002c037805f001a0bfc18180310002007c0db9295036a2474052401f80060004018800b06060bfc00980630dca01bc02f800d1fc20aa40db81b48027000c00986e505ba014c00582ff060a00340fe86a1270a007c2c893190042026408681af0152100c20384eb1e8e209a010c003001616442c593850dca0b7402982430062073c0ac8153080613ac04b8065007a161a00fc00b00260bfc00681fd04b24a540254013802600340fe800b0dca00c4000801f00421644011864d274220d47f281530c56422c0f581270149008e005859100320152010c00d03fa004c00c800b0d621b9432e801f0782166c1fb83f510fd007e00681fd00260064018800b0d621b940b681cf0cba16242b98089003e3c5c40780451db9007e310800c8033009c000803100161b943278fdd0452010c00c908d0c5605b2009c003001a07f400586e50e3e17b408685711eba0004962862b050e222c275817911e100360058021004e008c006803b0bda004c00f830d008238145338a610dee295200fc00d004200ec2f685710442002c00b88e31eb9004e010800d007617b42b882210016005c4718142801b002c37280132636032c01080130b7a1b94005931b021a12e40068051014d004e001800b0cda000401080990dca007c02f80630d6e211c31e802b016e00740098771019611ca015c00300161b9400f805f0002018c423866d0d6e18f4016823d004600840138099005600dc186814d009e01a40f38271019649da034c00300161b9402f800100c6211c11e806b050a09fc056817d09860a92027c0e304ca035c094403780161ecc07a8f2904ca01ac052402d80161b9418283351e8e03d2015c877061a01b403888d2803f008c00080170042009c04c800b0dca17b408685711ea2007400f801300d201ac01588e311ed00ae01580eb291d00ae327828b03ce0cd443b4023802e00840058037021a03ac0168021006e008c00585970d6215c417c83090dca150c000803d00561d3c1138051000604f4014800b0dca256407a82650cbe022496082ba8057043409e809900161b9400e931b0b8a021401594c6807b04f40684037804600a4103402d804600a401085ed040d008e01086e5004600f401b804f00ea) (q (ReplayFast.packedGroup 3 0x60008046800f001c0c5400380063b2a004c0171d69001600b800300b638ba000c003002e00040058eb0800345e4004800d000e005c0c18eaf20921d6c3cb800102c2031c10780490469000600b8eb5000a001c00b800120921d5c811875b0f021e5c75d85f103c2428c11a876d0bba083c01f8eb9018e04342b8846f025e09a4100821b1d1e098411f809301f5003600b800d22ce45e475a400d802e000c1c3809d1d62006c9699445001d00260018009001a0274076400d802e3ada004c0170052016c7194007804e011c0138017001a41243ab875b0f161e046bb8d7b0066001c16680111d1e076c8ba807f006a) (ReplayFast.packedGroup 1 0x4e00a40008003004a4d9c00440018002001c02340038052001400080070005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30846 : (runProg 6 (evenMask 217) (s30846,get4 s30846 0) p30846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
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
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30846 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R Z4957 u22 22),Z1141,Z1141⟩,⟨(R u121 Z2093 121),(R Z5479 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z172 72),Z4108,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1388 91),(R Z5101 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R Z5713 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3158,(R (R Z7302 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z531 27),(R Z4352 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1540,(R Z5214 u22 22),Z1540,Z1540⟩,⟨Z2542,Z5854,Z2542,Z2542⟩,⟨Z3278,(R Z7763 u116 116),Z3278,Z3278⟩⟩,⟨⟨(R Z775 u80 80),(R Z4580 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1761 u102 102),Z5391,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6316 u16 16) u80 80),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1194,Z5021,Z1194,Z1194⟩,⟨Z2160,(R Z5504 u22 22),Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R (R Z6945 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4162,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1421 91),Z5129,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u102 102),Z5752,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3193,(R (R Z7435 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨Z618,Z4420,Z618,Z618⟩,⟨(R u27 Z1560 27),(R Z5276 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2589 u116 116),(R (R Z5972 u16 16) u80 80),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3300⟩,⟨⟨Z916,Z4636,Z916,Z916⟩,⟨Z1848,Z5410,Z1848,Z1848⟩,⟨(R Z2805 u102 102),(R (R Z6348 u16 16) u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3568⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5056,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),(R Z5550 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2981 121),(R (R Z7071 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u72 Z380 72),Z4244,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1483,(R Z5156 u36 36),Z1483,Z1483⟩,⟨Z2417,(R Z5778 u36 36),Z2417,Z2417⟩,⟨Z3210,(R (R (R Z7457 u16 16) u80 80) u116 116),Z3210,Z3210⟩⟩,⟨⟨Z680,Z4496,Z680,Z680⟩,⟨(R u91 Z1598 91),(R Z5325 u22 22),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2645 u116 116),Z6062,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3322⟩,⟨⟨(R u27 Z941 27),Z4682,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z5432 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2845,Z6566,Z2845,Z2845⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1351,Z5084,Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z5648,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7136,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z495 74),Z4304,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1519,Z5181,Z1519,Z1519⟩,⟨(R u44 Z2447 44),Z5812,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3262,(R (R Z7486 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨Z724,Z4540,Z724,Z724⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5367,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2673 u36 36),Z6166,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3384⟩,⟨⟨(R u24 Z1008 24),Z4724,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1996 101),(R Z5457 u22 22),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2870,(R (R Z6716 u16 16) u80 80),Z2870,Z2870⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4967,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),(R Z5484 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R (R Z6886 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,⟨(R u91 Z1392 91),Z5107,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z5718,Z2356,Z2356⟩,⟨Z3173,(R (R Z7306 u16 16) u80 80),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z548 91),(R Z4360 u22 22),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1544,(R Z5220 u22 22),Z1544,Z1544⟩,⟨Z2557,Z5864,Z2557,Z2557⟩,⟨Z3282,(R Z7792 u116 116),Z3282,Z3282⟩⟩,⟨⟨(R u65 Z866 65),Z4592,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1786 u36 36),Z5397,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2781,(R (R (R Z6333 u16 16) u80 80) u116 116),Z2781,Z2781⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5033,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R Z2164 u108 108),(R Z5508 u22 22),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2953 57),Z6956,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4176,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1425 91),Z5136,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,(R Z5761 u36 36),Z2389,Z2389⟩,⟨Z3198,(R (R Z7441 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z642 u5 5),Z4444,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1570 27),Z5308,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2593 u116 116),Z5994,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3304⟩,⟨⟨Z922,Z4652,Z922,Z922⟩,⟨(R u37 Z1879 37),Z5415,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2815,Z6494,Z2815,Z2815⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5065,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z5579,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7077 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4260,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1498 u85 85),Z5162,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2424,(R Z5783 u36 36),Z2424,Z2424⟩,⟨Z3233,(R (R Z7474 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4504,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u24 Z1621 24),(R Z5330 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,Z3341⟩,⟨⟨(R u91 Z967 91),Z4690,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z5441 u22 22),Z1958,Z1958⟩,⟨Z2853,(R Z6658 u116 116),Z2853,Z2853⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1365 27),(R Z5088 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),(R Z5665 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7158,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4320 u22 22),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1525 u22 22),Z5187,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u104 Z2475 104),Z5822,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3266,Z7516,Z3266,Z3266⟩⟩,⟨⟨(R Z747 u16 16),Z4548,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),Z6249,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3390⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4925,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z2000 101),(R Z5463 u22 22),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2880 u40 40),(R (R Z6733 u16 16) u80 80),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4997,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u44 Z2119 44),(R Z5490 u22 22),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2940 121),(R (R Z6935 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z186 72),Z4134,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1396 27),Z5111,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z5737,Z2365,Z2365⟩,⟨Z3180,(R (R Z7402 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z558 91),Z4380,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1549,Z5235,Z1549,Z1549⟩,⟨Z2573,Z5871,Z2573,Z2573⟩,Z3291⟩,⟨⟨Z898,Z4600,Z898,Z898⟩,⟨Z1799,Z5401,Z1799,Z1799⟩,⟨Z2790,(R (R Z6337 u16 16) u80 80),Z2790,Z2790⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1210 24),Z5041,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2181,Z5529,Z2181,Z2181⟩,⟨(R u121 Z2973 121),(R Z6997 u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4192,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),Z5146,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R Z5767 u36 36),Z2404,Z2404⟩,⟨Z3202,(R (R Z7447 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨Z654,Z4460,Z654,Z654⟩,⟨(R u91 Z1584 91),(R Z5316 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2618,Z6022,Z2618,Z2618⟩,Z3309⟩,⟨⟨Z929,Z4662,Z929,Z929⟩,⟨(R u37 Z1885 37),(R Z5420 u22 22),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2830,Z6534,Z2830,Z2830⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1307,Z5074,Z1307,Z1307⟩,⟨(R u44 Z2239 44),Z5591,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7081 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4274 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨Z2431,(R Z5787 u36 36),Z2431,Z2431⟩,⟨Z3245,(R (R Z7478 u16 16) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z705,Z4520,Z705,Z705⟩,⟨(R (R Z1653 u80 80) u88 88),Z5337,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2658,(R (R Z6112 u16 16) u80 80),Z2658,Z2658⟩,Z3359⟩,⟨⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),(R Z5446 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2857,(R Z6690 u116 116),Z2857,Z2857⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1379 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z5684,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R Z7168 u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4328 u22 22),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1530,Z5191,Z1530,Z1530⟩,⟨(R u121 Z2516 121),Z5844,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,(R Z7693 u116 116),Z3270,Z3270⟩⟩,⟨⟨Z765,(R Z4564 u36 36),Z765,Z765⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5379 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z6296 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3446⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z4943,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u104 Z2054 104),(R (R Z5469 u22 22) u36 36),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2899 104),(R (R Z6782 u16 16) u80 80),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1154 24),(R Z5014 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2142 u10 10),(R Z5496 u22 22),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2944 121),(R (R Z6941 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4152 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,Z5748,Z2374,Z2374⟩,⟨Z3186,(R (R Z7408 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4404,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1553,(R Z5258 u36 36),Z1553,Z1553⟩,⟨Z2585,Z5958,Z2585,Z2585⟩,Z3295⟩,⟨⟨Z910,Z4612,Z910,Z910⟩,⟨Z1813,Z5405,Z1813,Z1813⟩,⟨(R Z2800 u102 102),(R (R Z6342 u16 16) u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5051,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R Z2219 u108 108),(R Z5546 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7032 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4216 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u21 Z1456 21),(R Z5151 u36 36),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2411,(R Z5773 u36 36),Z2411,Z2411⟩,⟨Z3206,(R (R Z7451 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z669,(R Z4476 u36 36),Z669,Z669⟩,⟨(R u91 Z1591 91),(R Z5320 u22 22),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,(R (R Z6042 u16 16) u80 80),Z2639,Z2639⟩,Z3314⟩,⟨⟨Z933,Z4674,Z933,Z933⟩,⟨(R u101 Z1896 101),(R Z5427 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2839,(R Z6554 u116 116),Z2839,Z2839⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,Z5079,Z1344,Z1344⟩,⟨Z2276,Z5604,Z2276,Z2276⟩,⟨Z3074,Z7094,Z3074,Z3074⟩⟩,⟨⟨(R u74 Z488 74),Z4290,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1510,Z5176,Z1510,Z1510⟩,⟨Z2435,Z5798,Z2435,Z2435⟩,⟨Z3257,(R (R Z7482 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u74 Z715 74),Z4530,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5358,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2668 u36 36),Z6136,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3376⟩,⟨⟨Z989,Z4714,Z989,Z989⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5451 u22 22),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u24 Z2863 24),Z6702,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4096,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1383 91),(R Z5097 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,Z5703,Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R (R Z7296 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4342 u22 22),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1535,(R Z5198 u36 36),Z1535,Z1535⟩,⟨(R u121 Z2529 121),Z5850,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,(R Z7737 u116 116),Z3274,Z3274⟩⟩,⟨⟨(R Z771 u80 80),(R Z4572 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1753,Z5383,Z1753,Z1753⟩,⟨(R u101 Z2740 101),(R (R Z6310 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3460⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4947,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z5473 u22 22),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u57 Z2925 57),(R (R Z6788 u16 16) u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4959 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),(R Z5480 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u72 Z173 72),Z4110,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1389 91),Z5103,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),(R Z5714 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3160,(R (R (R Z7303 u16 16) u80 80) u116 116),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z541 91),(R Z4354 u22 22),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1541,(R Z5215 u22 22),Z1541,Z1541⟩,⟨Z2544,Z5857,Z2544,Z2544⟩,⟨Z3279,(R Z7764 u116 116),Z3279,Z3279⟩⟩,⟨⟨Z830,(R Z4584 u36 36),Z830,Z830⟩,⟨Z1762,Z5392,Z1762,Z1762⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6325 u16 16) u80 80),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5022,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u74 Z2161 74),(R Z5505 u22 22),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2950 57),Z6948,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4164,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1422 91),Z5130,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u102 102),(R Z5754 u36 36),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3194,(R (R Z7438 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z621,Z4424,Z621,Z621⟩,⟨(R u27 Z1564 27),Z5281,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2590 u116 116),Z5974,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3301⟩,⟨⟨Z918,Z4640,Z918,Z918⟩,⟨(R u104 Z1851 104),Z5412,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,Z6362,Z2806,Z2806⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5059,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),Z5568,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2982 121),(R (R Z7072 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4254 u22 22),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1494 u85 85),Z5158,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2418,(R Z5779 u36 36),Z2418,Z2418⟩,⟨Z3211,(R (R Z7458 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z681,Z4498,Z681,Z681⟩,⟨Z1606,(R Z5326 u22 22),Z1606,Z1606⟩,⟨Z2646,Z6066,Z2646,Z2646⟩,Z3326⟩,⟨⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R (R Z5433 u22 22) u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2847,(R Z6586 u116 116),Z2847,Z2847⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3890,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u74 Z1352 74),Z5085,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2307 101),Z5649,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7139,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z496 74),Z4308,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1521 u22 22),Z5182,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u104 Z2463 104),Z5813,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3263,(R (R Z7487 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5369,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,(R (R Z6233 u16 16) u80 80),Z2700,Z2700⟩,Z3385⟩,⟨⟨Z1018,Z4728,Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R Z5460 u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u24 Z2872 24),Z6717,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1146 u85 85),Z4979,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2112,(R Z5485 u22 22),Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z182,Z4128,Z182,Z182⟩,⟨(R u91 Z1393 91),Z5108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z5734,Z2358,Z2358⟩,⟨Z3174,(R Z7366 u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z554 91),(R Z4364 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1545,(R Z5221 u22 22),Z1545,Z1545⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3283,(R Z7833 u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z872 65),Z4594,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1787 u36 36),Z5398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2784,(R (R (R Z6334 u16 16) u80 80) u116 116),Z2784,Z2784⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1199 u88 88),Z5038,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5509,Z2170,Z2170⟩,⟨(R u57 Z2954 57),Z6983,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z300,Z4178,Z300,Z300⟩,⟨(R u91 Z1426 91),Z5141,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,(R Z5763 u36 36),Z2392,Z2392⟩,⟨Z3199,(R (R Z7442 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z643 u5 5),Z4446,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1571 27),Z5312,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R Z6014 u116 116),Z2594,Z2594⟩,Z3305⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨(R u37 Z1880 37),Z5416,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2821,Z6496,Z2821,Z2821⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5066,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),Z5582,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7078 u16 16) u80 80) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z406,Z4264,Z406,Z406⟩,⟨(R Z1499 u85 85),Z5163,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R Z5784 u36 36),Z2427,Z2427⟩,⟨Z3234,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z702 74),Z4512,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1629 u16 16),Z5333,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2652,Z6098,Z2652,Z2652⟩,Z3351⟩,⟨⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),(R Z5443 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2854,(R Z6660 u116 116),Z2854,Z2854⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1372 27),(R Z5089 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2316 101),(R Z5671 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),(R Z7159 u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4322 u22 22),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1527,Z5188,Z1527,Z1527⟩,⟨(R (R Z2484 u80 80) u108 108),Z5828,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3267,Z7525,Z3267,Z3267⟩⟩,⟨⟨(R Z749 u16 16),Z4552,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6278 u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3437⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z4938,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z5465 u22 22) u36 36),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2887,Z6737,Z2887,Z2887⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4999,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2128 44),(R Z5491 u22 22),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2941 121),(R (R Z6936 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z187,Z4140,Z187,Z187⟩,⟨(R u27 Z1397 27),Z5112,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z5739,Z2367,Z2367⟩,⟨Z3181,(R (R Z7405 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z565,(R Z4382 u36 36),Z565,Z565⟩,⟨Z1550,Z5251,Z1550,Z1550⟩,⟨Z2574,Z5872,Z2574,Z2574⟩,Z3292⟩,⟨⟨(R Z904 u22 22),Z4604,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1801,Z5402,Z1801,Z1801⟩,⟨Z2792,(R (R Z6338 u16 16) u80 80),Z2792,Z2792⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1219 24),Z5042,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2207,(R Z5532 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2974 121),Z6998,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4204,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),Z5147,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2405,(R Z5769 u36 36),Z2405,Z2405⟩,⟨Z3203,(R (R Z7448 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z665,Z4464,Z665,Z665⟩,⟨(R u91 Z1585 91),(R (R Z5317 u22 22) u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2620,Z6026,Z2620,Z2620⟩,Z3310⟩,⟨⟨Z930,Z4664,Z930,Z930⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5421 u22 22) u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2833,Z6536,Z2833,Z2833⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1329,Z5076,Z1329,Z1329⟩,⟨(R u44 Z2242 44),Z5593,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7085,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4276 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1504,Z5172,Z1504,Z1504⟩,⟨Z2432,(R Z5788 u36 36),Z2432,Z2432⟩,⟨Z3246,(R (R (R Z7479 u16 16) u80 80) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z706,Z4524,Z706,Z706⟩,⟨(R Z1654 u88 88),Z5338,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,Z3372⟩,⟨⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),(R Z5448 u22 22),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,(R Z6694 u116 116),Z2858,Z2858⟩,Z3637⟩⟩,⟨⟨⟨Z139,Z4088,Z139,Z139⟩,⟨(R u91 Z1380 91),(R Z5093 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z5689,Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R Z7169 u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4330 u22 22) u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1531,Z5192,Z1531,Z1531⟩,⟨(R u121 Z2519 121),Z5847,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3271,Z7695,Z3271,Z3271⟩⟩,⟨⟨Z766,(R Z4566 u36 36),Z766,Z766⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5380 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R (R Z6305 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3447⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4944,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z5470 u22 22) u36 36),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z6783 u16 16) u80 80),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1158 24),(R Z5017 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2148,(R Z5497 u22 22),Z2148,Z2148⟩,⟨(R u121 Z2945 121),(R (R (R Z6942 u16 16) u80 80) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4154,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1401 27),Z5116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2376 u102 102),Z5749,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3187,(R (R Z7409 u16 16) u80 80),Z3187,Z3187⟩⟩,⟨⟨(R u74 Z593 74),Z4408,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1554 27),(R Z5269 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2586,(R (R Z5969 u16 16) u80 80),Z2586,Z2586⟩,Z3296⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨Z1814,Z5407,Z1814,Z1814⟩,⟨(R Z2802 u102 102),(R (R Z6344 u16 16) u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5052,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2220 u108 108),(R Z5547 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7053 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z335 72),Z4230,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1470,(R Z5152 u36 36),Z1470,Z1470⟩,⟨Z2414,(R Z5774 u36 36),Z2414,Z2414⟩,⟨Z3207,(R (R Z7452 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z670,Z4488,Z670,Z670⟩,⟨(R u91 Z1592 91),(R Z5321 u22 22),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2641 u116 116),(R (R Z6043 u16 16) u80 80),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3315⟩,⟨⟨Z934,Z4676,Z934,Z934⟩,⟨(R u101 Z1897 101),(R Z5428 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2840,(R Z6556 u116 116),Z2840,Z2840⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1345 74),Z5081,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u37 Z2278 37),Z5606,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7131,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u74 Z489 74),Z4292,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1512,Z5177,Z1512,Z1512⟩,⟨(R u44 Z2436 44),Z5799,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3258,(R (R (R Z7483 u16 16) u80 80) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u74 Z716 74),Z4532,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5359,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2670 u36 36),(R Z6154 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3378⟩,⟨⟨(R u24 Z1001 24),Z4716,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5452 u22 22),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2864,Z6704,Z2864,Z2864⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4098,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1384 91),(R Z5098 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,Z5705,Z2345,Z2345⟩,⟨(R u121 Z3149 121),(R (R Z7297 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4344 u22 22),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1537,Z5204,Z1537,Z1537⟩,⟨(R u121 Z2532 121),Z5851,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3275,(R Z7755 u116 116),Z3275,Z3275⟩⟩,⟨⟨(R Z772 u80 80),(R Z4574 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1754,Z5386,Z1754,Z1754⟩,⟨(R Z2748 u85 85),(R (R Z6311 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3463⟩,⟨⟨Z1138,Z4948,Z1138,Z1138⟩,⟨Z2064,(R Z5474 u22 22),Z2064,Z2064⟩,⟨(R u57 Z2929 57),(R (R (R Z6789 u16 16) u80 80) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z4963 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5481 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R Z6835 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z175,Z4112,Z175,Z175⟩,⟨(R u91 Z1390 91),Z5104,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),(R Z5715 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3168,(R (R Z7304 u16 16) u80 80),Z3168,Z3168⟩⟩,⟨⟨(R u91 Z544 91),(R Z4356 u22 22),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1542,(R Z5218 u22 22),Z1542,Z1542⟩,⟨Z2553,Z5858,Z2553,Z2553⟩,⟨Z3280,(R Z7765 u116 116),Z3280,Z3280⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4586 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1763 u102 102),Z5393,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6326 u16 16) u80 80),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5026,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u74 Z2162 74),(R Z5506 u22 22),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4166,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1423 91),Z5131,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R Z5757 u36 36),Z2382,Z2382⟩,⟨Z3195,(R (R Z7439 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z639 u5 5),Z4428,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1565 27),Z5294,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2591 u116 116),Z5986,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3302⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨(R u104 Z1857 104),Z5413,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2811,Z6390,Z2811,Z2811⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5061,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),Z5569,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7073 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4256 u22 22),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1495 u85 85),Z5159,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2420,(R Z5780 u36 36),Z2420,Z2420⟩,⟨Z3219,(R (R Z7459 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z691,Z4500,Z691,Z691⟩,⟨(R u24 Z1608 24),Z5328,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2648,(R Z6086 u116 116),Z2648,Z2648⟩,Z3337⟩,⟨⟨(R u27 Z954 27),Z4686,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R Z5434 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z6590,Z2850,Z2850⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u74 Z1353 74),Z5086,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u101 Z2310 101),Z5659,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R Z7141 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z497 74),Z4312,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1522 u22 22),Z5183,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2464,Z5819,Z2464,Z2464⟩,⟨Z3264,(R (R Z7488 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z744,Z4544,Z744,Z744⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5370,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z6234 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3386⟩,⟨⟨Z1029,Z4732,Z1029,Z1029⟩,⟨(R u101 Z1998 101),(R Z5461 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u24 Z2874 24),(R Z6727 u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1147 u88 88),Z4994,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2117,(R Z5486 u22 22),Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R (R Z6917 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4130 u22 22),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨Z2361,Z5735,Z2361,Z2361⟩,⟨Z3178,(R (R Z7400 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z555 91),(R Z4368 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1546,(R Z5225 u36 36),Z1546,Z1546⟩,⟨Z2563,Z5869,Z2563,Z2563⟩,⟨Z3284,(R Z7849 u116 116),Z3284,Z3284⟩⟩,⟨⟨(R Z878 u85 85),Z4596,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1788 u36 36),Z5399,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2786,(R (R (R Z6335 u16 16) u80 80) u116 116),Z2786,Z2786⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1206 24),Z5039,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2174 44),Z5525,(R u44 Z2174 44),(R u44 Z2174 44)⟩,⟨(R u57 Z2955 57),Z6990,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4180,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),Z5144,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2401,(R Z5764 u36 36),Z2401,Z2401⟩,⟨Z3200,(R (R Z7443 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R Z644 u5 5),Z4452,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1572 27),(R Z5313 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R Z6016 u116 116),Z2600,Z2600⟩,Z3306⟩,⟨⟨Z925,Z4658,Z925,Z925⟩,⟨(R u37 Z1882 37),Z5417,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2824,(R Z6518 u116 116),Z2824,Z2824⟩,Z3577⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3873,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5072,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z5584,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7079 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4268,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,Z5164,Z1500,Z1500⟩,⟨Z2429,(R Z5785 u36 36),Z2429,Z2429⟩,⟨Z3239,(R (R Z7476 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R u74 Z703 74),(R Z4514 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1636,Z5334,Z1636,Z1636⟩,⟨Z2654,(R (R Z6109 u16 16) u80 80),Z2654,Z2654⟩,Z3352⟩,⟨⟨(R u91 Z971 91),Z4696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),(R (R Z5444 u22 22) u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2855,Z6665,Z2855,Z2855⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1377 27),(R Z5090 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z5676,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),Z7162,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4324 u22 22),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1528,Z5189,Z1528,Z1528⟩,⟨Z2488,Z5839,Z2488,Z2488⟩,⟨Z3268,Z7688,Z3268,Z3268⟩⟩,⟨⟨Z761,(R Z4556 u36 36),Z761,Z761⟩,⟨Z1712,(R Z5377 u36 36),Z1712,Z1712⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6293 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3441⟩,⟨⟨(R Z1039 u116 116),Z4940,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R (R Z5466 u22 22) u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6764 u16 16) u80 80),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5000,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2129 44),(R Z5492 u22 22),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2942 121),(R (R Z6937 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z191,Z4148,Z191,Z191⟩,⟨(R u27 Z1398 27),Z5113,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z5743,Z2368,Z2368⟩,⟨Z3183,(R (R Z7406 u16 16) u80 80),Z3183,Z3183⟩⟩,⟨⟨(R u44 Z574 44),(R Z4384 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1551,Z5253,Z1551,Z1551⟩,⟨Z2577,Z5910,Z2577,Z2577⟩,Z3293⟩,⟨⟨(R Z906 u22 22),Z4608,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1811,Z5403,Z1811,Z1811⟩,⟨Z2794,(R (R Z6340 u16 16) u80 80),Z2794,Z2794⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5043,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2214,(R Z5544 u36 36),Z2214,Z2214⟩,⟨(R u121 Z2975 121),(R Z7027 u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4212,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1447,(R Z5149 u36 36),Z1447,Z1447⟩,⟨Z2406,(R Z5771 u36 36),Z2406,Z2406⟩,⟨Z3204,(R (R (R Z7449 u16 16) u80 80) u116 116),Z3204,Z3204⟩⟩,⟨⟨Z666,Z4472,Z666,Z666⟩,⟨(R u91 Z1586 91),(R Z5318 u22 22),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,Z6030,Z2632,Z2632⟩,Z3311⟩,⟨⟨Z931,Z4668,Z931,Z931⟩,⟨(R u101 Z1894 101),(R Z5424 u22 22),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2834,Z6550,Z2834,Z2834⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1330 u10 10),Z5077,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5595,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z450 65),Z4284,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1506,Z5174,Z1506,Z1506⟩,⟨Z2433,Z5789,Z2433,Z2433⟩,⟨Z3251,(R (R Z7480 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨Z707,Z4526,Z707,Z707⟩,⟨(R Z1655 u80 80),Z5339,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2662,Z6130,Z2662,Z2662⟩,Z3373⟩,⟨⟨(R u91 Z980 91),Z4710,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),(R Z5449 u22 22),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2859,(R Z6698 u116 116),Z2859,Z2859⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨(R u91 Z1381 91),(R Z5095 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z5690,Z2329,Z2329⟩,⟨(R u121 Z3142 121),Z7172,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4332 u22 22) u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1533,(R Z5193 u22 22),Z1533,Z1533⟩,⟨(R u121 Z2523 121),Z5848,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3272,Z7696,Z3272,Z3272⟩⟩,⟨⟨Z768,(R Z4568 u36 36),Z768,Z768⟩,⟨(R Z1737 u38 38),(R Z5381 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2734 101),(R (R Z6306 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3451⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4945,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z5471 u22 22) u36 36),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R u57 Z2923 57),(R (R Z6784 u16 16) u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),(R Z5018 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u74 Z2150 74),(R Z5500 u22 22),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2947 57),(R (R Z6943 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R u27 Z1403 27),Z5125,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2377 u102 102),Z5750,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3188,(R (R Z7410 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨(R u74 Z605 74),Z4412,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1558 27),(R Z5270 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2587,(R (R Z5970 u16 16) u80 80),Z2587,Z2587⟩,Z3297⟩,⟨⟨Z913,Z4624,Z913,Z913⟩,⟨Z1817,Z5408,Z1817,Z1817⟩,⟨(R Z2803 u102 102),(R (R Z6345 u16 16) u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),Z5054,(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R Z2221 u108 108),(R Z5548 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2979 121),Z7067,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨Z1476,(R Z5154 u36 36),Z1476,Z1476⟩,⟨Z2415,(R Z5775 u36 36),Z2415,Z2415⟩,⟨Z3208,(R (R Z7455 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨(R u91 Z1596 91),(R Z5323 u22 22),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R (R Z6044 u16 16) u80 80),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3316⟩,⟨⟨Z935,Z4678,Z935,Z935⟩,⟨(R u101 Z1898 101),(R Z5429 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2841,Z6562,Z2841,Z2841⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1347 74),Z5082,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u37 Z2285 37),(R Z5616 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3100 u116 116),(R Z7133 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z491 74),Z4296,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1513,Z5179,Z1513,Z1513⟩,⟨Z2438,Z5807,Z2438,Z2438⟩,⟨Z3259,(R (R (R Z7484 u16 16) u80 80) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z717,Z4536,Z717,Z717⟩,⟨Z1659,(R Z5363 u36 36),Z1659,Z1659⟩,⟨(R Z2671 u36 36),Z6158,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3380⟩,⟨⟨(R u24 Z1002 24),Z4720,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5453 u22 22),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u24 Z2866 24),Z6706,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4100,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1385 91),(R Z5099 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,(R Z5709 u36 36),Z2348,Z2348⟩,⟨(R u121 Z3150 121),(R (R Z7298 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4346 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1538,(R (R Z5212 u22 22) u36 36),Z1538,Z1538⟩,⟨Z2537,Z5852,Z2537,Z2537⟩,⟨Z3276,Z7756,Z3276,Z3276⟩⟩,⟨⟨(R Z773 u80 80),(R Z4576 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1759 u102 102),Z5387,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2753,(R (R Z6312 u16 16) u80 80),Z2753,Z2753⟩,Z3489⟩,⟨⟨Z1139,(R Z4953 u22 22),Z1139,Z1139⟩,⟨(R u57 Z2067 57),(R Z5475 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z4965 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2102 121),(R Z5482 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R Z6870 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z176,Z4116,Z176,Z176⟩,⟨(R u91 Z1391 91),Z5106,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),(R Z5716 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3172,(R (R Z7305 u16 16) u80 80),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z546 91),(R Z4358 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1543,(R Z5219 u22 22),Z1543,Z1543⟩,⟨Z2554,Z5863,Z2554,Z2554⟩,⟨Z3281,Z7767,Z3281,Z3281⟩⟩,⟨⟨(R u65 Z859 65),(R Z4588 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,Z5394,Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6332 u16 16) u80 80),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5029,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u74 Z2163 74),(R Z5507 u22 22),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2952 57),(R Z6955 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z287 72),Z4168,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1424 91),Z5135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z5760 u36 36),Z2388,Z2388⟩,⟨Z3197,(R (R (R Z7440 u16 16) u80 80) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z640 u5 5),(R Z4432 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1566 27),Z5305,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2592,Z5990,Z2592,Z2592⟩,Z3303⟩,⟨⟨Z921,Z4650,Z921,Z921⟩,⟨(R (R Z1868 u108 108) u116 116),Z5414,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2813,Z6394,Z2813,Z2813⟩,Z3572⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3864,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5063 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),Z5570,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7076 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4258,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1496,Z5161,Z1496,Z1496⟩,⟨Z2421,(R Z5782 u36 36),Z2421,Z2421⟩,⟨Z3232,(R (R Z7460 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4502,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨(R u24 Z1617 24),Z5329,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2649,Z6090,Z2649,Z2649⟩,Z3339⟩,⟨⟨(R u91 Z964 91),Z4688,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5440 u22 22),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2852,Z6594,Z2852,Z2852⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1355,Z5087,Z1355,Z1355⟩,⟨(R u101 Z2311 101),Z5661,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7144,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4314 u22 22),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1524 u22 22),Z5184,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u104 Z2469 104),Z5820,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3265,Z7513,Z3265,Z3265⟩⟩,⟨⟨(R Z745 u16 16),Z4546,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5371,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),(R (R Z6236 u16 16) u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3388⟩,⟨⟨(R Z1036 u88 88),Z4909,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),(R Z5462 u22 22),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u24 Z2877 24),Z6732,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1148,Z4995,Z1148,Z1148⟩,⟨(R u44 Z2118 44),(R Z5487 u22 22),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2939 121),(R (R Z6932 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4132 u22 22),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1395 27),Z5110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z5736,Z2362,Z2362⟩,⟨Z3179,(R (R Z7401 u16 16) u80 80),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z557 91),Z4376,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1547,Z5233,Z1547,Z1547⟩,⟨Z2565,Z5870,Z2565,Z2565⟩,Z3290⟩,⟨⟨Z883,Z4598,Z883,Z883⟩,⟨Z1797,Z5400,Z1797,Z1797⟩,⟨Z2788,(R (R (R Z6336 u16 16) u80 80) u116 116),Z2788,Z2788⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1208 24),Z5040,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 Z2175 44),Z5527,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2956 57),Z6995,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4184,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),Z5145,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2403,(R Z5765 u36 36),Z2403,Z2403⟩,⟨Z3201,(R (R Z7444 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨Z648,Z4456,Z648,Z648⟩,⟨(R u91 Z1580 91),(R Z5315 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,Z6018,Z2616,Z2616⟩,Z3308⟩,⟨⟨Z927,Z4660,Z927,Z927⟩,⟨(R u37 Z1883 37),(R Z5419 u22 22),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2829,Z6525,Z2829,Z2829⟩,Z3578⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3874,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5073 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z5587,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7080 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4272,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨Z2430,(R Z5786 u36 36),Z2430,Z2430⟩,⟨Z3240,(R (R Z7477 u16 16) u80 80),Z3240,Z3240⟩⟩,⟨⟨(R u74 Z704 74),(R Z4516 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1645,Z5335,Z1645,Z1645⟩,⟨Z2656,(R (R Z6110 u16 16) u80 80),Z2656,Z2656⟩,Z3353⟩,⟨⟨(R u91 Z973 91),Z4700,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),(R Z5445 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2856,(R Z6674 u116 116),Z2856,Z2856⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4084 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1378 91),(R Z5091 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z5680,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z7167 u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4326 u22 22),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1529,Z5190,Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z5843,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3269,Z7691,Z3269,Z3269⟩⟩,⟨⟨Z764,(R Z4560 u36 36),Z764,Z764⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5378 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6294 u16 16) u80 80),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3443⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z4941,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z5468 u22 22) u36 36),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R u104 Z2893 104),(R (R Z6779 u16 16) u80 80),(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5013 u36 36),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2131 44),(R Z5493 u22 22),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2943 121),(R (R Z6940 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4150 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1399 27),Z5114,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,Z5747,Z2371,Z2371⟩,⟨Z3184,(R (R (R Z7407 u16 16) u80 80) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u44 Z585 44),Z4398,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1552,Z5255,Z1552,Z1552⟩,⟨Z2584,Z5954,Z2584,Z2584⟩,Z3294⟩,⟨⟨(R Z908 u22 22),Z4610,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1812,Z5404,Z1812,Z1812⟩,⟨Z2797,(R (R Z6341 u16 16) u80 80),Z2797,Z2797⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),Z5047,(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R Z2217 u108 108),(R Z5545 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2976 121),(R Z7031 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4214 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u21 Z1455 21),(R Z5150 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2409,(R Z5772 u36 36),Z2409,Z2409⟩,⟨Z3205,(R (R Z7450 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z668,(R Z4474 u36 36),Z668,Z668⟩,⟨(R u91 Z1590 91),(R Z5319 u22 22),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2636,(R (R Z6041 u16 16) u80 80),Z2636,Z2636⟩,Z3312⟩,⟨⟨Z932,Z4672,Z932,Z932⟩,⟨(R u101 Z1895 101),(R Z5426 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2837,Z6552,Z2837,Z2837⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1331 u10 10),(R Z5078 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5596,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u44 Z3069 44),Z7093,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z486 74),Z4288,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1507,Z5175,Z1507,Z1507⟩,⟨Z2434,Z5793,Z2434,Z2434⟩,⟨Z3252,(R (R Z7481 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R u74 Z714 74),Z4528,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5340,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2665,Z6134,Z2665,Z2665⟩,Z3375⟩,⟨⟨(R u91 Z982 91),Z4712,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5450 u22 22),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2860,(R Z6700 u116 116),Z2860,Z2860⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4094,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1382 91),(R Z5096 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z5699,Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R (R Z7293 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4334 u22 22),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1534,Z5196,Z1534,Z1534⟩,⟨(R u121 Z2525 121),Z5849,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3273,(R Z7728 u116 116),Z3273,Z3273⟩⟩,⟨⟨Z770,(R Z4570 u36 36),Z770,Z770⟩,⟨Z1752,Z5382,Z1752,Z1752⟩,⟨(R u101 Z2738 101),(R (R Z6309 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3456⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4946,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z5472 u22 22) u36 36),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u57 Z2924 57),(R (R Z6787 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,(R Z5020 u36 36),Z1193,Z1193⟩,⟨(R u74 Z2152 74),(R Z5503 u22 22),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2948 57),(R (R Z6944 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4160,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),Z5127,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u102 102),Z5751,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3192,(R (R Z7434 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4416,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1559 27),(R Z5273 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2588 u116 116),(R (R Z5971 u16 16) u80 80),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3299⟩,⟨⟨Z914,Z4632,Z914,Z914⟩,⟨(R u104 Z1845 104),Z5409,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2804 u102 102),(R (R Z6346 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨Z2222,(R Z5549 u36 36),Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R (R Z7068 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z352,Z4240,Z352,Z352⟩,⟨Z1477,(R Z5155 u36 36),Z1477,Z1477⟩,⟨Z2416,(R Z5776 u36 36),Z2416,Z2416⟩,⟨Z3209,(R (R Z7456 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z679,Z4492,Z679,Z679⟩,⟨(R u91 Z1597 91),(R Z5324 u22 22),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2644 u116 116),Z6046,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3317⟩,⟨⟨Z936,Z4680,Z936,Z936⟩,⟨(R u101 Z1899 101),(R Z5431 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,Z6564,Z2843,Z2843⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3884,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1350 74),Z5083,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u37 Z2291 37),Z5634,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z7135,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z492 74),Z4300,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1516,Z5180,Z1516,Z1516⟩,⟨(R u44 Z2441 44),Z5811,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3260,(R (R (R Z7485 u16 16) u80 80) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R Z721 u80 80),Z4538,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5366,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2672 u36 36),Z6162,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3382⟩,⟨⟨Z1005,Z4722,Z1005,Z1005⟩,⟨(R u101 Z1995 101),(R (R Z5454 u22 22) u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u24 Z2868 24),Z6710,(R u24 Z2868 24),(R u24 Z2868 24)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4104,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),(R Z5100 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R Z5710 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3155,(R (R Z7301 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z522 27),(R Z4348 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1539,(R Z5213 u22 22),Z1539,Z1539⟩,⟨Z2541,Z5853,Z2541,Z2541⟩,⟨Z3277,(R Z7759 u116 116),Z3277,Z3277⟩⟩,⟨⟨(R Z774 u80 80),(R Z4578 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1760 u102 102),Z5390,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2764,(R (R Z6314 u16 16) u80 80),Z2764,Z2764⟩,Z3491⟩,⟨⟨Z1140,(R Z4954 u22 22),Z1140,Z1140⟩,⟨Z2086,(R Z5478 u22 22),Z2086,Z2086⟩,⟨(R u121 Z2931 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30846 ok30846)
