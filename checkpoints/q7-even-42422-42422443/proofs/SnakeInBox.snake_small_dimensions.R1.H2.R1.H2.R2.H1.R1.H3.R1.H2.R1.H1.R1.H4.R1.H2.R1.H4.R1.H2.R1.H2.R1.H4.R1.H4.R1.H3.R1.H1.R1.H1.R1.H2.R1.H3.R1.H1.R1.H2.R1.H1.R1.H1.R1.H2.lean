import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 8191345238716696985614) (lf 57349)) (node (lf 95119098552483) (lf 1035933476740448320) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 9150548916650155622428) (lf 1728707) (lf 1728707)) (node (lf 9298226494919463764140) (lf 1112510066051481648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 92919001325701) (lf 3318163) (lf 738675005310926874) (lf 92919001325701)) (node (lf 59927477723149) (lf 1117018061242564708) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206549) (lf 8265006130714777223212) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859795) (lf 8781316786604770230280) (lf 1859795) (lf 1859795))) (node (node (lf 7822122132367603810436) (lf 15301959780) (lf 990882084149575716) (lf 7822122132367603810436)) (node (lf 417827) (lf 125355869110316) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 1144046260170244208) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8781289767206029213708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 109964250382376) (lf 8781650074967428808752) (lf 33537050976269)) (node (lf 137451705688242) (lf 8264843990133075312664) (lf 137451705688242) (lf 137451705688242)) (node (lf 134156258156708) (lf 1153019920293822476) (lf 134156258156708) (lf 134156258156708)) (node (lf 141304224751809) (lf 8781641047976964751372) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597575) (lf 3522875) (lf 8117261028144852451348) (lf 1597575)) (node (lf 8412490009117514285188) (lf 126457260105830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1794253) (lf 9298275991627431346204) (lf 1794253) (lf 1794253)) (node (lf 1080995317913796782) (lf 120952453726259) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1206980094170578948) (lf 3359091) (lf 140747824168986) (lf 1206980094170578948)) (node (lf 11142328850567594819598) (lf 1144052853146370172) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430052505) (lf 8486529189186280128556) (lf 14430052505) (lf 14430052505)) (node (lf 16712114389) (lf 96766150443016) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 963853892469833752) (lf 11811651632) (lf 14429708439)) (node (lf 1098979476296319124) (lf 138550545711156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 105785658228184424395685918) (lf 9298276031209849946212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634616894) (lf 6493947545257412608012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2080595983) (lf 1035922481624170540) (lf 140746078945350) (lf 2080595983)) (node (lf 68723839311925) (lf 7895963154052764991516) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121016361) (lf 1153057303823384590) (lf 8121016361) (lf 8121016361)) (node (lf 3227907) (lf 8191020979543525720078) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 9932685332) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1080980471888609364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465167) (lf 8486276985408123666472) (lf 5436465167) (lf 5436465167)) (node (lf 7584194609) (lf 1071986465699643500) (lf 7584194609) (lf 7584194609))) (node (node (lf 95668115988618) (lf 3359103) (lf 1153006175592693786) (lf 95668115988618)) (node (lf 62125695688749) (lf 117658213859356) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 8486529196882861523002) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 1071931485487333384) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 32437673631771) (lf 837755301926486044) (lf 14764703814) (lf 32437673631771)) (node (lf 2023615) (lf 15034024032) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 999897532694511624) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841377) (lf 8781388846397831544844) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 999886538786652302) (lf 1008913530995081268) (lf 1153043558988234832) (lf 999886538786652302)) (node (lf 4228341807) (lf 9297933718055750565916) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 98416626024474) (lf 16040960235) (lf 16040960235)) (node (lf 3293453) (lf 8117306060842591354894) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 999880487445512212) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 1026943873429831776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14430134419) (lf 8855473075661373751336) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 6493893499862860808200) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 46732801187861) (lf 11543863340) (lf 120957285662756) (lf 46732801187861)) (node (lf 106114751783081) (lf 139648580960286) (lf 106114751783081) (lf 106114751783081)) (node (lf 9224371956933029675162) (lf 9298239982621621616704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816731) (lf 8707863076682223829000) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378261) (lf 109961767116830) (lf 130857722298476) (lf 1946378261)) (node (lf 12953526453) (lf 126459138850916) (lf 12953526453) (lf 12953526453)) (node (lf 15772475619) (lf 16577036300) (lf 15772475619) (lf 15772475619)) (node (lf 70926620958785) (lf 8781442889593360089100) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1297089471254331416) (lf 1008908580441292858) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 8657575999) (lf 8855301932278463594524) (lf 8657575999) (lf 8657575999)) (node (lf 139104396091627) (lf 1466438) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490073) (lf 8707655914397899292686) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 8707863079980758712334) (lf 155655)) (node (lf 125905692565667) (lf 1135012668542779456) (lf 125905692565667) (lf 125905692565667)) (node (lf 21744091140) (lf 9150593952646429409308) (lf 21744091140) (lf 21744091140)) (node (lf 62129856897071) (lf 122057803939900) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 900812293645844612) (lf 3309929) (lf 8191093043734633545754) (lf 900812293645844612)) (node (lf 130304007577741) (lf 1144039662764933220) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 9298023798844391161900) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 693629114103578632) (lf 2007157) (lf 2007157))) (node (node (lf 7822230220957885309060) (lf 16107724912) (lf 999889283538616356) (lf 7822230220957885309060)) (node (lf 1466531) (lf 138550008840236) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 8855473106447699329120) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527069) (lf 81373255860236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 1026927928699289640) (lf 122052099489852) (lf 86322065875085)) (node (lf 35738222026805) (lf 9372026936926361485336) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 806229005224329230) (lf 6912794663) (lf 6912794663)) (node (lf 141303956250849) (lf 9445732841830971326476) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1335443) (lf 3326269) (lf 90169885884436) (lf 1335443)) (node (lf 3154452519) (lf 136352864755832) (lf 3154452519) (lf 3154452519)) (node (lf 1925315) (lf 8264916051025648255006) (lf 1925315) (lf 1925315)) (node (lf 1974385) (lf 129750358917200) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 3539315) (lf 8191147086930162090010) (lf 112711552966797)) (node (lf 131404458762415) (lf 92369177608216) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101239449) (lf 9298276000423524368428) (lf 15101239449) (lf 15101239449)) (node (lf 16980549813) (lf 120955406614536) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 1035911486507892760) (lf 122057602613296) (lf 1677910025)) (node (lf 516119) (lf 125356808634426) (lf 516119) (lf 516119)) (node (lf 140202833862815) (lf 9372081028500401651824) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 8117261023746805940236) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4228112399) (lf 963865987097739310) (lf 1062971565098647622) (lf 4228112399)) (node (lf 68723570810925) (lf 8855193845887406506012) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121098281) (lf 806241100255068180) (lf 8121098281) (lf 8121098281)) (node (lf 3514795) (lf 84671925010446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 129752305074196) (lf 10000343173)) (node (lf 26940786647049) (lf 1144030862913814612) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 954873083440300072) (lf 7449862223) (lf 7449862223)) (node (lf 8657969233) (lf 6051162634893771505672) (lf 8657969233) (lf 8657969233))) (node (node (lf 1812127763) (lf 3539327) (lf 1071941381092147226) (lf 1812127763)) (node (lf 35737416605737) (lf 131951865233436) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087635) (lf 9372026955618059157562) (lf 6376087635) (lf 6376087635)) (node (lf 1153058410315284664) (lf 1062924286098456584) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957988797898440714) (lf 109964250284060) (lf 17180917830) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 16644636792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 806222408020246540) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808577) (lf 9395814412) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8191210140077751713934) (lf 1080971125033140276) (lf 8707863122861712195676) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 16846282987) (lf 11006271524) (lf 16846282987) (lf 16846282987)) (node (lf 3244303) (lf 96766553096206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 990873288056635412) (lf 10134610055)) (node (lf 828759099802173576) (lf 1080987068958376032) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6241820755) (lf 9150666016837537234984) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 8190993954647226564616) (lf 2023669) (lf 2023669))) (node (node (lf 86321931657363) (lf 13087703092) (lf 140748495257636) (lf 86321931657363)) (node (lf 132503030833321) (lf 102265856147496) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555767837) (lf 9372081002112122585152) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 9445795890026731372552) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15944730714125) (lf 1008913529518686238) (lf 990888681219342384) (lf 15944730714125)) (node (lf 12953526441) (lf 139653278580836) (lf 12953526441) (lf 12953526441)) (node (lf 827491) (lf 135799081844748) (lf 827491) (lf 827491)) (node (lf 116061638510497148122693696) (lf 76971183226892) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 1335331) (lf 1080971125435793466) (lf 1335331) (lf 1335331)) (node (lf 4362543153) (lf 954873082634993692) (lf 4362543153) (lf 4362543153)) (node (lf 132507057823917) (lf 2023504) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326235) (lf 1071934784022216718) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 9445795893325266255886) (lf 1106053)) (node (lf 125905692598437) (lf 116561655455828) (lf 125905692598437) (lf 125905692598437)) (node (lf 1468229558850871302) (lf 8855464061865049227292) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 110620845065368920025317422) (lf 120958292295750) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 106507) (lf 3195245) (lf 96767358402586) (lf 106507)) (node (lf 129754184654988) (lf 1135039056821846128) (lf 129754184654988) (lf 129754184654988)) (node (lf 14967038103) (lf 1080973873275338796) (lf 14967038103) (lf 14967038103)) (node (lf 8121131061) (lf 90169080578056) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 16913031292) (lf 8191345250811324891172) (lf 5838725143)) (node (lf 93089501971846011145191444) (lf 123156980039726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 666609716033650700) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86321998758028) (lf 1134999474403246120) (lf 999920069864292412) (lf 86321998758028)) (node (lf 33539064504365) (lf 7895918118056491204636) (lf 33539064504365) (lf 33539064504365)) (node (lf 135255434215590) (lf 135799216062478) (lf 135255434215590) (lf 135255434215590)) (node (lf 9482770506747171700960) (lf 5682263785514463297550) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1089541) (lf 3547567) (lf 738671708118220820) (lf 1089541)) (node (lf 11745435815) (lf 139651399639166) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173263921290) (lf 8855301933377975222302) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8657969263) (lf 140746079264848) (lf 8657969263) (lf 8657969263))) (node (node (lf 918828892453707914) (lf 3449251) (lf 990876586591354906) (lf 918828892453707914)) (node (lf 855780697969049742) (lf 86871887822876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101141145) (lf 900825490670485556) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 792708306576998408) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 1134990678310223896) (lf 573500) (lf 10268893333)) (node (lf 1515687) (lf 13423345728) (lf 1515687) (lf 1515687)) (node (lf 1144037465621479638) (lf 806229004821676040) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106334) (lf 9445426597056309575692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 87421577519247) (lf 1080959577409585198) (lf 1153051255569743942) (lf 87421577519247)) (node (lf 95509714830349899919622172) (lf 6862963500321660567580) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1621361844068057128) (lf 990890334245060628) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3211529) (lf 693632413309550606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 8117360107336654782484) (lf 11074183301)) (node (lf 3288670217) (lf 1026938372113596502) (lf 3288670217) (lf 3288670217)) (node (lf 184724396580942) (lf 1080973873006903336) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 8190984947447971807240) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403111059) (lf 10201686040) (lf 8781641055673546145818) (lf 10403111059)) (node (lf 91882494649641645491191848) (lf 98966650126366) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14832853203) (lf 9371900858127027437632) (lf 14832853203) (lf 14832853203)) (node (lf 8389615707) (lf 999873890375827464) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008776339) (lf 1035913685531148316) (lf 15972810832) (lf 102815008776339)) (node (lf 3825639449) (lf 138552693194836) (lf 3825639449) (lf 3825639449)) (node (lf 15101321437) (lf 1112470481216372748) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590897) (lf 129751768203276) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 4362330137) (lf 1135014320561684532) (lf 9445795936206219739228) (lf 4362330137)) (node (lf 17114341567) (lf 7084387479601361141788) (lf 17114341567) (lf 17114341567)) (node (lf 68726792478821) (lf 1112510065246175268) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178773) (lf 120955809267726) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188963496369373188) (lf 3195229) (lf 8191345242015231868948) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 1135030264486920288) (lf 26941055082509) (lf 26941055082509)) (node (lf 7852433429) (lf 8486313016404165951532) (lf 7852433429) (lf 7852433429)) (node (lf 2007219) (lf 5682263782215928414216) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 13087801408) (lf 8707655926492527198244) (lf 117110136283283)) (node (lf 8855301943827497320616) (lf 126455112319016) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839366271999406669852) (lf 1035953272043389028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889492573) (lf 78074720927756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129237069837) (lf 1134993976845107230) (lf 990888681219424304) (lf 51129237069837)) (node (lf 16711622825) (lf 138554572243056) (lf 16711622825) (lf 16711622825)) (node (lf 827429) (lf 990890333708189708) (lf 827429) (lf 827429)) (node (lf 141304359002337) (lf 1071933684510670860) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078370853) (lf 1144021520219095098) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 1080973872201596956) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127590605) (lf 15839158380) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326241) (lf 1062927584633339918) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 6493947549655459119124) (lf 1597573)) (node (lf 125906229502117) (lf 123158725222496) (lf 125906229502117) (lf 125906229502117)) (node (lf 647179) (lf 9150620974244193681436) (lf 647179) (lf 647179)) (node (lf 132507192058031) (lf 129754385449030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171595) (lf 3342701) (lf 120956614574106) (lf 1171595)) (node (lf 61027123601455) (lf 1135043454868357240) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101255881) (lf 8855446056262632734764) (lf 15101255881) (lf 15101255881)) (node (lf 7852564565) (lf 8191093033839028895752) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429659287) (lf 774702708119928856) (lf 8707863092075386617892) (lf 14429659287)) (node (lf 101716973625493) (lf 13423247412) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 9150621013826612281444) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023824991) (lf 8781316788803793485836) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 990878240020267148) (lf 878307491996762156) (lf 120952453726278) (lf 990878240020267148)) (node (lf 68723570860077) (lf 9371657643955939688476) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121016421) (lf 1112511163281424398) (lf 8121016421) (lf 8121016421)) (node (lf 9482770504547611443392) (lf 666610814203101198) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 73733) (lf 3260741) (lf 8781388850795878055956) (lf 73733)) (node (lf 15503515811) (lf 1008922877850550356) (lf 15503515811) (lf 15503515811)) (node (lf 129757137707148) (lf 9372080983420424912926) (lf 129757137707148) (lf 129757137707148)) (node (lf 70926084202545) (lf 1071977669606621276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 990876586591436826) (lf 9961593105863866925062)) (node (lf 1071961176664227982) (lf 102265050841116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008923978503880856) (lf 1026930678283665460) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2089207) (lf 8781442887394336833544) (lf 2089207) (lf 2089207))) (node (node (lf 12416393365) (lf 711654512359882780) (lf 15838576700) (lf 12416393365)) (node (lf 1466535) (lf 131954281152576) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 98415418064904) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 738667310071709708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365592731) (lf 954862086377865268) (lf 1071977664975962192) (lf 122608365592731)) (node (lf 4362592315) (lf 8264916049926136627228) (lf 4362592315) (lf 4362592315)) (node (lf 8255283307) (lf 1112479278249050138) (lf 8255283307) (lf 8255283307)) (node (lf 3178765) (lf 90169483231246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3293521) (lf 81368558567444) (lf 1543626759)) (node (lf 101716705222821) (lf 1135024763170685014) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839167571) (lf 8855446054063609479208) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541484) (lf 5460875831733246869512) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 10604339230) (lf 96768029491236) (lf 1220629)) (node (lf 11216124835161333661736) (lf 123155906297886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846151899) (lf 9371954901322555981888) (lf 16846151899) (lf 16846151899)) (node (lf 16980599019) (lf 8191345235418162102280) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618172539944263818) (lf 1144021518205829148) (lf 130856648556636) (lf 8043618172539944263818)) (node (lf 8120705081) (lf 131956428636256) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668572) (lf 1112479277309526028) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889525313) (lf 792710505600253964) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 6509797401) (lf 109963646165050) (lf 9445804952201567518828) (lf 6509797401)) (node (lf 12819226783) (lf 9297996768450533867548) (lf 12819226783) (lf 12819226783)) (node (lf 13429734148749317144620) (lf 491571) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326229) (lf 792711604440793102) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188972293469052932) (lf 3342685) (lf 8781650059574266019860) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 1035953267949748324) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 8486340038001930223660) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 666607516339306504) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 14362435670) (lf 990882084149493796) (lf 99516071190661)) (node (lf 1080969475564863656) (lf 98967589650476) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218715) (lf 1080990367828803686) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 639588118269378572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6241361941) (lf 810740301231980584) (lf 8191345257408394657840) (lf 6241361941)) (node (lf 11585104751533025091634) (lf 139654889193596) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134156258156770) (lf 1062947927746248716) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304358904001) (lf 1062926485121794060) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88253503491431971867082756) (lf 1008911878976176192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 8412670146501176623132) (lf 140750441922744) (lf 140750441922744)) (node (lf 9298240007368016167116) (lf 16577839214) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408175) (lf 999877188910710798) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 8707854072781503954958) (lf 90117)) (node (lf 99517145063587) (lf 1080969473014235200) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 9371909845535072895004) (lf 1859779) (lf 1859779)) (node (lf 9298240007367613317292) (lf 1062947930162167856) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 110512261243017) (lf 3342687) (lf 738675005982015514) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 1117018065000661092) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364884) (lf 8486367059599694495788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859763) (lf 6051225685288554807304) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957885309074) (lf 15302418532) (lf 1062939679261245476) (lf 7822230220957885309074)) (node (lf 417811) (lf 126455380754476) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 1135043458961997944) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 9445372553860781031436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 1008898684836642856) (lf 8781713125362212110384) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 8264852997332330070040) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1153057303689166860) (lf 1892455) (lf 1892455)) (node (lf 141304224686305) (lf 9445723834631716569100) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204363) (lf 3195197) (lf 8191048004439824875540) (lf 1204363)) (node (lf 8412526037914533249156) (lf 126457260564582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925325) (lf 9372062967922403770396) (lf 1925325) (lf 1925325)) (node (lf 1144046262788374702) (lf 120954265763920) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1206988890263601156) (lf 3391859) (lf 792718200839471130) (lf 1206988890263601156)) (node (lf 97318524477583) (lf 1144052856904466556) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711868569) (lf 9150611975841031946284) (lf 16711868569) (lf 16711868569)) (node (lf 16712114357) (lf 9127297032) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 1008889888743620632) (lf 11811733552) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 105565599039546) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862875) (lf 9150666050922397696102) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358985967) (lf 693631312455745548) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 6375596059) (lf 1080958477897957420) (lf 1062970465587003462) (lf 6375596059)) (node (lf 35738221912093) (lf 8264898035527627112476) (lf 35738221912093) (lf 35738221912093)) (node (lf 8121098341) (lf 806229005626982420) (lf 8121098341) (lf 8121098341)) (node (lf 3252619) (lf 8707529813608332689422) (lf 3252619) (lf 3252619)))) (node (node (node (lf 172037) (lf 3227975) (lf 9932767252) (lf 172037)) (node (lf 1384489) (lf 1117009265149542484) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 900815594260381736) (lf 6375989319) (lf 6375989319)) (node (lf 70926084186193) (lf 1112519965682810988) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 783713206178758790) (lf 3383707) (lf 990876586591518746) (lf 783713206178758790)) (node (lf 35737416622121) (lf 123155772080156) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376104027) (lf 9150611983537613340730) (lf 6376104027) (lf 6376104027)) (node (lf 17249018101) (lf 74772159971336) (lf 17249018101) (lf 17249018101))) (node (node (lf 85231410240267290920763402) (lf 864776899690758172) (lf 14898937926) (lf 85231410240267290920763402)) (node (lf 1368215) (lf 15302459492) (lf 1368215) (lf 1368215)) (node (lf 70925010329681) (lf 1062947927477813256) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841345) (lf 9445471633052583362572) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 999903581552459926) (lf 1026919680415924276) (lf 1071986461069115472) (lf 999903581552459926)) (node (lf 8523341883) (lf 900815593455075356) (lf 8523341883) (lf 8523341883)) (node (lf 15906726115) (lf 990890334647713818) (lf 15906726115) (lf 15906726115)) (node (lf 3326221) (lf 8191093037137563779086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062930883168223252) (lf 9597689991)) (node (lf 828759099802173604) (lf 1035951068926492768) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698569875) (lf 9150620980841263448104) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 639585917903945736) (lf 974965) (lf 974965))) (node (node (lf 83417800140907063963435012) (lf 13087637548) (lf 122056797306916) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 94569274638376) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810525) (lf 9372026958916594040896) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 8781650052977196253192) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378253) (lf 954849991749959710) (lf 140753327095916) (lf 1946378253)) (node (lf 12416622761) (lf 131956697071716) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 1112485874379390988) (lf 15504007331) (lf 15504007331)) (node (lf 70926084087873) (lf 76970512056332) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1297089473536049180) (lf 1026927929907249210) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 4362575921) (lf 9150449837458353291292) (lf 4362575921) (lf 4362575921)) (node (lf 139104127639725) (lf 2023494) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162395) (lf 8781442890692871716878) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3391797) (lf 8781650056275731136526) (lf 286727)) (node (lf 125906229436579) (lf 1135014321366990912) (lf 125906229436579) (lf 125906229436579)) (node (lf 178127595274244) (lf 9298167905236374257692) (lf 178127595274244) (lf 178127595274244)) (node (lf 69826572574767) (lf 129754385449020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7379454317793297612932) (lf 3391851) (lf 8707601877799440515098) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 1080990367493259366) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 9371810775139363586092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389599349) (lf 693629114774667272) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 16644137080) (lf 1062939679261327396) (lf 1237015)) (node (lf 1466515) (lf 139649520484396) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 9150666047623862812768) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606975724) (lf 6493920523659648335884) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506572230805) (lf 1080956278874701864) (lf 129749620408380) (lf 121506572230805)) (node (lf 35738222026797) (lf 6198817663272125448220) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143526567) (lf 9529876494) (lf 131407143526567) (lf 131407143526567)) (node (lf 141303956250817) (lf 8781713105571002810380) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6493992585651732906004) (lf 1597587)) (node (lf 6912548903) (lf 136352865214584) (lf 6912548903) (lf 6912548903)) (node (lf 1925339) (lf 9371720695450234617886) (lf 1925339) (lf 1925339)) (node (lf 7584211053) (lf 135805524607056) (lf 7584211053) (lf 7584211053))) (node (node (lf 774704907278172292) (lf 3252619) (lf 8707655920994969059354) (lf 774704907278172292)) (node (lf 131403519221903) (lf 105563317338136) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711852233) (lf 1117002670428586030) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 122054918258696) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677893641) (lf 1080947482781679640) (lf 129754184122416) (lf 1677893641)) (node (lf 93696104730989123072213014) (lf 131953878499386) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 122610245099679) (lf 9372081032898448162936) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 8191048000041778364428) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6375596047) (lf 1008901983371526190) (lf 1071978764487606342) (lf 6375596047)) (node (lf 68723570810909) (lf 9150341751067296202780) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361844068073572) (lf 135799618633748) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3547567) (lf 6493947546356924235790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 130851816718356) (lf 11074084997)) (node (lf 3288670245) (lf 1144030866671910996) (lf 3288670245) (lf 3288670245)) (node (lf 6375989263) (lf 1008916278968844328) (lf 6375989263) (lf 6375989263)) (node (lf 8657969201) (lf 76974940848136) (lf 8657969201) (lf 8657969201))) (node (node (lf 10134659219) (lf 3178881) (lf 1153006175592775706) (lf 10134659219)) (node (lf 62126769446957) (lf 136349911810076) (lf 62126769446957) (lf 62126769446957)) (node (lf 8255168603) (lf 1026930679088971840) (lf 8255168603) (lf 8255168603)) (node (lf 2056315) (lf 1071931485487415304) (lf 2056315) (lf 2056315))) (node (node (lf 87421711769747) (lf 1008892087766876188) (lf 14764703824) (lf 87421711769747)) (node (lf 1515577) (lf 16913072252) (lf 1515577) (lf 1515577)) (node (lf 6510321745) (lf 639588120886624268) (lf 6510321745) (lf 6510321745)) (node (lf 70927023743073) (lf 9395896332) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 2080612377) (lf 1116991672963498036) (lf 8781650099156684619868) (lf 2080612377)) (node (lf 12953575611) (lf 900818891990007836) (lf 12953575611) (lf 12953575611)) (node (lf 1126030764565946594) (lf 12013830180) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3260687) (lf 9529950222) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 999880487445594132) (lf 11208351879)) (node (lf 828759099802157192) (lf 1117015862219309152) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5704933397) (lf 6862999537914772619308) (lf 5704933397) (lf 5704933397)) (node (lf 2056437) (lf 8707502788712033533960) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 12483387450) (lf 792723699739787300) (lf 99516071190675)) (node (lf 132504104607917) (lf 105564391079976) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057693) (lf 1117009269243183188) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 9445804897225986129928) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 1035914785042776094) (lf 999895880608301104) (lf 33537051025429)) (node (lf 12953526425) (lf 131956831289446) (lf 12953526425) (lf 12953526425)) (node (lf 893029) (lf 98415686582284) (lf 893029) (lf 893029)) (node (lf 116061638501487749844697152) (lf 990868890010042380) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 11208532131) (lf 1116994971498381370) (lf 11208532131) (lf 11208532131)) (node (lf 8657575993) (lf 1008916278163537948) (lf 8657575993) (lf 8657575993)) (node (lf 139104396091597) (lf 14764703795) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178785) (lf 78070694854670) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 9445804900524521013262) (lf 1138821)) (node (lf 125906229469349) (lf 116561655914580) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646728) (lf 9150611967044938924060) (lf 1646728) (lf 1646728)) (node (lf 110621361578709332299202606) (lf 135804450734150) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 122891) (lf 3244397) (lf 10335256602) (lf 122891)) (node (lf 129753983254668) (lf 1135039060579942512) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 1117002670294368300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 6493992579054663139336) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 17046790270) (lf 8707854084876131860516) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 9372063005305799114848) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609204256988) (lf 8117234002149041668108) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990878240020267148) (lf 1144006673658003496) (lf 1062970465587003452) (lf 990878240020267148)) (node (lf 33539064504349) (lf 8264852999531353325596) (lf 33539064504349) (lf 33539064504349)) (node (lf 135255904018598) (lf 98415820800014) (lf 135255904018598) (lf 135255904018598)) (node (lf 9482770506747171700928) (lf 6051198666989325418510) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8117306064141126238228) (lf 872488965)) (node (lf 11342766215) (lf 139651400097918) (lf 11342766215) (lf 11342766215)) (node (lf 15906611405) (lf 9298167906335885885470) (lf 15906611405) (lf 15906611405)) (node (lf 7584211025) (lf 999920075568562268) (lf 7584211025) (lf 7584211025))) (node (node (lf 7527046286980775231620) (lf 3506553) (lf 1062934181703024666) (lf 7527046286980775231620)) (node (lf 1071961176731410598) (lf 92369446043676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16711950489) (lf 8855301945472603127860) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 8117360100739585015816) (lf 974951) (lf 974951))) (node (node (lf 10268893321) (lf 1135014318682636312) (lf 655420) (lf 10268893321)) (node (lf 1515671) (lf 123158187999296) (lf 1515671) (lf 1515671)) (node (lf 1008928926708973726) (lf 9127223304) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106302) (lf 90169349013516) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218076311) (lf 864790093830291508) (lf 1153052355081388102) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 7084324429206577840156) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925227) (lf 999897533499818004) (lf 1925227) (lf 1925227)) (node (lf 3227913) (lf 8707556835206096961550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8191147083631627206676) (lf 1105927)) (node (lf 97318121824421) (lf 1035945571368353878) (lf 97318121824421) (lf 97318121824421)) (node (lf 184725470322766) (lf 1117002670025932840) (lf 184725470322766) (lf 184725470322766)) (node (lf 132507192107185) (lf 8707493781512778776584) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 13087473688) (lf 8707863086577828479002) (lf 14161207443)) (node (lf 11216124826914795126824) (lf 102265185058846) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846135515) (lf 8855446067257749012544) (lf 16846135515) (lf 16846135515)) (node (lf 8389615675) (lf 1062924286098538504) (lf 8389615675) (lf 8389615675))) (node (node (lf 120409073901723) (lf 1080949681804935196) (lf 17180917840) (lf 120409073901723)) (node (lf 8120639541) (lf 123159664394326) (lf 8120639541) (lf 8120639541)) (node (lf 141302345490653) (lf 806229005090111500) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 130851279847436) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6509813785) (lf 1144013270727770164) (lf 9445804943405474496604) (lf 6509813785)) (node (lf 12819325103) (lf 900822190524940316) (lf 12819325103) (lf 12819325103)) (node (lf 62129722662957) (lf 11811577904) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195157) (lf 122055320911886) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188972292462395396) (lf 3244381) (lf 8707854076080038838292) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 1144037459983581280) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879316) (lf 9297969755648862617644) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056439) (lf 6051198663690790535176) (lf 2056439) (lf 2056439))) (node (node (lf 86321931657349) (lf 1638539) (lf 8781442902787499622436) (lf 86321931657349)) (node (lf 1080961229026328744) (lf 131952670539816) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861148) (lf 1080989268317175908) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492541) (lf 6493893502061884063756) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569883) (lf 1144001176099864606) (lf 999895880608383024) (lf 51131384569883)) (node (lf 16711622809) (lf 139654083887216) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 1112510063635562508) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002305) (lf 1152998479011299340) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528357437477) (lf 109964048818240) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 1117002669220626460) (lf 141300197695665) (lf 141300197695665)) (node (lf 139104127590573) (lf 16577822828) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195173) (lf 1071934784022298638) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 693635710502256660) (lf 1138823)) (node (lf 125906229436549) (lf 123158725681248) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 9150666010240467468316) (lf 876635) (lf 876635)) (node (lf 140203907735727) (lf 130853897093190) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269899) (lf 3285391) (lf 122056126218266) (lf 1269899)) (node (lf 61026184060943) (lf 1135043458626453624) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711950551) (lf 9150593961442522431532) (lf 16711950551) (lf 16711950551)) (node (lf 7852433461) (lf 8707601867903835865096) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 864774700667502616) (lf 8781713118765142343716) (lf 10671546515)) (node (lf 134702322458773) (lf 123157382692916) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418591) (lf 9298194966416557129828) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023726687) (lf 9445399575458545303564) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 120956816359564) (lf 1008900883859898412) (lf 122052099571782) (lf 120956816359564)) (node (lf 68723570860061) (lf 6862945485923151052828) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040425) (lf 1062927584633184270) (lf 6913040425) (lf 6913040425)) (node (lf 9482761497348356702400) (lf 666610814874189838) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 9445471637450629873684) (lf 1409392645)) (node (lf 11745419399) (lf 1026937272601968724) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 7084324435803647606824) (lf 5436465223) (lf 5436465223)) (node (lf 62129856716849) (lf 1153042462899437660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 999883785980395546) (lf 9961593105864873598986)) (node (lf 1450033) (lf 105563585773596) (lf 1450033) (lf 1450033)) (node (lf 1117015867253227672) (lf 8855301948771138011194) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2023655) (lf 74771488800776) (lf 2023655) (lf 2023655))) (node (node (lf 12416393353) (lf 756690508633669660) (lf 15972810812) (lf 12416393353)) (node (lf 1466519) (lf 136352327729216) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 135798813409288) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8117306059743079727116) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 963869285632622644) (lf 1153042459476590672) (lf 122606218043535)) (node (lf 4362592303) (lf 8412490002516081475612) (lf 4362592303) (lf 4362592303)) (node (lf 7449960547) (lf 10335182874) (lf 7449960547) (lf 7449960547)) (node (lf 3195149) (lf 6493992582353198022670) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 990873288056471572) (lf 2617368583)) (node (lf 97318121808009) (lf 1135024766928781398) (lf 97318121808009) (lf 97318121808009)) (node (lf 6107619411) (lf 8486529186987256873000) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990128) (lf 5682236760618164142088) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004497941) (lf 13087522846) (lf 11006345252) (lf 29139004497941)) (node (lf 97318524526761) (lf 125354929586206) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070875) (lf 9298185939426093072448) (lf 14967070875) (lf 14967070875)) (node (lf 16980599003) (lf 8707854069482969071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 756691608145297438) (lf 140752253354076) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 136354475212896) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 9395658764) (lf 6913040483) (lf 6913040483)) (node (lf 70926889394241) (lf 8117360102938608271372) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092317) (lf 109964250529850) (lf 6510092317) (lf 6510092317)) (node (lf 17114325167) (lf 900825489059872796) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314407980) (lf 1466428) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375385) (lf 792711605111881742) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92919001325703) (lf 3162463) (lf 8781713109969049321492) (lf 92919001325703)) (node (lf 33538124849165) (lf 1035953271707844708) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482325) (lf 9150422824656682041388) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 666607517010395144) (lf 2056419) (lf 2056419))) (node (node (lf 117110136316053) (lf 14362894422) (lf 1062939679261163556) (lf 117110136316053)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 1117019164847833190) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 8117206980551277395980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 837761898996252712) (lf 8707854091473201627184) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 5829873772398985314328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 129757741858980) (lf 1112518859728715788) (lf 129757741858980) (lf 129757741858980)) (node (lf 141304358772929) (lf 1071933684510752780) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922736) (lf 9150539909450900865052) (lf 140750441922736) (lf 140750441922736)) (node (lf 9298240007368016167084) (lf 17181335680) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440943) (lf 1062927584633421838) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 8781641049076476379150) (lf 155653)) (node (lf 125905424130211) (lf 1116998270033264704) (lf 125905424130211) (lf 125905424130211)) (node (lf 21744091220) (lf 8412724189696705167388) (lf 21744091220) (lf 21744091220)) (node (lf 1957999) (lf 120958292295740) (lf 1957999) (lf 1957999))) (node (node (lf 756688309476966532) (lf 3514795) (lf 738675006653104154) (lf 756688309476966532)) (node (lf 97318390243469) (lf 1135032459752079460) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8855301941074556616748) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 84671522357256) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 15436636262) (lf 1071946878650204196) (lf 7822230218758660702340)) (node (lf 1482931) (lf 131952938975276) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 1144050658216755320) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719069) (lf 5682263784414951669772) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569877) (lf 1008913530189774888) (lf 9445795912016963928112) (lf 51131384569877)) (node (lf 137451504287898) (lf 8265006119719660945432) (lf 137451504287898) (lf 137451504287898)) (node (lf 6913024071) (lf 806225706689396750) (lf 6913024071) (lf 6913024071)) (node (lf 141304224686273) (lf 8707863078881247084556) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335435) (lf 3277117) (lf 8707556838504631844884) (lf 1335435)) (node (lf 8412526040113556504708) (lf 131954818244720) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679499) (lf 9372080982320913285148) (lf 1679499) (lf 1679499)) (node (lf 1144046262788341934) (lf 129749620490291) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1206988891270258698) (lf 3424627) (lf 792718202181648410) (lf 1206988891270258698)) (node (lf 131403519221927) (lf 85772107743256) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101239497) (lf 8855473077860397006892) (lf 15101239497) (lf 15101239497)) (node (lf 16980549861) (lf 9127378952) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 11811815472) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 13423296570) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 9298276037806919712880) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358985951) (lf 693631313126834188) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2080563215) (lf 1116987274916986924) (lf 1071977664975962182) (lf 2080563215)) (node (lf 68723839311917) (lf 8412471988117571960860) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584129065) (lf 9932529684) (lf 7584129065) (lf 7584129065)) (node (lf 3318163) (lf 8781316789903305113614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 3342663) (lf 120956211920916) (lf 303109)) (node (lf 3288670247) (lf 1135023663659057236) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 9297996775047603634216) (lf 7449731143) (lf 7449731143)) (node (lf 70926084186161) (lf 1153057310265835630) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1204243) (lf 3408255) (lf 999883785980477466) (lf 1204243)) (node (lf 62125695688745) (lf 125354795368476) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241869907) (lf 9298185936127558189114) (lf 6241869907) (lf 6241869907)) (node (lf 16712114361) (lf 990866690986786824) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590831888008332066826) (lf 878307490923020316) (lf 15838576710) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 15436677222) (lf 2023591) (lf 2023591)) (node (lf 6510338129) (lf 1153057303420731400) (lf 6510338129) (lf 6510338129)) (node (lf 70927023808625) (lf 96766418878476) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 999903581552459918) (lf 1035926879670681652) (lf 1153051255569743952) (lf 999903581552459918)) (node (lf 4228243487) (lf 8412499009715336232988) (lf 4228243487) (lf 4228243487)) (node (lf 16846266603) (lf 999897533902471194) (lf 16846266603) (lf 16846266603)) (node (lf 3162383) (lf 8707601871202370748430) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 1071938082557181972) (lf 10134560903)) (node (lf 792726454291169416) (lf 1035951072684589152) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8043744303020015894674) (lf 9298194933431208296488) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007699) (lf 639585919246123016) (lf 1007699) (lf 1007699))) (node (node (lf 83418980732527781374738436) (lf 11678081070) (lf 129753378816036) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 95668786282536) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725718605909) (lf 9298276011418640646208) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250171) (lf 9445732839631948070920) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093878299) (lf 963857191004717086) (lf 140753461313646) (lf 4093878299)) (node (lf 12416622745) (lf 136354743648356) (lf 12416622745) (lf 12416622745)) (node (lf 8634112179769926238370) (lf 135799081762828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 116061638510497148659695712) (lf 990868890009960460) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1297089473536049176) (lf 1035930178205564986) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 70922862567473) (lf 9298023790048298139676) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 655411) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195163) (lf 78070023684110) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 9445732842930482954254) (lf 286739)) (node (lf 99517413531813) (lf 1144019867797536832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468229559387799623) (lf 9371954881531346681884) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 69826438291503) (lf 12013142086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 900812294652502150) (lf 3441003) (lf 8781388854094412939290) (lf 900812294652502150)) (node (lf 96768634421388) (lf 1117024658312331376) (lf 96768634421388) (lf 96768634421388)) (node (lf 12618104419007622332438) (lf 1026930677746794540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 8117261021547782684680) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 16644595832) (lf 1071946878650286116) (lf 2080579607)) (node (lf 1482805) (lf 105564793733166) (lf 1482805) (lf 1482805)) (node (lf 9298154428528259072156) (lf 9298240000213807661152) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153060609606975708) (lf 666609714691473420) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230797) (lf 1080971124227833896) (lf 130849266253884) (lf 121506572230797)) (node (lf 35738222026781) (lf 6346391615862070296604) (lf 35738222026781) (lf 35738222026781)) (node (lf 135255904018658) (lf 12013649934) (lf 135255904018658) (lf 135255904018658)) (node (lf 141303956119745) (lf 9445795892225754628108) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597603) (lf 3375425) (lf 738671706776043540) (lf 1597603)) (node (lf 6912598055) (lf 138551888011388) (lf 6912598055) (lf 6912598055)) (node (lf 1794187) (lf 9371783745845017919518) (lf 1794187) (lf 1794187)) (node (lf 62129856946257) (lf 135805658841168) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918820095354028164) (lf 3375481) (lf 8781442897289941483546) (lf 918820095354028164)) (node (lf 131403384938639) (lf 13423018008) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295834777) (lf 7084387492795500675124) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 129751499767816) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 1080971123154092056) (lf 130853695766576) (lf 10330428896601853558792)) (node (lf 1515699) (lf 136351925076026) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 806221308240166920) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 8707556834106585333772) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6375858207) (lf 1008913530592428078) (lf 1153043558988234822) (lf 6375858207)) (node (lf 68723570745373) (lf 9297915703657241051164) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621357445350457384) (lf 98416223371284) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3383707) (lf 693632411967373326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 140747421515796) (lf 10000375941)) (node (lf 2751766537) (lf 1008923973604081750) (lf 2751766537) (lf 2751766537)) (node (lf 7449731087) (lf 1026930677478359080) (lf 7449731087) (lf 7449731087)) (node (lf 7583965233) (lf 630578719320277000) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094675) (lf 3211649) (lf 8191345245313766752282) (lf 10403094675)) (node (lf 62126769446953) (lf 138548935098396) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087579) (lf 1080973874617516096) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 1152996279988043784) (lf 8523849851) (lf 8523849851))) (node (node (lf 102815008792731) (lf 1026906486276390940) (lf 14898937936) (lf 102815008792731)) (node (lf 4362543157) (lf 17047289982) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 1112467182681440268) (lf 8657838173) (lf 8657838173)) (node (lf 70927023743041) (lf 120955675049996) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 4362330141) (lf 1116999922052169780) (lf 9445732885811436437596) (lf 4362330141)) (node (lf 12953575599) (lf 8264952078723155656732) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 98417297113124) (lf 1941613) (lf 1941613)) (node (lf 3293455) (lf 9530032142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 747680011046158471) (lf 3539287) (lf 1062930883168305172) (lf 747680011046158471)) (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 7852499029) (lf 7084360466799689891884) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 8781289765007005958152) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 13087752250) (lf 8117360116132747804708) (lf 99516339626131)) (node (lf 132504104607913) (lf 13423149096) (lf 132504104607913) (lf 132504104607913)) (node (lf 68725718556701) (lf 1035951073020133472) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607261) (lf 5460875833932270125068) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 51129237069845) (lf 1080950781316562974) (lf 1062946276331012144) (lf 51129237069845)) (node (lf 16711688377) (lf 136354877866086) (lf 16711688377) (lf 16711688377)) (node (lf 7315693605) (lf 76973800554508) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002361) (lf 999876089399001100) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15235063971) (lf 1135009370007896122) (lf 15235063971) (lf 15235063971)) (node (lf 8657575985) (lf 1026930676673052700) (lf 8657575985) (lf 8657575985)) (node (lf 139104396091565) (lf 14765416540) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211553) (lf 990869989521670158) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 6051225691885624573972) (lf 1204357)) (node (lf 125905424130181) (lf 117661167083606) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 9298185919634883772444) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 122057803939910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 3260781) (lf 10335338522) (lf 221195)) (node (lf 1062946280693858444) (lf 1144046256076603504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150857) (lf 8265105209906579554348) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 738665109706276872) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 17047249022) (lf 8781641061171104284708) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 102266661453876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001951) (lf 9372081019704308629600) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8191020978444014092300) (lf 2089087) (lf 2089087))) (node (node (lf 120956816408724) (lf 810742500255236140) (lf 1071977664975962172) (lf 120956816408724)) (node (lf 68723570860085) (lf 8412426952121298173980) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365720846502) (lf 135799216144398) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770506747171569856) (lf 81373390077966) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8191093040436098662420) (lf 1409359877)) (node (lf 15503532199) (lf 963886877818667092) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 9371954882630858309662) (lf 14832738445) (lf 14832738445)) (node (lf 7584210993) (lf 1062970470351863900) (lf 7584210993) (lf 7584210993))) (node (node (lf 1171471) (lf 3539321) (lf 1071941381091983386) (lf 1171471)) (node (lf 1071953480082833550) (lf 94568469331996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711753881) (lf 9298023803242437673012) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 8191147077034557440008) (lf 974935) (lf 974935))) (node (node (lf 101715094446217) (lf 1143997877564981272) (lf 14764703804) (lf 101715094446217)) (node (lf 2023609) (lf 125357211287616) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479582) (lf 12013600776) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099733975230) (lf 738667308729532428) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014032031887) (lf 109963243511860) (lf 999920069864292432) (lf 105014032031887)) (node (lf 95509714830349899516968988) (lf 900814493943431196) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7449976939) (lf 1062947928283119636) (lf 7449976939) (lf 7449976939)) (node (lf 3260681) (lf 8781343811501069385742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 8707655917696434176020) (lf 1006706695)) (node (lf 92919941079177) (lf 1080981567642140758) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 1135017068535447592) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419363505) (lf 8781280757807751200776) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 10470121500) (lf 9445732849527552720922) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 105563719991326) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832853147) (lf 9150593972437638709312) (lf 14832853147) (lf 14832853147)) (node (lf 8523833403) (lf 1071931485487497224) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 1116978478823964700) (lf 122060555403356) (lf 6862900449933387776138)) (node (lf 4362543145) (lf 139652339056726) (lf 4362543145) (lf 4362543145)) (node (lf 17248821471) (lf 1112473779751305228) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590849) (lf 140746884644876) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6510092319) (lf 1144021519816441908) (lf 8781713150650979549278) (lf 6510092319)) (node (lf 12819325087) (lf 8412553052910864777244) (lf 12819325087) (lf 12819325087)) (node (lf 68726792429613) (lf 12013928496) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227925) (lf 129751902421006) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 8781641052375011262484) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 1144037463741677664) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832804051) (lf 7084387488397454164012) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 81372987424776) (lf 2023651) (lf 2023651))) (node (node (lf 99516339658901) (lf 1638595) (lf 90164651589668) (lf 99516339658901)) (node (lf 1080969475564880044) (lf 136350717116456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492372788973043740) (lf 1117018065336205412) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889361469) (lf 639588116927201292) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1946329101) (lf 1144021518340046878) (lf 1062946276331094064) (lf 1946329101)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 130307497681061) (lf 999897532962947084) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 990868890010124300) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528894308389) (lf 954868683447631936) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115624272048) (lf 1135017067730141212) (lf 106115624272048) (lf 106115624272048)) (node (lf 130307497500845) (lf 15972810803) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309861) (lf 1152999578522927118) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 693635711173345300) (lf 1204359)) (node (lf 6641602578041397330052) (lf 125357748478052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1486246157188972554) (lf 9298239962830412316700) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203773452463) (lf 140749501890630) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 3309935) (lf 129752707727386) (lf 1155085)) (node (lf 61027123585039) (lf 1144050654123114616) (lf 61027123585039) (lf 61027123585039)) (node (lf 15101255833) (lf 9298167914032467279916) (lf 15101255833) (lf 15101255833)) (node (lf 16980582645) (lf 8781388844198808289288) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 109961364463640) (lf 9445795905419894161444) (lf 14429642899)) (node (lf 828761849185206420) (lf 125356405981236) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105784551419033653416149022) (lf 9371981942711529554020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302559) (lf 1026915282369413164) (lf 129749620490310) (lf 1302559)) (node (lf 35738221977645) (lf 900812294920142876) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121098343) (lf 1062927585371848718) (lf 8121098343) (lf 8121098343)) (node (lf 3162371) (lf 666610815545278478) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 96766955749396) (lf 2483134469)) (node (lf 15503581351) (lf 1035944471856726100) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 900814494748737576) (lf 6376005711) (lf 6376005711)) (node (lf 8657969261) (lf 1062971569863491678) (lf 8657969261) (lf 8657969261))) (node (node (lf 86871016292486) (lf 3416479) (lf 1062934181703106586) (lf 86871016292486)) (node (lf 26941189365801) (lf 13423050780) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867253129368) (lf 9298023806540972556346) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2023639) (lf 990866690986704904) (lf 2023639) (lf 2023639))) (node (node (lf 828746454143238280) (lf 774704907143184412) (lf 17180917820) (lf 828746454143238280)) (node (lf 1564839) (lf 138551351017536) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 74774777298952) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8191093036038052151308) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122608365592719) (lf 963877534721294388) (lf 1062971565098647632) (lf 122608365592719)) (node (lf 4362592287) (lf 8486276978811053899804) (lf 4362592287) (lf 4362592287)) (node (lf 8255299691) (lf 12013748250) (lf 8255299691) (lf 8255299691)) (node (lf 3244301) (lf 738668408912248846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 1062930883168141332) (lf 4764852231)) (node (lf 101716168319113) (lf 1144031962425442390) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 8855464068462118993960) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 6051171642093026263048) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46731190542357) (lf 11275427880) (lf 11006427172) (lf 46731190542357)) (node (lf 106114751783085) (lf 131951999451166) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569883) (lf 8855473088855513284672) (lf 14698569883) (lf 14698569883)) (node (lf 16980598971) (lf 8781641045777941495816) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539877081226) (lf 837756401438113822) (lf 129757271130206) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 138553498501216) (lf 8120639529) (lf 8120639529)) (node (lf 15504023779) (lf 12013633548) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 8191147079233580695564) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 6510092313) (lf 963872584167505978) (lf 6510092313) (lf 6510092313)) (node (lf 17114325151) (lf 7896071240443822080028) (lf 17114325151) (lf 17114325151)) (node (lf 13429788191944845590572) (lf 2023484) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408153) (lf 8117360104038119899150) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3211615) (lf 90170288537626) (lf 110511187370119)) (node (lf 59927477723173) (lf 1080989264223535204) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832803989) (lf 9297996777246626889772) (lf 14832803989) (lf 14832803989)) (node (lf 2056403) (lf 8117233999950018412552) (lf 2056403) (lf 2056403))) (node (node (lf 117110136348821) (lf 15033524320) (lf 1071946878650122276) (lf 117110136348821)) (node (lf 434227) (lf 105564659515436) (lf 434227) (lf 434227)) (node (lf 123709890928797) (lf 1117024662405972080) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768237) (lf 8190993956846249820172) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361933) (lf 864783496760524840) (lf 8781641067768174051376) (lf 6241361933)) (node (lf 11585104751532957909018) (lf 6346382606463792283672) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155788370084) (lf 1071955127001006092) (lf 134155788370084) (lf 134155788370084)) (node (lf 141304224751857) (lf 1152998479011381260) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 88255274414894044026257412) (lf 1026926277485690944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119024) (lf 8265105201110486532124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8855504637150434525356) (lf 135801497845808) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457327) (lf 1071934784022380558) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 9445723835731228196878) (lf 90119)) (node (lf 99517413499043) (lf 1116999922857476160) (lf 99517413499043) (lf 99517413499043)) (node (lf 21743960068) (lf 8855446047466539712540) (lf 21743960068) (lf 21743960068)) (node (lf 69826572574827) (lf 135804450734140) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 900803497552822404) (lf 3228009) (lf 8117306067439661121562) (lf 900803497552822404)) (node (lf 130304007577765) (lf 1144039659006836836) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470535) (lf 9150449846254446313516) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 6493947543058389352456) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 16107266160) (lf 990882084149657636) (lf 7822230220957683957892)) (node (lf 1532083) (lf 136350985551916) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 9298185957018279116896) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 6051198665889813790732) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 1026913083346157608) (lf 120952453644348) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 9371810764144247308312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7449927751) (lf 693632411363393550) (lf 7449927751) (lf 7449927751)) (node (lf 141304224555201) (lf 8781650055176219508748) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597579) (lf 3309885) (lf 8781343814799604269076) (lf 1597579)) (node (lf 8412526040113757855876) (lf 131954818703472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794243) (lf 7895981169550786134046) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983726) (lf 129754385449040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887652997285959254020) (lf 3506547) (lf 8117360110635189665818) (lf 9887652997285959254020)) (node (lf 105015240155279) (lf 86871619387416) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711950549) (lf 9372026947921477763116) (lf 16711950549) (lf 16711950549)) (node (lf 16980549845) (lf 9127460872) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 1026904287253135384) (lf 120958090969136) (lf 1253401)) (node (lf 516153) (lf 123157785346106) (lf 516153) (lf 516153)) (node (lf 140202833862871) (lf 9372063014101892137072) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887647) (lf 693631313797922828) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6375596055) (lf 1144008872681259052) (lf 1153042459476590662) (lf 6375596055)) (node (lf 33538661785629) (lf 8486258964412544385052) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120999977) (lf 12013699092) (lf 8120999977) (lf 8120999977)) (node (lf 3416479) (lf 6051225688587089690638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 122055723565076) (lf 9463472261)) (node (lf 2751782921) (lf 1135023667417153620) (lf 2751782921) (lf 2751782921)) (node (lf 5302181903) (lf 8412580081105698816040) (lf 5302181903) (lf 5302181903)) (node (lf 62129722499121) (lf 5239505895649074839560) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 3506559) (lf 1062934181703188506) (lf 1812111379)) (node (lf 62126769446959) (lf 126454307012636) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 9298194943326812946490) (lf 6241869851) (lf 6241869851)) (node (lf 17249018041) (lf 999873890375745544) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590957989897477251082) (lf 109961632899100) (lf 15972810822) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 16107765872) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 639588116323221516) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 9395732492) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 999903581552427150) (lf 1080962875944468532) (lf 1153052355081388112) (lf 999903581552427150)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 16040943843) (lf 1062947928685772826) (lf 16040943843) (lf 16040943843)) (node (lf 3211535) (lf 9445471634152094990350) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 1153002877057810452) (lf 11208302727)) (node (lf 828755251310133384) (lf 1080987065200279648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1744981) (lf 9371981909726180720680) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8117206978352254140424) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840616371656237060) (lf 13087653934) (lf 130852890460196) (lf 83418980840616371656237060)) (node (lf 106114751766697) (lf 98967321215016) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 9372062987713613070400) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 8781713103371979554824) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241361947) (lf 1008893187278503966) (lf 96762392526896) (lf 6241361947)) (node (lf 16711622837) (lf 138553766936676) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 98415686500364) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148659564608) (lf 1071933684510588940) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1297089473536032792) (lf 1080966174479351866) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575997) (lf 9371810766343270563868) (lf 8657575997) (lf 8657575997)) (node (lf 132507057823949) (lf 1466448) (lf 132507057823949) (lf 132507057823949)) (node (lf 3277083) (lf 990869989521588238) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 9518673074317735018500) (lf 3506485) (lf 8781713106670514438158) (lf 9518673074317735018500)) (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468220762757849094) (lf 8486529180390187106332) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 110621361578709332567834702) (lf 16576544838) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 900812294652502148) (lf 3178861) (lf 9445471640749164757018) (lf 900812294652502148)) (node (lf 129754184655012) (lf 1117024662070427760) (lf 129754184655012) (lf 129754184655012)) (node (lf 14967038163) (lf 1035937877001551916) (lf 14967038163) (lf 14967038163)) (node (lf 8121131093) (lf 8707556831907562078216) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 16912572540) (lf 1153011673150914596) (lf 5838675991)) (node (lf 33538661720085) (lf 13423198254) (lf 33538661720085) (lf 33538661720085)) (node (lf 9298167940976408625308) (lf 9372026976508780085344) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609606910172) (lf 666609715362562060) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 140746078863420) (lf 121506572181645)) (node (lf 68723839311931) (lf 7084261378811794538524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720846502) (lf 98415820718094) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141303419248833) (lf 9445804899425009385484) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 738671707447132180) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 138551888470140) (lf 11342766243) (lf 11342766243)) (node (lf 1925259) (lf 8265006123018195828766) (lf 1925259) (lf 1925259)) (node (lf 62129856946225) (lf 140746078945331) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 3408249) (lf 84667093450778) (lf 918828891447050372)) (node (lf 131404458745999) (lf 125354526933016) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711950537) (lf 9297996781644673400884) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 130851011411976) (lf 991351) (lf 991351))) (node (node (lf 84122774184073) (lf 1116976279800709144) (lf 140749300564016) (lf 84122774184073)) (node (lf 1564857) (lf 138550948364346) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 806225706286743560) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 8781343810401557757964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52228882915343) (lf 1035923581135798318) (lf 1071986461069115462) (lf 52228882915343)) (node (lf 95507501207548606221221916) (lf 6641602571436743295004) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1621361844068073512) (lf 135799618797588) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3178761) (lf 693632412638461966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 792714903646765076) (lf 11074117765)) (node (lf 3825606697) (lf 1008923977362178134) (lf 3825606697) (lf 3825606697)) (node (lf 1513271053890756686) (lf 1035937876733116456) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926083956785) (lf 630578719991365640) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14161191059) (lf 3309953) (lf 8707854079378573721626) (lf 14161191059)) (node (lf 11215908654132681343016) (lf 139648446742556) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967087323) (lf 1135017070146060352) (lf 14967087323) (lf 14967087323)) (node (lf 8389615723) (lf 990866690986868744) (lf 8389615723) (lf 8389615723))) (node (node (lf 120407194837147) (lf 1026927927893983260) (lf 15838576720) (lf 120407194837147)) (node (lf 3825639465) (lf 123159530176596) (lf 3825639465) (lf 3825639465)) (node (lf 8657838161) (lf 806225706555179020) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 122055186694156) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6509813789) (lf 1135006071473012788) (lf 8781713149551467921500) (lf 6509813789)) (node (lf 12953575583) (lf 9297969746852769595420) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930667) (lf 135800692457508) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326223) (lf 9530114062) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3178845) (lf 1071938082557263892) (lf 1122313)) (node (lf 33538393350181) (lf 1135030260728823904) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241820693) (lf 900818893063749676) (lf 6241820693) (lf 6241820693)) (node (lf 2007251) (lf 9445372551661757775880) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 12886040640) (lf 8191147092427720228900) (lf 117108525670547)) (node (lf 864788446912544936) (lf 125355600674856) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861204) (lf 1117015866312949856) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727731888189) (lf 6051171644292049518604) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 33537051025421) (lf 1116979578335592478) (lf 1071953475719970864) (lf 33537051025421)) (node (lf 12416524441) (lf 136355548954736) (lf 12416524441) (lf 12416524441)) (node (lf 958565) (lf 135799081926668) (lf 958565) (lf 958565)) (node (lf 141304359002353) (lf 1062926485121712140) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351717) (lf 1144016569262653498) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 1035937875927810076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057627309) (lf 14899634270) (lf 132507057627309) (lf 132507057627309)) (node (lf 3277089) (lf 999877188910628878) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 84672327663636) (lf 1335429)) (node (lf 99517413499013) (lf 117661167542358) (lf 99517413499013) (lf 99517413499013)) (node (lf 876623) (lf 8855473069064303984668) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 135804584968262) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155211) (lf 3309933) (lf 10335420442) (lf 1155211)) (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 9371909854331165917228) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 8117306057544056471560) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 756688309610414104) (lf 9445723847825856102436) (lf 10268893319)) (node (lf 93091568007182266614972436) (lf 105565196386356) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 8855473108646722584676) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023825007) (lf 8707529812508821061644) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 120956816408716) (lf 864785695783780396) (lf 1071986461069115452) (lf 120956816408716)) (node (lf 33539064438813) (lf 9150296715071022415900) (lf 33539064438813) (lf 33539064438813)) (node (lf 7584145509) (lf 1112510063769780238) (lf 7584145509) (lf 7584145509)) (node (lf 9482770506746634698944) (lf 6493920524759159963662) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 8707601874500905631764) (lf 2483101701)) (node (lf 11745419427) (lf 1008922874092453972) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 9372026940224896368670) (lf 15906480269) (lf 15906480269)) (node (lf 70926084202577) (lf 1112518865097424988) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 84667764621338) (lf 9961593097067773902854)) (node (lf 1071961176731410574) (lf 98966515908636) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1117015867253227720) (lf 9371810779537410097204) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2040055) (lf 8707655911099364409352) (lf 2040055) (lf 2040055))) (node (node (lf 10268876937) (lf 1144021517937393688) (lf 14898937916) (lf 10268876937)) (node (lf 1564851) (lf 126456722931776) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 74770817638408) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881518900173848766) (lf 738667309400621068) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076303) (lf 109964250480692) (lf 1062970465587003472) (lf 122606218076303)) (node (lf 1564735) (lf 7822194192156302082076) (lf 1564735) (lf 1564735)) (node (lf 7315742819) (lf 1112518860265586708) (lf 7315742819) (lf 7315742819)) (node (lf 3326217) (lf 9445426598155821203470) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 8781442893991406600212) (lf 4764803079)) (node (lf 97318121824393) (lf 1080981571400237142) (lf 97318121824393) (lf 97318121824393)) (node (lf 184725470445649) (lf 1144024267790204968) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419347121) (lf 9445363544462503018504) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 8781713113267584204826) (lf 7748434236364146507923)) (node (lf 11216124835161333678120) (lf 117658348077086) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967070931) (lf 9298167925027583557696) (lf 14967070931) (lf 14967070931)) (node (lf 17114833147) (lf 1152996279988125704) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043492070650799079562) (lf 1144000076588236828) (lf 129757136912476) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 125359358771296) (lf 4362543129) (lf 4362543129)) (node (lf 17248821469) (lf 806234502648332300) (lf 17248821469) (lf 17248821469)) (node (lf 70926889525345) (lf 792710504929165324) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 4362313753) (lf 864793392365174842) (lf 9445804944504986124382) (lf 4362313753)) (node (lf 17114325179) (lf 9150422815860589019164) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314408036) (lf 16577331248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277077) (lf 130851414065166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188972293469052934) (lf 3293533) (lf 8707863083279293595668) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 1035953265466703883) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916693) (lf 900822191598682156) (lf 14295916693) (lf 14295916693)) (node (lf 2023635) (lf 6493920521460625080328) (lf 2023635) (lf 2023635))) (node (node (lf 117108525703317) (lf 14228676692) (lf 90165322678308) (lf 117108525703317)) (node (lf 1080969475564880040) (lf 138549740404776) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441811996) (lf 1135032463845720164) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68726792364093) (lf 639588117598289932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4093878293) (lf 774711504212951080) (lf 1071953475720052784) (lf 4093878293)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (node (lf 134706081079461) (lf 1112511163147206668) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304358904033) (lf 999876089399083020) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 55528894341157) (lf 963875882702389312) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 8265096193911231774748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127393965) (lf 15973376110) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522861) (lf 990869989521752078) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 693635711844433940) (lf 1335431)) (node (lf 8412526040113757855906) (lf 125357748936804) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679555) (lf 9372026939125384740892) (lf 1679555) (lf 1679555)) (node (lf 1144046262788374758) (lf 140754065293382) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 24740957888517) (lf 3482023) (lf 130852219371546) (lf 24740957888517)) (node (lf 11142328850567662002214) (lf 1144050657881211000) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16711868617) (lf 9371954890327439704108) (lf 16711868617) (lf 16711868617)) (node (lf 16712114405) (lf 9445471630853560107016) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 109964250251288) (lf 9445804912619148918820) (lf 10671546503)) (node (lf 1098979476296319140) (lf 131953475846196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664121374) (lf 9150666049822886068324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 84671790792716) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2080595991) (lf 1026927928967725100) (lf 130849266335814) (lf 2080595991)) (node (lf 35738221977629) (lf 7822176177757792567324) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584145449) (lf 1071934784626606094) (lf 7584145449) (lf 7584145449)) (node (lf 3195139) (lf 8117234003248553295886) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3162439) (lf 9932603412) (lf 106501)) (node (lf 15503515783) (lf 1080980468130512980) (lf 15503515783) (lf 15503515783)) (node (lf 7449747535) (lf 8412490009113151242280) (lf 7449747535) (lf 7449747535)) (node (lf 7584194641) (lf 1112518865231642718) (lf 7584194641) (lf 7584194641))) (node (node (lf 95667109314694) (lf 3539325) (lf 1071941381092065306) (lf 95667109314694)) (node (lf 35737416622125) (lf 116558702215196) (lf 35737416622125) (lf 35737416622125)) (node (lf 1117015867118911640) (lf 1080973874214862906) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2039929) (lf 1062924286098374664) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 810733704162213916) (lf 655430) (lf 1269787)) (node (lf 1564823) (lf 139650862661696) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 990890333439754248) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 8707601870102859120652) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 855771350710796430) (lf 1008905281906409524) (lf 1071978764487606352) (lf 855771350710796430)) (node (lf 8523358271) (lf 9150359765465805717532) (lf 8523358271) (lf 8523358271)) (node (lf 13355992209000642732130) (lf 806241100657721370) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3260685) (lf 738668409583337486) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 81369229738004) (lf 4764917767)) (node (lf 101716705222793) (lf 1026943869671735392) (lf 101716705222793) (lf 101716705222793)) (node (lf 14295916691) (lf 9150611973642008690728) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541424) (lf 78074452492296) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 46732801155093) (lf 13087604776) (lf 11006509092) (lf 46732801155093)) (node (lf 132503030849709) (lf 138549069316126) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846119067) (lf 9150666030031676768320) (lf 16846119067) (lf 16846119067)) (node (lf 17114816747) (lf 9445723832432693313544) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 864777999202385950) (lf 130856782774366) (lf 1286173)) (node (lf 8120639513) (lf 139653010145376) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 9396215820) (lf 15772459235) (lf 15772459235)) (node (lf 70926621089857) (lf 8707655913298387664908) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1297071879068287000) (lf 963877535123947578) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314358828) (lf 573491) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424537) (lf 8191147080333092323342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3277151) (lf 6493992588950267789338) (lf 110512261111943)) (node (lf 59926403915789) (lf 1080989267981631588) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416725) (lf 900825490133614636) (lf 16443416725) (lf 16443416725)) (node (lf 2056371) (lf 8707529810309797806088) (lf 2056371) (lf 2056371))) (node (node (lf 6641530511650192507012) (lf 15033983072) (lf 90165322760228) (lf 6641530511650192507012)) (node (lf 483379) (lf 13423181868) (lf 483379) (lf 483379)) (node (lf 123709890863261) (lf 1135039060915486832) (lf 123709890863261) (lf 123709890863261)) (node (lf 141304224768221) (lf 8707502790911056789516) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241624093) (lf 109962438205480) (lf 8707863098672456384560) (lf 6241624093)) (node (lf 104466155454618) (lf 7084252369413516525592) (lf 104466155454618) (lf 104466155454618)) (node (lf 1099008066820260004) (lf 1112519959240359948) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304224751841) (lf 8191345237617185357836) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414894044227608580) (lf 1026927930309902400) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140750441873584) (lf 8412679153700431380508) (lf 140750441873584) (lf 140750441873584)) (node (lf 9298240007368015970476) (lf 990890336124108848) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3178801) (lf 1152999578523009038) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p35205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27de35a83c3048d0e1e04d83870dba1b8c5048741141912e62428027004610b4232832f065a1ad425c810f03ba28dc34d80df142a19ec4fb89e10dba2674537874314e527de34d86b513ed285604d838713c227de1dc824691431eb4450866693b3218c8f249a9a4ba1f6a25cc027004610b4232842f004a498c49189d913ed072615c8485004e008c21688f30956119425783730d8a0db419688dd069e1adc2178025039226a425c9263124627de3b1874f125624d436b86870aca27762f2870a89730cbc1a784b9021e0bf435a809b08b21a6c06f812d0fb61f743d687a710c6202c42f91e5062a11cc1c4853f249e27824d4c6b513ea27e448d84590d36037c087812d0fb61f743d687a710c6217c8f2853f08e5072647984ab095e0dcc1b6833306620cbc46e834f061a0bf415c86b7004a004c4b18223039227d448d89fd0d36037c08781f5025a0c5c490c8130fb907260118013061a0414242842d013602644ec89a9124214c40e481dd085a12142988a3714be29cc4b380df03ea146c81a49a983ba299c2d28a5e92c715742c849218c2e164a409c8bd10151606371873489730ccc197809b013207440df8962848f0d3c17e824d048e47dc18b434b8f5a204c19542b98572126c4d442b98d6e0d2c364837306da0ae424f89f71242077452642b98d6e0d2c36482b90b02286435b86c906e612e41b68333065e277435b86c906da27cc35b86c9065e1d3c50a8373123928560868a310dae1cd4297896093bb026c04c9263021a277450489710e9e07242978aa093bb1d6c4f949ab939e1d6c4d9434b8d460d2c01286a300261a7c11186a10d3a23742168425004626ac24f849b094614140828a19142227740fa8a1c93bb247406f903309ce28b24ddc9350e8224c24d8c02500361ccc39a861b0c2e124493849ab8d3e1a7433586b711ba294452c89a9149a1d6c3ab874113ee295452e83d10b361ccc30b8a52935312bc50a42b9857212ac2c0c49714290ae62c082b9146a127c508458186ce0d2e4dd849f13690ae61b682b90d664a241a5849f11e50d2e199832f013602644fb81d1037e259215cc36d06620cbc46e80990b0226ac4fb89dd069608a44d482b90c32187452a874d14b926ae1b6849f13e623742c083310d6e26ac33d85908b03160494349ab865e0cb404d8387093623742c09289066202644d881dd14e627843a6834b14ce08a44d58619057126c6197832d01360e1c24f849b0d6e237439986170c3a28643b189e7136208a41a5528986e60db419786b7123624a4490849b13b3248c93187630e9e24ac49a86d70c2e1cca2c0c22b0b020d2c4ec89dd865e0cb404d89dd070e1b8c36e8a5d0e862962943ca53093e28824ecc32f065a026c24f849b143227643a783870dc628c22c0c36d13ee127c4f9434b8d360bf41b986c506da0d2c1dc83890656204c3d68809062a0c4c06f81ef03e207d44908919124e126c93185f30b014a1611e86190b254a0e34e86c8a5030f4436b927fa4f21cd293ec09b12ae25cc4d389ef02820e5c849527b8cfe0d2293cc42d0136026401380250036004c299922b037d49de06d902ca4eb28143b18a6aa4e704941a4527184820d22937c17d1e0949b60b181671e251f863d487e0a4d714bc0e4499d860e1ae43718686932b26540f981f1138526564ce81f5132949a6182831e86470c141915267812e0094009926585220882931c92312621d6c48d5261826e022a54cca99153a1d0c502525f850244821bcc2ff06f149764618862856f1b5c39942b5856a0cf415b525b880e039492cc83924af226c3eb525589aa055a929c307070219cc1a4431d860a0c72389c7130cd61c3a928c3070dba0e12927c30706fd493635387108af71aec11c85630b1d0ffe2bd866d0b010fee1ff832f07f5349e66c8d0f0ebe344a692c32f067a099a66fccdf1a4a1d0c693524b819a055a924cc810e92327a923c77b07a21cd2922c36f04d1490e04b804d015949061f983f10691222641d85ad0f4b1e94444523f812e0a2c21b804f015d48f690e923ba44248e64499237915620da91ac36904d248ce19e83f6a46310d4026818f015948be3fd88b1102d48b654e8a6b0e9e281244fc285015d1ff644f87fc84d708d42c9426584ca0cc4135522b822a044c299842d005d48a604c80bea44f25fc2d08a20934326842d08976a44b00f413880a305a6488e3dd88b9100148862b580390811487e05187a38f7a1e8c41b8408a43b15ac2ec521b86c20fe290cc7bf242f226c43a52158ae601142045213847208dc3105211806e0934039520f8b8210c2906c045081207f4905c83b0feb22043fa520989ae1a1a903c29b0171481626d8430814702440515203808a0924900c05700e502e604980b8a3ff0114125857103f547f6245866710ca47ee45e88a2907f22dc41f51f98c5e17628fbc32b1012230c40951f5852e18a417951f384b602228f8c05d017103ce1ee86d701e547be3dc87c5916e1f128f6c8b70fc547ae3f288b90f8d47a644b88810f81479e2b685d8a3cb116424540f38d7214a43b8873481d303a4079802ea3c71aec11a8348a3c31b8c1c14c69840a08540174595847a1652631cc691a4616946314c698b2e166c63451df8b2e33f28eec2350b1d04662498119097d0fbe1a6838907dd476e100820f005d) (ReplayFast.packedGroup 6 0x1e9c40a832b021e23cc24c88f8930f026c04c8529038125de35c802300361ccc39a89b1130e14a4939496581360c1c8f040db81b62472387c36107ed07ce0e483d103e60d841fb82eb03e91bb6087810d12c907ce0fa809705d607cc14841f5921e1d4448341f3812e009400982eb0bd2088c14641f191fa07cc0f881c90eba1d4c3a3870f12ee07d44d386ed132525de4c889771316254e2f6871283eb07243a9890f0e1e07243ae81f303e2026c04b802500261b5c4d089a3124e1c4c50a870d0332279c2f986a912a6088c53e89c7072607d450e49a18e1e0f4435c86d70e66185c0f981f103921c4c2f689a08e1f07243b087470eba07cc0f889f5132e280c50685ed0dae1c3a0f9c1c903e6252c4f68a11941a1d8453949ed839207cc508898313f21d7c4f68a66942307244fa86d70eba1d845018a0192fa1ae42d085a7140227f44f7c6170aba163c19e873283e707c40f981c893db1ae42d085a714c6297c30b855d0b1927164c98a730e7a29ba4c9c7530e8e2a8249ec09905ca24f24c3c0250036185c30d824092f716844e241f384da026c04b80250026249c47e875d0ea61d1c50881f3132225ec4c987130dae28542f2870d033208844c386a9127625e41cb81f7143907ce13688fd0eba1d4c3a38a11124e07cc4f689ef07a228b20f9c26d11fa1d743a98747142228640f983d1145a243a50ec09b012e2872516c6b90e261b5c2f287330c2e16842d38a7883e709b404d8097004a004c4ab8aa1072e1c4c2f28221150e07cc50ed0f9210205c479a4a199226025c04d8199121e285601180130dae1c3435386a9020928462178425152a2a4438986d70bfa2536352870c8973299c3a28a7283e3072435f8023002607c425d894d020a12e41b083f907a2248e47e8747122512e64a589230ec2246c50684b903a6257a491c94b124627e453984b903a2259a4d3c75d0e8e2a5417589a6929b07c4212842d0a0e22ce04d809703211f863f088b2864b0c1419241f1839211f423d81f092971d1c3a489f8927b186c15a492781361eb618387ac8ddb025c54a86ed134d2466182836106411bb62f6829083e310b4212809b012e0644285925103e2249c4a5875d0dda0fec48c81d912a60bac49e491992320bac495494b8136025c0c889bf1246252c4f080db07263c344a0c1632035249e04d809703220c141908361124e1bb63ae87470ec228344cb8a030dae17b438541f18136109421680970322142c012801304da07c41828325064208841b089270eba1d1c3b08a0d0dda280a493c9231296075c4fc41f184da026c212842d012e06442859251004a004c10e8927130626fc491894b03e2250493b492784da0094009821d0136025c0c8875d0e8e1d844a689271422246c0ec8942924f1c044934a1187f6026c928809703221c2c50881f10a9e43dc4a0c3a707222502508c9c713a6194c35c83d10e65253604d80970322245c0ec893a924f169c1ff894d03b2249a4fbc813115d27d64fa8a6f0eaa27e24fac7530ec228224ecc11507ba06fa4cac47d020d07161e781be8383070419f81c4923b026c04b89951239273e35c928093871eec4ddc8b90fd912e61ee84b8936729ac1b083f9079e074c4b749ab8d521c32417c7ab105d247604d809712392656936926e923b49b4810480b8aba15e23efc8b10fbd1eb61e5837e8973026c04c812124d50f861b086ad060a009400983e08393072448543e1863e0c8423e87130bca17b411042b9810a104a0e4c1c9048e0ae425589b48573091c0e482b90d6e23741f089bf09721a7c364836d136626ac3b1874f138e274c376c5e50dae1c2a25cc247137e12140138023085a119435b842f004a270c25c86c9065a0cbc1b689b313561d8c3a789c713a61b5c34387330c2e159225cc6b70cd61a744d589cf0eae1d044e389d307a21ccc30b859b13890f8612384af13690e1e35b869f12c60cc436442478d6e1a8c1b386c883931adc46e80250046006c009830d03921b24336869f0d42088c12384b3095e04140458a11143a07d448e80df1ce616942cd856b04a2289451090372056194c2c64247804a0c3400986b703921b2434f82230d421a74344866b11ba0ae4123838707c2291451d87570e8228fc52483d10e66185c2cd8a3c87c3237415c86b703921b24344869f0d3a1a84012830d0026088c1c38247084a10b4282866b069e121401184b9150a1d5c3a08a7d150e0f4439a9279020a249c1f0899505d60ff225cc425085a141424286b7097212d4516874114620f4493f44b983ea0d3c1868023002604141f0893113760f4439987571256166c30b892887c30bf435a810f01be0c5c81988090a7e1eb44ec4387884a10b42828013069e0c3417e86b5004628dc52f8a6f08b207d450c84b5020a248c06f83172066202437685691141091e1a782fd0d6a0e1c25c8a3714be29bc0fa83a10626202c3d387dd143212d4931810f01be04b41f0824689730e1c3ad81dd24c612d45164387884a10b42828013061a008c4fa89f913fa28240fa84e713e612d4082926301be40ca0e4c8dd061a0ae424286b7085a026c04c802300260cb4197833306da1b141b988f3095e12ac08281c9097227d44fc891b0d36037c087838713ae27dc5068a150dae1cd40df8532942b27d44fc842d084a141450484e72089)) (q (ReplayFast.packedGroup 6 0x26be2a889af136b23644d9c09b013226c485481a11fbd26c604d8099034606ac7d549af813602644c381c10aa644bc3a18912934f13340d78144934b0cfc1fe49a3818e05124cdc93d0145264e0508005028926463e38835917220d24bcd239081125be1e783fd066606fa4b5c14512c347b43dc4957927e02824a1c47d0a0d24fe203893d8f8620ac41e4939908622ac3e449318136009c01280130036026448b81c10a5e0f740df922b11fa0774468491791b2075447e48f991b20744468485f826e021a376c0df062913ee53781dd126112e61ec82b083271bb406d84fb134212e44b5885f127a064a42fc09b013207042ac85010fc1064e04d80970aa2217c48b819d03261f8242fc5510136025c47c84b1122e064c42f48f993e628a44b0874901e628c242fc551122e26940f88943127203cc47c47e191aa217c46c46ed8dda12e211ac2350b2113ee48384b90fc2129c35384fb135e24fa4a8c3cd13251f8606d852706d21f84497c3d107f11f8606d852706d212e44ad809b0046004c4d087e1060a1aa44ae9251063e040410684b107f20f3c93e874514511f864ad892f013602640118013020e25442a881c112ae1d144bc87e112e5255e04d80990382290c4e5896f01c21f824a8c0230026256c08381f1125d24fe4a8890a925f25543a2895692370cfc09e4527925e12e406d89a1140a1d1450685270d4a168c4fe452781e6257c4f984a50962246c2938551122e24fa293c4b1135e1404293492f8972036c3af89a30d721b5c4cd89a7094a12c44d2873513220cf41ee896f125e19b42c849a58136025c2a88917134924be35c899b125e26bc28081cb12a926be36b870c934f1ae44cd8a28934b07c44d249918dae1ae42178990934b064c4aa49a38e9a1d7c06d89a11539264e11882e1056125ee35b9282929711d4343492384620ac225cc94b048e12e406d897b124612e606d894b060a0d8c354831f04260834190842f085a10942fe87130e1611f436b8507097203d41238993136624ba4a5c0db1296268635b899b86e24a0a4c8c735125625f61ed86209297242c4cd80db12fa264c1b48025002612e44a583d107ee0b9c11289909337036c4be899306d200940098a8d09720f441fb82e71322266c11249939326299c54687611405264e93a89930eba27e24c8c97d013649444c8899b1216252e06d842f0972264c3ae86b90dae252c4fc499b81b610bc5338a8d0ec212e450186b90dae252e1b483d10e660fdc170894b0c4126464c88425085e17f44f589cb150226944d08a8c9323266c3ae89c713ce29f44c889a29337109421785fd13c226fc5338a5f133626860fb83910ba643ea4c9c75f0ec2299a4c8c1f70722436a4c5c6a513b9260e19e832f04d125f649180db12f725b448588fd0ec223ba4b6c36907a20bb41fb492381b6248c4b5c2ed07f5248e491922c897312e43ae874715291b2635b83710d91258e35b86c8929708d44b1486381f6141a0e4c7a710c5036e4b6896b0392036c49186d71296260c4fc875f14ce1ae42d085a714c627bc52f494b83921d8406d896b12da248c3ae8a030dae2802491c94b1421036e06d896d12d607244bb892292f3274c0708a4892ef12844794923939e248a48ec1851e5107c60f8891c92db07244b589f5138a0f4406d896586d60fe2408c3d712c91eae3d58810862b0bf418a496b81b624f625888f292571ae436b873090bf073447747e18136025c3f08f1502c6408a3f0c09b013206ac0d18f9087c319ec2bc41f3917a217a0f8c09b012e25aa06dc1f301b6244a06ec7e10259036e0e480db0e7a243a06dc8d103e2256c04d809911aa036c2a881c10396236206dc1f11256256c46a83e112ba24f406d80dc927b24ac1f0895d03e2256c25289b501b6251a1f0c1f112b6008c00980ff125607cc0f881c90046004c4ad8101094a0f8449e496b82ea05840bc8f2892b714044ad495d860a0d84354832092b7026c04b819692a31d14489493d94621d1451249358b522892495c1f3039223bc3a4891292531aec4b149178136025c0118013032e040247cc0970136064c3a4893503ae255a293c09b013207044a1891b0396257a0f9c1f103921ae40f986d70a4e245c2a88501130e491c47c89291286072c48d49298ebe07444954917839207c40f985270136025c494893d122e25f41e88a1507f2065c1b0893b01b625e249ec1c903e207cc2d4893c927f026c04b819312a103764dc80dd127d24f6293890692531d7c48348f992be1d7c4b646ed894a23ca293c93d130e1b5c35c85270aa2140439886170dda24a447c81d112a3072c4a147a98b422542376c95b122d149e29387a9127a1bb23d4c72f0ab11bb61ed865f0cb217b41774527927a261c36b86b912ca1ccc39a86170c361444293896b06be1bb44ad87a905fe275c0e8895c92b725f40e8895a927b261c36b88dd0d72491c293893d07a2259428887330c2e25ac376835f0f520bec17e897706c225ea3d4c6af0b4226bc4f28a5304520f0419588190f5221ac8f28a3d094a489a3d3c8c3115907ce0f987a692d7245c494c5a1125123e62d0896a8f4f07240fac90f0eaa23ba0f9c1f311c207240fa87a7127a23923d3c1f103921e9c46840dd81ba24723d3c3d112ca0d7c35788dd121e23ac11482ff07321b4c1e08379103a) (q (ReplayFast.packedGroup 6 0x106420a8163132526d620b85db112a226c43a88911172214c3f6888f116e1f8c21e9189136a3d8c4f9816702c2461c82c880d1432463a4f9c43d2312106420a8145018e41644f99187101a463c2a783ed03c527ce20a854b09e520362678435031e154c4a1437793ce10f41bb89f307c6224445c880105aa0a5c4068ec7146b018c914480d86ee10f44f983e313ce28d21bbc80d06ed1fbe44d87ee86ef279c43b819d036e0f8c51e816506ed28f604c8417217a3a242ed8063112202fc45c8297141b200416a4377882e0ddc2ed9144941322dc3ff437787c610fc2208419082a223c4488895116e22e444d87e30fda20044128147028a077c16a82d9076a0ddc06380c904520d3c150812d0fbe1fea4fac17b02ca3c92466c419082a264c7a4480d901a0f8c4f38417119a176c8d18a15141a20044f7c8b910e1233644a889b10ea28348a0480d90ee06dc46689e7033a106420b84151486176c85e83e302ca285440088051172226c3f288230fde05141da81df018a031c186812720c6063c02680fe8cc7205c406832b0cc60c5a466c06f13ce026415d841913de22e440089f51ede0f8c0bd82d505b2029414b824304921f0405f91031102004400f8827141121de220843f13ce10f420b88cd10ee3fcc7f88fef1fea3f9450085db1fda225444d8875141b105451f4877887e279c466843d082e026443b9189231e462c8c685db140222548c3889b10ea10f48c484150a9613cc0af816702f242bc4fc905893eb26d47a44877887e279c466843d082e10544fa8a0310ee3b2451685db147a3b1243bc9e7087a0f8c43b8a3513e521de506841713ce0f8c43b8a430bb521de8d1854b10ed290e1f18a34947f152c50e487793ce21dc8d14a3d8a9605fc51dc895146f485c2794a0d887e279c466914907c6105c5068727235e176c51ac8911172200450a4a318aaa14d2502c4cf0a6927d604c83e3140a22e440089f4945b3b1c7658ecd1403133c3938a00941b133c500c5530a69279e89882772289233620b8a010bb611045068fe507ca110421e8fef112a226c43a88911172233420a854f0ed21c544f38a1d1fd9279e26789e69407025c5014a1d82fe13ca50cc54f08ad285612882d89423026c0669254941b105c50085db112222e44008a0c936b00cc4da4a0d8132030414b83ed05a928068c583e514021cec15d83fb0a9e2cca504c3b5061a0a4410e4a05813227bc501c063017928068c583e5087a46a429d88770aa2468a4fec17b014921de2208ff10132462c21e91a910ee057c0b98185217a418c4fcc0cd09b6055a43bc4411fe2026420a84f310ee220440389f585aa0a5c06049f3882e46a48c482770bb527be3dd8891082e176c7648f6f13db00cc05149eb92ce21624f3c5510a6926d620b89b493cb1af435c853893c3106429d850913bb119c4ab49d98842275e35e86b90a61274e2b585712235273e19c86830b1d22264448408939700cc039496b82c624c4063896a8fcf226c3f349c78caa188a4e2c7270a6926fe15886269373092c9124993911e225c45b88810fc61f044c949b592de028a4d9c43b136310f48a149878dee0a040c385db23d202924bbc90f10ed25ce20f842512e30c2c184802e92df47a42ed49679102201a4afc85b10f2114420a84f092af00fc4ab495b8046005421b80b29263024401d81750141244e2a58456921f220444b4735885614ca30ac6150861160635c83d70b010dfe35c8734863f0c1c190831f06fe014410380cd005d23e61b8826891d70c1407a836506411276183849c91b32a6446c8a090e7a283246cc7490eaa2a82468c1f51215213e427841c918320d442947b3807e028c3d3c4510a4f1f0c415885a893b0f541bf437b87a20fda0e2c8ab0f6505060a0890f093a0fec1bd849d0ee60714475437b8282243c1bd849d0f0e25bc46c437b9366149c46a81cf06f6154447e4527936612740a08527038a243c3b983fa8a4f05044ad890e89f71e9c460449d91de026c04c849d038210b427d85270a6223e44bb88d091f3077447e47e1917222420c9c73b0325149e04d8099093a07040a0890f0aaa064c897449d89f60504293912f0fc212740c98a08893b44bc0a0842d122626cc29c849d11f1244e0c989708fc3149c89784fb085a14d44d9896712be1d3c4b9452789f610b4293853511d5149e04d809711d61f842a9819689f713ec0a08913120e243c3b88527225d13ee0a0809b013224c43b78777141229bc0ea84fb13b225c2498d12f0282064c4874913926223ba0e2c42d0136026429a85310922071240ec47d032105060a088fd103a244c46881d311b226fc48bc3cf07e9244e475881d028225dc216927907a214c2475c09b013207044da481d8282026447e86eb085a026c477875b1262245c0ee912f0f2a070446884a30a6105064c388ef02820fea3bdc49d0a7105064c3814111dd0dee04d809713723c840be90a682831dec39d89c50136025c46c8913136226cc35883c90d9a154c39088c5117a20740cb892711aa23ac1cd82ff02820dea4e2c09b013207042aa898712de23ba4dfc09b013226be199832f037d25be04d809912dd261e4df912f0e8626bc4c38912935f26bc46c49bf935e026c04c88d90aaa07024dcc16302ce3d6a461c8c3118126be4d783df0136025c0ce81970fc1) (ReplayFast.packedGroup 6 0x38c471788932195264e13b83e30576111421d841713c214d414b89930de6176c44888b91419264e1fd8a6b238d1ed61bb843b0f6a453a449c16507c6106420a827510ee1f043dc87bb110222dc45c88070fc61fb416a82d9028a051c0ef8229078203241ad880d865648bc15047b586ee111422384430876105c13b87b50bb6223c44a88b711361f8c4128893012e10d44c98d951b263fe47fe84cf14020f8c0ce880d1f3a05dc4d183b11f620dd40c6815b0a1600ac06a870514c5264e4c9841704ee176c44a889b104a224445c88010fda223c45b87e3088a10ec5188a01033a06dc4068a67953a0f8c16a8297146a299a54ec16502ee407a533c1df14ce407c0958e8a94cf268c8214a3187c6106420a82d505b20a5c51a8ed50492443402780c1033a06dc8648165146205141da81df20de03141868127031e03fa060c09701812826221843b10ee3dda449c37704ee105c3da85db112e22043e0843b10ee3d2a3e9c419082a21dc7938165134605141da81df1e220314186812702051ed61bb8445088e110c21d86eb112610d43e98ff91ffa133c3da47d391261bac1bb87d3132710ec221914c8fa710d413b844508760aec26787d30a1614140af818f031a0f8c83790c9018e119c222843b1412264c76a4a09940628d40ce829713460b5450487e29327010c095925a9127224c1bb47d38fa606dc500489384ee111c21d889314ce3be2449c277088610ec4498a671eed224e13b84450876106420b841513263dec500819d036e3c9c0b2856b243a223c44988b711561f8c41b814515330014204499384ee264a54ac03f0ad6487a1bbc37722612a464f78852951b224445c8852945b0a5c16a47d3813228040de8a2c80f322e43e9407780f2000403b4a6782f6299a543c33f07e925e690e856b12f12a063cb879106da0fd23eac8ab0fa929f63f188b71065219e458886694df08c41594381860e0e02533c419014a1f04440889714dd0dde1bb913e946304ac4d181df092b1f8c45b87ea86ef0ddc24a91450dee45024d8c7271461125624a89b093cf018c02380889007155c28547f183ce1f5e42d84ff90561fc224ac495086a10fc22083770dd6133c27f8ff11fe61bcc7fa85530f6b2804393850b0a0a14c40c68121037e0f3c40e44ff887e279c24a83770dd613fc0ce81bd036e1ed42678435012e0aec4018a2d07f6387470f90c107c605943eb9067031e14344a2848108f2298e4ee84308faf268c3f188b70ffe1fac16c81df0486049c09587d71d9928b626785530e4e141429886bd08ba125c23d879507ea0cb44ee843108061a1c92786e893bb17242e386869007133c21a91b3217e154c1f181650a16063c83289a30fc622dc3ff87eb05b2077c121812702563b2c3ebc063008e021227fc3770dd612544f384ff0f6b1bcc8a244ff89fe10fc21e8a03145a133c21a80972366154c1f1850b0a0a057c0c7818d08ce419485f812b018e00d407287d50fae22ac44d88030f6a0b5414b80c300a601c224ac3770832105c24a89dd2282261c8a249f58a9645024f0c099018127767b786f71ed527661f181e2932700fc20b8a6301452336008801f24c9207624b879489ff28048a44495932612545408f69233621dc1f1844b0f823fac440880705aa0b6414b922900c609447614495a27e12544c982bb088210fc27f88cd1fe23dbc8d783e310ee1eec45c87ed103a2a342a7819d03c5233622084ff099e12541bb86eb08321bcc40e8ef71fea154c4ee8504903b110427f843f099e264c1bb86eb013220741f188770f821eec44088b9100e1fb416a8297119a030240ec4cf1ee63dc42a98a010a1614140db881c919b06740db81e30a76278440e8504892b264c20b84950882233224ac993082e125454088cda33a299c7b44495884a264c15d8419082e105427f84951c1e46747b48feb014a0f8c3e08881112e201c2ec82d505b2159c2b98297048643fc06080bf033a06f40db81bb0022007c03590b7044625ac548905e892b13fc24a914489ff27d40bd8ef6892b0ddc21086eb09fe2b2415d83e315760fec3c787790a1214c424a8abc89ff264c20c841709fe29f477b44ff89fe276421f842513260aec1f18a87151a06740db88cd14dd2a46182834906c20c6414a8afc951b28041fd829115f92a1e20c84171ee2386c05287c11102225c40385d905aa0b642b38573052e090c88280c1017e06f40db81bb0022007c0358191150b088c18c83489503264c21e8f6d235205ec20c8417087a3db453eca63014929e6539919f0892466a539c43f087a46aa537c417243929ae30d82911909299e43b8a638f82220444b921c94bf031c0714a5d824e040252cc72f0a692956336867b0e21294e393862294a31a743884a4d8dba0e02524c431148b100c343437786ee44fa411c8b91045290e1b583f4947f14fc2794a3d863204124d1c419082a268a466c419112e23344408f250f82029250cc2511c9927f623384f493eb02644fe81b713e927f60af817b13ea05dc26d924b1e1d27ce44d8824932709dc13a8f6e8f8720ac3e1437786ee264a4dac039080d264e2208fcc90ef10644fe4377813221dc0ce89e7087a105c1bb9189231606dc2ed90af111e224444a88b71172226c3f187ed10ea26d475d89931ec6011c4f9815f02ce02b421a91869327)))) (q (q (ReplayFast.packedGroup 6 0x9dc50448a7812a269a44fc097113d0df617f837c89171ad424548a58d6a4792360c6af0d81123635a848c8e431ac4390471f8d621c7a0a1c0950285052604a8148828f02540a3488d8b32477a0a2c095028902ee04980ba86230bf4188431385fa0c4a18bc2fd062d02de04980b687df0ee41f740a181220282052c0910149029e04880a6910b0c1c526484b94c620c621d8a72904320c441047f790621fda415c8b1109520a641588288fd320ac3f447d990561f623e7c82b0f9d206645c8818801f22e400747f391721fca435c88510d521864428860854322f41504849917a2122445c8bd1175220644088ce904f220441347a191561e82443c8ab110d210e45588428f3f22dc3cf479d916e1e7243dc8b710f5199e4548666909b229c333484b914a199a2dfc88d0b7d212644585be883b213420e48479096107240cc84908391e7e423841c86572064195400f8f3e003a3d0c7a1001d1e763ce800e9c9b026c04c81c09c63111c04991f0846b1aec11a42b78d720ada717c6bb250925b63bc896c9c53026c92a426b8d7609aa0acc09b02b1055604d815482b7026c0ad415d81360572061c09901851cc635c8730870b0c1c1c247398d721ce2399c6b90e65055e04d815688cb100423240b1812e02c2059c097016502ae04b80aa8e6f1ae439b40d78616035a190c3050641164635d85908b2b1aec2ca458d8d7616324e7c6bb23b9163e35d858e8b271aec2c945658806159205ec099017902be04b80ae815b025c05644938d7a124a33cc679139d036e39d80da9c4b025c918489b88ce141a43fc89b10fd388e41a87b094cf134c5334e2185460d2244ec8811139387615586209c3701441104d95807e09fc2b9921e9adb01946b64b8d81222e326b6c0670691205e195881711621fec14f4d3d881248e42ec4b7d807e2df25c6c03316f91ede41587b696fb114c42987bb0141023e13f90da811b0234008808e95431bdc2794a8780ae272a40ac5550f31089e195866723f6205210fc227002e087a05fc09900d60ab405f4a7987ea0d841b580fe94d706c41a44a6789a21a1a531ca79088611148df4a518276021251dc19715691ed60bd87b490370cac418881a94631e5c52887988fcb22e43f249bb86d20fd2438c9bb10e10306518843b018219048a74a31818244fc32391449287026426d81b7128528b65068f2302ce3d92506c16302fa42c2504c2791e8d281e128807693fb1ec43ddc8b90f7527e62008430938b09e489c434f80660d3a4c9c09b13f1261e4fd8a0f0e8e281a43ac875113620e24a1c157003a02f2451c6e106fd225e03180490109225639482af0c45224e1b58a8702790e0e18383d5070522460bd816502fe3ca21bbc417082a1bdc1bb48778cf617242c88626906f2cfc5998747167520962a684f2901b0c1c1c1480786620aca3f1c3e305a9198e4558837244119762a889428833097409a808486ef28ec2ed434f84a24802060c3770876030489942a19146199a060c377088e110c21d8417082a030420c834f236a46f47fc86f702fe09dc1f185db111e224444a88b71172226c3f187ed1002209443a83b509ea0c34233865d033a0a841e0866320d50a86221843b088e0a847fc465d87c6280c50a8ed0869f0ddc32e841901820ddc1a788768cc7037c0ef43c1809a06240668106869f201c21d81b7069e0ec60b2817f21850d3e40381b7033a09dc21d8417082a224c2ed888f1122225445b88b911361f8c3f68801104a21d48a584f505430f8c1da83b1088a111c21d82d505b2077c14b80df146a0a8469e880d1d150a861a783c104520bf409482490cc622c43fd82a091271bdc8a54807888e10ec7e78a0304ee10ec20b8807140610ec37b8ecf04ee105c91e48078bb6224445c880107c6285475347d3803e088220cc0c106ee110c21d8419082e1f4c8da8f77130e46f23e9c0c106ee111c21d8419082e1f4c77c8ff7130e3fea3e9c3770876111c1f18445100e0ddc21d80c1088e28b41f18445082e105413b8993033a06dc0cb88930dee176c4478891112a225c45b88b9113622043f187ed104a21d43e089fd0fa5224e7118e211eea224c861499386ee10ec060827707c60aec14889930aaa0fec3898c890de61bdc8dd4993857610ec2228a0913c20a441578277145a0f8c506819709b627144c94a2d82f605fc7ba4a0d97662e345dc83f503a60dac5be4a098832105c8dc89871ef503061bb8443087645342a880c08f6b059479340c186ee1ed406088778876111c7e740c1888610ec8a680c10cbb10ec8a740c1899e21dc04b82bb07f610ec20b827707c628242ed888f112222dc45c87e30fda2004060819d036e19749188a9c8cbb10ec1f18435012e0aec59c865d14ce063c5f289450a0e10c435385c90e15030651680c0941310ec379915292df119c4da4877888e10ec20b8a09141a3be47fd8fff04f21bcc4b788769413110c21d84171eee47048de82790de625bc5044a0d888a111c21d84cf07c6264c403ce251c523de413a88770f82220440382d5052e27840ce81b71126431a4c9c3e3088a111c21d841704ee264c0ce81b7141a1bcc2ed888f1122225444b88b71172226c44087e3100220943e0887705b20b546b68f2702ca20361148445088e106420a83b1076a0bfc1a783c1028a03244064a0d9efa) (ReplayFast.packedGroup 6 0x1340c780b2a58700d496153c788ea11ec95553c589b64f0e0c48f28a7834efc293939ea77f00cc9dec17d01414eee9cd8450a77313540ad53b7a3ca1eba954c6030bfa1b6495453b584fe44e29d9c7a10f794ec621585f8a75f479442853ad8a964eae0d093a988824e8c22853a78f9e216a9d2c79f10a14e8e42887c51719477606391dca743068405b539f8a9611429cec63f2739211e7f985b5108d4e7601b92cb11564e6e3db885aa733133c29853918e4e14da9c0d381082122c621d939111614e3e02b8a3d806628f29c6c7070a094ab621d8033271a4ab49c75397908621529cac5c10ca60aac05f92990bf94e4e29380a0a71f015c3d88841271d4e4602b80a10f721ef441f81c5271f10442cf8a86a3d317648f480a2a71b00cc9c5c8ab2713149c0515387898e20629c2c03500ae22ac42a81c525854e0e498903ea703166c90047ff8f8a1ffa9bfc5530a154df62b586411a794dee00e808aa6f3136c0e353778b82188a9bac039088e2e349b9c9910811264e0db8992a6b31aac9ac537184ba09548ed936f81960d220fdc409107620f43fa87b703f6002c039536d87021b94218536b8dba20329b4c137112d482e90581faa6cf1edc03953659c424d8e0dd80bca6c31574343535f808a15cc205535d80ba111c05b48479086211a9adc8352441297601c840700e2119c52e465d899e063c32e5359843249a29abca0307b228d29aac1bd14054d4e14d80baa6a3056c9668156a4cb49942035207889a481a9a7c435031a02b29a6c46f24f2499643a9264a6970a6c71893498f92210c7f953478de2153427b534586860aca9a1c87b10dd4d0641c883d24ae1edc99fd33f01c94cee021805726754cfe0048070a67b031c97c43d78dc60f5c399533ba5864ce67119278a66f0f540ad5279808649e299ac1b714054cce14480aea663015c01a92c3265f1ebc996c83f1fe54cae93292e30f9e21e24d1c03500aa4b0c3d887af0fca1f144d151dd812a01740d0800f23b94ca62a88504a64f0d2409a8896a3f316d48fc5325827604cc1a44a5184ae2942991c7bb12614c8626784330aa2141c285847b08ea292638092ab14914c7e224879e9c4302f47109228a63b1194343531b86ca0c8298cc7a3014d4c5e3ec8878a62b0ab41578348a62704dc988c0631fe14c3e26785510a0d4c360dd81bd069138861ec8e20a617012c03191f2a4cb1504932530983164c1e066815aa60b10c40ad86e507014c0e3d893018f763b2a97fc20b005d4bf61268076a5f70cbc0e152f9834613340a252878aae141251ec175250e4b0a09cc13914794bde034806b069129ae0da8a6a909b218442641f388b2122c23981f310c94bd60ae92f3934e14e2978c49503c1478626381a123c20512977c01f04454bb623388baa5d71fbc3e54a4d826e2932930c04924c14ba60c58a4ca5cf012c04352e388964b8a4d1c1a1134602da972c0c701c94b8e0d580b6a5c330f42d48c92a5bf033496dc04908fa4b6a96ec04925b704dc08052d987aa0e0296bc48f08c94b560ba92c6a5a7017422381a102c64b4605b91ef01411206219870909021432902c5c101364812967c50d02b64b361ea8884a597093490052c980aa01c2963c03f0ad64b163d180a0a58704ac03852c1808e02b295fc4370516013c05952bd851202c295dc93d21ed4ae607f86ad02014ade1b19268a56b11142c3840ca56700fc13892b18ae2487a957c7c7255b1eec05152ab8b8a4aa62e18686a53710cc94d52a781fe04043569268a54b0874110857706414a8e20882970b061882950c01f01094a7e2b38408a53b206443e529b8bfa1804383865ea48f11149235299925218820d7c44b035d4a5e0678464a52b099457652938052088270dce1b0641042620889391c61040e0848015020527f64f689fd13954a46019824d2496388c4e5528b886615dc2ba928a89bb1374343528f886617e44fcc7090e02299c4fc8686a51b0144110802902014a2e533850b0a0e1c044a5528387a622121a7d283069d4a261a7928793fa0282936c5c1050e49b2942c27124064a0e4fe89eca503060c23788ba835f06bc05b482b88de03922dfc82b0b7d46ce0ce91b2a4ff10cc93ec7070bf149e62378406a4ef1bac2fc47398f361e6436b8738a4eb0f5c3718738a4e715742c752718eda1c327f9c4451fe549be2e0926d8ca617f220ec7e7083949ae12880731c46101a0a4c4c70291499626184f0a4c720f492dc7c30141491e2b89246a4ab20fc419524b8ae21022923c4090b0e20cc41f8410a46321043dd80a0a45f20fc3d7522d809e0a14055445f88be035a915c7270a614896063816d02890e0e3738382a3f70d248f8c11b023e00ba8f2c7c5016d47863f387cb016d477e0638144a3bb1f1c05b51c19c4610228d9c297018546a66b68084a31f169403948c98b0e1842410c821119146260c1803b014d440e2ed841b09e543de237840aa03722743084ff38b0e10427f8c04b04b60212794c0cd02ad3b2e01980a09d8b0aac9144b8d80aa02da539c2ab13c1298e02a80b8949b03340804a098a6a269e37183d7070125ae14d8e3092af06bc45388cf801202da12bc25704be0d2245ec0550f721f1405c48778ce621da45dc09112ad22e604a896a916f00fc90f41198d7a0462458c43b171922ae21d84529153)) (q (ReplayFast.packedGroup 6 0x3d4459552186be51daa8fc3d3056154761b0951b8d5249a29dad0db276a3d1aa8cc0f5032152b634894acaa2f096c11055158d9a1c82a89c3d30c45544622091e5a3ca3b2aa87c8c30e3d536626394d912c20292991d32310a5543636a8720a60700cc02a930300e551ce329947286470d8c35582130645542e2b392c4aa1316949625507879e0fe2a82c64d08a5540e1b38320aa030d9c3519268a547111c95149f393e61efa47ec8ff11fa00ba1bdc36d0eea0dea911c2d52446029a42fc04910bd53fe16c92230149220e34f86c88a3b220c28e54fd86de0d22a7dc8ab29922142a7cc17d01494f9e9f388aaa9ef063405949cb8882015412889ca819303240868144a9eb062492154f384de52fa3ffc7ff05a553c634389dd08064fbaa77c54b08a94cbe02b932f115553b62cc8af4a9d70d9418e54e980ba3fcaa73ca9109e54e961ff8ac4834b4e94227405980b2069405b53b7a76e01c23e9c0110fa54b2e01b92caa45f15742c6488391061f3c05b4075a45e01d2a72c44100aa114c997d39b00e5272e229939b1395480602b932f2401538e21a818d258153861b1831ca9bf05fc4ec54dd84aa07ac10e54db819604bc08254d982e20512a6bc25b05f153562bb85750d0d534e35f82470b5e16ac1218567043d534629e94cf887a1152094c43b02514f4e21093d2a99b0d4c18b4c75835631d29c0c03910a6214442a8835107e07149c08408a997193422b54c9888e5052a63c5770aea299aa62c43f08a5530e2e0843327de228c21854c1a8a65182951c05d0f8a20fc95180b8a97f0f8c16c54bd898e059c0a24aa182fe15042618aa0a97705ec053541f946a4d5ca0f542f807e101aa0ac83f0f8a0174a0a80b7090a50baa5cc4330856178428654b780ae1042a5ac2790145226e0af889aa51305f4944525ba3ee4ff243cc4f324b621e2a59c961014152c626793d788664f5a9c6c433271952be08888a4a95b0d4c36053d1831a4f42a55c34304d152a60db815ca777015422093bb00e1529e08c84b6a94b169c64354a38ae24b12a50c029002e0412a4fc45908e552761e781c306660fe2a4dc7a70141089e2ad8226a933058c9995497822207caa4ac64908ad524e5658ac50b4e2aca977c01125dd524621f948f8c76114a48dc36b12360fe2a46c9f7062d4b660ad92d902ad522e3de923729130114925548780a20414a42c0290445520e1c58b16a903111ca0a547f954a2adc06f8abea8fb1104228547b84f6029aa3cc599168951de34786c0a8eb14a41ee873699f715c42b58fc498db07ac213842d0096019c0174bb1963e2ce41c48b2a87272ec41c98baf07122eca1c9cbb1071a0e4c6364c7d850231f2629ccfb18a616746275473850e4fca63ac055276e01ca635cc91191a168c6494995860a0c2c4ca4bb1976231ac1cf8c74991309d492f912a98fb09ec8724c73a8e63224639838918f951cea398c75072a31b2a39c38f074231aaa38c03928df4704a35546d822e044c017546b807201c2a34c03f0145519e22080b8a8cb2bbc2d48b6292af47b43e2844b12ad1f9e3f38856a8c71eec429845283ff092c18781fea8c315ac204545f8ca24fcaa2ece2324014b1601f92c4a8b7047401748c58d9a4ffc37d888b118951663d58666a8af144c45240bb888202eaa2ac44108a5514e4608452a8a3010c203544f88a6010ca03544d84a2092c74d544b8856108432885f8a8931eac45f4c178b42305a67dc5a90b3e33eaa23c03f1336101aa22c4411fb1510e21594418d761ae430f543f80aa01caa1ec05101fd50ee41a8800a4d700e4935543985aa1ffc71851eb8f8a38c2453d1eb114d4dbe028810302020c149b75437a86e50e467985a719f950e62d285a919e950de6288c530b463132a1ac64d115550ce2da843f0f3d50c63238454a3cb01548f287b8938f1c9c4e3542f833a14caa16c8cf028950ae0b884c7028950a60c1940b243213c2a13d39f10a620d493c5425898610f440c54238f7a1eec91b8853080e1144233853b0a11143e02e84108a131424210850e934705844d15421807e4ef2a0fc087011208c4992541da42e13daa0dc0471241506638d851ea82f0dbc133541580ba103a912c4c72449504e43a84f4a823101c43a84f0a81f10dc921540d8a4e1152a05c03b03060282a04c057081d501e4608406a66700fc0504921886e4cca30cc317124204b2301c247043917ee2fd84230c05165630c8594a80b136c0ac46db805e25c411b83488db31b6436d8430a8070f1c38f54018022007c11251e9807a15b48f453ff8d9a1c7a9fec69506ae0e8437653fb8ede0f6c30d82b6a7f31aa447553f7a7ee314c627859918994fde9fb85a70b4233c29fbccfb0b3633d291ed221247a48dc20b885508a54fd62208453274e02e29f9c5c10bfd4fc636b837e947f130c51f53ef899e10c29f6c03d04fe028a9f5c6530c414fa621f863308a54f9e9d38e30a7cb1c9c31253e380ae4f867f9863327bf4e5c45553dd850a02ca9edc17d27264e7a9ecc46525514f5e2ab938ca7ab0634058489f809e227a39ac7350a620f743994a5d838a297299bd3371e5104a602b8a3d00721ec4420885300e2103c22881290a8a076405088bb0f7a07cc91b869908114f4e21585fca7a3135428353cf8856141a9e6c06924814f2e2a9922aa793) (q (ReplayFast.packedGroup 6 0x1022af4c56b0c8e0114139956b082e34f2af3d5790385579627f89d8abc70f4c15955dd8096018c0dd95dc8833012c031841914d55726025825d2b915786014821cabbf010cac255dd88320d22aedc16513b120ae0b380390256031c4154ddf836e377c0ae51df82c2477aaebc4c72bad57662b9890290e3079c43884f6905320a444c55d782ce13c2adcd5b90aae1bfc382894b07055756066804f0132107c210802f278607ac53554f7886a53da157c2af037a030aae9c3ed0a8e078a068c0d102b9574621a95cf831a573626a850cab9705dc0f355c986320872ae3c90f0bb9571604a84cd083a4cf2ae1c7e1100157060668189020156e621a818d0aae56e2abfc0952afd372626d8dc882a30f540a881c2a83f018c023941eab7f0624a9555bd87da0b62addc17f0a822a8443889d8ab73142c284847b14cd56de0bd81e2a613135498455b58a9a56ce1f381e2ab63522486f55af8132018c0258970ab5b0a9c4f083cf05e956ae0b1817d20414bfe10d92fea527005494955a9a29a410c9a5914a928305ec0ba8940941b02744488a0cab4f09ec86f55a5833637240cb5219a432029a9b1c06926c5568e883934b221156860db80c3003a0572acfc41311e95676210842b0bfd566e0358e20ab330a9c4f05597886617eca5c8600a323057c0bd8175141a46444c9905a927f24fc0535593ab26439aacad27914fa4892ac9c27b227524f649e9278ab2300fc9c4d38908a504c603481bb0922032c0988124ab1f10cc2fc842b0a094ec621991d70e0e4ec49eb558d887e18cc227558b8876562602b9380ab0f195c15585c114a556163d09534ab0739ec745933d1da1560621e957f899a1e7aabbc12b2586002407155418f7a07143dc883f08865504543557580ae3fcaa8bd31102764d92a6ec4c7098643129b2c06326c9051e26681a3028d533e279841508a150362a5854f22b547362a5854522a937d6185830702b537962a2854f23990ece05e81b11c41003e00783b29b17159c947400f9b16003a6e9c54308a1003e0078dd3007e0244180830304da028c3dc879d00a63b146f2800f04da00fc05187bb10a64fa46fa49f3836e02f21d7c0a713e60eba6efc01d0179376612e8084801f003c6c5c03f2aee02843e088272a2e376226ec4df09b9003e0078dd29a671514a6741fd880e050e4608456801f050c6c581fd2aea194c6fa8de506060c0401f809127d2214c0078d3300ae377a991d40d01413726066815c96574c8c22b42fb8d5649a20fec1fd0ace55dc96241fd8bf60beca6e81fd2aea37243838b2b05e60bd44f082592a0d2cae17f82a71bea379444286331655537615585c129ba3b1431182f305ea278408f83dd06d2478a6f5c3612a0d37266f28deb1be907f66ec817b03fa37226f5c43f1a664f046f5557d8ae255baabdc6a50af955e60978896aaeb0ecc01f95751bca4fa442987bb014255de0bd8dd8aaeb1c7c6fa55738e362dcaab8c03f0f4222aaa6cc409118255321d9c1431b1507f601f80a10f82209c17f82fd04f607f41d985670dd617ea905c045241507fe02081fe8c330d4430c51dd888e47728f0c16723c105c60b894d898eb112c63a550d88764e7a458c033116147a613f91e8a48f011492349cb8c9a272aa5dc0332975497e13c925e811f0a0404754dd85564faa87bc04321ed536e1e78964a99b0124a6d53c980965372287c4470a1d0f0e1e1950c8d231a44a6652d789ae4b5a32ec4350cb9386e21a93c89b7711046d24b7996ee2cfc3aa8b789b4b1e842294a118c9a51523face1b043d050e3fa81431bbd1e864608408828737640a1803f01260c0c180805d088e1e849d987c902be060405b8da5033a28446dd41fd807e09ec0fe80a292c3062c96f414386060bfc0b181a1266625840a1556d84da159c30047f5aada37aa0fec7c10fea07f2ab7c40911824fa2ab6c09302fa4ecc02e8ddeaac321ec28f54198a7e5062a8bc2752ac129360248a4c82930c0c17f8148a7670c0c180803f27664cca4bec97d0c3d502e0259516a57700fc95d940aaad718fca605569888255520fec30105fa00f40fe489ba85e226c99955678a9613c2ab2c12b01c5558e0c58a10aac30bfc17e817b07c60ebaa35c05728d5557e21d94b6a653133c994555d887e18cc925934d9182113a9a5c179269947ce02e934aa313012c8f9493d927a4622aadc587111155662c38b6aaaaf54d43f3933caaab18fc229437986f2147aaa9c4330a0d5546075802eaa9f463c229554d887a14f4228554b8b4a4c0aaa4c467288d54d621e9534aa8f01549715545898613caaa1c279152929162008a44aa83166ca5b553f84a24d9c910533f80aa4b0a967c435031e033426a92cf27854cf60b0933c92bf0a2c30047d98a9600e4237812b02f2257c3db87d9267d54f60c48992a5cb0584972553b8b0e2d12a9cc6210c4a0f742e495378a520dfa9d1c44127464e7a9e8c833107a48dc3e287b710aa02e403982c508a50e0e21a93d082a7054c1c1520ba4161022a9ac54508a114760d5844b0a82130c28e553388824e7aa98c44b016d54be94f85fca6cf4d9c41e531f89864c7a410c63f11551c7e0318ec486f30f0c36a837910421c7aa96c437016554ae0668154aa531b4c37d55278136025ca92c8911459548e28a94ae81f71ab407d931a9167) (ReplayFast.packedGroup 6 0x437c84b914b04e631a42638167001a051453e9214abab280c0dd9335033a4d5c05f804700c6379c9fd91972296410ca70d595212d4feeaf795f6a68b04d4af651db81823d2a816c0c1229d4066263943289130674aca40c1825e03042444dff80c64d5c2d882b303120ce4aea92c09b7f0cfc9a24da99076243c2ef4c698ae6482a5b5d34d24292c762b58b628833280c05f84190b6126ce022857304e634f2085c3050612088a060c0c102162c7c4d9863f026e2c7c5b58b1d10a620d4a30804320792dae0998435258206342d84b1f887610f48b549b38c7e030408589b3232e2c744298835242a43624f3ca350b6208c41998262936726cc58e88530fca20d4023856b08121014002804308ce279c1858305020a36a258ec44f1a6627ae2a5917893cf280c0ce935700c6011c042825d04aa026453595ef023618640829051297a40624d9c56b07d3018c0238085086a02bc10892c1031a026450185b10236240c8ed410b946a042c09d863f136608c41f482629367042c4f384b5096204dc501819d146a4d5499a89eb232e26cc6df8dff2b2a36a24d9d325055a08f432d89b293d7042c4f384ad096a12842588a3526aa011c03180992bee0ce4156823d046e196c3ee89b3a24e152c6848c590b42342a3eec047086a133c96085050a624fe415b86d704461c142bc8a450abe10c2085c63f02161a4621d91228217018c023810b01090fa66ea8b6a8217280c0ce933508a6214c3f28835242a0fa4085907f21da55ac00294bc8217011c0318b6b021625cc05743e9808e10d432e80af02162abc815410b808e018c04c8b6b042225c42b58902818303044d986470d22090c4f580c102150c4610694e08217191c2298853106a485442c89670486011c031809926ae280c51a829704621f8c16982d704da0fa4055810b04c60cccab581c300860624816410b808e09b40578973083e02ac0af819d08a6214c41a921510b613fc03795ef0216046c30c8c69239a0784557812d0fba204c1888b1f16362c7433087830baa2c82557c0432ad527ae4f589f7852e28d2418c55716b11a46060804700c60214348843b087a20c49ab8e15017e4c92348c9e700c6011c04284ad096204cc060869113ce018c0238085096204cc9b4864726ae28d4af583ff2bb51a461c185b1a6ae070c50140c1abfa4fec04180c1146a08c4121829726c64d54323804700c6114c4298859106a259c3d2921505ae0b4c1f6826d015e25cc1a48b6b06c60ffc2b5956b080a16c458e8aaf008654844fb869093d7011c21a80af04da03044f553fb946a4d8c9aa8647008e018c04293690962128425693fb2bd60ffcaed843b2bfe152cb018b570ae640bab01c04308de07f2affd5e92201576e323845310a620d490a95db206615ac2a58b56abd7018cafb8339055a196caff55db8c8e114c4298835008651829fdc647013210d426780af0a0a14c4060826d0dd64fec229890910a610c43f085b30bb51226244812e8833011c0318419031225cc9215559887e10ec8d75197808e10d414780ae89131224895864d232d20563938814a32f48dc42a8e038182114a244c4891405348e319955893d7114c4f582d2891312248a24b6ba6aa274e9b195ee891312244e9948921e2460c2c386330cb6348c8bf85451a66214441f8ff300021024701826b16d5380e023806313ce021425884b518b2169c6854d239c06011c031935526c628d4a0f95ef010a4da4afb84b520aa08f4691804318c2169c20449d38cb610ec023864d08a62d1c42d84ff2c0657ac1358b6b232e0ffc5b1858713a5465e0318047013219344848971033a097412a8a6b0b0e435c8ea85452bb6465aaf5cb4700c602149b48af3096212d45ac8b6f0a8a41dc2d395eaac0719340318047013224244b8935526c628d4aff83ff16c6580c118826306e209ac5b7859916d5580e1ff8b63010a2bcc25a96018b4e2dbaaffd5ef010a57dc57984b5047a57e65b794518b422daa244c48922551866101820d005e107c0574489abf21224a4490e4891357f451a829726ae02fc023806300de02640f795f704ba020caff81b114d60c1434286710d0625c471e84930af2240c47488fb11a615bc244861901be5142affc243033a070c08d95ff000a427432688ab10a621643f28967297a0b4c13680ab015e057c21a92f9239157fe2038467048610ec32688ab10a621643f2896705a609b4057841f086a00bc10194a12c0257fc8245601a04a509c86755ffa84e4cf48e455f9a6ae02fc03193632bf157f602380630132507c47a8970abf357e4afdd5f521c957e602395f71be257baafbc085264a0c1418486710d0615e411155f58c9a57ce45595f191825222af7c25d04aa0d22097c12f1ea1579eaee84192bcd57b618c943c8fc709dc3f146d1808a55aa097c6d11e89049609780cb0249054608d81508da3191c3688f49115621644b3829711520b541f18f468da31b444f0485d8346576a368c6470da214ec2a785450a963d2421d88ab2ad62144000883f1fe6103c2428f4d1eaa3d3c7a984cf24551b462b586472996214c42887e1106a20fc43d9461080a000400180431e9210ec7f9840f08221ad422c85830b0a57b42eb88190d2a1b44272949f10ba356c45055ed833a16cc20d8f530c4e188438a86610a3e1c9c7a755eb8086))))) (q (q (q (ReplayFast.packedGroup 6 0x501e2aa922a9b2b2e340e9947c8ba700fc13682811b2a174ca038fcb2aee15ac31f9221258e561491b815f02c6215422b81d928e2014c061963f202e06dc823563fa26e264c8495577807e05d40958931258a1ef42b381c50faa01dcb0295768ba70a5c2e98fcb055658fc01f856b258e55bcac2815f02c6457c4c9909eac7f00fc2b592c72ade58ee0ba904a9b2b58ec6ca92d5205158eeb1d8d95007e15ac963958502be058c871899320f958ee6ca803f2c7558f6b179454ac774dcc7dc5639907e1ee2b1bc05f03e558d60668138ac67159c3e95631892248aab17c44110a6214442a87bb0f8a07147658b8d03964b22b16c6f307ce0ed22e9c03f0882174c45e80a2ac571c5441b87490e9e2d6ab14c18702de430a69ec5b50ad618ac69e48c98c56102441d889d2262111446456278ae648e2073c83924ae039ab12c01f002e021a98dc6ab2635588e233815f117558862da862b0bad4ede02a93b6ac3f1ae431244ef898613ba6d4c5731b524852b0ed3f10c45586e321844ea43f159c90f56198d6e1ae43cc561788824e22b0ac2812265501e01f9373888255aa2ecc5b50c5a1762531d40708a5174e02a803f08824fd453185d326e5584e15487290c4958463dd88351135583e282894b88f6252ab06c1630346574a412c6f11049582e01f85050a16119c0af893eab9b062cae6560991825632a29c62d087e514aaa2c5412a89568626d95a0ac0f062c284560584860c3410f56038b6a18ac90e517f807e5182060d17f018244926ebc0cb1bad57fe23e85088273014409c55fd84a24802a59c163296657729c8c40303da00ba8c2c305020903060609543230916f62aa9390899716f4265879e9823169c60855f7892612daaf6c4d502b957760b192f8a30b453c8bfc0c122fe57748c2863f225546168c28eb7026a45b2af5c3610691482e2b8920aa2ff0304aee917f230b0b4489149798c7e25e28c1c03f2ad50b4601f82d0a2ff02448b6843b230a2df48bf8633230546160af816302ea05f4855905525be45ea8bfc43b007e024405092c516fa1ee43dd883f10a61144a8695350a76153c8bd917f230a133c91584850b2e1032aeec0c12a865772af3c485096d57768a280c12bb710ec01f950510a61eec05182752271517601c922104a2517223fc47f063604124bbc9770bbd575693c88752ba9538690a857304fa5382aeac4c708de05b427855a98632040a546ca8d089d53c613b86f70bbd538637b8da8a93f1bdc0b984f2856f1dcc15b543b906a10129a6d34d24f1507e07d832126ff1aa4284520d9e123d34aca8f1e942b2a342ef4107879a0fda060c0c1020e285252fc03902560c3c0bb937f241921ce0b2812b061e297a331c66310e5285650a9124a473102491c85dca83b431c0ce9562892b125442e535ba6b61ec29bfc00d01c52856753914f244220ec4b3913304ee0f8c3208a14a68321aca5751fd88da11a48fe5307807204ac93c846f02f24d0292cd27924b220aa6dfc78f07f511de1e88736825f11dc6df41078182041c09752cfa8a6485291ec8531225440e14b86249c071bfc38294f08d23015c0959470820f440c70181070d21476e41992208d231a448c551978c7e48f28c5c0392ad5440e0838ea0a05b49e423781792033507441c4ec98dca0e12701c107225537fe28284970f21375e06681c29b7f033c96b4a078fba1ec22b2c43f155d09ce0f68564820f281c083864704e6380a09ac43b0269281e0838a070c9a36fc48991569b7f216c27f8855038a21644b3803904a2562c039805323160f8c16b9157052e152c061819d29bd281e0838a070c9a380a503c64d140d31a62a2885c94fb05940f34a0790b2259c503913907c6412470d826d1429281e42a81c50256281a4f3c0952031208e267937e820f041c41195e91d2126ce429883528c121361f6871b0ed1208e74d95f51d91201e22c884d293d1f7641a94888c5f010c9be41079d5a191c083862f08a5041e75681070c5f10ec752410790a61f844f78647020e3aa42a58ea30c3309dc37b817f220516c675589931d09041eab580431cea001442c89670c8e386c751826d07c61f8ca5f8297048611f470d826d1d46214c3f287e1020e4b3c2ef8e850dd6059430c92f9099e3aaa083c5671d46214c411804f259e063c742809502ca16c42e883b5061a041c11145b190b613fc42987e10bb6206437584c10b61186621a818f0a19041e01481068b6310d4282853b03c606744f0441983124c1a1f4c03905a310ecab5413580ae04d2139d35b10a504d69c088aa818303046f480c11bae37cc51a8297026a10ec6f141358c8e114c42c89670fc63772060c0c1026a44920ddd325010904d6060902d23b604d40dd915105a2437a0ddc273026a28d40dd8dbf26ae201c6ff41bb8376280a168c5b50c5e26ca139ca35140606749aa9335026a011c03180991bce0acca0f8231046e02149b48de7208612c425084ad04e61f748cb4273a9c2452a09ac1351406011c13982d107d2062414780aa87d316c44f3957885a328d414b8de726ae02fc501804700c6026420c95e70236090c30c94cd08ce44cc13b83e30ad61904202943b05a109ce0dd91972b5106eead494e30ad616c408a83e8826b4cd49ab80bf1406011caea8e25037606740318de72bba0d2409a80850486) (ReplayFast.packedGroup 6 0x4c826d5c0452836023c38f8f531e9630fc7a74ca3887e10f47c34ca1889e34cc2a78f88987f1514aae4b03994230fc2d08ca28cf317fc2fd85c30af905a60b490b082171af425d408f811e4c4c047825b00964c4433c8a35054e0a8c140803f0e3e2c0c6d5956f27d2159c429810b0f764c944988db69b57389c715932496073904721932490bf1c6c5af4293aaf24c9a047c679146a0a8c140871f011e453c2c99559052519e633c825b10be09b4025963f146a4da498882a705464c9409d86690642087c2b3803f081220f43e18931258a05ec6d5467990be09b451a82a70cf2012409b936904be0b8c874826d013a569ca0a8b030ace17ec9e98885243e065c50692ed0205487e066815b2c460412874c25f00c610cc23e92cd282a533405e93b10385250601f87bb106a0284204840702be595a33cca3505461c7c33c859310be0274ad394c51282066c581817511762b1c233825f01060c74a3f4941ab26569ca628175087e24c496287bb0ace214caa790e890bf217c12d8287009658fc51a936926220a9c1519325027619a401f8321243e087a42fca3505461c7c2c9885f00c602f40db9363054e02744a0936905b64ec45068a3aa76304dc02484cf0aa211f44eb918504ad250601f809d1282064405387bd246e102455a82db158d4c3e219930e90bf00fc38f884b283a00fc9c480a30f6618a43de854b0a8a4ec491b885ea76300fc9c4944701461ecc23387bd0a8a153c91b84090ace18cc9d8565f8f2e12bc3c9541585f6546c2fd51918aae1c1c3cb45278a4e5432581c03f258a5614195c17d23210a4e01f809d05260cac05387bd246e1024a0a93890b2e2c0aa0ed41d0145597623e93d690bf522488846798e3e4c2c51a867904d60b8c031885f2cba59845a28b470b2e18ccb31565da616569cb2e4679946a0a9c151930b0e3e4da4046803f2cbe2bb4b308679168a166cab79663a58a05d481c46798d7619e2b30c03f0ae255f4b1d92c4acbf379cb2f565d946a597401f8aff01462bb416f87bd168e48dc2d28408acbf4c9435d86690cea1adc2be93f6acbb0b6c57f565b8b4a2d1aaa7c62908a550763de92372b615056a44910a8cf319e49924de58a96379296fc54d236949ee0be9068a4932f7c6058743181931f6339927a97670c1c1c0867326490e4e5d9924f07252ece5d7815b176622141d08bc0811f023c63e4c9ba492326a859c5090a0a3afe26a819099fb05f40bd8fe698a7314c67e8cf90b42314254ac03f04f655f4760493d8f8e1f243e28835038a2144aa784088657057c195919325be42ca0ecca9503b20a0401f80a3283a3afcb2d91b7127a41b275fc1d9152a0a0401f80a30f721f1475f919d088e017496992e3218e46f426a855128293afe01f80a30f7a48dc20487b9107e3afcb0b541d807e028c140941d229e596e01f87bd246e10243dc883f2c2e57ac2cb850f2345507601f80a30f7a48dc20487bb10a61ee441f87c505024514a0e96519156165c287563d85024512859c16302f642ca9d9d37902b531f663e9138a0bb594420441d983b20a0401f8a9520ba4b1405087b90f7620fc42993b3229d552e23a8464a1f70a0489c505d85020cae0ba817b20b9096612c82530691076687d805104da0a040ec825b06564b142b3940b0fa6087c0f681eb010a164407a8ac79566166c56353b3850211042298ebf8b2e143c8a2432b82f6057c8c9816325be42ca0ecca95050207641958eac919f068446794bc865700fc05087bd038a1ee441f87c5065622ea0ecc28103b23afa8c9c17b02fa464a75fc17b1d7d076654a81d92c850cae140809100aa4b249d9832b228943ee140965b21f5076601f963d03b2552c962565b84f644e287dc28118fa43eab2cc409080e595e2b384672b2d569ead39132a1d309b4219926f0bf6564c38389310f76214c464913d04f643a25e5c30f1795595621d84508db71b6c11d8348a98b40fc13d9028a7b310cc2fd959d298a142a9a0c3a117950cae01f943f06b601542239481296e4d7471886b5021e08ac1e2832b25c64d02954d2a9019e4f6290cc03f030e4864b29c6f5147d364621993092ac60f541c088850b8a17e26c7cd8f1b221a1ab0ac43f2015542e1e582f6a83b4b4ca0e935c89ef1bd427b499193224b8a9dbc44b276d53160af950aa7b34f4c9ec5383834252f20a1c14308110766220803f2c5e11440e781d9276d47d602a943f0882515405c824323e92a561408fd4919318dca62428185022a522d8c1ab26b90a062d8803f05024e0c38f8a35052e44ec2b585b51191406e2c3901b10754e0e140803f0ad6102441e87c327060a047e59131007e15ac204883d0f8620cc3e28281258e50840b191352c2a424ab28d32d1065593eb1f82f305f20f349208964a207160c881564d8692581417b964b87a2188ab24c2a3054e4c92b23c29305e559160ba817b1f31590e0bd9132ac0b0a94b02518586164612b20c19d02a958fe182830904395856ab1819d26b958161548348abd754cc293c527284157364988e74aaef05f40ba8e7c9d7b05ec0be8ebca05b15348164a8580a2042c00f806915094b36ab19309259a5732ab4c3052bd516c62d896151529174eb0280768b63174c01f856b28c220f491b87c310aa55a4ac28931258e057c0b18e5f0b6239d22e9c5d31529)) (q (ReplayFast.packedGroup 6 0x48fc44f84351ab239ec38f906c9ab3356476991b7105249e26acc71f1d4d039e073840694f7002c53d8d591c9e4cc47884d7f81aa552a6b5c365283d356653d8d590c2135760db80c29ab329ecaba88410f76590c99947358aa2123c39a4c7198e21ef253dca7b27c6355e0058e4a9aab152cb04927894f7002c9f18a7a98f3195c63c4d518cae342253dc63314f622aa684c5570e0e10ccac793c70bf132962b3958e98f31c1c2fd4c3f8f7220fcaba4b6183464cf42668e2a8bbf05dc187827d0de6177a53dc8530f76573253bcebf0a11297e78893071ee92946315861092e706dc6e4488980163a42443c4c702ce2092423c095098e015c222884690534954aba471f80ae3fcc92a92208c57015c923461180163a9a03ac057049a01d47f945dfac5a20a42ef46078f7a071496545ada42a20e492b857304fa297a2b2c857089d122626681a302c6024422480a10f721eec43d958110a6147c3038d3285b700f4a3d42a390a64fa212fc633087e4e2400088ab272e3fca047d325010d01060208177061e038a005c48926261c7c04790e7011e1c7c6fb8df9011e002c38f856504be4d948b09215246e21547139150811f0b6c04782a300160ffc2d690de8acb4da424442db811e0a8c00583ff0b5a122471280630e3e10fc31693690486097c135856526c627cc16d80010006372c7108db91b9e374426388468acb18b42da856521c643742b58d330b0e214c53b94248acb18b488091110ad6161c2b245ad8912012465186111bd216b2308c04500c625cc6aa45ada42a20cc2b985b50912389438f936904be09ac9b2914b229a4c7c89f858714ed0a8e00590e50016453c04c80630016122402483ff0e3e4da413585ad008a023c71282a318f238da2d6ce1912e215c42c38a7a8547097c0059365187d023e38f808f1ea616b4244871f146a0a8c2c9800b07fe0a9c14b808f0c2235646ab8f370526161c2b5862b05c6345a308c5b5242a20ec7a4889d088a161c31586108b5b1c7c51a82a30b26002c1ff808f1e7e2d847b745658b5a34cc4438854891315944448489011e1c7c7bd84890e3e023c78c804300163e2ca30923710aa18fc6be8d7f0aca34cca8b8f868acb2944244871f21cd1226528800b194a011c2b28889221640c40218d09210a34f413680af086a280c24491069a134cd4a7195a28acb32945288d09111215948144889808e018c44f930b262210844b98d5d113e28d41519311140604549ab8063008e25cc142825b245a002c04c81c302964e4409d93fb0cd20c842bc821e85b728d402380630486097c16d80af12e615ac71088890b0e373a684cca514a2002c68490371b6e36d49888a3526ae0a8c9924d09994a011c528800b00c6342444f930b2622108421a8973140628d49ab82a31aa23576a8b84b113ad354608a93fb1c6e4d2c71f4d0980164392652ca51011e329479c8d6f1ad64c44b248a34994b29440478a3505460a9c6848d511a9e32947834d09946a0a9c15182971a123c74528808f00c6010c6ae93631c864c440428d591aae095a721c62d087e16d4047813b1c863d0a6aec0431e76096c6ae8f3c9e7718b404294611a7a48dc1368855241a34cc6bb93249e3b18b421f85b514a2023c018804b146a0a5c79b8e43a03651826aec62d136726cc6994d098016023c7a84ca19b6e36d41a44a519a121c7c8a88d5d242a48dc42a8d091942011c031871f26ae37dc6fc8e2726c629449b24e27a2be18fc6994d5d9a12002c38f91609a1301146848ca31a7a09f48994d55815e09b469e4d0980161c7c51a82a30b2639040f783ff233a2d862c3857116c130fe0228c3f22b9328638f808f19423d4a651d453242932860478e411e952ece6b08d5d0691002e721941b011e002c12d8f328767100c20f84290bfe55ec2fe400ba6d2390ca0d808f0766002c12d825f1ab2355c9b2400b80c602f41d981b71c860674a0d808f00161af435c8d511ab2355498593112b2a12c49cc8d728017023c721941b001609b49068063017a0ecc0db819d0132545c7838f1d2b2a389c79d43b39c8628d41538063017a506c0478bb304b6097c6ac8d57076642c25d9ce43001609b4a0d808f241a2ecc7218a35054e0a8ca0d808f0e3e3d046bf8ca49767018c05e941b146a0a9c72190b10362023c005826d241a06741518d0917663ce46b78ca497671c7c651863319422164428889d10f63584992931117653426a0d920d146a0a8c32b82f924821aec35b8d6f1a12314a906cd5721d3012cb1f4d098c6635a46ac8d770b0e4c442a284b11a1142c604781c3022a4c447994f439ad2359c9b24e43a836023c7a5941b011e1c7c7a98e41808a55f2715c7e510fa147a6d5c5712ab53296992931097673cdc79e8f430b0e151438d860f0836147a005c08f28361c7c5d9931326d2090c799800b241531c691b840a97672ecca0d808f00c602f40ce8c71036e4832638cf0918e23d3a63cc54b2ab931c69a58f4c9767506c04780630e3e36ac988804b04b60a1cb1f8133027628d471082a3054e1aec3348d691ade35fc5d983210c66161c6b28c7918e232941c482e5190536aea0d808f1e6636aca0d808f00c61c7c05e81b71ea63d2c7a785450ae20114b0484088017002c7a992471e9136aea0d808f1e66506c04780991b5635846ae8e278322) (q (ReplayFast.packedGroup 6 0xf8c4cc433ba47e013c341867106120c1419d923f04da34d48cb8df092df04ac554489b9136074c0e58bde91372e140e78b7e90330c1c18287a7962e2c8c1ca8b3c8cff02dc0d08dbc8953372c15d8339065a098469a824915d50cee2bc822482533754094896f067636321e0d1ef26650cee0ec86830ce20cec2548097103219fc02383c10f4e014c02e89711c3237342bf95d88f4f11043e280b7033a4b8c3d38dbc87830a141e047a7860e0c2c4ca467f90321f1433f833b0882226c69f80550f4e2e3244dc8190882226c569805d00aa34e2569c7c5060e0c2c05b92e315a306744cac15d09b637ba44dc33b095234c43ec889a9033214433f84a90676110440c8d4103122654568950d1b592b462209426932b38d45578db09033370ca868dc08cff12a419d8db71b7912a619d8441060e35e46a98d4909524c245578d4e895335e42208d711a861f1433f433b888212a419d8d791ae22f94220867f90a218fca77433b866e0cec09f81bf0cfe058406c81a1027e0654558467f95be025c0d084410cfe19c41848307060a0c2c40c804711b62b4c568802f00a602dc3e387c510a2173c38889951c09173e4f784410b9d20666508db1103234ba650c1a1088201346508d3f0a96059c2638be50fd621bc0f084f1024e119c8c24ca1834211045c68bb38f8a2144aaa4819888206845c687c510a21f1c4f785cf8126152c0b384c729de13cc2e7881895bf068433f8671060e0c145698ad11c161c444cac39515bd12a619b833b027e06fc6ef8435132a369c02684a8932b06841828ad1113e372c1878dda92df04a46ea8339066e0cb419d896f132a2ecc6c681630342359c6ba826d014a1ee43e28ca09aeb0f046e5803d25a637826b3c1630342544469a4be58f8a47b4467499592de04a45f289949a930674183830b1a92354c0d5815d09b635d26a1d35d1acd26564ca8d2d1b7a350619b833b060e0c2c0aa93791be934b606c819a99434d746f04be5825225bc4ca8307061636f426a815d033a37846c6804326ba1f1c3e287bb106a2144498840728fa119c2a793d71b01265618389951b4e4c246de499586720cdc196833b17663634af58dec92df3754094830706160a24a0d8d351b1a26546de8db71bda1f649d1896f2c8126564d193ad1b4e386c6f647a7a5c606743d3496f860e0c2c0c48d85274606740d5815d09b636ca44dc54b007236246d19533277601344298127106a25bc8c247a7860e0c2c6e18be51c6512a60c789948783096c874412987821e9c6ea84a9113604a46e8489b860e0c2c6b38dad1c2a4a0470884cf2952226a094c0570252353c96187af038a20fc42a88211b9d04a619c8337065a0cec140938f0a4e36cc6508db10866133c09444a987821e9c6ea830709524c240058d411aea34b46b38075087635f41f48d791b9e561c4218d8110aa153c2284d4189c6002c44d8d411c2a38246e2489b8016138c1408d430866133c6e88de10253138c21d81290f7620d4ac5889b0a7611426a1ce191a86371c704c163260204a26efc339066e0cb419d8bb2895312a46ef8d71001634b46b38dcf272e54326efc4a90016377c69f85271a71377e6ef85271bc1377e1838e331c6a25cc6e181631d961eec4298e212b0e38ec556c54f2929215e39385550f2d12a619c8337065a0cec1408bb287831e9c6ea867f0ce20c1c182830b10ae3b140088921155a377c6da934f1c7a36cc71981890782152c704871101fe12a437b8b5c9bbf369c4908e251bb637c46f68de11b7a152c0b384c70dee539ca864aad9baa002c19d832d01b204f469a812b08262ab23d3cdd50f4e377a710ce3900ea38426fcc1631d961eec42995349bbf0cdc19d8511038629cc42bcde100ea37da3d3cdd50f4e37b442b934b1b4d215e6ea800b10ae34d26e8c00b1a69373e6b38d7900ea557c6be8583152b0aac2e093ea90af37543d38ded087a4f04aa68853106a0c144da8467078256246b347a780160c1c185930909aa2a540ae815f031a06742a2843d0f4e36e4696812b03c21fbc42b95349b7300eca4d47a79a5e353c3d38eca9b6f063454a4db589b6377a5f2c4db02b92f465f2839517a12c9e34b952896372c9c58d83891665355e06391e0952b13546fa471f80ea18461408f48888b001ca19425f887e462a03ac25f00ea01344908e250e3e002c30886331d5a111454a8ea89a7b002c7564a958a96113c429885113de279c7518aa11d5654f4742425f84be1c7c00586111aae024422286331d7a2df22d5c6f507ce1da212fc71f00ea002c3088d3d0826111430285ab0122097c3198b7d02f62a5474a45ab9c92522402285870c6615c4aae883b106614ec3d2883f0b564ad423e86bf2bcd34f603a80510016104c308871f0c0a355c12f826d14f654ea61fcd3d2c060004996888e8c231c7c3084a7b84d648bc2bd8220911302644444a49890a4a5a38fd3e3149201d402689210e3e453a524d3e322663d2c0bd8a489113133c2a889d71111292661f93329113133c219847d025e4ca43848a48883b133420e814680eb29ec03a93e31c8222222ecc5d9121e21649f44d5987e61e6a53dc075001629ec9f18e7494f729ec44f843500ea002c9f18633088a3aa4528c54b269901d66ac807514a240c203ac00b1d4e04ac01a8d5900ea437a6acca7b0016) (ReplayFast.packedGroup 6 0xfd433583050ce60964372867b134e259492982411e52188c2c64f2985d6195491787f49c0f0d941e5838118fa19ac190830507ea19cc12c86e50cf62214929892705ba08ec17287f50466107c6b9c5ff0af130365dc88ea97832f046b9817f1ac92f060be817b1c0d137e5e083cb09be3ca492744df884e137a601c3cb07012e465c88c0317fa146c6064c038a2e14546014b9197262e442898b9897830d941e58321177319ac1c04b51959a2d442748b5c976f2ee45e084e7176d4abe1b28321027a1aaca0541518796494c0e3815107ea01ac005802f00a204f2929c1eb24a5498e97f82fa846703e4aa8422f846608ba92fc8ab272e5202923c0332c5d48c62e48430a43f05e49954e3f9c7e388226fc42109bd483e2379410a41b06ac9db4e3b80ba3fcc3198e3aa3d300fc95792e2a3c355049625197888e52046ff8485085648aa8c2c59f115543d6ac595348f4700e43d189ec821301742238108a1d3170421a818d09aa0a24329895b26a217fa2e7c441034202dc3e387c510a2173a858c047015d428e0d58db2810f018c05f808701122e1408b94fca0b7110441992370f8a20fc42a935d290214542284cad887637fc951913d10a219244554731841a32b2117c22f005d1b7e36f8730a03710cc26787072962588c2854f43807e061c98c4f418132483a79fc7070a111cae39583d90a693cf621193ce9a2f14043894c6198c243b41288e9698c3092c1268eb2908f44e42b690f9210243f474a884721e928de90a8c611072106c51b4c61808a589a623c59f0b2e311a62fcd2505ed31762cf8c5e98b7316c68b8c5d0b32318268bc5a70b42345a62dc5a90b3a168c62d4f3b8aba08d270ad24f07a6542a26fd24f0702033426f8e1484c30cf419782609e47015401c953e9e3b136c9e1841903724db2467c441119e54ca2b2d2170ac93c1e9ae93a72ca9282626d8a091b913b2e01992310a1d3af62a5863f08ad3926311861f047a164252ec83514b9390e37b8bf49c7f0004ab544898a8a00fc2444e3d80ba389a71dd39728a938e621592a280e301c4b0887b09c6b02846f78b7c9c67522c16d4e2b88f64ca26c4c08d0112019c9924a07940e50fa656c3632a35325e182836306913256106950098530ea41cc8cac984f309c64a8c290a36327a613cc97184e144c6154c978a2a145c64b4caf87160e941ce8cae99bf339466f8d8919c5389ea9a93a725c5388697193a71a6537de0be817520b537c60d18df6991332246f84ce58e2a33926c2c7491b092c9e1ca8b269a7309c469c447f80a211fa34dc0cd266d0c5e34d83169aff13446bf412580ca049270cc011269d385604d93049c23463c2044e0b8dbe10c24e1c9c3266538263e283509c0b136c0db89b09c0703340c484db033a055a6ffc05d0e4e0426311861f052e160c0844dfb8896024c3cf4df7a67a15140b0812b25e137d6851800b1f5937c692f91389bdf1ee43de883f246e143c2cb84089bdb00fc9c54de1a47e2662467c853119e21426efd5f12a09376e572913c9bab01143268571028521d6204887509e537462cf955e9b9f114c9cd92c89b9b11048c54dcb9d8a02fc9e64dc7851617f26e2c97d0561370e1f6913c9b83192cade4dbd8c7a2dc26d9c44d26a536c61f6864b167136b6220956b00024fd249cc93929011cce30d83db0e65369e00a801d0111368e00f8017011136366c48cdf1a5736246954ce599ca337c6c48d8c99cb1d143a6873f19c934ae3ac8d2a9b131d7c3a48d889b1b1d1439e8ce09b131d546944d858e7a1d1c66b410785c20da40834c71807e31c40534d7d807e498c20547ff8ad615c479f40b98ffe02e26bcc4d50316141a401c707100535d61f381e69ae3189c31087270cc1359ead29404919f1f943e288ce9aa727cc0db8db500d6578c4f0448f8aa6133c9158727091e380c6ff4d4f836e14d26a4c4d709b210ac393865128be17f430f870326c1350e2a5864729de214c4f787e10c3134fe31d843f08a934d603180c28ac708e42b1859086a306849ae431786a2037c18b4d319a6234d466a874d1a2534e613d91209a6b1d2c3b18ce69a631d7c3ae874519b1045e08a8117017934be7b28f0d02da3c8a22fc73d1679052eb158b5e81df046c0a580ef08bd3286503921097cb015c21d93812a092e1691483d901792dfe291843095cb10cc383945e823b118408e80d695bf013c9ee4ad380aa54c2568caf315d60b1c5724417a7be557a13fc63f007a09fc8f48417271105163f2814486130c24182805104452aa62e0843327dd26e613180849333002c06049958b3a16a4578432d8b4a585a094c12905760cb44ca4819807e4b14051815f28450cee32689b8866f053c0cb432d8252376c1f182bb06760cdc19683f5103217b459c864d02510cee094833b05760cdc19683f51bb60f8c57e433b867604a46ef82751bb519fe2a58043284e11bc20a941086770cec023809702520aec19b832d1bc219fc6c6806312e20fd42548dda8cff10ec15d8339066e02d402e82b10cfe1f243e2884310a2143c22995352922160c314864f1bde37dc31287271bf519fe183830b0cfd26560608d8d025237842208307061601746f8864708a621443e2867fa5c602dc568867e8d0710eca1344a987c623c219dc12906760aec19b832d07ea376c1f184a88ce3)))) (q (q (ReplayFast.packedGroup 6 0x251a1e3cbf517a60e645da425784ae0f1c5d3859d17510f1e2d48c1684af2eac60d859f1831027e12b86ab013e0d9419081370825027e2bd822f04ae1aac4758365064205444ca8bb905d6027c30680fb060a2c0438a855d07c2259439d8785078d0f8648e922d06820f3c1f8952b2a4a142494583e11315157612b855d16ae0cf42c84b57845e095c1b286ab04162ee43068b5696032c045dc4b579e522592596c23f0b212c065a683d10ef2259248ecb9d0b422fba2bdc2570d560d9419089951772027c306878f12ca536c19e857b026e2cb2374c4650dd21a1a2bdc78f12ca0f4419e834106ca1aac19080eb045e086c0a88305096215ec9c892ff084e10a452286e90dab17942bc457b9252489a12bc151045e26545dc82eb013e183412b80fb060a247407c80f5044248b40f5894f16d215ec258856327ed15ee5ab8b290e8e1b545808ba5178a2fe41ae85a10d1e1b0460788ad0af6230c302940296030bac5dd913d072e2c025ddd2410f0a14245e0494f8d720f44ab4491d97720bac117860d0fa60d944a7891d231204f24a7c365064219a418294db248207ac957491d86ca04f41b283210cd22ee4175822f0c1a4a4c4ca825702a20c14025940b03d655a492083d10962158c5dd891d02aa253c6b59525181d2ee64ca822f0c1a0bcc12b821928ca027a5cdc0eb272216425b6c07d165b27840364995813e18341728b2d132a16a4a284995932a2bca596c3cd0d7608f4ab4439b8b3e2db204fc151165a2e6c1cd8b0706ca095c5b286ab064204dc5cd809f159510e62f38438813f0d94117825717362d94355832101d648b409383971e8e3a8c04f890b121a498c029946e8737183412b822f06ca0c1410c828705d624045418c13146e347c35d839b108e16442c985c72c990e6e12b815119862574690839b227218fc8994b9b84ae23ac3558b64912303d409e460d845e096c109825704d7104c5a1425784ae08bc12d836505c20bb418284130c1a478c135823507a2171c31143ad81ea066a12bcb9b04ae159c11783ad040e0b741758a370d76263c4488233108e01f4ab4806d079e27824c7c5671772263a448c365064219b42b383ad05d628dc5cd813d0b220cf400589650b1a12c44ae87910e4e08bc143828511222ede00581d891232edc2b58f791dfe38f47b743ad845e0eb400b8051255d0eb65cd84b1045e159c11081eb25262e6c12b8151075a536c4b2834107a20f34b27889101ea246c2b1891d1777506c05786590846189a48ec19b2bda0642448c5670fa6030c9499391044203ec182922d02aa2eec448937f12392eee2bd84a10ca62eec0ec856b227205947964bbb8a6e2e440ec8bb78ad63e1248ec8911e7a299c28384330c4e1962448d525158d0eb62b3822f02a203ec18292410d7619a451b88eb0cae1e149168509178222441d690fb1ac905ae5db816b1e0a05cc789416b82d624725dbc1812b552e6e5a485a715d92bc65ce85a717e522ce190866f01ad095e2b3822f01f6004c0128425085a22cc12b8221050e0bac51b8af112ba1434a934af18d7622cc217842d084a08bc07d8365060a0c6ca9385070a1a1e1c4b2870b067a19ecb26858e845f03eca8e822f084a53ac07a842d0a1a549c46a426781ea549c12bc9550b4e24ea117c36524d219b433494eb01ea5474a8082fb02a20c14117956924820f4412b82670b222bc44a78cc1181e346468d8d1d072e1cf489e494f929e2d92578c3ad227a2bc42cd94ec95e32db42d38c650e7a319a133c36524d219b4a8082fb05da099c2c88083145b183467a8cf10b3a33ca306c88d1689095e1b2950105f6095c17682e704ce020c6354257a9d603d407583cf02aa0d94934866d01f25474a8082fb01f6164451b82eb01562c0c306889104ae44e4acb8a2c91232efc2cc8bbc84af15b479a908102c62ad2117c36524d219b433494eb01ea03ac07c951d2a020bec0a880fb060a0cf412b822f108e28dc17580ab15e222445cd8b0291234ed41d6889095e32bc451b4b9b946e0bac5cd860d976e16642d3860c976f32a45df839b18f52e6e17589650f1e195c28491390ada43e479a817d176d2bc632b896493c730642cd8baa875b278c1cc83ad1736169c5eb49e393c60e5c5d685a71841278e663859b1889224644883ad072e33124a7c5a115dd249e9d98154912330545ea83991775211e11c892684af0cf420f8427085214340ad8af105da0b8417391e304ae17e43109243108e278c4cf894f072e4ed2423c8471122235a578c02d00422bc412082e5146d2bc619e823d0b1a2bc432a896495e310a420f85f915e12ee62d385a31319263e4c78a8f0b4a2a0a578d2432c8d05461b283cb02a22ee49344a3798b6318c68f8c5d1a31249e11f823289bf05fc13e86f7146d05461e5892706ca0c14929896507ea303426f8885134e0e04339866b0cf631f412c8e07245e008411f8af102a12d3e27684eb169d2bc61b28c4f05d6195c2bc87f48c1b2e9c62083ad18c90f1e5788b450b422fcc6558d0519d633bc6498d0309d60f1c306869519f12bc657a8af11886312c5ce8c5518ae30f462483c70c1a13a43458cf9875a2312627c5550f2212d41798219189b31346278c510b3633e2627ccf3189b313c626859f19e131366268c4f8b2e1694627522f9c0e0d941e5838118fa) (ReplayFast.packedGroup 6 0x3ec0a8801700da03ac03e951901f2027c03d813d17720bec9ac80810962142421c815881032e741e38bc3176a0af4890407b86ca098c922808100f6020c1018947129200ba09ec06d00fa546400b813d292507c60f889e3182507c60f88ba50b322e9a0f8c5a10b4e303a09ec06d00fa546407c80eb002e2eec1e783411772253c0a8813d125207c45b683650d560bec10d80fb060a498c9c884270852128437441f192aa1ea449d413d86ca1aac9ac809f01f201b403e9519002e13ec405927328be0fea07ccbb91776005c036807d2a320d94a8d895d013e04f40ac83b7286e095c1e781f107f61c1c07c8267120103e607c8b6d17350ede09b924483e3005c03680eb00fa54641b2951b12ba027c09e815901f2095c9338591119a4e420acc2131252095a09ec09f0f0a0fea03ec06d01d6027c07d8097027a10d40ac93f911d603d444883fb0cde1a8ca75804b0aae4ca4943842700fa2d4c10380ae80fb01f4afb4159827a027c07d83fb03e205643c0857a83e31e146df850882b304f400b8435013e0fec0ac8e1b076e03ec2ab85090e6207c21dbc13d0a7638946b543ad974a2eac2d18ba8845f306c2d28c1283e3302460385a9174504f609e93f906ca546c95f87130f0a1e0400b83652a364fe402780ab26b22b2c56485a3158904f604f813d07f505763a98741184504f609e80fb00da2eec0548017079e2ee44a7809f02ba49140f884b50966128c29b8b91045e45520f8c0d901f607c42b38ac7096212843c38b91076e2fec5cb8c2118021a641d643b78d1a169c5cf8b8b175a0eb45d041f181b207c418d92bf076e13ec4058ac689f724745f943b781f612c4250879117220edc2bc880b0abe2d3a1dbcc13172a2fe460a878717fe1a2c1d6c4e7292d07c607d836505f62fe460a8ba5158e3184258878c82bb04dc09ec36500da02a407594eb064204f4027866d0d461aac0ac841f02ba02ac10681f082bb013c04b807d005e081c0554159a9d6055602780ac815303d40ca406d802e2eec1e7894f013e054407d806d0b66108c215815902ba4fe447580f5112200541fd866b0cda1a8c35594eb250e0eb427d929304da0a2c6d385cb0962128452c8515226e2b5c578917920e218bc8e4406d97760f3c1db894f013e054407d806d084205640ae93f911d603d444883fb0d1219b435186ab29d61cec054819b09c6155c9eb879105224a4c041865b0c0a0a445a58aff191205542ea8f5082ab2ca45b48399118902a606a80a92526020c1fd81550c1a529a0aac78f046a28b2036cbb9129e027c07d806d27f223ac07a83fb0cda1a8ca7589950f2205541d68591247e2d3e313865a95e31bdc8de867f20ed2b5e5b38b750b4e2bda4cac09f00da224407a94eb11d61aac02586a307f61e3c2588557075a50dc27dc20d015d07c62c893f682ab1354282406d813e01b46df81f102a22eec1e781552a560354a02849313290f0e27d83c2958f2bc45f6499586ca0c8435180fb096d07c60a88bbb079e05641b2952b06421aac33694eb12ba005c04f81f10c0208341fd944b0b1e2b1c562478d89ce1e1e6048c050b4e2e8a0f8c15117760f3c1b2952b013e04f41b2952b06421aac0aa8015010602b4148899480db2ee40a88bbb079e0d94a9583210d561a8c336895d129e027c31183fb0f2212c40f8401797760f3c5dc894f013e05441b2815f00da0fec3c7878d002e54ac0ac8321085619b435584b10c4607c62c78a2c802f057c0758ae1012e07c421484230f0e02cc008801716a51e1e0af81f108462b845a7924329d507c61b2809f00da0fec3c7878715c207c45a89359177a155c56b4bbd886e17e20f8cae103e22d460af8b51009e02aa5a8d4eb01f202aa0f8c09f03e22d3e1b29359013e01b41fd878f0f1a0834258943683e31734147406d82be2eec1e7815103e254ac0368ae195c205940bd8f1e95c33d1c0b1909295af2b5c0bf913895af44e40b290ce80db07c409b815f01f62b84284809717760f3c0f880f9129e027c1b28b4f083e10dc30680c100da2b5c0558233040e49a433784930a2a44448bc91b52bd247225a7c15f24852b8604f83fb0f0a1e045dd83cf03e22ee40af83652a36025c07c92430156107c9ac8731040e2784a1b823300fa01b20f8cbbb079e253c0a8895d29d60d9409e804b02be35ac0f894050c1a02b40b441f1a9d60d9409e804b02be35ac0f883210d4619bc07d8ae1015a02ac20f8421040e05640758b5300fa529a570c0fb15ae0d94190866f02be35ac2498515226e05ec7bf4ad782be2d3c5a8460d884214d228ac60d0a2a2b842898ad696ab44f489b85432265145628a851716a92eee1b2809f07e92ee604f8365079a0fd25abc0bd05612d4e1b28233005e53ac025813c91670f3c0e1423b879a08ecab440eb86ca03ac4594b018e8e309256cc75318390f863a883e091230d944484995aa56055494994ea830707ac110416b82ce3eb20b4c16b132a56ac0c18168932b05ac697498b8f16091a493c7b52265211e28d94ae8c1b2d7c5a9851b15b115ee3c685088abb1adc35c879087c330843ae8c0a845f2fa45fa84e717d5027e0a880fb06ca0c14117809f0d6e1a8c12384b509660c8447583f124821e2c3c0850901d6096491683e10aba5494acd89268abb2fc45ce89490b3e211c5f743e1aa4e)) (q (ReplayFast.packedGroup 6 0x3d60d0898a813f313c8978c5d083e0064056913d013e203c4d788ed11e237ac60488e9269e0e543898910813f313c897841f003202bc89e80ad025210a4201802d004200ac46d809f11da03d447882eb05ce242446f860b11d20e5448887131a2e23f42a281d311a625941b5833f06820cf41e8964d0b1e28145ec89048c17540416ec5a9121903d60e8838901e9027e46d8c4f225e317420f8019227a0b7405689a70c1623c40e8809f01eb234c07a88e88c17107c00c80af134e2454473913d08520bac17383cb1212188c70a88850c164d3c48891d30dee476204fc8db084e00b400c8021005607540e883a111fa234c4888501013d0b7620f8019015e02b416e88f1135e236c0e888d301ea23a41c483a111da4a0c48849af883e0064056880f11da0e3c1c4891111d21c4ca8d818d135d317620f8019004202f491480af015a227c16e880f11e223b489e838f0712244447487130d52063c19249bf8d760d041a286b9137d313e15d83fb095244f24cac429189d105e01c89950812191c2cd841698b74c0c765859b25890b06223803f080e511c5318833058247aa62bc447007e024471a48cda25e03047fa88cd2021315612181270109313ea208e4498971a942bc4bd9a35a161c8eb4bd1813213649184a07849a281a4ecc2772249085e02481890155081e1038217005d0376087835f01ba1b024d2c33313490c2e5e8838907422f6216dc18105b5035606a92d8816f110c02e81ab016e4bac4ec40d586160354a6a432186620c849e44c49887a374a622c649225d310e4948c5297df2fbc0bd817f02ee3c4a620cbb51252187a61ec46f203243da612cac9115520a641484089847135ca6a4c1d89b2535260bcaed182e2d1a60dd4d51833252c96b459f968a2bb42cf8b46982f16a45a444f98a0213e49a84c15a27a09d48974c139146303e19e859112f9303615489c6981700d49074c09935e541a602c5ed0efa1c4a385c6d70d3a1db438543298a26230c92e95150652515a600c3df0c520b345684bff8dba1c425fdc69f0af12fe6ae4802926892fce12e804b011a368c1b2821c97df37dc5d58f6497d7136c6a743bd821a0ef41a54be98d161d4c3604bd78f0223125ead29d0a3d2f4e281924c978b05341ea936a97870da417383f497830d841fa4bbf899e142a5ded46301492eee97b80c297731acc11683c4976b187c11e8622975b333467f838f197d2eae0bc817f1e192ea639386552456127c3cc4ba7807a09ec0514ba58ac61644201802e89ef153427b4ba3822a22ca5d0c7070866195c1438d510bfe56742bb92ab08ea4f5a5cfc3e302f653fa4bbc4c702e609f44bb84f2973b18dc8604b9b8b8210cca208a4514ce3d025cbcd0b1a1a1d5466947a988ce1ea25cac24b1b5509c613893889723344c68a875519b12e2e32993f296db0ccc19781c6964f1d4c2738b2696d30d841b4822296a700049f04b518dfa1c0c52244f59072485c41d890f030a1bdc27a8b4f8836175a0fdc03903f526ee13089ba965f1aa41904b29886e53d243ac5ff0bfa1bac2b3887481eb03d4a754b21888202dc9d3953295e348dc42a883d0f6e20cc3e291f495b300049d74ad785be48a2569c4db02ad2b2601c8ac580ae374403948eb93ba387207cc25b01f2368c046821d0d5623aa559c8331c72255252cc25905ed226613c91f9111e22643e287c3240e0004a5a49e38f7648f24d4c5672815266e26a80cd26a1265602a844100724f424c5d35d274e20824aec25129c905160a287c692ab20cc91b94c910aa14ecb2a494992ae21ba4a3c4852569154e2a9901a92772e140e1491d80724704a1f48cd8c8e37b2463c56724fd02a63e9821f01523fc22b0c5610b21211e2a4949489d719445294473a45201a417995ad04b1038627583ab01c211ca0e4c68f108e072436048c586da258a45fc3d1114522f635180512a0121ae1ec91fa86271a5c1d0831289fb13f42ac48618a360f24423951510d6231a351c6a32a05203e0a6849c8247048ca2d47aba8da005a37dc10f08b2037c24689a9025911ce34a8315101e1eac43088bf08e6199437d48918dbe24ac2ff484f888210fc780480b8dd621e23d4c56708151e462d18b488f1b16d4226884e8f0f47bc569477b895612943cd46e98b3a2422346cce51b1a33a233cc8bd13d919be01995fc8c5f04a4706460d8ad62bba2eac1291bcd172e2cc890c8af72c841c48b2e8a5f14bc1ee812106fe19f424943c5878a04341a5450980aa51c227dcb5b16ba1cf45af443997e62e742d48bf0881700fc4cd840a87c310e460483e1180d10e621c8c210eae306a21cc75d15b110be33c83fe85cb0f3417283fc885b3d34893827121c10f1e370920881f7012c07d43b7848e50da133c421079e0f4429c4183879e0f3469a40f984b603e20acc441155d05462208dce827b10b4213802e81f709540c140f980961f4c044409f8ef61562040c3452b3501f6212842f0c0101ee5a494791685005e1b2809f002e0cf41fa406d8a2e0f24a8a4017813e05441b28bb9002e01b403e951900f61a8c123898b06421e0425a813704d203e49ac808081f309a45f68ab30b4a2b2203dc06d00fa54640758017013e0d9403d813d084a107c07c9263292503e65dd801700da03ac03e9519013e01ec1e78bb901f22db456340f986ca) (q (ReplayFast.packedGroup 6 0x559219fc44909950c5e01b887285cf36dcadc42b982fe56d20ffc26f03fd08ae2018234844f2444087c09f0456043c0168019004200ac486875311f9043e17384b1044e2454087831705ce25b400c802105710c5e04f822704560c5c08783d107f20cfc04f822b0ea21684087433f84562432173c22b14560b9c04f8751144d0c5e54f8751152d0b9e115810f013e0b9c4b6899485cf08ac173898117b20eca173c22b132a027a115c3bd021e0db404f822705ce24bc11542e7821e089c04f8427083e006401582e7061a0c5c53a8b4d096a12ac49b849f0a0a292c08280df0a62139c2a39070862f25b417fc8f50032008425a82b885cf043c1b682e7044e091c4ea42e7925e043a115ca970eae29d2087c10f11e1089e1138911140a027a113c09f04560b9c113809f0e7e08ac55182e785ce1cfc3a08a6885cf2a4c3a58a7084571c5404f8427083e0064015822b05ce12d425784ab1266127c5388247148e141452d853113a2041428980df0a9a41c2173ca2f04570d5c04f8741045629841ab84af143d08ae366809f0e821ac434982e7096a12bc2558925093e091c51c8a4f04562702173c09f0e820b9c50d84a714250b9e366809f0e821ac450d86930966091c24d891f136e285c115c45905fa15c42b49459062d043e04f83df021e1c543a189fb1536089e2578a2e821f244404f875b14160b9c0878c09130e1ccc33586c91051043e1738a0b094e0cfc5dc84af0b2a28cc24d87330cd61b2c37184b30d9226045098a1f123e285c4ed8a2306aa08ac34a810f0d6a116417f83b9044d0cfe04f875908061004441869f070e12cc1ab833f148226344968a8b0936267434a83550d6608ac52b89e9021e0bfc1dc838f06962024376824713910b9e5058985077626b417384af14650b9e04f8759085251d425782e7070e0d5c31042e7944e260450f861705cd26b62578a33141e19ac36443bb813e1d6c2018c09135a14bc1dd8a4f0d6a29b412386c9046a27043508a6505fa0d3451c822d143612d4492810f24b529b604f8987105230224c2ca0b013e1d6c5368c09130e26b44b48bfb10532614530835786ae20a24c2c98517b2166c5324bfb8776027c3ad8403048e1b2411a89c10d42299417e834d14721acc1168a1b096a24949fe810d23ed20a644188289773027c3ac8aa3895e289a536ca0b077b12bc47a43578bd229b2114c35708060ef45dc8229120a08d446f4a0f87ba54da505c09f0eaa24324fdcc09141e282c3a089fa930f261c549876314e1261e3ac875b14d11aae355898695372a6c3aa87491545291635c86d70baa2912536c40317f51aae3558a750e9229b2355c7610e9e2a7a2bfc6ab0afd31862148c5d879a592a627c3cd05612f662018bd8931f262448242eb931e0baa2d0c40306620da42c885a08b2b100c2ca4c0998122a8c3a78a7098131d6c3a18a7495372a7c3a18a9a97b3185c2c64ad7866248ca547c6b90dae291253fc9a112190c4e1a6831294bb10a4172c96d06d20b943134a058e7a24324caca2b145e1cf451949899312237a4b2c4b1010920a6201802d0032180c2bec69f0af9203e25a80848b432a3c54585a1131919c69928ff0876728ac2d08a22867f0cfc3a6875915450cfe54b87431525027e19f8c4f225e027c2098a5c813f0cfc04f86711cae00e44b28f8d1b0636048a4880f0852107c20085fd0bfe0ecc2b394d50dae31044148f8e8ce319c419f8965229226548e28ee9116205ec89e49958baa29fc502833f144e203c01f91490852107c2fe8567081220cc41f89952aea18cc76b4995901e0ecc214841f0bfe17f4200899494ff281452ec629067e25948a4840314ba194c2c68a230b0e471c09a8eea94bb471409a8ee8940b0cfc2094995932a535436b8c4122c92596502828112c928168a4833f013e44bc502945d1cad2816897880f04f2238a19fd149013e0cfc7aa4671982a19c219fd13d02f602448a9843b101e10a420f8b7d258a18a42b385fd1332076419f4671a25e203c89e83fb0ce126be11a89049313168448649458c764e22466c05d23d1203e89e809f101e04a44668c4f225e25147b98ff502f6262431495eb258a0a042b389ae931309b4407809f119a25147fa84411ee644f40bd8bbc928b233404f880f04da109c015843b128a37b42298f0310a2017471387c5107e3e241a8935d29023cc40ce848525e9251640788cd189e44bc89e8629128a259604f8f54928b04a42148403004e05ec29381d918ae4b148038da11b1523364078965016a44f4136817b131244bc1fd83e3128a2334326913d07c605ec05287bb10a61f044b38129013e00846f68d3305aa46b414b80c3036e06444448196931309b40058a05014a1ef491b803f08120a044c44a0580422b5a4c4c567014a1eec42987bf242e10a420f89890a96149ca6792772361262609489af255a35144c449af8852100c0138e1f23624a3c8d349898852100c0138ee9251e3b7a4b2c09f00423dcc19f80751d8a3e3a19fc33f2279203e136809f1efa00fc89e817b014e1ef491b880f189e44bc0ec8409050e15c4887480fa27a0cfc8d0802100ea3b148e3409f813e454a305c7c714ba1f22254c6ad06490cfe1fd84a9225d0bae53f89890b522a0a04fc019189e44bc490809e85cf166c511409f989e44bc20f889f013d) (ReplayFast.packedGroup 6 0x54820a6c02d0056006401088fd01c223c420f80af015a01b44848763013e58640a688e927f21cc4042959e829b038447889090ec6027c036814d03b61a7415b414d80da05341c4829122650ade07088f100da100c20085d522421a1c1c486dd11d90a5607088f100da006420f80f7015e0aec44f8921056e5404389870b0d3a3014474873b122a2ffc3888909077e23b4365829481ef03840368403080203dc15d88f1056e1adc34e8227013e1df43b68909122a17541df868716a21b2c36e88ed052a23a41b3926905960be416384d112050b2e12d959e858f01b415b869d044e027c3be89090b4a237a15bc02d0056006401088fd01c223c415d806d121a1d8404f81db11d20c143548a8f0f320b8c34941db81c223c4486876100da52b445a882f03aa0fbc46d88ed178a076c46b429587120fbc8999139105a18b4a8742918c8e44e40948b50829b01b4476890925060b1c4734121805a0064010802b11fa243448a88ed024223a41e194ac81fb03f40a641f7877e22b446181210e4103de0fb80f7044f0bac47f40f781ee07dc036840308020a4418386dd044e1a1a148c09f01ee01b4148877d12190a462ea829105fe0a5447182cb12110a5689088e3071623b2148c0e1013e58640368b51052103de0fb829501ee027a14ac6bf05d903de03682b701c21a7c07b93f911fe23c439d806d06b2075447b88e928ee236c34788af178a204c47683891a5a0c520fbc06d0d3a07dc48688ff013e03843b088f083ef0adc0fb806d0d5223a20fbc06d03361a7448680d900da1c0c39d86a50d120384a56835f06a622bc0f78813052a0c540fb899f073a27fa0fbc1f711c50bfe07088f085db03840368a450d550bae07088f100da1d3c5228914856f01b4213802b26a20ada16ec02d0056006401088fd00da109c2018401151e1a1c48a89d7024244da15bd52511ad08ae19a834107e9089e35b890c81ef03dc353814d8802140c24140278806009c2c640e181c201b4201802d00321004010802b029a027c11386b90dae0adc11588fd05ba24242ea875d0d0e0ba634e890c85bb01b436b86b90486100c20085d50c2e1a1c482869d131108ae0368227056e0384121822b12120ef430b898e845701b411386d70d7203841218403080218a42ea86870d4a1a741754227829a027c0368915045624243a28226845701b4201822b0d4a1b52115c14d045623fc1de890d01c2169c481422b813e01b43a38227899624320a6c0e100da1e143c082dd1211048609084e681c301b446f80e1056e1a5448a8905029a242411387810455089e036809f0e8a29fa0a6c06d05da1e1432f40e191be01b420180e1046a1e1452e40e191be009c63080e106d201b43b983fc81c310a420182ed05c21822036c06d11be145c036959f003200840428089096212d411380e10f2a2f644c740e180da0064010959f010a02242508133027612d42588911044e1cec28b82e90ef2005c19184ad05fe109c298835d0d8222b4457888b029a03844de832913a905365278a7510c2245c4b440e181c22c9c0a689df0796290a0a6d25d2a460ca44ba89f112b205345d144ad80da0064010959f010a022425688f68ddb459c2c3917682431444289812111f5134610c84d08dc718b47b0457f907e52da28bc9090a2e0bfe17f890c8a2f01b42d488de89cf145c46d402788520064013802100562ed45d2861e85ff01b417f44d1880615fa087c3cd178101b60368403021e1344484890d0b3a26ba087c10f046201b448184e71212165c48246b19db63b849a58e7e89cf100c2c8410f80da10a408786230d2a2424482859712061344115c59d1219043e0368911021e08ac3ba84e68d43449414d8fce89cf242448684e70852100c30444e789ce1a5620189ce8c1308d431044e78b3a2412115c8e70baa244408786b90806100434a87270e4a1a1c2aa88f100da2424163810f05d2109c20f802d00320084015879b11fa08ac35089050a0a23dc30484e722f91a5647388f100da242416382e9085208ac310927511da0e3c890406d80da2442345c33329550d7e1a9948d29590486200812109250c8e34b868b139901b647a86b100da1a7c34a806d11e20efc47a86b111a6104c037810f0e760ba4214841f0f121264252890d11f623dc345952101ba22b406c80df118623a49ff831106461814300865a80db23d4087878f0f160da434a82e9005a0064010802b0d62243447e88d306be2fa445688c300da245c46d4695821e1a5408789150eee1a7c35888f48d3f00b400c802100561a7a358c08308251a7e47888fd03ba234a34ac77912291346214841f0806134434f82111ae50ba6acf84030d2a08d44828911021e0b8c484825b0b3a165c48684d112050b8e20f80190042195c17182e92b3e48a4057825b07fe240c0ec87fe8d2b1a5417f890c8d2b244408788df0d2616a448446938d7e100c32a858d131d15f6407808889a3100c2be43b989a20ee21d9c09107650ca63a08328878f1ae41e3467f886e257a2d0c00b1d450e961d28c28870f1d341c34113807e1022036c74100d903ae08980ea8b2b0134ae044cb8d3a2f5a15bc3d1056d043e375810e88b3111c6ff441d812a10721ddc4211a910ee633e873481cf010c073406b80d62a121d9c43b16f90e1e3148d2a86af05e433f4355806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c42e48f582ee574a18fc05d1c4e4464267855129922144b2a88ab0a9e18a418f911c81cf0c3c07348f1a1ca1b7487148ed864a05dc5e548e9a74e0d42473c7070aba3422471c0750181237e21d80451b49236e31d824929e51dbe3b7912f07ce448246bc435012e1aba469c5570e0e10d414486572b3a17fc2ae93c70a09231e0c18bc291871c2471548b5a11a01d47d3482588362092371c6470dc522be1b0831c8b9f22bc21094f485c701742e7868320fa0b8c81448af831203349a88acc914f15cc3c4489b808e018c51a8a03052e06741698c5503c10de621d854b2862214c261885b09fe214443d87e51a86059c4f381a3028e574c1bc488b93323e9a439c2b10c4921ae02e854b0d063c1c71388cf20f606748ea93c521ad206602e854b0d063c1c71388cf033a2062431c3e329e631540f3482f93323f52416c9991f8920a621d92ce84d715ac1ff826a903340dc84593c522310f0e15583c2902f1bdc50e48138d661ad42064809a886275a3ffc12b24191eae1f18a7c8f3b39ac03a8ee68f1f4dd40e9850880db00e4323806c8f1700549bd4789aa1a01143d047818b821e0477d92a31c4e21447bf9655083e153c7c14781952a160c0e4854f0a8a3e0cac38f7e8efb1aec2604779886e0a249ca477180ea456227bc17f09ed106688a90ed08323f023b7c3e31b851306a208207a41210c2098c1290262081a0b5c16b09e61304218416b82fe05aa3b1cfd1239a107ca06475d8fb604b204ac095270d1d3e09385948e973a5c819812b28d51aae3269590840f4c5435540198032081a39fc01917a11cd600c91f08e67006443546db80321b6a398c0190f55048e00c81228e4b006478e4721803251b2119c01904651c2e00c92628dff00647a046f980324812374c01916fd1b7600c8aa88db3006497f46d5803256ba365c01929851af600c89708d77006436c46af80324fba30ac0190c2910c600c843081d30064074402f803200ba355c129261a2782353c64727111a7e21d869f04da37b4a2387b3103218a4233853b19491a7e4a0885311565954314853b27b11a5e4208835022511e692f847914911a562b88da48d2717041d888aa8d1f549451d46898c7e479a304d4130809176e2b186268b971cbc31340a984b602a228bc63b0a2d15b645381ae8853191c21444198882106229ac707225d145e14d93f48a0f0f9464044f1887648542b98045156618a46d244e788de13c2268c467095b04dc2ca448392ae214220fc5c1083d10a62b58a152a09109e3e288512869107e3288458883325ac9d3948e8527006403193710525105e00c94e326ae018c0238a03017e025c91f8aa903860ccc08b89b88807006450184371e82053c9604401898614f4279411f8ada047a1f7c04517290f0e35d961e877f4a8c41943bd806e281a1d8d2a310a10dfe4288855107e0714562435f80ae1f1441f94672206557a1aec5972abd0ca63938c4086474c345dd431f899e275c2474315850a0aac2394313899e4f2a183d12f060b155c0e84303849a07ea180c62915650bfea448e2325950bf69cd954c85db1bdc2ed837715190a8e3dd82a285d7269c3cc41d586020c0c3ce41d18e0e10cc9ec826d2c16206421588c6838f226c0ea81d1039a2e020c7c18f1c36025c26a8114823f1bdc4bb411580320334026841902ae1a6c0e38b6d022a047c95c831f01fd0ba63a1874916e90b8e066818921be0ba4171896121c10ba60ce81ab15a6438a171c54b1e0d0b7613a90da85974e9c85142c788664b3215bd393119108fe26a95528473006411c823f005d0a5600c88a31c160dfa0a8c43b02a222aa148d60116c508a66219436844f15aca2641f7888e01649ae8e310352205a0edd1850a1d009e1d08026839310ecb2a8151a72e10420a6c03902a104862298ad914c504660218da481ef0f441b6877507f103ce118862081c33a3c76d88cf1cd5027e0bb8165204501b620b932e805b3dec03a8f68805746dc769930720d9009e34b831328921be2010c3b12265006647a802b095e12c4036801900421a94481402185fe00b4013809f00da100c01087490daa2a0a010c5d500da2a3c0708a888033100c00c80210826021411a85cb12090386016806d08061b52016c027013e00ac070806d11e22424016875f01e6243446d84b303a2234a016c027013e038447889090e9a2452013c02d004e00ac03687830dd100b6015806d0efe2432013c02b00da1dc43c18027120900ae07088f1005a0064010802b11fa03dc03682eb0ec20ba207bc0f700da053428188f70806100404f87050dfe0464474834d02420e244768307178a267434388db122a1af435b88fb03922432090c06d01ee1bfc3828120829b03dc0368427083e235c28386a7044e027c37f811911d20e7c090c5d505b9046603680f70dfe1c142018401060a1a1c19a8b2f023211f4085c6b702150466213841f27f2218a07ec6d70d3a49c207bc06d0032107c07b80af015a0384213802d0802008401588f111fa0a540a685ed180a254c486873b0ede1abc07e88e902420bf4a5686dd178a4a0c4568bd311b614d4473925d11ee548c11488fb11a6128408c40fd81ee0a540a6806d083e006405680af12a61dbc48a80e111e23014486873b0bda00b4015802111fa1aa49fc80fd0e22234c47b86cb03ee) (ReplayFast.packedGroup 6 0x85c2118e27015204dc7f8801d003e0194033847f2b9224a42bc867506920c0431f898b1b5a497c0d08297090a433413382ee8603473c8e481a9ac0a172a0d2c05d27c20ffc0b5863f0ad620a45b190db222a195438991170de62d9a0b5c05d27c2473c88994890ae2237c82d862915664722064c0b3000624cc8ab4005a912416c00240b3800601b405980c91bc23f42064d0e1283610ec6ef9126816701b421b941b0006017471393e1000a02cc95f8189019245e48be90a7083e0684496912e819310eca8288510f8a0d4484c40b3816a10ec20c90ed2222541437c88511c12421a002c05d27c210ec6ef94890ae2237c8bc830122f9000e036843b0006266400280b302d60a1491682170a964e7c05488530ace27bc3f08fd50c7e03220b5c999087633ec2a5939f0f12214c86d882d13de1f8431f8816816700140368003133210ec2a5939f10a627bc3f080b30c7e15ac064c8171f9502ce21d806d000600149cf885b09fe214441f88530fca27bc2a589991fc2366c6ce80b302be06247d99139098e0254aeb885d0f560324a6f84f30d9e11b42349009033a1bd4808855502d6403c4c092b482d7214441f86050e4e14dc242840d0b0a16fa059c00500da000c4cc8fe10c9a36746cd843b273e216c27f885313de152c03780b3084244e47f0817f29be06749e18fb3098e217427990090dea40444d885550cb6301a059c64d08764e7c42d84ff10b2259c2a5804d01b202cc89c826d02fe0f8ca6f94bf05aa079c0868245049e0f143ae400580da000c4cc804d087601749f080050a964e7c467885310a227bc3f088350f8a5224718829702d60a14916825b113e085c0af82f3084602a431485b90ace21ac40b90b482d7152c40c90db029318fc088c56b102d001602e93e1000601b421d854b273e2c844678e270392214c428819d0b061f843e28e31052e001421084232786426c6b8909e800b16dc02e93e1133210ec002886b1a8644ea002c64d087600140c4909d1a86424a002ce31052e0134059826d000a16cc215921d27864272002c6271ae2269cadf909a800710ec036941b273e214c3f28835291206a41af8de1257e057c0c4814910a227bc2c4883f0a9603641bc8003122e131c04a890d2bae13cc36785670812000400293e102a2103ca5e8d9f0221000e21d939f10a61f9495f815f02920a2c42d84ff10a220fc41a89ef0a9610dc04b85c102d61baca2f867f0ede159c0f381e3081210140868001000613940a8840f034a1acc2c286cf23f90de695f815f1bc24e7c42988350fca152c06c8917121a4be42b38a98829305246c3435fa83610ec9cf885313de20d4a4481a90b120d7ca0d843708764e7c4298835291206a42a58fb9258242c40af826d06f116262a5941b086e025c319864d0c9244bc1af92bf051637840c48fe30b82517c375816a86bf506c86c41a988764e7c428883f0f8a2164440854b01b2017459088cf1c4e38c4a74850f033a0a5c2c181a90b124afc0c489152136424c2e0841f0c4e0d7c850458988764e7c428883f0a1e160c3e28e31052e017471388cf10b222042a5843721ce1704871841f0df2189c847908106bf1c542d541a98c9a1924492912f083e43bc8548189257d01b621d81a900da462c754406d835201b4094897708763b6c71b81352b124f8c31486492a6a59548e791d1239214ec393835f20060aac05f8dcb10ee28c21afc43b2b12595409a86290072015c3c7835f0f5e463a0d4c06d057625dc21d854b273e214c428958913de1f8441a883f0eee18fc2b5956b102e101400093e10392103c2c481a90b42397a0d4d39f10a21f1459093f51c4e01640d488a5053e1ff4434477788764e7cac48eac80db25dc209843b018201b42a5939f1682214c428958913de1f8441a883f123e18fc2b5956b168e205c20280010cc21e0c2078e630e761ddc5a58b2110c22d3248fc43b00da4e7cac480c11cd6247c02e8e271dc101b6036813517ca18fc8bd406d8182399c0368eda930f56a49b74977809a25dc49089859d522f94893497788764e7c4298835291256244bb41118b0a04424c0c5bb23f925de91f8e9092eb107c2e4870c92e3030473044d989b210c24b4c3fb0ede2cc24afcfa506a2409a4acc65527c9255e4b984db036e4bca4a7c6831e2d226e4d38dc88ba30a5c4f045b984b6214442d87c509fe38c414b82ef07be079c0938ff1003e019403387d3043a24a44a786268b6f16c49ae819d2252424434184db278640f211dc01f00ca08ec10e437990b613fc42c89671135067e21d939f10a220fc42988350fca27bc2a581670292131c04a95d706f213cc2db85b90ba2102400080050822103ca5e86b3033e47f249bc0c11f29044608891fc88b3455422c915a926724cc323912692670174713843b08a621443e2915506a24d74701909880db449c0368ea8925f136ca03492d8a9e3c1a2e4c4d90b9210c2492d0ad278a460248fc54b1cd63c1c341819d01c24f1473f486b90d6403a48bd2bf1f2a06247d44915a096062484f49118072561240bc6f7169e205a486c9ef257e057c04a84c70b6613cc375867e86833aa43418e74837f0d1c1a081bf13c9242604c86dd133124167298e4701321b72481cf2f2ac63c62471c8e31f1523fe2e0927c91f7382444748f79c323b123ebc5452862)) (q (ReplayFast.packedGroup 6 0x4f8481343b185de03d400183b106ba40921d8c26705de03d40598003012e0a2432986dd0b822b9480b803502560ec49068aad21a9099e13380f521210bbe1778483283603d484e448381ea3a12177c26701ea42ac743923f04ce02cc07a809720fe120c7d5841705dd120e71e90a90dba0bbe72090ac81eb02cc17780f50af2120c2dcc435113d120e03780030c7e4e1424140f58af203d417780b3086a227c21a8003087616e40058aaf1f2916e641088530fca1f840018e751cbe16e403a8eae8b7329cc762819d0022477c0578e91083609b4344457984ce0bbc07a85cd0af103d607a82ee84d71734135457981823f22272c0c11f2d0bbe05982ef09ca15e406381610b72002c7ea83510ada1f243e2884310a253a4a408aad22c245748b18485062516e6272857906ba3ab22bcc67509cb16e4177941b025202cc27286cf0af201d41ae8eae8af30d74a0d828909ca104c73686330b0e39042bc8e5d1cd2013c53d88d30aa239bc2a78cec8d9f0a24a0d80b3086a025c3bc86dd24de159c1ae95df1cd116e6177941b0166000c2dc86cf0eba1dde03a904a8ebb39649f18fa48d9f0a24a0d8435012e1de436e926f1cb23e842b389108b730bbca0d82890166000c1a887c90f8a0714421885129d22ab42dc8c251d0116e6572904c8af3151499e87e708ad0bbe133800305de41541bc84e5808611a2177d23f05dd11a61a887c70f921f1441a884310a2594420442ef84ce11a40598003012e109c13380b3012e010c17784e521b213c6720912c89cb025c20b86dd1f763f7c2b8958485df0d4417787dd0f8d109e81580451c8215c482b9585084d11a6133846906ba3a82234c2670af1109e36e9052878b3a4c0218e410ae23ae4ac286dd1d690de60608fe0868309441a042678876099c323845310a21f141bc9385078a099c3238379270a1dda1e2c5cd0576000c1a8893686f310ec1338aaf078a10ec133864708a621443e288530fc2173415d80b30006109c3bb800308760d442348647086a025c3eb82770b9a266490e83791f4111a66f08f98884f39c41a880c11cb10f1621d8267155e10ec133864708a621443e282bb000613941a886ce81930ffc15d841304ca0322133cbe504ce0f1491f909c878b099c21d83c5084e377c8454427808e04a40598435012e10ec27884692162018c960815f0eba16e429d8545084e133c46b85c50b86178c4eb894b265116e632694cb10b2216c4b384ff0b711d766ef90808b73218c83e44f1887601748f9835f084e1b746ef908c884f377c8444267857602cc21385b904ce13c42dfd23f018113c67ea80b3009e025c14584f10c9a0aec21d80431b4a298c2b384670b7e4a6c53d842b27ae1dbc1fd865f19ba161c7eb45bf8dba3f4a278c54509e24cf2133c5bf0876099c21a90b104da1934a828ddf10b2436c4b383e313ee0b522dfd5f51f7116e621380030b721d7473a45b9800611fa2d0d5f51cb9109e213835089e31f9ca654483a0524e7473a4341849639ca0cfc4832a9902ce21d80b3033e0d04278804306ba55ac2d085b91bc2506c80145b99cce01d43d545a1887602cc0cf834109e2010cab5828500ba389c2d0941b113e433c8e4842123ba25540f489a90811168602e93e11c4e02d421d80b3033e0d0427880432ad60d7414280e11db23b7421b85a089e3000c21d902109e23e7c0058e7d247e462c83944f180060d440d087c90f8a262c0e2884310a230942c44341833e0d04059435d86ba04d21a0c43b0682010cab580030f12455a1a0c003087640848288be52a0a39f44288de10f8a0d447cf419f8166000c21d939f0d0656240cf84f10eba000c1a044f1850a10ec9cf8851107e1f142a5804f000602d446794e912be39c4916889f02be108c2dc419f88764e7cac486830166000c27885bf0f1e067c3bb478f800602cc34184f10d2237847d18789832a4afa348c00308764e7cac483408b7f39dc6f08f9689e31a0c00188cf202d02ce001843b0f1e13c405985bf008655ac3c4863306ba1a44a0d800b20051a4621d80030b7e010cab587ab0d210d7602b92c302561ebca38883f06b91eae76d87791db91a467e08e670ae21a422dfd0331f3e0114720956b20ea1de483940b38f1e000c21d85bf008602ccab587898f1e000c21d8da5026a15c474b91130e97011c3c440b38f1e000c0598437032a4b044c244f18f1e000c02e8e2727c21eac3a59021210e43348688043140e13c4746941b02d51d2e001835103421f1c3e4898b106a07140b5948928361d2a3d5c43b000a43b484388e92a091e3e001843b273e1a0c4299589106a522480a8e73119e011c7c989990f1310dc0ca80ac8f072abc82245cb88762abc2e547778006405a3aecde11f291b4621d86d08d9f17340608f972bd23e4a359c5c1156654ba33ac0032091172e00190448b7f40cc6ef90508b6f20fc3db8ac88b43194c9378ab3253d15b602e856c8b1341cca0d8e7c8af3000c81e44e59bbe405223fd5f5205111a66ef8fa6878b377c74140039c4a000a1bcc5b30d5d0d7e97185450f8a2144a6542ef80ba389c9f090ef0dba43ca133d5f51d21089e4199278834b013449040c99686089c57640b38c7e19348bd406da1221be4894400380da000c05989991fa202cc001806d00ba03242ea93e1034a0a14916825b113e) (q (ReplayFast.packedGroup 6 0x43e20e8d11503a2447a14fc1f7116208b431f827f82f644e2116c13503ef149c14f81f702d610ec8c1827f0ca608b4171805d0d26192488b841f1c4e444214fc16b053e0b7486c429f845a05ac21d86ab0f66152c876422d83ee05ac11682d104fe10cc1838649053e09b493785672ae10c1e0b5822d05a209fc34f87071d3e44f40058fc718ae05bc0c0908f12c240ea13fcbb71d3508b60b590d903ee08b413f829f02d60b7214fc6491bd909fe21d827f1bda09b45728c1484ff18a4326830684e3155c79f422d82d60b44afd90f083ef05ac065843b007e07dc9ed911483ef05ac065843b2306446c34f90fd0e0e447c0eac64902f60eca0b5c16b00ae4a420b5c341087607dc01e827f019608b402e8e2703aa4f6c314864902d645642e08458845b08b41a0803d019610ec9ed8271001615c4962958502be058cabb8e8513263b62138c43b007a4f6c0ec9005291248dc42a876308a108b61a0831f087600f400193db085907de01e864d04e1075602e8e27007a09fc048843b11564f9c92f815110a208b435a85850f8a07540fb8059064e0a7a1a0c31f04f60d0401e827f087652242b892371b4a2154314864908a214ec1ae8d3d03b10d760e8913c853f0a7c3fd87f910ce122c332845b10921e7a1a0cd39063f00f495840cb8c0a38ec9f493e327c2214c00087bb014224c49de81631c82032c1718075116a39744b08f9281974fa442987bb27c200049de863308764e24001842d1c824fa442987bb27c20004050817b277a24c40af863308764e241368851107e4ad442c8881106a017c71d86052306101c20480cb063e15bc34f853b0aae07cc3759121109a44f218fc4070812032c23385671e7a4a6a0a2c14526b90c0600a935085cf3f0c0058e9885c73f040058e9684cf000c7af80c11052485477986290dc6416c5598f5c82ab0a3457241118006416c5598f8881eb000c82d8ab31f09032e0608fc48193032c98a406d8b8213aa002c2790d4d000e002806d0006013c14294f701e9000e0368005086a044496080c902aa099c00192bd0f39000e1338155022203d400284352582000c21d835d27c656243ae95351c3227cc83c426782aa044400284352582104c064800300ba4f8471382671dce3b8c4618e9d1d0223b4760426780ba4f841ae8039140e40e20aac155000a01b408880f511ee03248748fd482ab044407a806d000a10d496084130192175400190e922720ffc1718045140e15c473f817717d90446002818d01e903260028435000610ec960863f155e462c4148e7280db001407a94e30192001407a818d0006025c03692bf084e0d741e2406d80da03241bc800308762abc27240c9800a03d4a71800501ea063421a81550222001407a818d09aa10d4064826504ce200c32f42678826193400280f5031a000c5f88c51049609441a081771d290446002843501ea06340aa800501ea538c00280f509aa10d408886ff019104460368be50b4101b600280f5031a017408892bf05ce01b49f0826680db0b9c00280f5022204fc21a8e3d00d90b9e00280f5031a044495f82e723e657d487342e7800a03d40c68111257e173402e835f000a025cafa88f082230444895811123e6458400280f5031a10d40888df322720f8c02e835f0c9a025c8ae86af0b8e0c040bb82e707f619845f04301822219d2171c005086a025c18f4111800a03d40c684d5131606740ab80b3802a4d3a002c003000a04441718129076201bc05982852836002c12d85891c6e227c801842108460174713804327c247244aa84090ace502c07d87d3043e158c7f8836502660c0499240b387620b8c088800501660bbc14583e9886e42c2177c0c1200502ce088805d01660bbc9f0917c85df47cc8ac40b381660bbc21b805d02221be41f48e2722f10fa602e835f22a90ec61718111000a000c91f907306ba3b6a177c2e30222455a171c5cb022304443488005000610ec059813f1bc24e7c1ab88510f8a20fc17189171f450b8e00185b129d2412495f8437027e245437c90468223208442989ef0fc20d5c171863f0a960442171c003207d001600282e307620bbc0058fd085df0ec417782e3000a0fa4209847f0ef21dc223fc3ff080715c45a143e985fe399a1d8c2ef05c6001407a8fd10762030420183e91c8245f21f4d5f505dd0ec617182ef000657d4828835d1d650bbe87082e388760fa41d88005000610ec9cf8853106a0bbc00582e287630ec420cc43b07d357c49cf43b1800610ec9cf8853106a49e423f902a85df49e47c942e38d065624739400581ea000c17182ef02d610dc1f4800528360ec42418e4106ba3b72002c0b5000a10621f4c2e305de05ac21b805d01ea000c1f480050df2506c713907106ba3b621f4c2e305de03d488983e9222210dc37c42ef88764e7c429883500ba4f84a44843b273e214c41a805d1c4e03d40018819086e49e41774483a0ea18ac2c443e9800640cc171911300ba16c41af87c921da0714a0d92c31d2d0ec602e8e2727c2444437c911485df40e481b86f920690b8e001843b0c7e0fa41718829155e40ca171c8a708762abc00182e31ce5099e27890f281eb03d40598435113e099a07ac2ef01ea18fc001843b155e20a480a42ef8762099c17780f50006427424187791f510ec617780f500060ec4241c05706ba) (ReplayFast.packedGroup 6 0xc21d8f851ca65624a9a41198222002c001843b0232462c725411982220aac00580990026001c09480031af6241409a862901ba123c21189c68223000c77880c10027004c02e80070866138c09480cb000604643148649039a0a1c936947315ca159c3808d8329aa04447138405039e3e24233802325ad073608c864d0026000c0e68e3d1eb90466009805d000e10cc09480cb000610ec710822d0ca649b4a3985770aea1c041228d770232299ca6a84791e2909162ba85c10dba51040118c1a845b004c02e8e21000607347a741198ace04620e6c013000e099c36e876f07f623ba009c007086604a406580030876004c329828724da51cc57285670aee15d43808b9b1a9a3c0ca6a8a67155a153c324885310a2050c41a883f0002010c202840f1dda119c5244013800e10cc09480cb0006004c32686491de6358c89786ff298e0d62009c0cb000e004c0018051039a07dc7a780031e8a151421d845310b613fc0018f1f10ba3d1a0fbc5c10866026c26a8430839b10cc26786dd0dfe008c00d80250399004e0018007002610cc0fb864d1de63c2c7ae86ff2aae135479041f78006001c009843b08a6214c3f28f4f03ee3c2499e8f1e83ef10cc26a86ff1de1004e21984cf0dba1bfc011801b002600940a0864d039b241c3288f030a9e154447e4007839a001c02e800327c23d4a0e6c0031e9a001c02e80031c4e10ec467939f164221440ce87c5107e38c4a40850f052e12142c18245000e01740018e271e9e08b4003843b273e214441f850f0b06520424287c51c620a5c02e8b21033a07dc4ac83070e2a000c003805d164210ec9cf8851107e143c06e843b273e216444088530fc227bc2a58003129e07341ab8f1a845b000c116800708764e7c428883f290212143e28e31052e143c42c888110a61f844f7805d1642152c00181f71c4e19347a78583033a0c1c38a87271ea207347aa41f780063d34003805d000610ec467939f1642389c428819d0f8a20fc71894810a1e0a5c242858303ee09167a78f1f11360c1a0fbc003048a07dc116424588764e7c42880070b82194c95141f78c9a07da116c3571e1507de00183271e1104c62e086510c3d043603a829e800f001c0018f4c82171cb443b4007800e10ecac4950c81bb18fc1ae40618aaa042c25d86c72619001e0018e4b00063bc40018f4d0016000c7a2800701ba193421d939f10b613fc42c89670a96018c09894df02fe0f8c0ce80c3052e0b5c127835708764e7c42d84ff0a96079c0868851107e214c4f78511000601843ed925d045a559c45281f6845b1444262848b03ef4ad47a9413180063d1a092c0031e11037621d939f10a220fc409885b09fe21644408967000e032c001864d0a963d1ca6f817f07c606740f389e1021a35846ad8297055a0b5416b826d048a093c1ab80611e121f6c098834b17f20f240cb85ab1c0a3d52030c1e303ce0434096400780063d3ca9a80070006392c77885cd1331001e0018f4d00060b7400180071ea201843268f4480c3216c27f8851107e21644408545000610ec7a28ef11c9601847aa83ed01ba103c09282b91e8d049628d85ab1e8d0376001934b1e12018c428883f10b2259c2a28129019610ec00081fd028607dc233819d01ba030c2428297081a166c16b40618006032c725934b1e12018c6b085c10986214443d883f0a8a04a421d8651112a01841168151081e160c242861f0e2a147c0ce80dd024a1294af79260845b000c9a58f0910a220fc2a28129019610ec00081fd0286119c0fb80dd090a126424d888d081907de42d84ff29be3d1a06ec0631ac206740d1812501863c7cb1a931480c319442a28b58800f1514001843b000e4e7c22b86331f01001e0018007045a3d4a003c0070ab2000c030854500060c4c32f8b58800f000c0038061853e01d4778400780063d3439d80030626216c27f8851107e21643d2889d12ce214c2a280cb03de10ec7a98f451abe356c2c393e1256a07dc000800700c2017c2439425067e16ec6aa81fd08da199c45087f7103622b412780dc86bb19247c643598866194447f43418a7a13ba193c43b14a10bfe263949e85330054a4242838b8a13620fcc5c304e5073637887650ed216640e688250bad039e11c8ba48197039c06580031e6507de14c871d0c2503762d780dd0d820d6416c81e702fe0a0a0e7cf890dba3e0a073c2ff01cd05560018f5281cf106407340f584de07e2073c00301ce032c72540e782aa017407a80cb000657cc31486330c9a039c7ad87811f01039eaf986490c6618a40aa805d01ea032c001843b008a52242348e27106648dc3e2885526ba11440ce81d3039e039c5598f4e81cf3e3c7c389032962119c0738f6682ab032c00181f701ea032c00183272be619343248f5b02aa44ba193c0cb000657cc189c6330c9a3d82183c5390856189a16ec1f71c950a7e72a800b1e01099e5008313033a121449c935c83ef002c77840f583ee032c00186d11ca6002c77f8e41291215c47c588df0c5203d2116c82110a220fc42c889d0c7e10ec2c385b527c24ad43078519088907de06595f504cd0746656913682d73b040058fe8819707dc45880330876032c116837f08a213a4a1788330b6e20f2065c43b019605ac14f822d0c5219240fb803306fe114429d81d111624ab4136817b1bb6)))) (q (q (ReplayFast.packedGroup 6 0x551207bc0510ac63cec49482f1043a08e407b80ed0871072613790de82a3004c0a8816f80063f3a0a8c0c104da032c21b804d015d04d6128824d21d5032e0018f4a80571bfc39f8c228027004c015800301963fec1368ef1283610dc93785670233000c7328fbf00ae0462065c0030016032c1ff84130806442a015c00300563fec91f812580063be2015c003001600ac065c00b00061de452f8e4e80bf000c86f40138026000c065805e8233093401c93670811032e03780570006104c065806f04ca43ac1268aec819709448a59043006a4ce4039405f9f9e3d2c02f89991da5017e136843721623a9a009c01300ae000c0658ff71f3a017c7ed411188de1822086c33d125225f2065c057000616fc7ac8f111eea017e237926a8027000c1368ea7229e0fa47a540058b8a252a001c0030876460c00280cb000a004c001813504fe001400188350226159c3dd946904da18a402b805f08664f4cb08853b0b2e0722065c7b11082214c6124007a88211ca002c003000a02d406581d9000e10ec8c181191d6d032e001800518ae057c02f80070d3e10cc383810d1c76032c760818102de3a044cd8e848197000c0658287007e001c329926d0d261acc2b38649045a3b92002c003000e10ec092800500060a040038eac800b00fc0028110824b017c0868125000e3abc3198003000e0ecc0bd8ea2824b000c34f87090e0e1c040948433000e032c329926d0ace15d4ab88b9b0c9239ba086c0071d42000c003843b0d5609d4751405f821a017c001843b026a56240928a87123a1ebc2cb857e824b000c0ed85a50d2d043602f810d1fa2000c009958b2a6a0caa02fc10d00bd0016002897082230304735405f800e3aa2009c8b10005001e00382d10005001e0018013176e004c00386050cb6032c0258003087618cc9f08001271209b40e8401380be004c09280cb050e0aec00380030222057c0bd816300064fa471d88531bea266c4a041258026002c0038003022238ec67e4013824a44840098007000605ec0a84125800e017c009812900065244428883f087618ec2198605007e1a7c6f68a632ae21c1c384826d04ea119c2b3865f1bba251c9544013800e18cc009405f800e0494001817500bd04960038125001638ec7ca4125822204940e741d194f6348a0e7c007207a000c01f843b128a09d481f415180060ecc34f863b0c6e14d2092c17500050446003805f80064f849f480012725001e003800300160764001811102be049402f815102f6058c001869f133642d20a8c111024a58ec001405f8222049402f8002824b0494065843324da159c143800302f6376c3249570824b000c0bd812500ba194c2e08e2703a104960058cfc8223002c088812502a2000c1d9869f0c921c1c80941258222000c62b800b0006149c802411181960444219926d0ace04920a8cc570005049696280028223000c62b800b1fa20436293800280bf05f40bd9194800f001c02f810d0006315c08c9139030205bc855896120a90436094800318ae0184001869f0e121c1c375843300ba032c21d864d286a1aac9f3957102a2214c42c8275182a0afc2b385830b3222040fc876b1bba299c29d961080bf001c08680030d3e1c1c02f912103aa44ba02fc0030d3e1c1c375800f007e138c21d864d286a1aac1d9957114c621644288c150ad215bc440883f0876204c001876f02ea153c3b587690b320544206805f100e1c640f94007800e044408c800318ae04948bd4119abb6000a088c00318ae0464088812522f9046608c81cf224d08b682d8112839f000c62b8125830e448208cc00318ae017421d82c10c9a50d435593e72ae2054442c8275057e166444086930ca244d427484ed0ed63052088c00308761aac13a913a821b03047ea40dda9be0f8c0ce85d1059d001e00180070a4e0bba009c0030a4e0ecc0bd9134800f001c001852722b1001e09485c1000e1934001843b007e149c7ee801300c2028496288bb0f721eec2b78597107e214c20684112a6a58da030c17b2241004e3268649225e18a444a80030a4e380421d893102ea1ee46dc92c5117620fc29d85450b2e119c8bc840d0e4e121429b8bb5264a0182003c0031156214c3dd8931106a032ca1785272666119c822815f009604dc08080cd1419000e08c8e3b00063bc400385cd0026000c08840078026000c06e800700ea043487a8f86800f004c00188e30026000c1898007000622ac42d84ff039e04944b08f451e3e3d1c6348f4e839f004c003800308262d1c32f85571682151409a8e50824b10ec00384330026000c0e787070aae0494a2784672165073e32f81cd8ede05561fd8b388233004c0aa40dd81ba000c009843b02323c045a9956a82331734088c43b2316043406040dd80061444009800709c604a421d80dd1dfe3c049f4863327c2214402f883f256a04440008da514c615bc0f94111a7d2216444086330866351c6a585110086513c6d2846708e211ac2b494b126523c0c37588a50a9e3bd443283e705421c5c3b440dd8aa2133c04c88e30866230c4eb843125560ee423a94b08027044402e8013000e000c21d80dd0232262c713819d03423cac55795631e2904667138f8481bb044400980070006099c06e8007099e1544a7d411180063bc408881190016004c001843b039a2084ac48e4a839b) (ReplayFast.packedGroup 6 0x3d2a056c003229a000c0d5935d0f961fbc056826d15ca44cc1379085221e0594ae940ad8006017c0d5935d0f8e1fcc3f28109008e06ac219800321be02b40af8003212e4d743e387f30ada00348ff41099e723c9c49391ff001a4be207bc003229a017400180f7035e1f240e290df0006480c75340f78006425a06ec4330bf21ea4282405f81ba017c00980f7000644cc13a817b07c651a446687c112ce4b142b3835907f625a47ff8dc10a8e169c59984af1675037602f801301ee000c219913304ea51a43dc87c501ba03dc001913307c605ec04e80130212089c7fc41098866170435784cf11aa23bc0c8965d07f5037637c914c80bf037400980f70006017c219809d00c61bfc36a84d5021244cc49393330f821efc4b387ef029e054e21986ff09a60d6432885750aee2e6a0a7c275029e432c325854704c5053eb0691528213037400980031212453206ec0030b8209147588141002610cc357917303ee4294a4c816323c100662e484c08027037408480190026194c2e080032266061c0a941098212104c0a780190ca6004c2e0816f012e10dc144940f165249bc5c5815f0ace1bac35289750006089c3e389ef106a551420480391da1089e02e800325c60d44862416f80ba000c727803925462d1c3d788331c2104260a780190026000ca0d8653088e1704951886f226605fc0b787c90f96210c43f850f0b0604247bb84c30a8206acb29851f1efa1c5409841098b824a8c4658003083e04247be87150a9a0f9c2d586f50b3a1d9a0b7c05d00064d749718351033a3ddc7938dc9134e04220a7c14f0032004c32985c100064a0493d8153a6664a8c3dc414f8032004c0a986530b82000c0b786530b82000c91f814e82df05bc81883bd1cf5054e32985c10006506c0a7c16f1e2103de00191248027053c2e68013000644cc0c3801901ee569c05287bd246e000cad840f7800617540a984131f9e014414386530b8202641558a9528824ddc2b180f7044a17ec110831b0dae1c3444a81db00d209620a9c2870ca6173400985c104b64b142b385fb2816158c30f80fd81fa28da00cc003003244920a7c5cd0026000c94090428033000c00c914a816f000c0a7405f8006092a00cc01900be032c001913304ea061c05287b9107e00fc7a18def0a1e166c5cf405f80be48fc00c85c10006437c1df948880bf48fc00c80b70006017c1de8ea681bb000c8a540b780320aec05b401980061734009824b0006452c0018fcf0032104c2e6801302a60aec0018b47017e44cc0c392c52a12168c57688f91691006611985cd0026000c127801902a61704031804b0b9a004c001928128d2089c3e087bf0b4a259c3f780dd2265076e44a809903b5037644a8099000603741f18541059e0a5c3108a530186039c6eb906a8033000c2e68013049e08cc0a985c100c6012c44a80990b9a004c0019447044e119c2b39133030e099c09b801883b7188452980c31bae039a00cc2bb173e0f8c121948706320fd40ed8be101da0062133c0032266027415d819b173e0f8c5f0824303f108ce2e68013000608cc8a9854d00c6192c127817d29f21f043df89670fde098e1f682d52366078a127c2752265054e0a985cd002609160018233a26609d41a78ea682a717340098003048a3f3c3288629013a0aec00180630dfe089c119826d0bda44cc1fd876f02f602943e0896705aa0b6414b85a70186054c19b830b17c6091c5e442338ca208ca125d2b321bd09162f786510b9a004c119c2bb000644cc1fd876f04ea2bf2113c113107a1f0ca10914a8173186c2968d34816f194405c80032266454c8a5817f016d02e611386510c5210dc2e080030df202e414b86270b06143c42290970f9e0d4205cc003226601742238e310f9a259c1f4826d05160b5411980b8816f45348a5853f016d08ce1f2824b221d089e0018227086e185c3288047015e44cc4a989a70466091c1bd876f0f4d08ce1fd876f16762cd4116c599166d089e21b80470bd202ba0f4c8dd120e0b3447741cf81360334017416fa546089a09acdc50c4103be08688a28027004c0b740578ae20c0a009c1cf002604d407780570512032a078d5f90b520e6a077c00301e2032c077814e8387104c57640ef886e1bfc0268a3514064d5c9608297055a53d40ce8063000644cc2e08099026e4da4121826306660dc40e1852d0a4a14ac25d80ef01ce00bc30f813103d218a4116920b21d508b61698801100a1fcc3f7822d23fe441a116c2b922a503c691f80ca80d707b4028809900d64e44111823301da03c44c341f997820fd41b681f38446158c51b41db80a2087c11083190ac60fd46428c471905075612e82050e6504d609a8779019504d609a80ca83a32bcc57785a315e9054657b8ae7072a2ba209ac4370dfe000c91f8135029f104c08c9294826b280c960814f032904966498599191d046609a8ea68027000c009815103a23fec136800303aa0494a0d8fbf0ae204620eac6530b82014477c8097283610dca968ff71b26399493694731652057c01c85770aea1df47d88ff9098e150443a41d184da015c0e7c003229d015e00580030ef2393c02b81cf19423ce20e7c0030ef2002c727803900ae3dd420982ab0ca64ddc54a856301320144899817f01ee088411285fb04861bac36b89ab00e6561c3d88f7713de)) (q (ReplayFast.packedGroup 6 0x9a206c187087a2ef219fc33f1695100e209840287f308ec1ef43d996962d245a3875123421934897423d806e004c2e08653050e51cc2fd8437086651042b38577021a31042c0823d0ab20e941d883d908020fe43104401806e0a1c0f1c2a503c50fe62ba859106620fe21ecc3592342469c7b983d923590ec620083de847b00dc14386530b8217ec086857728e610cc21b80130826159c1d881ff042608a4629823d05e507fe0ff83de880715641d28b40876323141d841238246124a200c247118a08ea1efd1331ec6461c89b83d9807e53621e4c9a513060da48f182e4878b317419543bf96662d6c3af8b58874b0e942a7854725bd0b266698c99059231621bfc37f077e1d643af8b74877f2cec3a88b3c873b135c60e41f581b607d41ce414b906e58ac0a5876116ed0ece5a58b410eb62cc21d8c88305f10cde19b8b06875b260c345826923c608c431343a98a8a27aa1d2cde522a50e8e5838ae30b522c121c4cc7f18de0e2463b4353956e2b2c5528abf15820d4c37d42bd80960fd45218dd8828323840a088dd057a23921cec88312150e6e5848af9072a2bea1cbc0ed071d0e464d3832a871f0054af0438d871e0e341d1839716450e3657d838d15f90e3e55c8ab507162aea1c3c98306d203ca196c32d070e1d7c3a68b7686370c6c899438796de1d245b9437f96e22dbc3aa8b38866f2bf43aa8b0881ab17b42f580d5043d0b7619b82dc86f32d1c3c88b4286cb32ec659839519c10d7e01f887886bb15242a18f7f049640020aec15d24910d665cb83591a221d7c66b43598eb21d5c3a88cd486a32fd49a08bda86170c2c5e38bcf071e2f221a5cb350b362cda174cb7905d2117c59d4341807e24fa0aec15d1602308219fcb490e7a2d3219dcb911b0a34443a18cd4866f0cdc1c89482866f2c541ce8b22865b2ce459d8745167d0a4619881eb01e6088a0e8c1d1052216a42d28b6486572ed41588622864f1e9c2bd838f07422c52192c203041a00bc21285fc8197032c89940f38d1603cc134431f87ba0f6431140f3a3c603ca18dc31b1eea0614788431b830e060483440cbac52032c7ba42d38f7e1fbcadb424d9a62349c685874919a508be1d6822f0b5230420fdc1c10ace065ca9280370ca6093455881fb226e06ac169423b847631cc1d28cb5072232f2177cce50d1a337c1c3875119cd0b4e7f38f9925763bd2126c2870aee084c48c82f883f700dc1438ab503f62adc1d48391159a221455c423b87be32bc63941ff95fe2c641d483911696221459241fb8ca60aa49bb83d105e900de01b82ee80af06ac7e74037802643740ff80130476015c01b81fb087a377c009912283f708ec02b80970dba004c8a14037812e1b743bc90e905122b9470d827f1d4a00dc126831b18ea3e6c6f88fae80af004c02b90dc82e71b9c1c0405780ae004c0ff8ea480af08ec009805705a604a40b98037063e07ec01b82d5224507ee7ec8571049209bc0fd431f9fca0b548904173886e170404b84310b92194c144944102e50b4e02b801305a506be0d7954c85a70b4c8a0431b9fde4eac85d42d39f9a0b4c8a14057802607fc02b8ea484cf2a4420040578476004c3bc826700ad0c4e4d3951307010c0e2e08651112a2a020b9c17306050c1e03684b90b790c0e2fe894d2b390bf602681892a590bbe009913e85bb2be457d838915f90b6601c893c85af06ac0bd810885ab19344ae413180aa00cc3d1832d13f903f607e813085a7015417e921083ff004c0ff913e859b10f435541ff802607fc86e42c193c650820ffc1ff0016004c1668417058227d46ea42d1927602f2166c01303fe3d240319229052e0cec160c00b22450ae60b381a10896150442e87ed0fd61f943e2942c839f01240e7423384662e9a150cb6d2a0d0a7e1878177179109fe2a78545235909ee1f195b683ff004c89f801321ba004c7e6801303fe11046ef912283ff004c86e8013283607fa133d0dd226209bc89142638ae21e84624424f807e1104122824b2ada3692125c03f2c2e09163268c448477004c86e801303ff3d240ff831e84671ef491b924a844f24a431241ff84f644c20fbc43d08823fba0f1c25b009608ec33841af90a627bc1a041738b820eec218416f9ada034c017414f8bee035635d89aa815b159c6c8405f8866135437f401380be02b414484370ef2506c04b80030b82004c70d86af21d23f3c001805d044e1f1c3e487e5038a560c9619042815b017c32980030b8202b4143814f01aa3be404c82ab26ee004c2198ae50d96043493640d58006017c056814f1ade0a1c2ea86530b82004c2198ae524da51cc8998f7d0aea15dc380819314ce1abc7bb83e7254606ac2a387eb03c6057c06a8926829f000c899805f015a004c219926d0ace05ec96240ad815a004a084c5472b6502b60fb800322661ed47a580032946437a02fc0ad247e017a065c1731e4d017e02f80ca815b02b400940b788660c9435687090a1902b605b80ad00be000c06584171f9d03de0c68433016102b600191250866017c05686f9016e1354219800312c204240c68803226603dc8a6410992c201740018f391eee3c442b892e30f8e1fcc0ff913281ef000c0d5935d0f961fbc82188f522a502b621980030b8202b4132811901ee237435740f781ee02b6219805f0006170405686af012e) (q (ReplayFast.packedGroup 6 0x95c0e84199806e19442e081990e521e5c3c9862309660f4c046820d064d066601b82870ca21704a20804b07220c9c1068d8882a74e4498e40f3833205a418540f1806e034c025805f002e19442e085750aee08242fa80f302a203c404c806302a61bfc0179441043631020a8c33d07a20f3411340f1806e017c14380d304320844009826d0516105c07980170aea08b4115804b0ca20af412b8067165a0ac431289a701e20542116c08d16962c64521839507962c9210dc6e109ba118c27040f38026017c136803705160a1c20b8219002e19440f785cd064e269c3cb8793095e009a069c03700be0a1c145826d002e194400985c10436260c106838701e6105c1b880d30f25086e00b8651042a00dc02f8287051609b400985670432105c2098aed16962c641d592c51432086a10ac41303f72d0cb2d8aec81a7269c193405f802e194401b85c10bf6517c212833f2882043439194d500be034c025816f03f60fd41b0821d003e0af20fdc037002e19442fd945f084a1704a20810d067e1c8ca6a80d302de10dc2bb959d15ca08b43bd81fb0f36126494b8321125208520fdc16f03f6127c1c78464840b4f2422d416f80960974102816f2bdd095e25a86c7235108b601b80d3002e19442e094410bf60434025808917e635b20cfcf6d1ed23dac77b819f1e49086e9628f5681a7017c00b86510bf6517c19f84370b82004c20980d30eea0e1c0a092e11921034e00b86510bf6159c57285c1006e104ca20945f067e1c8ca6a8437084a08b41098c170b8217ec2b38037045a086c35180d3019e188411c8928845b004c4d383f881a718742cf405f806e005c32885c1288217eca2f833f0e465354086842500be012c12d80d307e610046b6862101ce158c06792a481a700dc00b86510bf6517c19f89a70b82510402f825b0e4653540868437084a159c572801305e218741ef823b03f60854067831901a508565f7819b04ad07ee3518367019e034e6b686d880bf00dc00b86510b8251042fd945f067e1c8ca6a810d086e1094ace8ae5134e017c17c877501a3104c60b405f806e0854102825904263cec39a80d30e42034454a95a5287a07ea00bc017006e017c1458295086642c202fc017006e0a4c116805f052a018c168811780c602f45c2809900960ccc1a381170e6a08048d4423da2ce150c8b5422d852608f4009826d059a0fec00b823d052610cc2e08013067617e4136842d05ca0f9459a8b3d045a2ccc3a9874116762cfc1238581064d08b61f28b31095e0ba459d861704590cee13684330bd20b346d8842c8527005c21980370026170430085750aee109c11e83fb0b82004c11e8017086600dc30084530aee15d49f9829508d20ba435c8a6711a21852127cd8f1ad2093c7074017806e48fc11e83fb002608f400b826d059a0a5420683a50ab2018c914829306b2186c19d429380c62e1405f8099006e012c03780130d6e091c0438293093e12bc25a84ab17de066c5e68bf717022ff45ef834d0df511ae8998f630582461a206c01704da08f400982cd06ba0b9418d83e5066e1bd41fd8b3c866f466403e8f6a8637459c7ab8b1f0f650b96172912083ef0b9418d81f70d563dac0c28f0e85cb44cc7b1807d83ee1aaa00bc017006e0a54025823d002617042fd80fb00fa018c9148b851c5e186c6f18559074a117c992808505ca050464f8c810e86327203ec017052a08f4009807d0b020fec22b8247081a07560a0833680fb004c01b80fb00fa012c23681d50762091c206814108d511b60098559074a117c5998b5f0e862d72208c21f048e0ba42084457847644cc7b18fe50282092a1aec35d16aa3da48cd921923310ec62e0822512a2176a0eac5c125261f4c0738c4f0c4d050622b9130802f08f401b80130b8215d42bb801704da17d42f48211059a050437f8c13188105062b3842d07be192c1f28b3915e6231456b892901e1005e01b82950096005c04c8063017e48a45c280bd02821ae499281d50109050614a80370aee08f400984690ab20e9427d845e802f00dc14a823d08e21ae41d888bf07a2005c22d82b127e618544b68140802f012c1a1833104aa4f2400b91a88763004c01b85670aee16041d885c108f2114c236833688f3004c2f3847386fe117a238c013047a00dc2bb8567052a170419f845308d211ac236c45707bd11ae5838b090e7a2c2a234c04b1106258c301813b254111861f2836488bf4684897864d0821116e494845a88af115c891445b8b82179c09a4459a2ce3d5c160916888af09d47a44453a3423dcc1278ff4885b459c7ab824f1fb110468d091a705823dca206cf73182a1032207d1a71ee64aec833440388c2048a19fc5c10bce310214ac23d0b82100c2198445085a17e419f8617082623cc14a898308210cfe0098403047a104c22284330b8210b4300826d059a0cfc11e824707f600dc209840e859b46847b991ad059a44ba222d23f006d10b601b85770aea100c2098433047a07bc00985c10b9a10b447984390d72299c2184439883e091c4628026885b15dc2ba8433084f1bfc6f18a6680f717ec30b807a883f0cfc20cd1a11ee63b3489789cb1fe90eb61b183ac882f44cc7b19137059a4482206d1a1234e3dcc8d6913d048a1032208cb430386166c5a2440f83de1734013cb4b16322d3459886cd0e86) (ReplayFast.packedGroup 6 0x179c2fa85750096170420086210ac62cb4073821d019e2462043c65300f70a1c2fd4027806e009c02fd473005f0fec00d4027803600dc2e08027005e194c1e44027804e006c00b803700be194c2f385ef043e1f4c1b082af07f9017e20980370036170462e805f0bf60a1c1fb836d286d017e20980370aee231460b4027806e006c013802f0ca648d2017c5c1070e0a1c1708253253217ea013c413086e00dc00980270ca6034c2f7821f048e01ec20f4027882600dc00d80130b82317401385fb050e0cac1bd83d8804f00dc00d8577118a034200dc0170036194442b401b802e021c0138063055e026436e8037005e18a42e0801b0cfe004c02f80890df2180439f880d041a065ca92830b08d502262108de304aa097403182af2bde0c8c98684910c3614e202fc013004e005c04380370b82006c33f802f0ca6026436e845f00c60abc04486f90e7e1bfc40684d70172065ca92808f00be07c40ae8e2f0a4a34d202fc4b500bd023e025808b24c22b1c09d813301ae1adc63683488113004c0138017010e00dc2e0801b0cfe00bc32980990dba117c31485ef043e091c025806301324a4c0738459028211ac1f28b03294a30ea043c5c1005e194c00b8037003602243008087041a09b437c80130cfe18a422980eb0d920ba44d383271ec644cc1258fe48113022401b80130b82006c33f802f0ca6005c21084330bde117c0ea8247093e12bc22b89a70a6102260178653006e170400d867f002e022430089bf010e083400984530df2009c12a825d0c52012c07586c905d21cbc6b6808e81d719ac4618385064e11aa044c02f0bde10cc01b8027010e095412e80130b82006c33f8653002e117c04482e90d721cbc9928d6d25cd022601b8027010e095401786530b82006c33f804b002e004c35b824708ae0894a8f85632c4a02243134087806e006c00985c10cfe00bc3298629002e03ac37c808708a5017e12384ab290e03cc02f40eb8b8200bc3298017006e006c013804b137e004c33f8629086617bc07d87d3010a1044044c72f2649021e21680db0dba11ac0cb952507ca2aea017c0370b82009c00b9441010e018c15789d30026005c01b85c1003619fc2fc84330bf60a1c043802708be00bc04482ef134e28dc30e8d352b4214a40cb952507c10226031804b101d00be00b8063055e00dc2e085f9084a5104025808b264a07ac5da82ad044600bc4d395a101d5021e01b801b0bf60a1c13685c10cfe009c009802b010e095409a859106fe19b43644087802600dc2e0801b0cfe17e42fd826d050e00ac013842500960224064402ba3423fd41258f728037009c00b80370026006c0158063055e026402585c12882310439694d502de02fc0dd401b8026170400d86530bce11140cc81f508a5006e0138017006e1704a208c41021a1cb4a6a8153002e00dc2ba85770286004c2e0801b050e17d40438018803700dc00b85c12882310439694d50aea15dc0a1801b00264fcc219812f05f211ca097c24709560e3c96b4089848e0dfa00dc017006e004c00d812f0057179c6f1802a803700dc00985c1025e194c2f385e9088a114c0cc801b1106084c46c881108ad006e09785e70ca600dc013804b0332006c0444199806e15dc2ba80170026170421885c909ae093c1ce412f806e009c00b85c128823104086872d29aa04bc0a9c21102de10949f941438b82025c21b8018825f17040869441006e009c0258d88810f036c22940278826005c01380990dba00dc00985c1010e19fc09786290ca6117c59883ed08b104be01b85c1010e19fc00b802701321b7400985fb050e04ba043c037002e009c04c86dd0026159c04386290bce00ac69d8e0f1c26387c01c85490285021e01b85770aea005c01380990dba004c2e08019086e17d4043812f88be2d1c59887591695021e54a8f3b05f1009e209803700261704043812f0ca6034c33f8b31004e2bfc2f7845307da10b2013c017006e23cc36e8b4b1662194c31481ef002617042e68153004e186c58782bf08b1054e12383ad1692186c3aa8b0f057e44ba069c037247e179c01b85770aea194c00b81ef00261734069412f810e00dc00985c1025e17ec143820f041a260c1ec829111f104be2e08087006e084444182131882269c11d837f2279021e01b801700261704043867f03f6194c0e18b31169623cc07885ef08a610c41d987430a462d32078cb43043e091c2d38b48810f00dc00b81ef002617342ba8577010e194c2f3923f01a710e41e388f30c29021e01b85770aea005c00985c12882310439694d501a6159c01b801327e6021c21b8433048e0e3c96b812f081e129c1d940d385160a1c2fa842d03d20062043c01307b20bc4152822880bf3d8c8c3928120b1005e01b85c1002e194402f828701a6012c078808718ba2f0c0fc40c9a5de0a6411180e703d604d2043c0170ca21704a2080d300be00dc0cc8895010e045caf74087802e194407880870ef600dc069805f0332018c0258287019225943cd40c98ca217042fc9441084a512c24f86c30d8e12bc181872302a60a6435180c903b5021e01b80d3002e066432885c12882012c04341998026017c136803705160a1c00b8651082e034c0cc82090e52597a104c0170ca21704078805f01a6004c136803705160a1c20b81992882012c1c88327041a))))) (q (q (q (ReplayFast.packedGroup 6 0x943b983f30056187c9bb856305c21fd2015c007004a004c31780170ee619442e08c40804b001c32885c1006e0a1c012944124da10949e980130c5e005c0178727181a187c2b1940b082600ac12c83790efe58c2017c0070ca200dc1438025002618bc00b8707005e096ca05856301f900be0038651004a104c1bc85c1002618bc00b8007006e194437e8313050e1c1c3bf8aff164a2cc45a0838b226e44cc29e91868057087c94987d3286e22f40738c4c804b001c32885c1065200dc14380070ca2535c0124027830e21e2012c0070ca2017c79d9613006e084c20980130c5e005c2b382870e0e07fa003c037247e001a00cc4130049001e0038433004e00dc01580190dba008c009862f002e1c0401b85c10aea1794a208c1a803349b41fd4007806e004c31780270032001c1fd4025870e50da003c5c10ca60a1c15580068033009c009862f002e00dc01580870032012c068802504aa00bc2f6810712da21dc4d583b0804b034402580250bda17ac07740258096170462e808f0e1e0324012822281a317042f28c410e5a253200cc013010e00ac3178017004e132c01b8413169223cc00c8b430b4e48d457640198b8215d42bb85e50be20062043c027002618bc01b85c10ca60a1c62e9441010e012c12d8401243618842b1821c810f194c01580130c5e005c01384cb006e104c1bc85c10aea15dc2f880191452289449a859d12fe3cec510402b804e00ac1fd402f86d2170462e83f68037104c2f2801b1e76305a015c027006e170432982870056096c017821f18ba486a017c03704b6012c1438653004e004c31780170ace05449f8921b043a158c312802f080100ae01b82870ca6009c009862f002e1704209802b01ae3174170961c8057194c01380130c5e005c0a893f100563cec17086248057194c009862f002e009c26580d0804f00dc91f8087004e004c3178017006e035421986dd24da050404c8193005503560438027002618bc00b803701d6012c06d809900c6043415780d501e218a49b195ef1c1e384c1608d6881e3018c15785c12882274a06ac0d5146e07cc2b1814f0441036e009862f002e021c07880db0bda17ac37c81410d1d03be2e0821f04421aa44df802503da0a0c10340db81d603c4009862f002e00dc2e080db04aa04d411a866d0cf61c3206dc037002618bc00b802701e203ac025808f04da00ac06d80c98b82053c06440eb81e2021c01380130c5e005c01b85c1082603ac04c810d025e17b42f582830862135c077868b1306050c092868704e6162c7178c97280248a2092c5ed0cda08d40a081251919050e19a834504d104be01b80130c5e005c013808706f2043612389a10d3a087c38685f70e7d03ae2098b31083203ac2f685eb01de04344d08b4881d7104c0758214821b23cc3b0874916821ba45a640f1804e00dc329828701e2096ca05821f0ac6091c51b40f1806e009c32982870826004c06b862f002e03ae4d0837881af0edc10f4087806e48fc013803701d610cc93680130c5e005c04380d704da17b4166841701e214ec09740f184da0b3410689a1077e052c11e85810c962ec206bc013004e00dc075843324da18bc00b808713420504166841701ae14ec08640d7886617042fe803724da004c3178017082e03c411e80d707ca1ae430b899704e627e2078c507063503ae009862f002e021c4d080f101d609b42f682cd02a615640a14153859a105c1ae812f8636192c1f28b3881d703c4009862f002e021c4d0812f229205042ac83a501d6326a0a1c3a501d60932097c0f100260504166841706ba043618d83e515f903ee2e082250ac604d2079c41306f103c6043803704b6104c01380130c5e005c4d0865306f1021e01b923f010d035e1f28c870e8e322a043c037004e004c317801701ae17b410f824700be03bc02582210ac605041668417160603c41f2808681e3320c2cd8c3a81df104c0788aec81d74fc41ee83db13c1035e01b8027002618bc00b821503a2012c123897b25de0dcc04240d3886e371a047c04b0b8217f494987d3084a03ec073813480bf00dc329828705f1009e01b80130c5e005c2e085e50be215d42bb802700323104396944129aa008c60c870c804f004c31780170bca00dc2f98567004e017c4d08213247e023c2c0814105ba105a05cc1410712105a044c16f29a9017e009862f002e17942e0810d00bd021e11e831a80bf004c3178017006e15dc2f985e5004e170402f85f10112034c043856727e202e4047c32d227a44bc0478f7281a71c342ac83a50dae09348d0912f0c9a0b2205cce1b064224a4439408f84ea22da043c0130c5e005c2f285f10112009c04389831e764fc44918624810f1704009862f002e179402f80868113170437f80ef1881021e2f280d080bf25ec19793f11881009e009862f002e179401b85f329ae009a017ce0f1c2e35a401f9584804f004c3178017082600bc4d08026805f004c31780170bca17cc17c40279e76179400dcb47169216745a24017806e170400b801b004e19443938c5d1882021c19585550605009e01b805f006e009c043802e804f109401b80270096006c00b833f0bea1ae4397872d29aa05bc044808f040a018c1fe836b0109023e0b7804b04160d8439891a8811300dc2128017067e1cbc35c80270e5a53540b7801b0aee) (ReplayFast.packedGroup 6 0x192401884330e76001c896871b22420fec3b78ce30e6e49d436f892b11220cbc2fc935901f900c632480ef086610f42a1800700b2002c02d82891c3602c40c680bb00621c6c03a8e7916c23a22018c543051210cc05880bb124200c444f800b04c63a7205dc91116b2159c28085fa80b7016c3248059017601d47b180070e36002c39d80d68177001c7a940598c9203bc219873b000e03e4a0d82891c36224405d871b00b20f9c0798ce3034606ac48d8b890396307c0c68f910256396a02cc5430e36343c02c8e631f3204ac68084b1171101662a181ab00b24ea469b40bb8512386ca0d843d0a861154428885b0f8a13fc07d83e7020239b405d8fa4820306acaa3810902ee3a0207dcfe92a8e3b0207cc64901de10cc02d873b000e03ec07c82872ae61cdc93a86df08ee24ac19785f905f63d1c07ec3e706c903e6219873b0e36001c07c40fb887a150c78084551c4206ac42d805300aa13fc72a8f6707ce04240f2815f02ee05940938f1912063cbc0248e4d16da3644066870b287a4a9a079cc370542338a05dc12b2b9502b61f387f080c30fec3b78cd280b710f42a180ef00b61924056803f00c102b601f80b50a86001c00580bb00ea122415b817b02ea3aec82c80ad215d02ee01f843d264605ec0b1963b02d642d4056c0ad1221016e077864901f603ca02cc43d0a861154428887b0f8a000c38d873b1c4206ac02c805b186e02ec28f852116da541c14e84c90d6a1234671886d07d6206a07dc71b086610f42a1873b000e115442987bb28d209b407cc89116e50186030932281e700fc21e8543000e1154991885102f6058c3e2963b1fd242d4aa389611cda3b04078c2d702f6270a077c73b0ab2150c3248b5881db000c8a140eb85ce43ba073c00722bd036e495832f08c24d642fc40d78826340493a847712562eb206ac891194d034e39d808a81a3001c8a840cb800646aa064c0070173000c8a340a59a1e11dc669409b8f0e27b2013c6f5004d024e001814081170914045408f8b2628b2009cad1011e3004009408f96720b0c589408da292000c8a9408b8c62192c8bb408982e6493c04d8430810f131c15c40838aae239a040c43f128900de342803680ff18fc6d6407d802a100a038c4331005006619c801880db10cc461406b806601c202fc6b5100d00de33b8c18805f15545d4402b809603e2012c0072535006e049878c80330d0c040401781361c92009c2c51619001e0158007002618bc00b801b0ee6009432880370b822254620861f0ac600640258b6907e9006600380130c5e005c00d87730b82194462084cb004a0062015c013000e19443178017004a006c2e087730789006e00386510056205403e80070ca2170402f9441006e00bc009862f112a57bc0318099002e006c06980250282012c3838417017a045c0d8873502364f4ca92819704060e4a02fc0070ca200ac40a80130c5e005c00385c1006e194400d80d3004a0504015802f00fa017c29d831b0e0e09740378379010601fc24c84a500d601b41068203039e1a3a036d4a10206073c0cb406b965e07dc0cd835280bf004c3178017000e1c1c01285c1006e194400d80d30282105c035805f00561e644d3807d000e1944b0c802f006e0974009862f00561e643948d6d0b82006c025801700da0834597832501da0e32036c541163500ae01b802f00fa09540258025002618bc00b80070ca2170435b876d0056026444a806326ee187caf785630e6a2d5a015c037002618bc00b8007003601f4017876d0efe1afc35b82550096090c2e0865101a600943838089005601b4183832b0c3e0a5c25184970e56160c2b183bb09b63254043810302be44fc7a480a50f821e942d7864d2245021e08e8169027a014c043402b802600dc31780070ca2005c012801b00fa00bc12a80890b82034c3b6877f00961c1c20b805f00d6022c07d8201011a023c0e7805300fe2d345a085130055023e09b86eb24a2023c23381050206008c062840302be14540cf8b1b033a05c429e90b6811f06bc7b480cb117502360cd8bef159e2af45618513093e2b02045c5c1041a080c2fe84250656303c18f86810246309a044c5c101a6050203ec0130c5e005c0038651004a00bc03e801b01e501f64c1868b0eda0dc447c91e304621892035c33722d100be01780070ca2006c0e8402f8036004c3178017000e194401b85c10d6e1db4017804b00fa22545da861f0ac61644111806b0d4501f601b801b005e012c009862f002e001c3b685c10ca2034c012807d00da2ed430f8297060e158c24f84a3092e088c3c5808b0d46014c080815f010f050489f80870f7221440528ef714223d5a043c7c528ce3f3203ec0130b8200dc00386510036034c012862f002e00bc02581410eda1dfc20b857d003a014c97786a3026e0234255849f0202057c02f8515033a01f47b491e91fd501f6a9a854510b6579418d405fa3363db403e916a805f001c3288215003700dc91f801a8057152c8cd851d1fd5006e2e080070ca20ca4009862f002e17cc01b80250dfa00bc109801b01322254a2088850112104c05c401b805e3cec01b80070ca2004c3178017004a00ac00d82550b8204d2017c0070ca2004c3178017004a00ac2f98141074500ae2e086510eda3102012c445006e0a1c009862f002e001c38186510b82)) (q (ReplayFast.packedGroup 6 0xc84a4143a7d204ac42a81c525f904f6aba93972b1902ee2b583ff15b5021603188c70176021209ac6f70ae64d7c09a883b0836571a09ad41326bd04be1e583cf1b9103a60318099086e4cd49aa8a3525821d2c1598a6f112e08dc074412589b6359a091c43b288903f621e80fc824309d44e240e3861e0604071411d80063daa08dc661000e197a01dc27500760604911411785da0ddc20d94e7089d0446220843d1df904362208ef6820f10ec5b5410180063fb2072c0c7244a074c07240fd8882585207dd27901ef4954a7440f18c6a0fba076d175000645b2070c09b1f91015e02b80dfa24a036e0019122813710f431f8e3e80af016c06f80570136458c2a2864d1061032e2a280fa8137026c02b80a38182027e0018fcc8137016c0788057a29e030406f805b01b6026c732809f1c4a3e7409580a30382015c07b8aa681474d3c02780fc813f030473280391df209e405187bd246e038204dc0c101b6037c02d80ed01363894027934f0382015c75380f701962a9a04dc09f00b6036c0d5809a81ef44cc44983e315a9026e07b809b1d4d03f621a818d051e02c206dc05b01be036c0608101031a03f2080c435258103e660182ea81b703e406d40fd8382015c3208adc81f309dc89940db8182036c7a540f79e46393a070d2211cc9037e06f91570182037c02d80f7087a14f407e80e11cd611443ec93c110a6216c7d18eff106a13fc4da8467227205fc1f1885d03ce1d3c7d940e18a7a06ac9d4864d01f22d6416086b101c212c425285951ca503f606f882f00b603dc06f81ab000610f432695eb2696233c0908f6f20c6134485e40fb859634fa07cc64d168d03de06f914e81e7000c8a040df81be016c06080031f9a03c6323843d1c7d03be2098cf281bb12fc06e84bc81db046413283ff0c19039e0c2811081bf452c32091330dee2dc452a8c4b1639037622e812281b73f3c466913e81af000c8a240d580063d22069c26729a10346883830f20d1032e09590428177060c52140a5835656ea04fc2791e95024623784f524f1016e076914c8063000c7b8402d805a453439d803100b618dc0e6405b805a039a018c02d006210cc02d82891c360244835913707ce4f5489b817728363b440958007237e431404f81df03423fe403a919a813f1fb403c8317113e4422048c05b00620a24219802d000e4f541448e1b283644dc1f3809f0196153c00188c910b613fc0f38ec70256418202dc02d229a00b489b805b02f601860018f6c80b700b400380cb1e9e00fc15b405985464cca018c02d0e76001c1d285590062506c1448059236a3b4402d82fd20d605e4237812b226e0f9c37a887080b7506c76894dd218a016c0d2906a80b7059c2739317105501660d2941b00b2472c77187d920f100c6016914d0e7615641d2802d000e00c402cc63716b100c67c391cb007e4ef43dd8853108d00b639d80070062016c219802d00b244cc1fd876f00c213540c692bf01ee389405b80910e3602ec875829f209d0246886829f20dd018639d876f226610cc003806122a21c6c05d912480c310cc2a3873b000e224470d80610e3611246718639214a2d8482740618a8e45dc864906f092a4cf202cc02d00b610cc2a380310e76001c048871b00c244cc1fd876f00b202ec0528f5881771cec31c8ce30e6e49d436f80da814b44cc0bd826d0e761dbc1fd84d50866001c05280bb0e6e49d436f892b065e17e49ac808b01f902ee39d83fb17ce062c28084fd209e0bbc66884b30d4602ec5c340a5800e029202cc4330e76001c448805919c50186018802d01223d2c224871b224a018484b40bb81be32da052ccd90dbe24ac06e4091800e45dc1f6873b07f6034c59c40618a8e583426681a32ac21faa016c05b0866151c018873b000e44cc1f3802d0512386c8a8871b0892018403a80b1031a417c5b090b680c310cc00382891122386c899806109aa063456f895b016e38a45b6950717ce322c1d38cb680c344cc0038a9d00ae070406880ba805b00c402d913307ce151c00380a501ae01d40308091005a09b4005803f02f6029c3df87ef2b6e079c0ce956320be04ac761409180b600c406b800722660294016913302f610cc39d800711221c6c1f38547012218c460f80d519c614042ff8d290b8a0e646018cc88123001c4488b5e80c3001c89980a500ea0f9c2a3892700c209b40488f4b007e0b4c0534091834642da030c927000e44cc05284490e360f9c21985470e76224407780611e4e13340d1851f01a221f4a4e87e517ce322c0a38501073233a2030c73b08921c6c89983e70a8e001c0489097086622440d1806101a216cca4e85ff0a022f9a077c00711223364a4e8c350346425a06bc03122663d2c0788fce81a310cc4488c2b173214042ff8c391d920e6461640bb80ae070405d8477185d02ee02b81c1186902961f385471ef605ec0788ffd00163b5499987bf0fde56dc0f3819d034604ac864956320dd018626681a317a9016e2a380310e76001c2ac913307ce016c03083fb014a1bd466b892b19b21c6c8a840a5a37218e48b8405b80621cec2ac805b05121cec00384371122151c42f80d080b700c489983e70e7615642a3800700b61c6c31880a480b7151c00391b91ef6130c0bf86f506bd016631c9124806300c41f6864f05761cec0aa403181de) (q (ReplayFast.packedGroup 6 0x422017c015113e1084142922d001604a47f68f9f0c7e10ec0219461106648dc41f88550156113c803853b0016365c2ea8195005600bc7f881330276128407e8349037214ca017c00b1fda365c2ea805300ce01947f99241005e4012094c4410f05045e001835720b104262208003274242e2083c0d50212152c08b9215246e2154a998015001618fc0838fcc822f15ac31f90db002a002c37b817f0122045c1368129042e04c47de888b027b10ec2b282fe8263233c00190828253000c8174109802a002c03f856b00063fb40849100821b10ec086407f80fe0354060809f0cba110409e407f80fe04a426780150016035404b8047086a538c71286af015e06fc2d9826d0262110435785c70b6617242b5894b26521bac2ee890f10b2555209ec003155e4102098c015001625e40218f94821318fc05cc0451b7501fe08480b901b60304001807f1f9904560c6850a821304242dc80d4821300540b78047086a02bc13680b90ad6176207ec1eb28164c6c9e440a39eae3d8c6a18f6e81030054a0d80d4802b000c7528039002a0b5404080150576028a064c63b087e145c0008a6280ff0a6c03f408180060204752403b87ca00ea040c0c90102005491f949110b2259c001913111b64372058c007228d02060018f49002a032400182bb0072020404e81408157153cb0d4089886a063426a828912b6055c9dc83d5011101ee13e8da880d7030409180032ad645b2027c04d012e0624a7a80ab0842045200ac0db0baa01ec00a804f086a227c712806b000e0a2449080b10022057c0c68003000a01b4425827f08a2216c27f80bd05a2067424e949d0666078418e812b05ba4162036c4cf00da235a002c6570e0e31e42ab85ff2b3a1574282855f0009035e21a84d5031a4d3c180850a80d701ec0278435113e01aa056c00321b901ae001826b2289013e00a807b007217540278007086601ac001884b015a09fc22888530f7620d4203846701aa4ccca4c893102f6416496690ae815b001c42580030cae0c147b68d691222159c6a8407782ee0422035c433000e0264267843100d6154c036c55100da0ee44eb92aa80d7000c2198099099e10c42e1800700723dc4209858d1c824fa4ab786331e6e216442a8567050e1e940e28c7911123c3c09580770486166ca6993f6809f035c0018610802b01ec2ea806b086a03f400a81310512386c09e804f15be53dc0af8f95025602b448895350a8a37c42b3885b1f5a31e427f8d751f6d02b60038d99201644dc5d080ad201904f61448e1b007204f4a9a885310aa01e441a81c5080e119c0a1812b1be24b0c004814b031a08fc4ad84f92cb1052e7d380411f59050e003814f1f4904f60038143201504c600a80fd00d604f41428130827b01ec03580fd002a386c098804f29ee3e547e98df11f5104c67e98cfb1221005607e806b00f6015409882891c36389c82380551c4e0a2401c812b13464eec284854f0ace31e400a90d48263015407e806b00f6389c09882851b9a0ef488c413180aa389c2208e1b0262013ca7b813d1346462c869413d80aa389c220918b20ed04c602a8e27007204c4095933f13464eec3d8853b106a101c233838321a605ac844413180aa389c83b816b2069005621a84d5031a53dc00a815726a20674285853b275102b62a780ad119104467208fbc81fb027c2ea807b00d6000c07e80070512386c088855120ca268c09e90be82230a2470d84350aa204f408886570e0e04c42ae8ba0827b133c21a818d12b64d445df413180da195c383842f18f1044600181110256268c5ce814c8223000c80e90670a9e4eaa07ec0030baa01ec03584cf0222154432e813113ae05946e680fd20c504c60018435235e41940b589a3220a05a485f41118006097c8a240fd934642f2035c07b00d604440ec8007026204f407e953510a61eec999817b1fd103f60ec813d000e03f4219803927d218cc4298a630f76119c9998df902f659149668fac827b001c80593e910a61eec999817b226d04c601c8055026209b457884090ace31e4713800702aa475c9238aac822301ac03d85d502963bf46a681111dfe001c780815317423c0c2a1813d1ded054e00381731e01052e03580551c4e3d3a035c07b007203540ec80070aa601ac0a9814b2026153c5568b2b03fa214c7d284670f760b1ca4c8fb4829710cc26793e910a61544b08406b83b210cc267844100aa0b645c6855100d6104c0e98b4080f7000c0b8814b02e2000c03d818706ae035c490804d2081061e00191a3234a48fc720910082e305c407941838ad64e920b5c4410ae648542848833246e1f1442a8d94829f39047c9407b80f60354140814e822304448c5407b82d603540c18193030e000c2a5817d277e0b049e092c50f7e18a420a85670ae2485c27991050dd601ea0c3c00327d2214c3dd9333030e44c20c9d16127d2214c3dd91932665060e8ac800327d2214c3dd933302f6461a0c0c567101617ea0b9ce411ddd05ae0b5828100061c7c7b8416b8502213c01c800302d63dc20b8d22111823af20b7c0031ee2328c79b416b8c5a53020b4c18d15bd059621a80970d5e17242a885c712960e0a0aac63302a9057638f8f5282ab491ca2a41538c66192480941518c52190c02b408987021b9404441439f42050c7e1414f8006052e0039144828f) (ReplayFast.packedGroup 6 0x5cc27b81c28123053c08085d5050a227c211804304b6070c2b58409106620fc2878583020e024431482f305f225f4a2081e2815f061c0a781e5008617541ff856b120207a4267855113ae000c023843511ae02bc2e485b30b8e09b44a593290dd648e20f4c1e50ad602d40f494e30382047456d41e980f6032c0a9805d13225222090c3ff023204820f2c5b900050786314864500ad055e37986f702ad075e79180de8243099457740738072015403987b10f7604844f641c7838e2dec0eb8b8e83bb1f5497241d7824e07740eb412f809a0334097818914f1075e5c18c2f03ae2e4a0e7c6f502e505d671280ac823b068408e4155819216c40aa416d82ea073a074d6392779025604a87c727410396b1c94e881c705b4072407da83603a201bc67d006d008e011807c80330cc400c403d807a038a08ec1ab0239049631a82770fc6570cb0140d187ae0492000c00101a1072600081c88233000408c41df80021bb20edc0010d4107560008a9c8043000401041d1800227620e7c00124f507360009642839700048e141c3800244ca0ddc0011ef506be0008f78834b000472741a380023c9a0cfc0011ef906660008e2c83270004769418f800246720c3c001229d061600091bc82e700048e24171800241b20b7c00122ed05ae000917082d300046fe416580023dd20acc001236d055e00091ba82ab00048da415380023dda0a8c0011da1053e0009042829b0004834414b80023c420a4c0011b5d051e00091be828700048dc41418002471a09ec00122e504ee0008de8826b000480f41338002425a098c0011f6104a600090c682470004864411d8002431208bc001218504560008e8a8223000485b410d80024292084c0011d4d041e000914a8203000489f40fd80023f3a079c00122a103ae000919e81c300048cd40db8002417a06ac0011d85034e00090fe819700047b440c98002466205dc00122cd02e60008e0e816300048d040ad80023b3a051c0011d61027e00091088137000487540938002443a040c00121bd01fe000903080f7000479c405980024432025c0011eb100c60008d6e802b00047fe40039e96000600a80030001005603d803f002a00c40058633013a10fc0499388806318cc03d843f0062012c15d803f0d564fa4ab78a6304da214c2b38467058202047e8404b8c6601ec025803105820402025c07b007e012c319843f006200549c480032ade09b47ec856704b60164949815f25b6591203dc01500fe03546f0807a80ff00c404f404b800600c4088400181620002018c001000602c403f8031007e000c220863327d255bcaf5961714c6214c2b3826d08ce02048a0403180064fa442887c50062012c05180cb1b6606740d09141228642546aa93c52081012e018863300fe000c05a8001000e026c14d80cb056a2c4c08d811d1eda15542a58b1080634fa442887c500060054018804b0002028c6d981a1015a0a2ca7b9094815b028c064846701960a6c319807f000602d40008007056a2c4c08d94b11ed9028e03f80da813701fc7a240818f764ccc0af80011282009438394b9039901fe040807f007e00040188287002a096c22086332ade57ac02c8a630ace057c233809b026e4a3204dc07f02ea4112040c00100620a1c03f803f002a096c001956f00b2159c0af817502f64a4c96d905880ff020400040318062026c03f80030002001c326916e806300c401f809b00060004003910504664632018c0150002506c018809b8c6601fe03d8003088200040039105008a1a52018c007006101ee72080ac800b10cc002406b8d460c9a030c1a125a1014e17980a305f10006001914500a6550c0004053800200fc140806a805f10d426a8114800300bc00a899900c2014c0a88001013601ec7e58d3310a627bc04d8aa11fa101ee04d80e11f9615ac6998853086a20d4202846710b613fc04d8545087a09dc42e84290dd6573c7d44001802a266402981511fa611049b99555000221443e293a100f644dc220955510a61f844f7856b00fe350c8aa407fa2f20ea440b407b8ad655544298835080a119c5578435226e01ec13b84290dd6573c84d407ba0a6063c8544053802a266403d805300fe026c7e5407f913e10d4916815f0c7e01fc04d8fd080a744dc44f84350172014c02791552136233c7e94053913e10d47d090710a96014a05cc56b0c7e02440ac900080f718fc03d843d017215145b590da817301ec21e863f017202ec2a28b6b01a60054037809b05c5034e0bf807e817700544cc94e31c4a07047ca81ab017502e631f8043136501ee89b856b0c7e005415d899900de034c0798e25009e02e437b807b026203aa05cd00101724442079d03501723e82069c56b0c7e00544cc80431b763f4a055c27d08de061409a4061805e00544cc806101363bc2051c2a903c501fe37b80d2805748b4142802a805f00bc03f80c101e602ac051854b0c8e244c42989ef0fc2186441a800328c200047e688cf164206740018117278a42ba051c0030182043405140ab8246152c31f856b089e214c4f787e1102e4482017c07f01aa041c00a8285001600bc05582170a9603f431f8fcb1f5204f47e640fd919e051a055c02f0a96014c00a800b06ae3e52029d533022e214c4f787e1029100be00a8285001600bc09b82171fe2014c7e884411766)))) (q (q (ReplayFast.packedGroup 6 0x26402486bd01c610cc04c813b000604cc01f94b300b6133c2188481255501de03b809081cf046c01640e381760204048800b01be038c07980e581e20402071c09101b7001c4cc40bb9bc20242057c04b115206ba056c16d1755022e04580070c9618f407640958e3611242a38b608123005c07e40778016037a02ec12300ea044202ac17101b6001c3bb4053803a004407f4029817e0aac4ac8561138d006e014811702c2053200bc0bb0386005c14d812500ed005e00d801700b5006e06f80ad00aa16e4080805d00aa02b432e80bb00a6006c03f804320b9006e00d810080a715ac03b401b838601dc13e80bb187e01da00bc017015e01da00bc01b020e02447128091089601dc00b801b00a606ec0b281a50b6a25840d184cd1bf6223c0e18ae1083a580c1cc8094812302b400b80f3029e01540488077089616d4ae294e3026502460848091029d03562da80f2816b10ac2e185c50bc2583a056c01b020d019691d80948037015400d80bb00ca053a00dc1c302fe01dc37b85cf0176006c09940958ad6588200dc4c70b6a113404a801b00121fa49c14077830e01dc04080bb00aa0404056862b021102b608081c3016a506c06f81db04de0f8c31a943880ef48fc02a406581f60402030d2791072495c41991ed008611bc03b40558006014e02980bb089a038c03280e50252015405684330aa211f406a8d7900ba018408a405580aa038c032812900a602ec22680e70866154423e8d7901ee018408840f780a604a4071806501ce11f4987815f18b5039e08380e581c604240be812080a7039402980b503b203b2030c16300c1039605d80f70201014e02980bb089a0a6c13c867901c9014e071805303250396071810d1d59038e00b80f301c6041c08080e52841038e073812912c202740e18ae1266638cc3dc80e301a5039e094813701ce258404e80b504b63fc457081d9258a0a1cb194139a68604e2030c03f00c1039e0e180df02f6005c07380f2825f09d406f406580b604bc05d844d035601940e141298252053a09cc4c3283104be752805d01764d242d88eaa81cf039c0804129802e03cc49887b9107e53a4080412198b6040201dc639007503de07b917e821b15ac44c40e7878225aa071c83f29d102ee00b80f28153072c03a818e812f05740d74073828e01d40704067aaea0402027c275297500a60bc81670269005e00b8029000e013caa181868053005c0038028809f013c076406582f64792029c25100e5013e0e1817b258d00ae1fd876f15f9008e2b58b66802f001c027802b0006061c0eb80170046061c32e81c301be041c080856b0c8253c447d8132802f008c00b83ff00a6064c2b5812080a7136c066818902b6013432e8137257203fc09781c317fe540495b80650236014c0ac817f045d014e2b5805280cb1554393879480a7070c3b7815719b5005e0118189016a3504084801708464f140d981b909b603340c4815b009a197404b8137095a4d1495c812f17fe014c08d85550e4e20744974053a88257bc1a48d6d0db608e490982408057013c001802b030e014c080856b26ea0684099405380464f140ce80cd0312013408080550c164d72015c003009e02ec0c381090046197402986550e260084071865d038618a432a810702ae175405a808d0a9a53840408b5d026e197412d889f00560a147f8842108461294054839700ce01940df8139125206a46b64053804619742ea80e71012014c080856b07fe041c0869197108220d408ed489010104360e186f70e2602342a68d0681cf070c2aa871302ae36f404640e3a45a060a05dc04f0006008c05d810909b6062434d80cd02b6013409b8217245a4a9c1c082df0662042a05dc0230312136c34d80cd02b6042496084230702269c33d8e488157198c443404f800e013c02d80af030d029641a80a3a44206ba027c007009d021e2b58cf6809f02ac0118003009e021c0c9815102ea028c05281c2810f02ec0718185025203b40ac80870385038e02d80bb0386008408380a51542252408640bb830e016c01184ad08ce070c071817f014a4cac02e80ba81c705543e3856b2875013e0848023016a013c0e1811d0382038c32a8559074a1c4c6198157039e0562071c18700b6070c2ea81070276150426f808100a70a1402940ab804638940014023800e061c0a780ab004502be01c856b081220cc3e2954681574d6c99f409180721ffa03bc0e32ba9008e011810880a7096c02940238046053a02bc28102e1008e01192d5030d00a605a81d8804702440118187029e040402e84470052041c6ab846f02f204cc26d856b21ee20cc41c87c5242e4d749a3819d13620232014c05d020e016c237921e8047061c0a780030386010c01188d70b6607449be80de804704040e1817700ba01dc39d855700ae008c08e805b0266031c26681448047070c21a8097031a1354017861526a21e14014802301be0f8c5ef8be717ba144c02d4077838602d408d83fb0ede015c03b811d038218f4618407782ee06345f081e1027a44bc0d592e325d601da048c0af0122061c0a7856b01ce070c083846f015643dc27a80d3106618a431e883f012615548cb40e78ad6070c08380ab0dee027c26180e6812302bc001889f084202440b88159031e010c2378407106620e441f9217290212149a58185280e) (q (ReplayFast.packedGroup 6 0x2c084804b0062025c702865502a6028c419883f019602442ea800b0212110ca0494b7090a160c6bf88ea8097001401f4041850201fa016c0910002155c0208005001604240168057271e58f2020c47d2c0d00b604880010aae04fc0058109019600b40958091000a002c084946b014a1ec2016c0e72bfe052a002c0910002135415d85d5027e002c08480170cae00149eb808300e2070c136828708ce159c0af8c7101ce003403d4001812200b432b86550002025c01fc281030d00b6048800b021200fc01681b70aaa3814008930714120152016c001000600b4048800b0212041c07b93be805b00fc0168159000e0042016c0910016042401c803f030e001c1438073005a130c0be8181258900fe00082810005007e00f80f2807b03cc048801f80ea0402008c091028601d406440018122000432a8015001604240e1818701e600fc0834001802a1754042800100f2007c920801101220a14ad6804a8023024400580850baa00f41ff83490d8e104c04740018122021400885550a7600542ea800b1d8a02fc1558a7300c6372c53582f706de0d8c0e1804108260002020c18900a500061ff8109008215ac65c8ccb00020e841cf8c3d029d01060c2817102b2130c0204085812202e403a83c3033101fe0548090807b024400582a707e2317a008c091002a02142ea800b011201e400f801124820a9c17b82f5050a349200fc0190121004604880670baa002c92083490d8e00f43cc86d7012601fc76282ab00c6004400f82f7282e0372049c09101f236d2044c0910016104a042c6690ce61c442ae407f86924904363873880fb1bd4378913880f3024403481b1017901de37a8449027228fa036cd530121019e04c809080c303a4aba404d8986009a025c25905f1011e33780d2808b3224057402f837a5662016c54100e500ae03380f28037005c0e1800701e6006c01c95fd0201005e009804d1242037a009d23f0386001c00a801301be0a242ea8017020e0754002806d029e04cc003802b00b2024c04a809e8057031c00d83170fa247b497c805a8027070c0e4801b07c60aec00a8017020e00ac0098311115e53ac5758aab049204ac03f40138386005400b810705760f8c0e4802b00261c1c2f185ed11ae00b4046401383860f8c00d8015002e041c01782bb039200ac0378007064e0e1492783d30cf60cf413080130b1e2bac2f4834a805f006c03782bb112626ec00d82bb00de053c08c896e805700ac57e8707115e1eb41cd401596520054044818d09aa00bc0599350805f070c712818d257e135405b95d1005e135403884a50ede0fec1a88cb10756333a021c0b902d257f40cc4015802a041a020c179181500fe37b8064807b1b1c6ac40258386006e084801b010200f405d80910016009201ec0bb007e119c001817b068100960978002803700f400d847d007e042200dc1090baa02444cc81ef007e12a4005801b008e0fa4042814f061e2c5c1f180de8037006c0bd81770295006e048803d133200fc23d8475003604ec955401b807e006c28180910016266421981ef08ce0a3430085671afa000a00dc09103de002c14680910016006c4cc81ef007e12a423d847508ce2ebc187814902964aac6388567004900f608381090122002c0f7803d008202741464041812200fc4cc8007008a05fc2338041037601f493281468083024400580e501bd00f6048899907d200f4048800b0096266400380c5037500f6048800b007e26641f4801b02fe119c2b88c70807705ec0bf8164803734e4137804a801b04ac2d6800d05b628f43de80090faa00f2006c12b061e011406581af28d6001c3d881bb00f21fcc03a80410096003412480f4802b024400b80150076053c00d9335029e3784005934b027a0384078809e8077053c27180ad00764ccc001403b8f7a48dc93c4015829e005404880071332006e9838108802b03ac99d801509c604244cc9281037601f49a58146802f00ec048814f002e0184237801709c6006c4cc80070e96010c0dd4061a4b2042200bc017026a048c003899902124cec088403b8266138c00d8077021202444cc874b007601840a5403b8c0a0424976803a8087010c2639333117250a43de81d303b901de92c814e80c719541558ec513c2372c03481b514b1012621a93d4802f005c0984015802e005201fc09101b600ee071809100c601bc03b80a702be070c01d81070336065c09b8049019a041418680cf04ea00fc99983e30f821efc1d78967104e1fbc1ba83b512e61bbc02d83e304ea065c09f819b01b2057c2a0827b03ce06740d681a706fa207c06187df052e04b41ad82ce81cf052c0c581a28077029c0af80e301221754001899926661ee401d814f058e04cc073888900b5039e41f803f01e652cc0048ff3020100ee048800b014e038c4cc80d90322135401d80e727ae0232073c73b01cd00ee0718091014e03640c880770006266407981c300c652c46ae808d052e00ea07bc7bd246e0472067c0e30005031607880ca814f038c00180a7012226640a780c52502041a062c091001609c498780e70119029e0718003149a04cc0678107038601dc13a803f0122002c0e680a70f82209c09b8103061a4b7406287b923da0f8c1da86f5285657740ce808d00b6155469a810f038d033e048899925ba033c0628a4d00c6) (ReplayFast.packedGroup 5 0x3643e087b90f7a209c41f81c5246e2a1ca3584070226090c09384670ace1a6418492e9290e070c00f8ae1061a0f8c13a884b076a0ebca0494b70da6156c02f4023802a0094028806f0826008caba8b45108229ec3dd826d13d900460178011004a00cc94480318cde050a008c025006600440308014805f001c00e4029800e00a2016d38d0e0e29da000c00100d900ae00080428053000402240278002022a011c00103bd0086000822a803f2224048401d812200040604019800203b200bc00102350056000816e802300040b5400d80ce10c2005c00107f5002600080de800b026c000c091000a02740008ae10012002c084803301421ee441f8091001600ac0844009806200160028009001a000c0c380110102024431481c3000204cc083810100ea03cc32a808d0a9a047a008c0810122007c0e181871c4a18a432a808d0ad6177c0a7400d800a0024001800d030e02440e180010016042437b8133002203cc32a80ab01190046048800b00ca0422006c5b9020d002600280030122005400680850baa002c0848009062a212c03f8011002e476a004c0910012007a00bc0d52afd0026048800d010a1754000800b055629cc0048ec4802b003402d4009817e002403483491166317a006c00d00790046048800100b9003604880850baa0c540e1802900160ffc209800d1c4a041c38981870dee021a006c0910016104c0e18029000200340838021032a1c4c7218186801b02440058413010a1754155801902163b1400e802914e600bc9b1834911ae171c2c886252a7214bc01b89dd12961b1425b400986664bea002c2bb002e000a000c005000600c4048800100160424019800503860734020828100aa0284962938f001a04ac51e87bd0ace034c00481c50faa0a1c2e9835480030244000818b0386002c209817b1579000600080110386001401d819d01e6005403b8106802b02440db805a8003000404640118002023404895630002001400a800b021200cc0e1802312ae121400893bf004e1ee420a883f28120402011c0910002001400a800b021200cc0e18011009a01ca00ac0910a760e945f581b701a1001601f8285002a070c0008049000a1c4c0114005812200fc14280490ad600541ff8001001623dc32c8005005a03ba024c015030d00fe00a8001009200fc0c4804b02e605640b8807d2059012e01f818902be000402481c30ad6055c083808d029e153461e402382ae0ffc011403f8122005400080490e26070c916894307fe061c2ac83a502ae15ac6834031800e00fa016c63d0c62072a002c0910002050403a80b0800300042ab80d7012200040168705000a))) (q (ReplayFast.packedGroup 3 0x1400080072322155c93a806b0f35002e00481c307c6001c0058b39003218d40a04001800a004c003843300022b840c8882300162aea00fc707000a001c0098027004a067c0a0801f0161009e00c81c300120f9459c87070015008e21180b4801f003c900401f8cde002200cc73b004d0056002814e802300140a5400f84a20022002c1010012007400d801d000e009401c80052bfa06ea002c025001e001400e9285000e011c02c4005801e0094002801127da0064003862b0029004600780050c0e0092007c009004a02740078029069d003e0128023001e013c0e1400f8046007400780250022138c0288033013a) (q (ReplayFast.packedGroup 2 0x6c0058007001a0094019802a801b002400d800b038609d40068001002e5524138400d803600340028ebe801b10cc00085d500460032005c0250072001c001c1bb001e032a000c0010042002c0028013003e10cc2ab802d08ce11d423d85d501064aac2b385ff04da102c00140018016007c00481c307c6) (ReplayFast.packedGroup 1 0x740038005002600940008011006a000a000c001004a002c00e8007001200c4064400ba5020052000c01d0002002c2ab80168017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35205 : (runProg 6 (evenMask 217) (s35205,get4 s35205 0) p35205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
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
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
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
  have Z4673 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h34 h36 h38 h52 h72 h80 h85 h94 h98 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,Z7158,(R u1 Z3 1)⟩,⟨Z910,Z4534,Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5169,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2804,Z6472,Z2804,Z2804⟩⟩,⟨⟨Z181,Z3756,(R Z7309 u94 94),Z181⟩,⟨Z1115,Z4682,Z1115,Z1115⟩,⟨Z2162,Z5457,Z2162,Z2162⟩,⟨(R u121 Z2942 121),Z6762,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z507,(R (R Z4026 u8 8) u72 72),(R Z7533 u99 99),Z507⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4807 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,(R Z5785 u36 36),Z2371,Z2371⟩,⟨Z3192,Z6899,Z3192,Z3192⟩⟩,⟨⟨Z688,(R Z4276 u36 36),Z7680,Z688⟩,⟨(R (R Z1495 u85 85) u94 94),Z4914,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6098,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3303,Z7025,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7182,(R u65 Z27 65)⟩,⟨Z932,(R Z4570 u36 36),Z932,Z932⟩,⟨(R u101 Z1891 101),Z5190,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2855 u103 103),(R Z6605 u104 104),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3833,(R (R Z7331 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1174 u21 21),Z4730,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2258 108),Z5494,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2975 121),(R (R Z6806 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4090,(R (R (R Z7567 u21 21) u85 85) u94 94),(R u91 Z557 91)⟩,⟨(R Z1356 u94 94),(R (R Z4836 u8 8) u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2407,Z5860,Z2407,Z2407⟩,⟨Z3234,Z6920,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z726 16),Z4350,(R (R Z7775 u99 99) u104 104),(R u16 Z726 16)⟩,⟨Z1513,Z5080,Z1513,Z1513⟩,⟨(R u52 Z2656 52),Z6168,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3321,Z7048,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R (R Z7218 u21 21) u85 85) u99 99),(R u1 Z43 1)⟩,⟨Z985,Z4608,Z985,Z985⟩,⟨(R u37 Z1962 37),Z5322,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u52 Z2872 52),Z6702,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3880,(R Z7369 u99 99),(R (R Z350 u72 72) u103 103)⟩,⟨Z1205,(R (R Z4760 u8 8) u72 72),Z1205,Z1205⟩,⟨Z2276,Z5693,Z2276,Z2276⟩,⟨(R Z3075 u44 44),(R Z6837 u94 94),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z621,Z4142,(R (R (R Z7599 u21 21) u85 85) u99 99),Z621⟩,⟨(R u91 Z1389 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u16 Z2439 16),Z6010,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3267,Z6957,Z3267,Z3267⟩⟩,⟨⟨(R Z772 u80 80),Z4444,(R Z7811 u104 104),(R Z772 u80 80)⟩,⟨(R u27 Z1564 27),Z5100,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),(R Z6258 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R Z7260 u99 99),(R u1 Z104 1)⟩,⟨Z1036,Z4652,Z1036,Z1036⟩,⟨(R u121 Z2106 121),Z5408,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6736,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z478,(R (R Z3990 u8 8) u72 72),(R (R Z7495 u21 21) u85 85),Z478⟩,⟨Z1232,(R (R Z4783 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2325,Z5748,Z2325,Z2325⟩,⟨(R u121 Z3143 121),Z6875,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z672 16),(R Z4214 u36 36),(R (R Z7630 u21 21) u85 85),(R u16 Z672 16)⟩,⟨(R u91 Z1421 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2525 121),(R (R Z6052 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3283,Z6980,Z3283,Z3283⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4486,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u16 Z1616 16),Z5144,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2781,(R (R (R Z6414 u21 21) u85 85) u99 99),Z2781,Z2781⟩,⟨Z3437,Z7115,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,Z7164,(R u1 Z9 1)⟩,⟨Z916,Z4546,Z916,Z916⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5175,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2813,(R Z6514 u94 94),Z2813,Z2813⟩⟩,⟨⟨(R Z190 u72 72),Z3799,Z7315,(R Z190 u72 72)⟩,⟨Z1137,Z4692,Z1137,Z1137⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨Z2946,(R Z6770 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z511,(R (R Z4036 u8 8) u72 72),(R Z7541 u104 104),Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4811 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,Z5843,Z2378,Z2378⟩,⟨Z3201,(R (R Z6904 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z702,Z4292,(R (R Z7700 u94 94) u99 99),Z702⟩,⟨Z1501,Z5053,Z1501,Z1501⟩,⟨(R u52 Z2604 52),Z6106,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3307,Z7030,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,(R (R Z7202 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),(R Z4578 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1899 101),Z5215,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2859,(R Z6619 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z293,Z3841,Z7338,Z293⟩,⟨Z1183,(R (R Z4735 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2262 108),Z5506,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2979 121),(R (R Z6812 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4102,(R (R Z7573 u21 21) u85 85),(R u16 Z570 16)⟩,⟨(R u27 Z1372 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2418,Z5871,Z2418,Z2418⟩,⟨Z3246,Z6926,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z732 16),Z4390,(R Z7788 u99 99),(R u16 Z732 16)⟩,⟨Z1518,Z5084,Z1518,Z1518⟩,⟨(R u52 Z2665 52),Z6186,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3337,(R (R Z7055 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R (R Z7224 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z1001,Z4618,Z1001,Z1001⟩,⟨(R u37 Z1972 37),(R Z5373 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2876 52),Z6717,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3886,(R Z7375 u104 104),(R u1 Z417 1)⟩,⟨Z1212,(R (R Z4764 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z2287 37),Z5704,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3100 u116 116),(R Z6853 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z643,(R Z4152 u36 36),(R (R (R Z7604 u21 21) u85 85) u99 99),Z643⟩,⟨(R u91 Z1393 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,Z6030,Z2449,Z2449⟩,⟨Z3271,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3271,Z3271⟩⟩,⟨⟨Z776,Z4456,Z7834,Z776⟩,⟨(R u27 Z1572 27),Z5116,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2740 101),(R (R Z6349 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3385,(R (R Z7095 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R Z7266 u104 104),(R u65 Z125 65)⟩,⟨(R Z1040 u116 116),Z4660,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u34 Z2122 34),Z5412,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2930 121),Z6743,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z486,(R (R Z4000 u8 8) u72 72),(R (R Z7500 u21 21) u85 85),Z486⟩,⟨Z1240,(R (R Z4787 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨Z3155,Z6882,Z3155,Z3155⟩⟩,⟨⟨Z676,Z4228,(R Z7654 u99 99),Z676⟩,⟨(R u91 Z1425 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),(R Z6068 u99 99),(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3288,(R (R Z7001 u99 99) u104 104),Z3288,Z3288⟩⟩,⟨⟨Z830,Z4500,Z830,Z830⟩,⟨(R u16 Z1623 16),(R Z5148 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2792,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2792,Z2792⟩,⟨Z3449,(R Z7126 u94 94),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z7171,(R u65 Z19 65)⟩,⟨Z922,(R Z4554 u36 36),Z922,Z922⟩,⟨(R (R Z1788 u33 33) u36 36),Z5179,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2829,(R Z6578 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R (R Z7320 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4714,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2203 108),(R Z5469 u36 36),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2950 57),(R (R Z6793 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4044 u8 8) u72 72),Z7552,(R u27 Z531 27)⟩,⟨Z1328,(R (R Z4819 u8 8) u72 72),Z1328,Z1328⟩,⟨Z2382,Z5850,Z2382,Z2382⟩,⟨(R Z3209 u94 94),(R Z6909 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4306,(R Z7718 u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1505,Z5065,Z1505,Z1505⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6136 u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3311,Z7037,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7207 u104 104),Z35⟩,⟨(R u91 Z967 91),(R Z4586 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5264,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u52 Z2864 52),(R Z6627 u104 104),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R Z297 u72 72),Z3861,(R Z7347 u94 94),(R Z297 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4751 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2267 108),(R Z5598 u36 36),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6821 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4114,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),(R u108 Z595 108)⟩,⟨(R u91 Z1380 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2429 u103 103),Z5966,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3258,Z6931,Z3258,Z3258⟩⟩,⟨⟨Z761,Z4406,(R Z7795 u99 99),Z761⟩,⟨Z1524,Z5090,Z1524,Z1524⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6210,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3352,(R Z7060 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7232,(R u65 Z69 65)⟩,⟨(R u52 Z1008 52),Z4626,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5378 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2887,Z6726,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3974 u8 8) u72 72),Z7386,(R u65 Z443 65)⟩,⟨Z1223,(R (R Z4771 u8 8) u72 72),Z1223,Z1223⟩,⟨(R u101 Z2307 101),Z5724,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3111 57),(R Z6858 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z656,Z4170,(R (R (R Z7610 u21 21) u85 85) u104 104),Z656⟩,⟨(R u27 Z1397 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2462 108),Z6036,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3275,(R (R Z6968 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u16 Z783 16),Z4464,Z7841,(R u16 Z783 16)⟩,⟨(R u91 Z1586 91),Z5127,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2758,Z6380,Z2758,Z2758⟩,⟨Z3412,(R (R Z7101 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3743,Z7278,(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨(R u34 Z2137 34),Z5438,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2934 121),Z6748,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z495,(R (R Z4008 u8 8) u72 72),Z7509,Z495⟩,⟨Z1249,(R (R Z4794 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2351 u38 38),(R Z5774 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3172,(R (R Z6888 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z680,Z4246,(R Z7661 u104 104),Z680⟩,⟨(R u91 Z1429 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z6078,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3293,(R Z7007 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z894,Z4512,Z894,Z894⟩,⟨Z1641,(R Z5153 u36 36),Z1641,Z1641⟩,⟨Z2796,(R (R Z6438 u21 21) u85 85),Z2796,Z2796⟩,⟨Z3475,(R Z7142 u99 99),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,Z7176,(R u65 Z23 65)⟩,⟨Z927,(R Z4562 u36 36),Z927,Z927⟩,⟨(R u37 Z1881 37),Z5184,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2839,(R Z6590 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R (R Z7326 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1157,Z4722,Z1157,Z1157⟩,⟨(R u108 Z2254 108),Z5490,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2954 57),Z6801,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4062,Z7558,(R u91 Z548 91)⟩,⟨Z1347,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1347,Z1347⟩,⟨Z2394,Z5854,Z2394,Z2394⟩,⟨Z3214,Z6915,Z3214,Z3214⟩⟩,⟨⟨(R Z722 u94 94),Z4328,(R (R Z7770 u99 99) u104 104),(R Z722 u94 94)⟩,⟨Z1509,Z5072,Z1509,Z1509⟩,⟨(R u52 Z2649 52),Z6152,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3315,(R Z7042 u94 94),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3637,Z7213,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z977 91),Z4596,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5312,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2868,Z6666,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z7364 u99 99),(R Z323 u8 8)⟩,⟨(R Z1200 u85 85),(R (R Z4756 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2271 108),(R Z5611 u36 36),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6827,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4122,(R (R (R Z7585 u21 21) u85 85) u94 94),(R u108 Z607 108)⟩,⟨(R u91 Z1384 91),(R (R Z4855 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),(R Z5994 u99 99),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3263,(R Z6951 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z766,Z4434,(R Z7806 u104 104),Z766⟩,⟨(R u27 Z1554 27),Z5095,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2708 37),Z6240,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3372,(R (R Z7082 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R (R Z7239 u94 94) u99 99),(R u1 Z99 1)⟩,⟨Z1026,Z4642,Z1026,Z1026⟩,⟨(R u57 Z2067 57),Z5399,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6731,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z459,(R (R Z3982 u8 8) u72 72),(R (R Z7489 u21 21) u85 85),Z459⟩,⟨(R Z1227 u8 8),(R (R Z4777 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2316 101),Z5737,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3136 121),Z6869,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z668,Z4188,(R (R Z7621 u21 21) u85 85),Z668⟩,⟨(R u27 Z1401 27),(R (R Z4885 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6048,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3279,(R Z6974 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z790 16),(R Z4474 u36 36),Z7852,(R u16 Z790 16)⟩,⟨(R u91 Z1596 91),Z5136,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2776 u38 38),(R (R (R Z6405 u21 21) u85 85) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3420,(R Z7109 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3749,Z7285,(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,Z4674,Z1111,Z1111⟩,⟨Z2150,Z5449,Z2150,Z2150⟩,⟨(R u121 Z2938 121),(R Z6755 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z499,(R (R Z4018 u8 8) u72 72),(R Z7516 u94 94),Z499⟩,⟨(R Z1253 u72 72),(R (R Z4800 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2358,(R Z5779 u36 36),Z2358,Z2358⟩,⟨Z3180,(R Z6893 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z684 16),Z4262,Z7673,(R u16 Z684 16)⟩,⟨(R Z1469 u21 21),(R (R Z4903 u8 8) u72 72),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6090,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3299,(R Z7013 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z904,Z4526,Z904,Z904⟩,⟨(R (R Z1655 u80 80) u94 94),Z5159,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2800,(R (R Z6444 u21 21) u85 85),Z2800,Z2800⟩,⟨Z3538,(R Z7147 u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7160,(R u1 Z4 1)⟩,⟨Z911,Z4538,Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5171,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2805,Z6482,Z2805,Z2805⟩⟩,⟨⟨Z187,Z3757,(R Z7311 u99 99),Z187⟩,⟨(R Z1120 u21 21),Z4684,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z2168 u98 98),Z5459,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2943 121),Z6765,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z508,(R (R Z4028 u8 8) u72 72),(R Z7536 u99 99),Z508⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4808 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,(R Z5786 u36 36),Z2374,Z2374⟩,⟨Z3195,Z6900,Z3195,Z3195⟩⟩,⟨⟨Z689,Z4286,Z7685,Z689⟩,⟨(R Z1496 u94 94),Z4930,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z6100,Z2594,Z2594⟩,⟨Z3304,Z7026,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,Z7183,(R u65 Z28 65)⟩,⟨Z933,(R Z4572 u36 36),Z933,Z933⟩,⟨(R u101 Z1892 101),Z5191,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2856 u103 103),(R Z6607 u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3835,(R Z7332 u94 94),(R (R Z270 u8 8) u38 38)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨(R u108 Z2259 108),Z5496,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z6807 u21 21) u85 85) u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4094,(R (R (R Z7569 u21 21) u85 85) u99 99),(R u91 Z558 91)⟩,⟨Z1357,(R (R Z4838 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2411,Z5863,Z2411,Z2411⟩,⟨Z3239,(R Z6921 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u16 Z728 16),Z4354,(R Z7784 u99 99),(R u16 Z728 16)⟩,⟨Z1514,Z5081,Z1514,Z1514⟩,⟨(R u52 Z2658 52),Z6170,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3322,Z7050,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3645,(R (R (R Z7219 u21 21) u85 85) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨Z989,Z4610,Z989,Z989⟩,⟨(R u37 Z1969 37),(R Z5330 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2873,Z6704,Z2873,Z2873⟩⟩,⟨⟨(R Z352 u103 103),Z3881,(R Z7371 u104 104),(R Z352 u103 103)⟩,⟨Z1206,(R (R Z4761 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z2278 37),Z5695,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3090 108),(R (R Z6848 u99 99) u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z639,Z4146,(R (R (R Z7600 u21 21) u85 85) u99 99),Z639⟩,⟨(R u91 Z1390 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2443,Z6018,Z2443,Z2443⟩,⟨Z3268,Z6958,Z3268,Z3268⟩⟩,⟨⟨(R Z773 u80 80),Z4446,(R Z7815 u104 104),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),(R Z5105 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2732 101),Z6270,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3380,Z7090,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7262 u99 99),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),Z4654,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2109 121),Z5409,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2914 57),(R Z6737 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z480,(R (R Z3992 u8 8) u72 72),(R (R Z7496 u21 21) u85 85),Z480⟩,⟨Z1234,(R (R Z4784 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2329,Z5749,Z2329,Z2329⟩,⟨(R u121 Z3144 121),Z6876,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4218,(R (R Z7631 u21 21) u85 85),(R u16 Z673 16)⟩,⟨(R u91 Z1422 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),Z6056,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3284,(R (R Z6983 u94 94) u99 99),Z3284,Z3284⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4492,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1620 16),Z5145,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2788,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2788,Z2788⟩,⟨Z3441,Z7116,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3564,Z7165,(R u1 Z10 1)⟩,⟨Z918,Z4548,Z918,Z918⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5176,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2815,(R Z6522 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z191,Z3803,Z7317,Z191⟩,⟨Z1140,Z4696,Z1140,Z1140⟩,⟨(R Z2193 u44 44),Z5463,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2947 57),(R Z6771 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R (R Z4038 u8 8) u72 72),(R Z7543 u104 104),Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4812 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,Z5847,Z2379,Z2379⟩,⟨(R Z3206 u94 94),Z6905,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z704,Z4298,(R (R Z7702 u94 94) u99 99),Z704⟩,⟨Z1502,Z5057,Z1502,Z1502⟩,⟨Z2633,(R (R Z6117 u21 21) u85 85),Z2633,Z2633⟩,⟨Z3308,Z7034,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7203,(R u65 Z32 65)⟩,⟨(R u27 Z945 27),(R Z4580 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1901 101),Z5221,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2860 52),(R Z6620 u104 104),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,Z7340,(R Z294 u72 72)⟩,⟨Z1184,(R (R Z4740 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u108 Z2263 108),(R Z5548 u36 36),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4106,(R (R Z7575 u21 21) u85 85),(R u16 Z576 16)⟩,⟨(R u27 Z1377 27),(R (R Z4845 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2421,Z5872,Z2421,Z2421⟩,⟨Z3247,Z6927,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z733 16),Z4394,(R Z7789 u99 99),(R u16 Z733 16)⟩,⟨Z1519,Z5085,Z1519,Z1519⟩,⟨(R u52 (R Z2668 u36 36) 52),(R Z6192 u94 94),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3339,Z7056,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R (R Z7225 u21 21) u85 85),(R u65 Z64 65)⟩,⟨(R u52 Z1002 52),Z4620,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1973 37),(R Z5375 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u52 Z2877 52),(R (R Z6718 u21 21) u85 85),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3887,(R Z7376 u104 104),(R u65 Z434 65)⟩,⟨Z1216,(R (R Z4765 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u37 Z2290 37),(R Z5711 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3105,(R Z6854 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z645,Z4162,(R (R (R Z7606 u21 21) u85 85) u104 104),Z645⟩,⟨Z1394,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1394,Z1394⟩,⟨(R u16 Z2450 16),Z6031,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3272,(R (R (R Z6963 u21 21) u85 85) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z778 16),Z4458,Z7835,(R u16 Z778 16)⟩,⟨(R u91 Z1580 91),(R Z5117 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2748 u85 85),(R (R Z6350 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3386,(R (R (R Z7096 u21 21) u85 85) u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7267 u104 104),(R u65 Z126 65)⟩,⟨(R Z1041 u116 116),Z4662,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u34 Z2126 34),Z5431,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2931 121),Z6745,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,(R (R Z4002 u8 8) u72 72),(R Z7504 u104 104),Z488⟩,⟨Z1242,(R (R Z4788 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2345,(R Z5758 u36 36),Z2345,Z2345⟩,⟨Z3158,Z6883,Z3158,Z3158⟩⟩,⟨⟨Z677,Z4234,(R Z7655 u99 99),Z677⟩,⟨(R u91 Z1426 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R Z6070 u104 104),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3290,(R Z7003 u99 99),Z3290,Z3290⟩⟩,⟨⟨(R u65 Z859 65),Z4502,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1625 16),(R Z5150 u36 36),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2793,(R (R Z6425 u21 21) u85 85),Z2793,Z2793⟩,⟨Z3469,(R (R Z7137 u99 99) u104 104),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7172,(R u65 Z20 65)⟩,⟨Z924,(R Z4556 u36 36),Z924,Z924⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z5180,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2831,(R Z6580 u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R (R (R Z7321 u21 21) u85 85) u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4716,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2222 u99 99),(R Z5470 u36 36),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2951 57),Z6794,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4046 u8 8) u72 72),Z7554,(R u91 Z541 91)⟩,⟨Z1329,(R (R Z4822 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2388,Z5851,Z2388,Z2388⟩,⟨(R Z3210 u94 94),Z6911,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z719 u80 80),Z4310,(R Z7720 u94 94),(R Z719 u80 80)⟩,⟨Z1506,Z5066,Z1506,Z1506⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6138 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3312,Z7039,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7209,(R u1 Z36 1)⟩,⟨(R u91 Z970 91),(R Z4588 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1939 101),Z5296,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2865 52),Z6654,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z298,Z3863,(R Z7350 u94 94),Z298⟩,⟨(R Z1196 u85 85),(R (R Z4752 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2268 108),Z5604,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6823,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4116,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),(R u108 Z600 108)⟩,⟨(R u91 Z1381 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2430 u103 103),(R (R Z5977 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3259,(R (R Z6946 u21 21) u85 85),Z3259,Z3259⟩⟩,⟨⟨Z763,Z4426,(R Z7796 u99 99),Z763⟩,⟨Z1525,Z5091,Z1525,Z1525⟩,⟨Z2700,Z6214,Z2700,Z2700⟩,⟨Z3353,Z7065,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7233,Z88⟩,⟨Z1016,Z4630,Z1016,Z1016⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5379 u36 36),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2889,Z6728,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3976 u8 8) u72 72),Z7389,(R u65 Z447 65)⟩,⟨(R Z1224 u8 8),(R (R Z4772 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2310 101),Z5734,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3112 57),(R Z6860 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z660,Z4174,(R (R (R Z7611 u21 21) u85 85) u104 104),Z660⟩,⟨(R u27 Z1398 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2464,Z6038,Z2464,Z2464⟩,⟨Z3276,(R (R Z6969 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z784 16),Z4466,Z7842,(R u16 Z784 16)⟩,⟨(R u91 Z1590 91),(R Z5128 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2766,(R (R Z6401 u21 21) u85 85),Z2766,Z2766⟩,⟨Z3413,(R (R Z7102 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3745,Z7280,(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨(R Z2140 u44 44),Z5441,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2935 121),Z6750,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z496,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7510,Z496⟩,⟨(R Z1250 u72 72),(R (R Z4795 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2353 u38 38),(R Z5775 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3173,Z6889,Z3173,Z3173⟩⟩,⟨⟨Z681,Z4250,(R Z7662 u104 104),Z681⟩,⟨(R u91 Z1430 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2560 34),Z6080,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3294,(R Z7008 u99 99),Z3294,Z3294⟩⟩,⟨⟨Z896,(R Z4514 u36 36),Z896,Z896⟩,⟨Z1650,(R Z5154 u36 36),Z1650,Z1650⟩,⟨Z2797,(R (R Z6440 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3489,(R Z7143 u99 99),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R Z7177 u94 94),(R u65 Z24 65)⟩,⟨Z929,(R Z4564 u36 36),Z929,Z929⟩,⟨(R u37 Z1885 37),Z5187,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2841,(R Z6594 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,(R (R Z7327 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4724,Z1158,Z1158⟩,⟨(R u108 Z2255 108),Z5491,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2956 57),Z6803,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4078,Z7564,(R u91 Z550 91)⟩,⟨Z1353,(R (R Z4831 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3219,Z6916,Z3219,Z3219⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4342,(R (R Z7771 u99 99) u104 104),(R (R Z723 u80 80) u94 94)⟩,⟨Z1510,Z5076,Z1510,Z1510⟩,⟨(R u52 Z2651 52),Z6157,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3316,(R Z7044 u99 99),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7214,(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z4598,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),Z5316,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2869,Z6670,Z2869,Z2869⟩⟩,⟨⟨(R Z324 u8 8),Z3874,(R Z7365 u99 99),(R Z324 u8 8)⟩,⟨Z1201,(R (R Z4757 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u108 Z2272 108),Z5659,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6830 u94 94) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4126,(R (R (R Z7586 u21 21) u85 85) u94 94),(R u108 Z611 108)⟩,⟨(R u91 Z1385 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R Z5996 u99 99),Z2435,Z2435⟩,⟨Z3264,Z6953,Z3264,Z3264⟩⟩,⟨⟨Z768,Z4438,(R Z7807 u104 104),Z768⟩,⟨(R u27 Z1558 27),Z5096,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2712 37),(R (R Z6241 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R Z7242 u94 94),(R u1 Z100 1)⟩,⟨Z1027,Z4644,Z1027,Z1027⟩,⟨(R u57 Z2076 57),Z5403,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6732,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z471,(R (R Z3984 u8 8) u72 72),(R (R (R Z7490 u21 21) u85 85) u94 94),Z471⟩,⟨Z1228,(R (R Z4778 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2317 101),Z5741,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3137 121),Z6871,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z669,Z4190,(R (R Z7622 u21 21) u85 85),Z669⟩,⟨(R u27 Z1402 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),(R (R Z6049 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3280,Z6976,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z793 16),(R Z4476 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u91 Z1597 91),(R Z5138 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2777 u38 38),(R (R (R Z6406 u21 21) u85 85) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3432,(R Z7110 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z175,Z3750,Z7290,Z175⟩,⟨Z1112,Z4676,Z1112,Z1112⟩,⟨(R u108 Z2155 108),Z5451,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),(R Z6756 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z501,(R (R Z4020 u8 8) u72 72),(R Z7519 u94 94),Z501⟩,⟨Z1254,(R (R Z4801 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2367,(R Z5780 u36 36),Z2367,Z2367⟩,⟨Z3181,Z6895,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z685 16),Z4266,Z7675,(R u16 Z685 16)⟩,⟨Z1470,Z4904,Z1470,Z1470⟩,⟨(R (R Z2590 u98 98) u116 116),Z6092,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3300,(R Z7014 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨(R (R Z1656 u80 80) u94 94),Z5162,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2801,(R (R Z6446 u21 21) u85 85),Z2801,Z2801⟩,⟨Z3539,(R Z7149 u104 104),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,Z7161,(R u1 Z5 1)⟩,⟨Z913,Z4542,Z913,Z913⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5172,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2806,(R Z6510 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R Z188 u72 72),Z3763,(R Z7312 u104 104),(R Z188 u72 72)⟩,⟨Z1133,Z4686,Z1133,Z1133⟩,⟨Z2170,Z5460,Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z509,(R (R Z4032 u8 8) u72 72),(R Z7537 u99 99),Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4809 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,(R Z5787 u36 36),Z2376,Z2376⟩,⟨Z3196,Z6901,Z3196,Z3196⟩⟩,⟨⟨Z690,Z4288,Z7686,Z690⟩,⟨(R (R Z1498 u85 85) u94 94),Z5005,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u52 Z2597 52),Z6102,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3305,Z7028,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,Z7185,(R u65 Z29 65)⟩,⟨Z934,(R Z4574 u36 36),Z934,Z934⟩,⟨(R u101 Z1893 101),Z5192,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2857 u103 103),(R Z6617 u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3837,(R Z7335 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨Z1181,(R (R Z4733 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2260 108),Z5499,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,Z4096,(R (R (R Z7570 u21 21) u85 85) u104 104),Z560⟩,⟨(R Z1358 u94 94),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2412,Z5869,Z2412,Z2412⟩,⟨Z3240,(R Z6923 u99 99),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z729 16),Z4358,(R Z7785 u99 99),(R u16 Z729 16)⟩,⟨Z1515,Z5082,Z1515,Z1515⟩,⟨(R u52 Z2660 52),(R (R Z6181 u21 21) u85 85),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3326,Z7051,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3651,(R (R Z7221 u21 21) u85 85),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u52 Z996 52),Z4614,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u37 Z1970 37),Z5361,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2874,Z6712,Z2874,Z2874⟩⟩,⟨⟨Z406,Z3882,(R Z7372 u104 104),Z406⟩,⟨Z1208,(R (R Z4762 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z2281 37),Z5696,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u108 Z3094 108),(R Z6850 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z640,Z4148,(R (R (R Z7602 u21 21) u85 85) u99 99),Z640⟩,⟨(R u91 Z1391 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u16 Z2444 16),Z6028,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3269,(R (R Z6959 u21 21) u85 85),Z3269,Z3269⟩⟩,⟨⟨(R Z774 u80 80),Z4450,(R Z7816 u104 104),(R Z774 u80 80)⟩,⟨(R u27 Z1570 27),Z5109,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2734 101),Z6274,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3382,Z7092,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R Z7263 u99 99),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),Z4656,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2112,Z5410,Z2112,Z2112⟩,⟨(R u57 Z2924 57),(R Z6740 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z481,(R (R Z3994 u8 8) u72 72),(R (R Z7498 u21 21) u85 85),Z481⟩,⟨Z1236,(R (R Z4785 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2335,Z5750,Z2335,Z2335⟩,⟨(R u121 Z3149 121),Z6877,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4222,(R (R Z7632 u21 21) u85 85),(R u16 Z674 16)⟩,⟨(R u91 Z1423 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2537,(R Z6060 u94 94),Z2537,Z2537⟩,⟨Z3285,(R Z6986 u94 94),Z3285,Z3285⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4494,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1621,Z5146,Z1621,Z1621⟩,⟨Z2790,(R (R (R Z6417 u21 21) u85 85) u104 104),Z2790,Z2790⟩,⟨Z3443,(R (R Z7119 u94 94) u99 99),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7166,(R u1 Z15 1)⟩,⟨Z920,Z4550,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u36 36),Z5177,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2824,(R (R Z6570 u99 99) u104 104),Z2824,Z2824⟩⟩,⟨⟨(R Z192 u72 72),Z3805,Z7318,(R Z192 u72 72)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4710,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R Z2194 u44 44),(R Z5467 u36 36),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2948 57),Z6773,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4040 u8 8) u72 72),(R Z7544 u104 104),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z4815 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2380,Z5848,Z2380,Z2380⟩,⟨(R Z3207 u94 94),(R Z6906 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z706,Z4300,(R (R Z7703 u94 94) u99 99),Z706⟩,⟨Z1503,Z5058,Z1503,Z1503⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6118 u21 21) u85 85),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3309,Z7035,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7204 u94 94),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),(R Z4582 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1902 101),Z5257,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2862,(R Z6624 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R Z295 u72 72),Z3858,Z7341,(R Z295 u72 72)⟩,⟨Z1193,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2264 108),Z5587,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4108,(R (R Z7576 u21 21) u85 85),(R Z589 u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,Z5954,Z2424,Z2424⟩,⟨Z3251,Z6929,Z3251,Z3251⟩⟩,⟨⟨(R u16 Z734 16),Z4396,(R Z7790 u99 99),(R u16 Z734 16)⟩,⟨Z1520,Z5086,Z1520,Z1520⟩,⟨(R u52 (R Z2670 u36 36) 52),(R Z6198 u99 99),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3341,(R Z7057 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R (R Z7226 u21 21) u85 85),(R u65 Z66 65)⟩,⟨(R u52 Z1005 52),Z4622,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1974 37),(R Z5376 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u52 Z2878 52),(R Z6722 u99 99),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3888,Z7383,(R u65 Z437 65)⟩,⟨Z1219,(R (R Z4766 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u37 Z2291 37),(R Z5713 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R Z6855 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z647,Z4166,(R (R (R Z7607 u21 21) u85 85) u104 104),Z647⟩,⟨(R u27 Z1395 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u16 Z2451 16),Z6032,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3273,(R (R Z6965 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z780 16),Z4460,Z7836,(R u16 Z780 16)⟩,⟨(R u91 Z1584 91),Z5120,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,(R Z6366 u99 99),Z2753,Z2753⟩,⟨Z3388,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3724,(R Z7269 u104 104),(R Z139 u99 99)⟩,⟨Z1095,Z4664,Z1095,Z1095⟩,⟨(R u34 Z2134 34),Z5432,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2932 121),Z6746,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,(R (R Z4004 u8 8) u72 72),Z7506,Z491⟩,⟨Z1245,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1245,Z1245⟩,⟨Z2348,(R Z5769 u36 36),Z2348,Z2348⟩,⟨Z3161,Z6884,Z3161,Z3161⟩⟩,⟨⟨Z678,Z4238,(R Z7657 u99 99),Z678⟩,⟨(R u91 Z1427 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2554 52),(R Z6071 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3291,(R Z7004 u99 99),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z866 65),Z4506,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1626 16),(R Z5151 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2794,(R (R Z6426 u21 21) u85 85),Z2794,Z2794⟩,⟨Z3470,(R Z7139 u99 99),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,Z7174,(R u65 Z21 65)⟩,⟨Z925,(R Z4558 u36 36),Z925,Z925⟩,⟨(R u37 Z1879 37),Z5181,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,(R Z6582 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3814,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1147 u94 94),Z4718,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2251 108),Z5481,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),(R Z6795 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4048 u8 8) u72 72),Z7555,(R u91 Z544 91)⟩,⟨Z1330,(R (R Z4826 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2389,Z5852,Z2389,Z2389⟩,⟨Z3211,Z6912,Z3211,Z3211⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4318,(R Z7721 u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1507,Z5067,Z1507,Z1507⟩,⟨(R Z2646 u99 99),(R Z6140 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3313,(R (R Z7040 u21 21) u85 85),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7210,(R u1 Z37 1)⟩,⟨(R u91 Z971 91),Z4590,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z5297,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u52 Z2866 52),Z6662,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z300,Z3864,(R Z7351 u94 94),Z300⟩,⟨(R Z1197 u85 85),(R (R Z4753 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2269 108),Z5606,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6824,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z605,Z4118,(R (R (R Z7582 u21 21) u85 85) u94 94),Z605⟩,⟨(R u91 Z1382 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2432 u103 103),(R (R Z5978 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3260,(R Z6948 u94 94),Z3260,Z3260⟩⟩,⟨⟨Z764,(R Z4430 u36 36),(R Z7803 u104 104),Z764⟩,⟨Z1526,(R Z5092 u36 36),Z1526,Z1526⟩,⟨(R u37 Z2703 37),Z6222,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3355,Z7066,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,Z7235,(R u1 Z89 1)⟩,⟨Z1018,Z4634,Z1018,Z1018⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5380 u36 36),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2894,Z6729,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3978 u8 8) u72 72),Z7391,(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),(R (R Z4773 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2311 101),Z5735,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3118 57),(R Z6861 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,Z4178,(R (R Z7618 u21 21) u85 85),Z665⟩,⟨(R u27 Z1399 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2467 108),Z6040,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3277,(R (R Z6970 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z787 16),Z4468,Z7846,(R u16 Z787 16)⟩,⟨(R u91 Z1591 91),Z5132,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2771,(R (R Z6402 u21 21) u85 85),Z2771,Z2771⟩,⟨Z3415,(R (R Z7104 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,Z7281,(R Z165 u36 36)⟩,⟨Z1109,Z4672,Z1109,Z1109⟩,⟨(R u108 Z2144 108),Z5443,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2936 121),(R (R Z6751 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z497,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7513 u94 94) u99 99),Z497⟩,⟨(R Z1251 u72 72),(R (R Z4796 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2354 u38 38),(R Z5776 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3174,(R Z6890 u94 94),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z682 16),Z4252,(R Z7664 u104 104),(R u16 Z682 16)⟩,⟨Z1447,(R (R Z4901 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2574,Z6082,Z2574,Z2574⟩,⟨Z3297,(R Z7010 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z898,Z4518,Z898,Z898⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5155 u36 36),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2798,(R (R Z6441 u21 21) u85 85),Z2798,Z2798⟩,⟨Z3495,(R Z7144 u99 99),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7179 u99 99),(R u65 Z25 65)⟩,⟨Z930,(R Z4566 u36 36),Z930,Z930⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5188,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2850,(R Z6598 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z247,Z3824,(R (R Z7329 u21 21) u85 85),Z247⟩,⟨Z1168,Z4726,Z1168,Z1168⟩,⟨(R u108 Z2256 108),Z5492,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2973 121),Z6804,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4082 u36 36),Z7565,(R u91 Z554 91)⟩,⟨(R Z1354 u94 94),(R (R Z4832 u8 8) u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2404,Z5856,Z2404,Z2404⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨Z724,Z4346,(R (R Z7773 u99 99) u104 104),Z724⟩,⟨Z1511,(R Z5078 u36 36),Z1511,Z1511⟩,⟨(R u52 Z2652 52),Z6159,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3317,(R Z7045 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R (R Z7215 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z4602,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R Z5317 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u52 Z2870 52),Z6678,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3875,(R Z7367 u99 99),(R (R Z348 u72 72) u103 103)⟩,⟨Z1202,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2274 108),Z5661,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6833 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4130,(R (R (R Z7587 u21 21) u85 85) u94 94),(R Z612 u80 80)⟩,⟨(R u91 Z1387 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R Z5999 u104 104),Z2437,Z2437⟩,⟨Z3265,Z6954,Z3265,Z3265⟩⟩,⟨⟨Z770,Z4440,(R Z7809 u104 104),Z770⟩,⟨(R u27 Z1559 27),Z5097,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2714 37),(R (R Z6242 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3375,(R Z7086 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,(R Z7245 u94 94),(R u1 Z101 1)⟩,⟨Z1029,Z4646,Z1029,Z1029⟩,⟨(R u121 Z2093 121),Z5404,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2909 u104 104),Z6734,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z472,(R (R Z3986 u8 8) u72 72),(R (R (R Z7492 u21 21) u85 85) u99 99),Z472⟩,⟨Z1229,(R (R Z4780 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u101 Z2320 101),Z5743,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3138 121),Z6872,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z670,Z4206,(R (R Z7624 u21 21) u85 85),Z670⟩,⟨(R u27 Z1403 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2516 121),(R (R Z6050 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,Z6977,Z3281,Z3281⟩⟩,⟨⟨(R u16 Z796 16),Z4482,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1598 91),Z5140,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2778 u38 38),(R (R (R Z6408 u21 21) u85 85) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3433,Z7112,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3752,(R (R Z7307 u21 21) u85 85),Z176⟩,⟨Z1113,Z4678,Z1113,Z1113⟩,⟨(R u108 Z2156 108),Z5452,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2940 121),Z6758,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z504,(R (R Z4022 u8 8) u72 72),(R Z7520 u94 94),Z504⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4802 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2368,(R Z5783 u36 36),Z2368,Z2368⟩,⟨Z3186,Z6896,Z3186,Z3186⟩⟩,⟨⟨(R u16 Z686 16),Z4270,Z7676,(R u16 Z686 16)⟩,⟨(R Z1473 u21 21),Z4906,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6094,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3301,(R Z7015 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z908,Z4530,Z908,Z908⟩,⟨(R Z1657 u80 80),Z5165,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2802,(R Z6464 u104 104),Z2802,Z2802⟩,⟨Z3540,(R Z7150 u104 104),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,Z7162,(R u1 Z8 1)⟩,⟨Z914,Z4544,Z914,Z914⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5174,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2808,(R Z6512 u94 94),Z2808,Z2808⟩⟩,⟨⟨(R Z189 u72 72),Z3795,Z7314,(R Z189 u72 72)⟩,⟨Z1134,Z4690,Z1134,Z1134⟩,⟨Z2181,Z5461,Z2181,Z2181⟩,⟨(R u121 Z2945 121),Z6767,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z510,(R (R Z4034 u8 8) u72 72),(R Z7540 u104 104),Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4810 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,Z5841,Z2377,Z2377⟩,⟨Z3198,Z6903,Z3198,Z3198⟩⟩,⟨⟨Z691,Z4290,(R (R Z7699 u94 94) u99 99),Z691⟩,⟨(R Z1499 u85 85),Z5011,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2600 52),Z6105,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3306,Z7029,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3603,Z7186,(R u65 Z30 65)⟩,⟨Z935,(R Z4576 u36 36),Z935,Z935⟩,⟨(R u101 Z1898 101),Z5214,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2858 u103 103),(R Z6618 u104 104),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z272 u38 38),Z3840,Z7337,(R Z272 u38 38)⟩,⟨Z1182,(R (R Z4734 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2261 108),Z5505,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,Z4098,(R (R Z7572 u21 21) u85 85),Z565⟩,⟨(R u27 Z1363 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2414,Z5870,Z2414,Z2414⟩,⟨Z3245,(R Z6924 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z731 16),Z4366,(R Z7786 u99 99),(R u16 Z731 16)⟩,⟨Z1517,Z5083,Z1517,Z1517⟩,⟨(R u52 Z2662 52),(R (R Z6182 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3331,Z7054,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R (R Z7222 u21 21) u85 85),(R u65 Z62 65)⟩,⟨(R u52 Z999 52),Z4616,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1971 37),Z5367,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2875,Z6713,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R Z7374 u104 104),(R u1 Z411 1)⟩,⟨Z1210,(R (R Z4763 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u37 Z2285 37),Z5700,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3097 108),(R Z6851 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z642,(R Z4150 u36 36),(R (R (R Z7603 u21 21) u85 85) u99 99),Z642⟩,⟨(R u91 Z1392 91),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u16 Z2445 16),Z6029,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3270,(R (R (R Z6960 u21 21) u85 85) u94 94),Z3270,Z3270⟩⟩,⟨⟨(R Z775 u80 80),Z4454,(R Z7817 u104 104),(R Z775 u80 80)⟩,⟨(R u27 Z1571 27),Z5115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2738 101),Z6282,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3384,Z7094,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7264 u99 99),(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),Z4658,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2117,Z5411,Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z6742,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z485,(R (R Z3996 u8 8) u72 72),(R (R Z7499 u21 21) u85 85),Z485⟩,⟨Z1238,(R (R Z4786 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2341,Z5751,Z2341,Z2341⟩,⟨(R u121 Z3150 121),Z6881,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4226,(R (R Z7652 u99 99) u104 104),(R u16 Z675 16)⟩,⟨(R u91 Z1424 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,(R Z6066 u99 99),Z2541,Z2541⟩,⟨Z3287,(R Z6990 u94 94),Z3287,Z3287⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4498,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1622 16),Z5147,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2791,(R (R (R Z6418 u21 21) u85 85) u104 104),Z2791,Z2791⟩,⟨Z3446,(R Z7122 u94 94),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3569,Z7170,(R (R u1 Z18 1) u33 33)⟩,⟨Z921,Z4552,Z921,Z921⟩,⟨(R (R Z1787 u33 33) u36 36),Z5178,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2827,(R (R Z6572 u99 99) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R Z193 u72 72),Z3810,Z7319,(R Z193 u72 72)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4712,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2197 108),(R Z5468 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2949 57),Z6776,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4042 u8 8) u72 72),(R Z7545 u104 104),(R u27 Z522 27)⟩,⟨Z1324,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1324,Z1324⟩,⟨Z2381,Z5849,Z2381,Z2381⟩,⟨(R Z3208 u94 94),(R Z6908 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z715,Z4304,(R (R Z7704 u94 94) u99 99),Z715⟩,⟨Z1504,Z5062,Z1504,Z1504⟩,⟨(R Z2642 u116 116),(R Z6134 u99 99),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3310,Z7036,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z7206 u99 99),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),(R Z4584 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1903 101),Z5261,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2863,(R Z6625 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z296 u72 72),Z3859,(R (R Z7344 u94 94) u99 99),(R Z296 u72 72)⟩,⟨Z1194,(R (R Z4745 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2266 108),Z5596,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6816 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z593,Z4110,(R (R Z7577 u21 21) u85 85),Z593⟩,⟨(R u91 Z1379 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,Z5962,Z2427,Z2427⟩,⟨Z3257,Z6930,Z3257,Z3257⟩⟩,⟨⟨Z739,Z4402,(R Z7794 u99 99),Z739⟩,⟨Z1521,Z5089,Z1521,Z1521⟩,⟨(R u52 (R Z2672 u36 36) 52),(R Z6204 u104 104),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3351,(R Z7059 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7230 u104 104),(R u65 Z67 65)⟩,⟨(R u52 Z1007 52),Z4624,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z5377 u36 36),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2879,(R Z6723 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),Z3891,Z7385,(R u65 Z441 65)⟩,⟨(R Z1222 u8 8),(R (R Z4767 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2304 101),(R Z5715 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3110 57),(R Z6857 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z648,Z4168,(R (R (R Z7609 u21 21) u85 85) u104 104),Z648⟩,⟨(R u27 Z1396 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u16 Z2455 16),Z6034,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3274,(R (R Z6966 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z781 16),Z4462,Z7840,(R u16 Z781 16)⟩,⟨(R u91 Z1585 91),Z5125,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2755,(R Z6368 u99 99),Z2755,Z2755⟩,⟨Z3390,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R Z7270 u104 104),Z141⟩,⟨Z1106,Z4666,Z1106,Z1106⟩,⟨(R u34 Z2135 34),(R Z5433 u36 36),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2933 121),Z6747,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z492,(R (R Z4006 u8 8) u72 72),Z7507,Z492⟩,⟨(R Z1248 u72 72),(R (R Z4793 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2350 u38 38),(R Z5771 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3168,Z6887,Z3168,Z3168⟩⟩,⟨⟨Z679,Z4242,(R Z7658 u99 99),Z679⟩,⟨(R u91 Z1428 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R Z6072 u104 104),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3292,(R Z7006 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨Z1628,(R Z5152 u36 36),Z1628,Z1628⟩,⟨Z2795,(R (R Z6430 u21 21) u85 85),Z2795,Z2795⟩,⟨Z3472,(R Z7140 u99 99),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z7175 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z926,(R Z4560 u36 36),Z926,Z926⟩,⟨(R u37 Z1880 37),Z5183,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,(R Z6584 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z4720,Z1148,Z1148⟩,⟨(R u108 Z2252 108),Z5487,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z6800,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4058,Z7556,(R u91 Z546 91)⟩,⟨Z1331,(R (R Z4827 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2392,Z5853,Z2392,Z2392⟩,⟨Z3213,Z6914,Z3213,Z3213⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4326,(R Z7730 u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1508,Z5070,Z1508,Z1508⟩,⟨(R u52 Z2648 52),Z6148,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3314,Z7041,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7212,(R u1 Z38 1)⟩,⟨(R u91 Z973 91),Z4594,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),Z5309,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2867,Z6664,Z2867,Z2867⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R (R Z7362 u99 99) u104 104),(R Z322 u8 8)⟩,⟨(R Z1198 u85 85),(R (R Z4755 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2270 108),Z5607,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6826,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4120,(R (R (R Z7583 u21 21) u85 85) u94 94),(R u108 Z606 108)⟩,⟨(R u91 Z1383 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2433 u103 103),(R Z5985 u94 94),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3262,(R Z6950 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z765,(R Z4432 u36 36),(R Z7805 u104 104),Z765⟩,⟨Z1553,Z5093,Z1553,Z1553⟩,⟨(R u37 Z2706 37),Z6224,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3359,Z7067,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,Z7236,(R u1 Z92 1)⟩,⟨Z1021,Z4636,Z1021,Z1021⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z5381 u36 36),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2900,Z6730,Z2900,Z2900⟩⟩,⟨⟨Z455,(R (R Z3980 u8 8) u72 72),Z7395,Z455⟩,⟨(R Z1226 u8 8),(R (R Z4776 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2313 101),Z5736,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3132 121),(R Z6862 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z666,Z4186,(R (R Z7620 u21 21) u85 85),Z666⟩,⟨(R u27 Z1400 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2473 108),Z6046,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3278,(R Z6973 u99 99),Z3278,Z3278⟩⟩,⟨⟨(R u16 Z789 16),Z4470,Z7848,(R u16 Z789 16)⟩,⟨(R u91 Z1592 91),Z5135,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2774 u38 38),(R (R Z6404 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3417,(R (R Z7105 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3747,Z7284,(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,Z4673,Z1110,Z1110⟩,⟨(R u108 Z2147 108),(R Z5444 u36 36),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2937 121),Z6752,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z498,(R (R Z4016 u8 8) u72 72),(R (R Z7514 u94 94) u104 104),Z498⟩,⟨(R Z1252 u72 72),(R (R Z4797 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2355 u38 38),(R Z5777 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3178,(R Z6892 u99 99),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z683 16),Z4254,(R Z7665 u104 104),(R u16 Z683 16)⟩,⟨Z1450,(R (R Z4902 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2585,Z6084,Z2585,Z2585⟩,⟨Z3298,(R Z7011 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z901,Z4522,Z901,Z901⟩,⟨(R Z1654 u94 94),Z5158,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2799,(R (R Z6442 u21 21) u85 85),Z2799,Z2799⟩,⟨Z3534,(R Z7146 u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7180 u104 104),(R u65 Z26 65)⟩,⟨Z931,(R Z4568 u36 36),Z931,Z931⟩,⟨(R u101 Z1890 101),Z5189,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2853 u103 103),(R Z6600 u99 99),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z264,Z3830,(R (R Z7330 u21 21) u85 85),Z264⟩,⟨(R Z1170 u21 21),Z4728,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z2257 108),Z5493,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2974 121),Z6805,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4084 u36 36),Z7566,(R u91 Z555 91)⟩,⟨(R Z1355 u94 94),(R (R Z4834 u8 8) u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2406,Z5857,Z2406,Z2406⟩,⟨Z3233,(R (R Z6919 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z725 16),Z4348,(R (R Z7774 u99 99) u104 104),(R u16 Z725 16)⟩,⟨Z1512,Z5079,Z1512,Z1512⟩,⟨(R u52 Z2654 52),Z6163,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3319,Z7047,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3642,(R (R (R Z7216 u21 21) u85 85) u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z982 91),Z4606,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1961 37),Z5321,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u52 Z2871 52),Z6680,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3879,(R Z7368 u99 99),(R (R Z349 u72 72) u103 103)⟩,⟨Z1203,(R (R Z4759 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u108 Z2275 108),(R Z5668 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3052,(R Z6836 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4138,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z618⟩,⟨(R u91 Z1388 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,Z6006,Z2438,Z2438⟩,⟨Z3266,Z6956,Z3266,Z3266⟩⟩,⟨⟨(R Z771 u80 80),Z4442,(R Z7810 u104 104),(R Z771 u80 80)⟩,⟨(R u27 Z1560 27),Z5099,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2722 u21 21),Z6246,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3376,(R Z7087 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R (R Z7257 u99 99) u104 104),(R u1 Z103 1)⟩,⟨Z1032,Z4650,Z1032,Z1032⟩,⟨(R u121 Z2100 121),Z5405,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z6735 u21 21) u85 85),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z475,(R (R Z3988 u8 8) u72 72),(R (R (R Z7493 u21 21) u85 85) u104 104),Z475⟩,⟨Z1231,(R (R Z4782 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z2322 101),Z5747,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3142 121),Z6873,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,Z4210,(R (R Z7625 u21 21) u85 85),Z671⟩,⟨(R u27 Z1404 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),(R (R Z6051 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3282,Z6979,Z3282,Z3282⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4484,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨(R Z2779 u38 38),(R (R (R Z6413 u21 21) u85 85) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3434,Z7113,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3754,Z7308,Z177⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨(R u108 Z2159 108),(R Z5454 u36 36),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2941 121),Z6761,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z506,(R (R Z4024 u8 8) u72 72),(R (R Z7531 u99 99) u104 104),Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2370,(R Z5784 u36 36),Z2370,Z2370⟩,⟨Z3187,Z6898,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z687 16),(R Z4274 u36 36),Z7679,(R u16 Z687 16)⟩,⟨(R (R Z1494 u85 85) u94 94),Z4910,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2592 u98 98),Z6096,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3302,Z7022,Z3302,Z3302⟩⟩,⟨⟨Z909,Z4532,Z909,Z909⟩,⟨(R (R Z1658 u80 80) u94 94),Z5166,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2803,Z6470,Z2803,Z2803⟩,⟨Z3545,(R Z7151 u104 104),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35205 ok35205)
