import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s40355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457101795695841518534718) (lf 140747824168986) (lf 57349)) (node (lf 125905424130211) (lf 1026927928967725100) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 9150611973642008690728) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 76974940848136) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10268778629) (lf 3195149) (lf 140753327095916) (lf 10268778629)) (node (lf 15772115107) (lf 1008923977362178134) (lf 15772115107) (lf 15772115107)) (node (lf 15638012103) (lf 8265105231896812109908) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 8191201120230085984264) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214797321) (lf 3293511) (lf 8781496943784004911136) (lf 2214797321)) (node (lf 1532083) (lf 7822194189957278826520) (lf 1532083) (lf 1532083)) (node (lf 134154714497220) (lf 135801498353678) (lf 134154714497220) (lf 134154714497220)) (node (lf 1144045712696983758) (lf 8560009903114404757516) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 8781532987974186729532) (lf 86441664369572614550798358)) (node (lf 16845856923) (lf 9150341751067296202780) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218653) (lf 1112496870435356698) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 8707556835206096961550) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1597575) (lf 70927023841377) (lf 120957285662756) (lf 1597575)) (node (lf 8412526037914533249156) (lf 109964250480692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728433) (lf 9150593961442522431532) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081112293) (lf 84671522357256) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11610988677) (lf 3359007) (lf 1044931880908816410) (lf 11610988677)) (node (lf 15906218149) (lf 1117018065000661092) (lf 15906218149) (lf 15906218149)) (node (lf 1794243) (lf 1117018059967430756) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 8781641045777941495816) (lf 1925227) (lf 1925227))) (node (node (lf 102815008792731) (lf 3342685) (lf 8707863089876363362336) (lf 102815008792731)) (node (lf 417831) (lf 900825488791437336) (lf 417831) (lf 417831)) (node (lf 6510272597) (lf 1152999578522771470) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 1062946278478807052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022470681) (lf 1035935126880305176) (lf 8707863109667572662340) (lf 18144022470681)) (node (lf 35738221912093) (lf 7822284264148849655836) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 1153009474127978528) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599003) (lf 7231862345302922264590) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221601413) (lf 70926620958785) (lf 120958896275516) (lf 13221601413)) (node (lf 57727112241189) (lf 107214866874426) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 7231817306008113594376) (lf 1892455) (lf 1892455))) (node (node (lf 10805682313) (lf 3457327) (lf 9445624763136495632410) (lf 10805682313)) (node (lf 1360121175480778766) (lf 6420169582758764707864) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 16040714439) (lf 999897532694511624) (lf 16040714439) (lf 16040714439)) (node (lf 62129722662957) (lf 8190993956846249820172) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 51129237069837) (lf 3195245) (lf 8117450188125295378468) (lf 51129237069837)) (node (lf 2023575) (lf 8265105198911463276568) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 1466544) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 8191345237617185357836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 123705863954585) (lf 1144021518205829148) (lf 8707863122861712195676) (lf 123705863954585)) (node (lf 139100906021021) (lf 9371954881531346681884) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 127555160957032) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658419772) (lf 7305793436785970806798) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208351879) (lf 1157564759124213952) (lf 129755660517446) (lf 11208351879)) (node (lf 128105521225897) (lf 123158725681248) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504854511682) (lf 1035951073020133472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 6936714436824497684488) (lf 1908841) (lf 1908841))) (node (node (lf 2080579607) (lf 3375425) (lf 8191093047033168429088) (lf 2080579607)) (node (lf 97318524526761) (lf 711652311524687896) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 1112496869495832588) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574827) (lf 140746884644876) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 990879889489084556) (lf 3539315) (lf 1044943977013116998) (lf 990879889489084556)) (node (lf 16711622837) (lf 9372062965723380514840) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 16577708126) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 11812323342) (lf 16980549861) (lf 16980549861))) (node (node (lf 2617548835) (lf 109964250382376) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 1008916278968844328) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 990900781685899334) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527069) (lf 8707863079980758712334) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 141304358887615) (lf 107762877497376) (lf 286727)) (node (lf 95119098552453) (lf 1116999921515298860) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 6862999537914772619308) (lf 1581121) (lf 1581121)) (node (lf 64328745918533) (lf 792710509358055432) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 13490135177) (lf 3326221) (lf 7231844337501482516506) (lf 13490135177)) (node (lf 128655344107682) (lf 1117010368419266646) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 1008923971792142422) (lf 13490495625) (lf 13490495625)) (node (lf 136904835915945) (lf 8560172030501967134728) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 828750302635278472) (lf 3244363) (lf 8560172043696106668064) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 9150359763266782461976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151175) (lf 1112496869630050318) (lf 5839151175) (lf 5839151175)) (node (lf 1144045712428351662) (lf 7231862344203410636812) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 122608365609119) (lf 3539327) (lf 8707908141265799938108) (lf 122608365609119)) (node (lf 35738222026797) (lf 7084324429206577840156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520860) (lf 1112511164086730778) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1153058410315284712) (lf 792721504877150222) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 873787397950718084) (lf 70927023808577) (lf 130852890460196) (lf 873787397950718084)) (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 7121298999747529801888) (lf 900825490670485556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134705812644005) (lf 103363220307976) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961448981879698046982) (lf 3211553) (lf 8117414153830718210074) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 1117019164512288870) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1144050653250650224) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 8707908112678497615880) (lf 15906726115) (lf 15906726115))) (node (node (lf 120409073901723) (lf 3318163) (lf 846773497975242788) (lf 120409073901723)) (node (lf 1564857) (lf 1008916277895102488) (lf 1564857) (lf 1564857)) (node (lf 6510272537) (lf 10335182874) (lf 6510272537) (lf 6510272537)) (node (lf 2007251) (lf 8560136003903971360780) (lf 2007251) (lf 2007251))) (node (node (lf 53328528793625) (lf 878300893853155356) (lf 9445777908613570691140) (lf 53328528793625)) (node (lf 68723570810925) (lf 864776897878818844) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 846775147242684452) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 8560027918612425900046) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 141304359002337) (lf 130854501072956) (lf 1006706695)) (node (lf 10920724715757726105608) (lf 109964250579008) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1459212463387459588) (lf 1144019866925006912) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407277777123) (lf 8707556831907562078216) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1319053) (lf 3473717) (lf 9445723842328297963546) (lf 1319053)) (node (lf 12819243183) (lf 8264843990133075312664) (lf 12819243183) (lf 12819243183)) (node (lf 16040714383) (lf 1152996279988445192) (lf 16040714383) (lf 16040714383)) (node (lf 13429734148749317144620) (lf 84671790792716) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 51131384602653) (lf 3211631) (lf 9445624768634053771300) (lf 51131384602653)) (node (lf 3825639465) (lf 1008889886931681304) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 12617932860) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 9445723834631716569100) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813401) (lf 963877533244899358) (lf 8781713149551467921500) (lf 10805813401)) (node (lf 106115557073053) (lf 9150620974244193681436) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329693) (lf 990895284127760444) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768237) (lf 8707745986390446866446) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7305658333200028598407) (lf 3227907) (lf 127558113624156) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 13423370352) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 118210990497927) (lf 125357748256868) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 8707601867903835865096) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671562903) (lf 3522881) (lf 9445471644047699640352) (lf 10671562903)) (node (lf 11879702697) (lf 7084306412609045069848) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1044933529236733964) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302559) (lf 3424633) (lf 1044956071641022556) (lf 1302559)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 15838576691) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 120955809267726) (lf 16443547829) (lf 16443547829))) (node (node (lf 1368227) (lf 1026927928699289640) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 1117002670025932840) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 1153057307581481030) (lf 15101304993) (lf 15101304993)) (node (lf 9445872513900345131228) (lf 9445795893325266255886) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548899) (lf 9445881521099734106334) (lf 127554087092256) (lf 548899)) (node (lf 125905424130181) (lf 109964250431534) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 1026930677746794540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 107598678076773038304280612) (lf 8117197971152999383048) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 122891) (lf 3260687) (lf 792723704705744922) (lf 122891)) (node (lf 59927477723173) (lf 1035951072684589152) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 9150621011627589025888) (lf 745551) (lf 745551)) (node (lf 128108474212521) (lf 8191246156226359771144) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 828750302635278472) (lf 3211609) (lf 8191246169420499304480) (lf 828750302635278472)) (node (lf 134702859460773) (lf 7084360455804573614104) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631447) (lf 1112510063769780238) (lf 122609976631447) (lf 122609976631447)) (node (lf 70926084202601) (lf 8560027917512914272268) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122608365592719) (lf 878288798956634136) (lf 8781541999571487998020) (lf 122608365592719)) (node (lf 33539064504349) (lf 9297933718055750565916) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701911) (lf 738678307805233184) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 8117288046444081840142) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 4630585349) (lf 70926889590897) (lf 14765391964) (lf 4630585349)) (node (lf 11745419427) (lf 1144021519816441908) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933327044768) (lf 1144024268998164538) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497435301) (lf 122054918258696) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81605370723245044522893318) (lf 3309861) (lf 8117450182627737239578) (lf 81605370723245044522893318)) (node (lf 103915460010125) (lf 138551552344176) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 16846282987) (lf 78074720927756) (lf 16846282987) (lf 16846282987))) (node (node (lf 981886983952629915) (lf 3424613) (lf 999895885306118180) (lf 981886983952629915)) (node (lf 1564851) (lf 1135017067461705752) (lf 1564851) (lf 1564851)) (node (lf 8120868889) (lf 12013797408) (lf 8120868889) (lf 8120868889)) (node (lf 2023635) (lf 8560172032700990390284) (lf 2023635) (lf 2023635))) (node (node (lf 53330676293661) (lf 954870333855924252) (lf 8707854103567829532742) (lf 53330676293661)) (node (lf 106115557187757) (lf 963880281889751068) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862815) (lf 107763951657028) (lf 140202833862815) (lf 140202833862815)) (node (lf 68727732019293) (lf 990888684574965774) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1543626759) (lf 141304358772929) (lf 122058944790596) (lf 1543626759)) (node (lf 97318121824421) (lf 1026927930309902400) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 1008922878186094676) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608413863) (lf 7231844327605877866504) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1450121) (lf 3408183) (lf 9445777885523826507802) (lf 1450121)) (node (lf 131404458762415) (lf 9150287705672744402968) (lf 131404458762415) (lf 131404458762415)) (node (lf 1843401) (lf 12013633548) (lf 1843401) (lf 1843401)) (node (lf 130307900350637) (lf 103363488743436) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 121506840682651) (lf 3441009) (lf 891820490170613828) (lf 121506840682651)) (node (lf 4362543129) (lf 8486529178191163850776) (lf 4362543129) (lf 4362543129)) (node (lf 16846151899) (lf 16577495108) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 9445732841830971326476) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813469) (lf 1135014319085289502) (lf 9445804952201567518828) (lf 15100813469)) (node (lf 139100905971869) (lf 8265006123018195828766) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329633) (lf 999906881429028932) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067180221) (lf 8560181040999756775438) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 127558247841886) (lf 1188972292462395396)) (node (lf 11745468579) (lf 963886881576763476) (lf 11745468579) (lf 11745468579)) (node (lf 8486466157489772093634) (lf 1117019164847833190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454227497) (lf 891809492369981448) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14429642899) (lf 3227973) (lf 999895885037682720) (lf 14429642899)) (node (lf 12953460909) (lf 8264898033328603856920) (lf 12953460909) (lf 12953460909)) (node (lf 7852499029) (lf 9529876494) (lf 7852499029) (lf 7852499029)) (node (lf 110621361578709332567834702) (lf 8707556834106585333772) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 34636831121423) (lf 3187075) (lf 1062971569662165086) (lf 34636831121423)) (node (lf 1531963) (lf 9150296715071022415900) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 15972810803) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 130851414065166) (lf 974951) (lf 974951))) (node (node (lf 55528088969251) (lf 1135014319756378152) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341871) (lf 9150539916047970631720) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 1071977669606621276) (lf 6913040483) (lf 6913040483)) (node (lf 9335178535360133824700) (lf 103364428267546) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 11812503588) (lf 1335429)) (node (lf 125906229436549) (lf 1116999921649516590) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 1144024268058640428) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474425509) (lf 8781280757807751200776) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1206988890263601156) (lf 3162395) (lf 882802294323183642) (lf 1206988890263601156)) (node (lf 12685025453) (lf 1135030264486920288) (lf 12685025453) (lf 12685025453)) (node (lf 12175328519692063621130) (lf 9298276029010826690656) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1049465172316979368) (lf 9445624753240890982408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 50029859676187) (lf 3195229) (lf 8191345248612301635616) (lf 50029859676187)) (node (lf 1098979476296319140) (lf 7822257240352062128152) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108007568553951382) (lf 1044913185855266830) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1657395039200706664) (lf 891809492638416908) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 8191210140627843104910) (lf 954870333587488792) (lf 8707854102468317904964) (lf 8191210140627843104910)) (node (lf 68723570860061) (lf 9297969746852769595420) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364418639) (lf 990890335050367008) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523833435) (lf 8781370833098833657870) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 9463472261) (lf 70926889525313) (lf 15973351534) (lf 9463472261)) (node (lf 15503515783) (lf 963877535123947578) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 8265096213702441074752) (lf 680003) (lf 680003)) (node (lf 8707908163813707907236) (lf 140746616209416) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171597) (lf 3457321) (lf 9445615755937240875034) (lf 1171597)) (node (lf 8707709976289488437388) (lf 1144052856904466556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 135801498304520) (lf 1827023) (lf 1827023)) (node (lf 1941613) (lf 6936615359831718608908) (lf 1941613) (lf 1941613))) (node (node (lf 18143888236557) (lf 3424615) (lf 7305757420083579682852) (lf 18143888236557)) (node (lf 1564823) (lf 8412670144302153367576) (lf 1564823) (lf 1564823)) (node (lf 1549304248956256280) (lf 12013830180) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056371) (lf 8560181039900245147660) (lf 2056371) (lf 2056371))) (node (node (lf 10625756967207516209176) (lf 1035935127148740636) (lf 8707863110767084290118) (lf 10625756967207516209176)) (node (lf 103916399665309) (lf 8265105201110486532124) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194702) (lf 122057602613299) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 7231970431693979353102) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10134560903) (lf 141303956119745) (lf 140750642741316) (lf 10134560903)) (node (lf 128104984289445) (lf 1135014321366990912) (lf 128104984289445) (lf 128104984289445)) (node (lf 954873085387358340) (lf 1035945575461994582) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266394278) (lf 8560009900915381501960) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3506491) (lf 6936714450018637217824) (lf 10403111059)) (node (lf 12819226767) (lf 7084261376612771282968) (lf 12819226767) (lf 12819226767)) (node (lf 6107603027) (lf 806232303625043980) (lf 6107603027) (lf 6107603027)) (node (lf 138554371817644) (lf 122055186694156) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 121506840682637) (lf 3359091) (lf 1062957276011003972) (lf 121506840682637)) (node (lf 8120639513) (lf 9150620972045170425880) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 14765416540) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 9445804899425009385484) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454617) (lf 878300894658461736) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 109961766895646) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838113) (lf 1112518863486812228) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719037) (lf 8560280120191559106574) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10268778631) (lf 3227913) (lf 129757942218856) (lf 10268778631)) (node (lf 15772115117) (lf 116561319690324) (lf 15772115117) (lf 15772115117)) (node (lf 8486466157489704943750) (lf 139651399532656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1062946278210371592) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7895918115861830975622) (lf 3162439) (lf 7305757417884556427296) (lf 7895918115861830975622)) (node (lf 483379) (lf 9150341748868272947224) (lf 483379) (lf 483379)) (node (lf 134705007206597) (lf 806229005224329230) (lf 134705007206597) (lf 134705007206597)) (node (lf 131407411994799) (lf 7231844329804901122060) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 52228882915351) (lf 3416479) (lf 1071986465498316908) (lf 52228882915351)) (node (lf 12819341499) (lf 8264898035527627112476) (lf 12819341499) (lf 12819341499)) (node (lf 121510733455517) (lf 17181335680) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 7231817309306648477710) (lf 2023655) (lf 2023655))) (node (node (lf 55528894341157) (lf 878304193461829676) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575583) (lf 9150593959243499175976) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 1112518865231642718) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726655) (lf 122056126218266) (lf 70927023726655) (lf 70927023726655)))))) (node (node (node (node (node (lf 155653) (lf 141304358985967) (lf 90170691190816) (lf 155653)) (node (lf 99517413499043) (lf 1035935128222482476) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819226783) (lf 1035920280788975656) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 5682227753418909384712) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11342520453) (lf 3244301) (lf 140753461313646) (lf 11342520453)) (node (lf 102266259734690) (lf 1026938375871692886) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 9150548947436481200212) (lf 13490512009) (lf 13490512009)) (node (lf 128108608659657) (lf 7305793433487435923464) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3825410057) (lf 3342663) (lf 7305793446681575456800) (lf 3825410057)) (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 1112492471583473678) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144045712696983726) (lf 8707583855704349605900) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 122606352326811) (lf 3408255) (lf 9445615774628938547260) (lf 122606352326811)) (node (lf 9224227824150620029082) (lf 9371702679952213475356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 990890334647713818) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956283625) (lf 8781343811501069385742) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335443) (lf 70927023841345) (lf 122056797306916) (lf 1335443)) (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 9371954890327439704108) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307766132933) (lf 87970057289736) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11611119757) (lf 3440927) (lf 1062946279418331162) (lf 11611119757)) (node (lf 12684992653) (lf 1135032463510175844) (lf 12684992653) (lf 12684992653)) (node (lf 1925315) (lf 1117019159479058534) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 8560289124092278980616) (lf 7449976939) (lf 7449976939))) (node (node (lf 120407194837147) (lf 3162463) (lf 8707908125872637149216) (lf 120407194837147)) (node (lf 516135) (lf 8265006119719660945432) (lf 516135) (lf 516135)) (node (lf 8120885333) (lf 1153019920428040206) (lf 8120885333) (lf 8120885333)) (node (lf 2023669) (lf 1071953477733564428) (lf 2023669) (lf 2023669))) (node (node (lf 35736342749213) (lf 107212585173016) (lf 8781650085962545086532) (lf 35736342749213)) (node (lf 68723839311917) (lf 7896071240443822080028) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424395685918) (lf 1153057305031344160) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980598971) (lf 7305649321597894688782) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221798021) (lf 70926084087873) (lf 122058407919676) (lf 13221798021)) (node (lf 31338833158153) (lf 1116999922454822970) (lf 31338833158153) (lf 31338833158153)) (node (lf 1859779) (lf 9371954901322555981888) (lf 1859779) (lf 1859779)) (node (lf 61029942616135) (lf 8117261021547782684680) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879424137) (lf 3375413) (lf 8191345245313766752282) (lf 11879424137)) (node (lf 1360147564766552102) (lf 6641530511643681980440) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 13893165199) (lf 1112516660436992008) (lf 13893165199) (lf 13893165199)) (node (lf 68727060930605) (lf 8559928838321111941132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 51131384569883) (lf 3244397) (lf 8191237164420267802660) (lf 51131384569883)) (node (lf 9076653869361316282518) (lf 9150548914451132366872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 1441911) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 8560280119092047478796) (lf 2007157) (lf 2007157))) (node (node (lf 12953329823) (lf 878294296917508126) (lf 8781650099156684619868) (lf 12953329823)) (node (lf 106115557138605) (lf 1026906484464451612) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371950412022486253726) (lf 135805256728680) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658288700) (lf 8117450176030667472910) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355835527) (lf 1157564758855778496) (lf 130855172161606) (lf 13355835527)) (node (lf 128105521160329) (lf 125357748936804) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027664488512300269574) (lf 1117015866312949856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454243941) (lf 7231862342004387381256) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2080563219) (lf 3408193) (lf 8560027928508030550048) (lf 2080563219)) (node (lf 106114751783085) (lf 6346436649659320827928) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1112497969007476748) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 5903651734897633214476) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 990895282853224602) (lf 3252619) (lf 1062958375522631750) (lf 990895282853224602)) (node (lf 12953526441) (lf 6198817663272125448220) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 15570722920) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 103363622961166) (lf 16980549845) (lf 16980549845))) (node (node (lf 6644080675) (lf 954870334661230632) (lf 6644080675) (lf 6644080675)) (node (lf 4362592315) (lf 1026930677478359080) (lf 4362592315) (lf 4362592315)) (node (lf 15101321377) (lf 1112511167039520838) (lf 15101321377) (lf 15101321377)) (node (lf 139104664527037) (lf 9445732842930482954254) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 548871) (lf 141304358756543) (lf 108862389141536) (lf 548871)) (node (lf 125905692598437) (lf 1135014320024813612) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010401) (lf 7084360466799689891884) (lf 35738222010401) (lf 35738222010401)) (node (lf 64328745918501) (lf 6936606350433440595976) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 13490266249) (lf 3162383) (lf 8117288053041151606810) (lf 13490266249)) (node (lf 128655344124066) (lf 1135024766928781398) (lf 128655344124066) (lf 128655344124066)) (node (lf 128106595131529) (lf 9150593984532266614870) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 8707745983091911983112) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87971199107208) (lf 3260747) (lf 8707745996286051516448) (lf 87971199107208)) (node (lf 11363716799950966136882) (lf 9297933715856727310360) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054855) (lf 891811142040076302) (lf 6376054855) (lf 6376054855)) (node (lf 9372022478413690945710) (lf 7305649320498383061004) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421577519247) (lf 3309953) (lf 8117459212916736180292) (lf 87421577519247)) (node (lf 35738222026781) (lf 900814493943431196) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135028616763703452) (lf 1062947928685772826) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445854497302812360888) (lf 6936696425724523053070) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1089541) (lf 70927023743073) (lf 12617908284) (lf 1089541)) (node (lf 6912598055) (lf 107214464221236) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 8265006135112823734324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474179749) (lf 107761266884616) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593097067773902854) (lf 3244321) (lf 8560136011600552755226) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 1135033563021803622) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1144052852273938544) (lf 6375989319) (lf 6375989319)) (node (lf 16846266603) (lf 9445777875628221857800) (lf 16846266603) (lf 16846266603))) (node (node (lf 120409073868947) (lf 3342687) (lf 882802294994272292) (lf 120409073868947)) (node (lf 1515687) (lf 1026930676404617240) (lf 1515687) (lf 1515687)) (node (lf 8120885273) (lf 12013748250) (lf 8120885273) (lf 8120885273)) (node (lf 2007219) (lf 7305793435686459179020) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293663) (lf 878304192388087836) (lf 8781713136357328388164) (lf 53330676293663)) (node (lf 68723570810909) (lf 9150449837458353291292) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 882803944261713956) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 9445471634152094990350) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1543577607) (lf 141304359002305) (lf 140750105870396) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 954870336271843392) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1459221259480481796) (lf 9298276011418640646208) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608643271) (lf 6051252706886319079432) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1450125) (lf 3506485) (lf 8560289133987883630618) (lf 1450125)) (node (lf 11879702671) (lf 8412417942723020161048) (lf 11879702671) (lf 11879702671)) (node (lf 15101190345) (lf 1153057303420731400) (lf 15101190345) (lf 15101190345)) (node (lf 13429788193594314407980) (lf 87970325725196) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 51131384569869) (lf 3285391) (lf 8781641061171104284708) (lf 51131384569869)) (node (lf 3825639449) (lf 9150593950447406153752) (lf 3825639449) (lf 3825639449)) (node (lf 16846135515) (lf 12617441340) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 8560289126291302236172) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677893785) (lf 1008913529518686238) (lf 9445804943405474496604) (lf 106113677893785)) (node (lf 139101174472877) (lf 1116978477548830748) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051105) (lf 891820490371940420) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768221) (lf 9445615749340171108366) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1122313) (lf 3252619) (lf 129757136912476) (lf 1122313)) (node (lf 8560118005452542083208) (lf 136352865214584) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127007083520135) (lf 1117018065336205412) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129454243881) (lf 8781388844198808289288) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10268893319) (lf 3547567) (lf 882802294725836832) (lf 10268893319)) (node (lf 12953460911) (lf 900812294651707416) (lf 12953460911) (lf 12953460911)) (node (lf 6241820755) (lf 1112516660705427468) (lf 6241820755) (lf 6241820755)) (node (lf 61030076833839) (lf 8117261023746805940236) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 18144022454287) (lf 3449251) (lf 1062970470150537308) (lf 18144022454287)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 15839158380) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 122055320911886) (lf 16443416757) (lf 16443416757))) (node (node (lf 1859747) (lf 1035935127954047016) (lf 1859747) (lf 1859747)) (node (lf 4228341791) (lf 1144024267790204968) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 999920075568562268) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 87971265249306) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099734106302) (lf 129753110380576) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1026927929101942830) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601568) (lf 109962706419756) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 107598678058756990325784612) (lf 8190984947447971807240) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 221195) (lf 3293455) (lf 7231862351899992031258) (lf 221195)) (node (lf 59926403915789) (lf 123152819290179) (lf 59926403915789) (lf 59926403915789)) (node (lf 745539) (lf 1117015860944175200) (lf 745539) (lf 745539)) (node (lf 136904835670185) (lf 8560181037701221892104) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 101165808427144) (lf 3227993) (lf 8560181050895361425440) (lf 101165808427144)) (node (lf 846777897163571364) (lf 900818891721572376) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 999877188910473230) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084186217) (lf 8707601870102859120652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7010483411371519295630) (lf 878307490654584856) (lf 9445624786226239815748) (lf 7010483411371519295630)) (node (lf 68723570860085) (lf 6862999529118679597084) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690001951) (lf 135801498501152) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 8191075022739054264334) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 70926889590881) (lf 14899609694) (lf 2483134469)) (node (lf 15503515811) (lf 878307492936286266) (lf 15503515811) (lf 15503515811)) (node (lf 9445602263833815416992) (lf 109964048597056) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 134705543946405) (lf 127552476479496) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671480967) (lf 3326245) (lf 8191237158922709663770) (lf 10671480967)) (node (lf 130304812884133) (lf 139651063988336) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 16577003528) (lf 6375989263) (lf 6375989263)) (node (lf 1958123) (lf 5682236762817187397644) (lf 1958123) (lf 1958123))) (node (node (lf 981886983818403986) (lf 3457381) (lf 1062946280089419812) (lf 981886983818403986)) (node (lf 1466535) (lf 1144024266716463128) (lf 1466535) (lf 1466535)) (node (lf 8120967193) (lf 10738393120) (lf 8120967193) (lf 8120967193)) (node (lf 2023603) (lf 9445615748240659480588) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293657) (lf 963877533110681628) (lf 8781641079862801956934) (lf 53330676293657)) (node (lf 106115557187741) (lf 109961632677916) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612375) (lf 135802840809540) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492573) (lf 999895883829723150) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2617368583) (lf 141304224751841) (lf 127556503011396) (lf 2617368583)) (node (lf 128104447402149) (lf 1035935129564659776) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907571875973) (lf 116561655234644) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526599) (lf 7305631303900850290696) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1450145) (lf 3424567) (lf 9445795899922336022554) (lf 1450145)) (node (lf 131403519221903) (lf 9297861658262689251352) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034073288) (lf 16577036300) (lf 15034073288) (lf 15034073288)) (node (lf 139104127590573) (lf 107761535320076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 103914386186381) (lf 3457393) (lf 990899681972944964) (lf 103914386186381)) (node (lf 8120705081) (lf 1026904285441196056) (lf 8120705081) (lf 8120705081)) (node (lf 14967070875) (lf 13289021510) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 8707908114877520871436) (lf 7852564565) (lf 7852564565))) (node (node (lf 123708011454621) (lf 1144021518340046878) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 9298023791147809767454) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838173) (lf 1112511166905303108) (lf 8657838173) (lf 8657838173)) (node (lf 139105067049149) (lf 8707754993589701623822) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 129757271130206) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 1008922877850550356) (lf 12550791341) (lf 12550791341)) (node (lf 7896134315035445444742) (lf 1144040762612105318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 990888684172312584) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671546503) (lf 3260741) (lf 1044931881311469600) (lf 10671546503)) (node (lf 12953460905) (lf 8412471985918548705304) (lf 12953460905) (lf 12953460905)) (node (lf 7852433477) (lf 12013649934) (lf 7852433477) (lf 7852433477)) (node (lf 110620845065368920025317422) (lf 6051252709085342334988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 52229017165839) (lf 3219847) (lf 1071978768916922462) (lf 52229017165839)) (node (lf 11584834534455804051482) (lf 9297870667660967264284) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218715) (lf 15973376110) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 140747018862606) (lf 974935) (lf 974935))) (node (node (lf 29140078370853) (lf 1144021519011135528) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8265105207707556298792) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 1112516666208354398) (lf 15504023779) (lf 15504023779)) (node (lf 9445872510601273245884) (lf 107762474844186) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 103365099356196) (lf 1597573)) (node (lf 6641602578041397330052) (lf 1144021519413788718) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 8265096202707324796972) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681093) (lf 9445363544462503018504) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1206988891270258698) (lf 3195163) (lf 891809493577941018) (lf 1206988891270258698)) (node (lf 15906250925) (lf 1144037463741677664) (lf 15906250925) (lf 15906250925)) (node (lf 1695939) (lf 9372063005305799114848) (lf 1695939) (lf 1695939)) (node (lf 9150634525732254580904) (lf 8191345235418162102280) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 85231410240267290920763402) (lf 3244381) (lf 8560280130087163756576) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 7896044216647034552344) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108003719927611542) (lf 1044933529370951694) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007733) (lf 990888684440748044) (lf 1007733) (lf 1007733))) (node (node (lf 8191210140627843072142) (lf 963877532842246168) (lf 8781641078763290329156) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 7084387479601361141788) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 1112510064977739808) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523833403) (lf 9445453619753585475598) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 70926889394241) (lf 17181311104) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 811075) (lf 8412724209487914467392) (lf 811075) (lf 811075)) (node (lf 9003056068993060733092) (lf 5903651732698609958920) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1171593) (lf 3522857) (lf 8117459189826991996954) (lf 1171593)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 882803942382665736) (lf 1958095) (lf 1958095)) (node (lf 59930565189677) (lf 7231763265011608305676) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 33537319477275) (lf 3178857) (lf 8117414159328276348964) (lf 33537319477275)) (node (lf 2023615) (lf 954846691403137048) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 11006828580) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8707754992490189996044) (lf 1859795) (lf 1859795))) (node (node (lf 10805829789) (lf 107212853608476) (lf 9445732873716808532038) (lf 10805829789)) (node (lf 139100906021045) (lf 9371909845535072895004) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 122057602818142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727329235005) (lf 7305757407988951777294) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208302727) (lf 1157564759124410592) (lf 120959567364166) (lf 11208302727)) (node (lf 101716168319113) (lf 1144021520621748288) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026930679425286276) (lf 117661166862422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 8707583853505326350344) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3522875) (lf 7231862355198526914592) (lf 14161207443)) (node (lf 16040583343) (lf 900806797093486616) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 720652914179440652) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 127552744914956) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 121508719763613) (lf 3391859) (lf 1153029268558577732) (lf 121508719763613)) (node (lf 12953526453) (lf 1116976278525575192) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 14764925020) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 15101075617) (lf 878304193193394216) (lf 15101075617) (lf 15101075617)) (node (lf 9298023808194401632412) (lf 1117002669354844190) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 1071964475467087940) (lf 15101321437) (lf 15101321437)) (node (lf 141304224653533) (lf 8707854072781503954958) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11342520455) (lf 3260681) (lf 130857453863016) (lf 11342520455)) (node (lf 12550791331) (lf 1117009268907638868) (lf 12550791331) (lf 12550791331)) (node (lf 13490512069) (lf 1135043458961997944) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004648) (lf 7231970428395444469768) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1253401) (lf 3211591) (lf 8117414157129253093408) (lf 1253401)) (node (lf 417827) (lf 6641602569237720039448) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 720654013691068430) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773485231) (lf 7305631306099873546252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 52228882915343) (lf 3441021) (lf 7305793462074738245692) (lf 52228882915343)) (node (lf 12685107355) (lf 8412471988117571960860) (lf 12685107355) (lf 12685107355)) (node (lf 139103053766813) (lf 96767358984218) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 7305604285601620901902) (lf 2023639) (lf 2023639))) (node (node (lf 88253503491431971867082756) (lf 878307491996762156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 1112519965414375528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747998) (lf 127553684439066) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))))) (node (node (node (node (node (lf 548869) (lf 141304358985951) (lf 11812470816) (lf 548869)) (node (lf 125906229436579) (lf 94565516730412) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325167) (lf 9150620980841263448104) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971941) (lf 5903588682303826657288) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 92919001325701) (lf 3260685) (lf 6051252716781923729434) (lf 92919001325701)) (node (lf 128654538801314) (lf 1035945575126450262) (lf 128654538801314) (lf 128654538801314)) (node (lf 128106595147913) (lf 9150593983432754987092) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659625) (lf 8117450172732132589576) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520954929289) (lf 3162443) (lf 8117450185926272122912) (lf 88520954929289)) (node (lf 1466515) (lf 8412490000317058220056) (lf 1466515) (lf 1466515)) (node (lf 134155184283844) (lf 882783596854009870) (lf 134155184283844) (lf 134155184283844)) (node (lf 1076488969238724782) (lf 9445453618654073847820) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 122606352326807) (lf 3441023) (lf 8117459208518689669180) (lf 122606352326807)) (node (lf 1548349) (lf 6641602571436743295004) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 1112510064575086618) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141303956283577) (lf 9445426598155821203470) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597587) (lf 70927023808625) (lf 127554355527716) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695649) (lf 1144024268192858158) (lf 141300197695649) (lf 141300197695649)) (node (lf 130307766132901) (lf 90169080578056) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 94568470126724) (lf 3490079) (lf 1071953478673088538) (lf 94568470126724)) (node (lf 15906349229) (lf 1144039662764933220) (lf 15906349229) (lf 15906349229)) (node (lf 1925339) (lf 1144040757645934694) (lf 1925339) (lf 1925339)) (node (lf 8255283307) (lf 8707863076682223829000) (lf 8255283307) (lf 8255283307))) (node (node (lf 120407060603027) (lf 3211615) (lf 9445777888822361391136) (lf 120407060603027)) (node (lf 93696104730989123072213014) (lf 954873082366558232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839167513) (lf 1152999578523328526) (lf 5839167513) (lf 5839167513)) (node (lf 2056437) (lf 1153018271026380812) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793629) (lf 1116999920173121560) (lf 9445732872617296904260) (lf 53328528793629)) (node (lf 68723839311901) (lf 8265006121918684200988) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195735) (lf 96768029515812) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816747) (lf 8117306060842591354894) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696314450053) (lf 116061638510497148659695712) (lf 127555966140476) (lf 882795696314450053)) (node (lf 57728185999397) (lf 1135014320964337722) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 1116998268758130752) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 8191047997842755108872) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155209) (lf 3391797) (lf 8560280126788628873242) (lf 1155209)) (node (lf 1360147564766552078) (lf 7084252369413516525592) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 16040845519) (lf 1112518859460280328) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 8707502790911056789516) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 33537319477261) (lf 3309933) (lf 8707745998485074772004) (lf 33537319477261)) (node (lf 1515577) (lf 8412724187497681911832) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 2023600) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 8707854071681992327180) (lf 8389599349) (lf 8389599349))) (node (node (lf 15100813471) (lf 878307491057238046) (lf 8707908158857985982556) (lf 15100813471)) (node (lf 106115557138589) (lf 9150611967044938924060) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 882808893070671932) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 8191237152325639897102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355901063) (lf 1157563659344150720) (lf 140750776959046) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 126457260564582) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027736546106338197510) (lf 1144037464077221984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 7305649318299359805448) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838725143) (lf 3440961) (lf 8707601881097975398432) (lf 5838725143)) (node (lf 11879702701) (lf 6420223625954293252120) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1112510063635562508) (lf 14698569875) (lf 14698569875)) (node (lf 69826572574823) (lf 792718206208000012) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 990895282651873420) (lf 3375481) (lf 1071965574777389126) (lf 990895282651873420)) (node (lf 12953526425) (lf 7084261378811794538524) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 15570231400) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351843) (lf 963877533915988008) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 1035937876733116456) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 1044943973187911750) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664395965) (lf 8707908115977032499214) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 286739) (lf 140204578824415) (lf 120957017227296) (lf 286739)) (node (lf 99517145063557) (lf 1144021519279570988) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862567457) (lf 7084387488397454164012) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162274341) (lf 7231754255613330292744) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7379454317793297612932) (lf 3211535) (lf 8560009910810986151962) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1144031966183538774) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 9371954913417183887446) (lf 15638012041) (lf 15638012041)) (node (lf 136904835899593) (lf 9445615746041636225032) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101165808427158) (lf 3342667) (lf 9445615759235775758368) (lf 101165808427158)) (node (lf 11363716797751741530148) (lf 900815593186639896) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839052823) (lf 1112497969141694478) (lf 5839052823) (lf 5839052823)) (node (lf 62129856946281) (lf 8117306059743079727116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122606218076303) (lf 702645109250031640) (lf 8191246189211708604484) (lf 122606218076303)) (node (lf 68723839311931) (lf 8412490002516081475612) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232471708) (lf 1153019921233346586) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058410315284664) (lf 7231844330904412749838) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 70927023743041) (lf 13154779204) (lf 872488965)) (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 9445602264933595545760) (lf 1144024268595511348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134706081079493) (lf 108860778528776) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9961593105863866925062) (lf 3277089) (lf 8707709964190497603610) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 1144040762276560998) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 9372081032898448162936) (lf 7449731143) (lf 7449731143)) (node (lf 1941739) (lf 8781713103371979554824) (lf 1941739) (lf 1941739))) (node (node (lf 837756402579759250) (lf 3514795) (lf 891809494249029668) (lf 837756402579759250)) (node (lf 1515671) (lf 109961364242456) (lf 1515671) (lf 1515671)) (node (lf 8120967253) (lf 10335739930) (lf 8120967253) (lf 8120967253)) (node (lf 2056439) (lf 8117450174931155845132) (lf 2056439) (lf 2056439))) (node (node (lf 35736342732825) (lf 878307490923020316) (lf 9445804930211334963268) (lf 35736342732825)) (node (lf 95509714830349899516968988) (lf 9298023790048298139676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862863) (lf 1112496871106445348) (lf 140202833862863) (lf 140202833862863)) (node (lf 9372081034554964132026) (lf 882802293517877262) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 2617319431) (lf 141304358969569) (lf 108864805060676) (lf 2617319431)) (node (lf 89464347826474012186542088) (lf 963877535526600768) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11953940565910645915652) (lf 9372062987713613070400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777095) (lf 792721504474497032) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587977) (lf 3522869) (lf 8707863086577828479002) (lf 11879587977)) (node (lf 16040468655) (lf 8486204919017992585240) (lf 16040468655) (lf 16040468655)) (node (lf 1695945) (lf 806222408020246540) (lf 1695945) (lf 1695945)) (node (lf 13429788191944845590572) (lf 90169349013516) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10478164998020239958042) (lf 3309935) (lf 8781650068370359042084) (lf 10478164998020239958042)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 16577429564) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 8707863078881247084556) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863938201) (lf 107212987826206) (lf 8781713150650979549278) (lf 123705863938201)) (node (lf 103915996946589) (lf 1134992876326748188) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838175) (lf 1112497972765573188) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768189) (lf 8117459183229922230286) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 130856648556636) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 138551888470140) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023109831) (lf 1144039663100477540) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 9445471630853560107016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429659287) (lf 3178821) (lf 891809493980594208) (lf 14429659287)) (node (lf 106114751766697) (lf 7822176175558769311768) (lf 106114751766697) (lf 106114751766697)) (node (lf 5704933445) (lf 1153019920293822476) (lf 5704933445) (lf 5704933445)) (node (lf 69826438324271) (lf 8191048000041778364428) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 52229017165851) (lf 3473785) (lf 1071977669405294684) (lf 52229017165851)) (node (lf 16711622809) (lf 8264852999531353325596) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 15838666860) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 127552879132686) (lf 991351) (lf 991351))) (node (node (lf 1351717) (lf 107213658914856) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 7896161319033439420456) (lf 8523341883) (lf 8523341883)) (node (lf 17248821409) (lf 1062970465587003443) (lf 17248821409) (lf 17248821409)) (node (lf 9445872513900345000124) (lf 90170288537626) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1106053) (lf 9445881521099733975230) (lf 130852622024736) (lf 1106053)) (node (lf 125906229502117) (lf 1035935128356700206) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705568800) (lf 1117002670294368300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307766132963) (lf 8559919828922833928200) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1155085) (lf 3326223) (lf 8191093043734633545754) (lf 1155085)) (node (lf 59927477723149) (lf 123158389456992) (lf 59927477723149) (lf 59927477723149)) (node (lf 876611) (lf 1135030259722092640) (lf 876611) (lf 876611)) (node (lf 1117020816129425608) (lf 8707754990291166740488) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1269787) (lf 3277145) (lf 8707755003485306273824) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8264952076524132401176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 999897533097164814) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577380161132323242088) (lf 9445471633052583362572) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 8191075032088930599054) (lf 109961363873816) (lf 8191345268403510935620) (lf 8191075032088930599054)) (node (lf 33539064438813) (lf 7084360458003596869660) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701855) (lf 1112496870838009888) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 8560009904213916385294) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 70926889590849) (lf 15570698344) (lf 4630618117)) (node (lf 11745419399) (lf 109964250529850) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 1117002671636545600) (lf 565315) (lf 565315)) (node (lf 9003074085041039229124) (lf 129751499767816) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745353871) (lf 3375401) (lf 8560172040397571784730) (lf 11745353871)) (node (lf 130303739076749) (lf 1135043458626453624) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 1112477078017802248) (lf 7449731087) (lf 7449731087)) (node (lf 1925347) (lf 6051171644292049518604) (lf 1925347) (lf 1925347))) (node (node (lf 981886983952621714) (lf 3359079) (lf 1071953479344177188) (lf 981886983952621714)) (node (lf 1466519) (lf 7896161310237346398232) (lf 1466519) (lf 1466519)) (node (lf 1549291054145634328) (lf 16577200160) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056419) (lf 8117459182130410602508) (lf 2056419) (lf 2056419))) (node (node (lf 10625756950164884652056) (lf 1008913529384468508) (lf 9445723866517553774662) (lf 10625756950164884652056)) (node (lf 139101174472891) (lf 1117002669220626460) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610245099679) (lf 135802975027270) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 1044931880103510030) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 141304224751809) (lf 129755526299716) (lf 4764852231)) (node (lf 128104984289447) (lf 107215269527616) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377182341) (lf 1144030867007455316) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 8117288043145546956808) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 792721504878035080) (lf 3359035) (lf 9445804907121590779930) (lf 792721504878035080)) (node (lf 11745419407) (lf 9371648634557661675544) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 806229005090111500) (lf 1728595) (lf 1728595)) (node (lf 138554371817700) (lf 108861046964236) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 121506572230797) (lf 3482023) (lf 999906881227702340) (lf 121506572230797)) (node (lf 3825541145) (lf 9150611964845915668504) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 16577511494) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 9445777877827245113356) (lf 7852564533) (lf 7852564533))) (node (node (lf 12953329817) (lf 878296496611885096) (lf 12953329817) (lf 12953329817)) (node (lf 7084401006900703232156) (lf 9371810767442782191646) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510321697) (lf 1044942877702815812) (lf 6510321697) (lf 6510321697)) (node (lf 141304224719085) (lf 8781541969884674048014) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1188972293469052934) (lf 3178761) (lf 130856782774366) (lf 1188972293469052934)) (node (lf 15772016813) (lf 1026937276360065108) (lf 15772016813) (lf 15772016813)) (node (lf 8486430125394151096454) (lf 136352864600176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 999895883427069960) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14429708439) (lf 3293509) (lf 1062946279820984352) (lf 14429708439)) (node (lf 864788446912544936) (lf 8486258962213521129496) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12544308438262509879364) (lf 9530433550) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110621361578709332567638062) (lf 792721504742932492) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 52231030448159) (lf 3375485) (lf 1062977067220303976) (lf 52231030448159)) (node (lf 11585104751533025091634) (lf 9371657643955939688476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890977949) (lf 15972884590) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 5903651735997144842254) (lf 2040055) (lf 2040055))) (node (node (lf 55528357437477) (lf 878297596391964716) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575611) (lf 9150548923247225389096) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 1062971565098647603) (lf 15369789603) (lf 15369789603)) (node (lf 2089087) (lf 108861986488346) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 70927023841401) (lf 107763145932836) (lf 1204359)) (node (lf 8412526040113757855906) (lf 878304193998700596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744801) (lf 9150539918246993887276) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681061) (lf 78074452492296) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9887652997285959254020) (lf 3277083) (lf 990888685380272154) (lf 9887652997285959254020)) (node (lf 12684992677) (lf 1035953271707844708) (lf 12684992677) (lf 12684992677)) (node (lf 1794255) (lf 1035953266137808996) (lf 1794255) (lf 1794255)) (node (lf 1117020816129196200) (lf 8560280116893024223240) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 85232590831888008332066826) (lf 3277149) (lf 8707854082677108604960) (lf 85232590831888008332066826)) (node (lf 516153) (lf 8264979098121896673304) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 1044913186862333966) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958563) (lf 999895883695505420) (lf 958563) (lf 958563))) (node (node (lf 8191210140077751713934) (lf 1008913529116033048) (lf 9445723865418042146884) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 9297996768450533867548) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 1112516662047604768) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114833147) (lf 792723703900438542) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221568645) (lf 70926621089889) (lf 107764756545596) (lf 13221568645)) (node (lf 1384489) (lf 1026927929907249210) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 1008911877164236864) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 792718205939564552) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1319055) (lf 3359023) (lf 8191246166121964421146) (lf 1319055)) (node (lf 61026049777679) (lf 6198808653873847435288) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695887) (lf 1112496869227397128) (lf 1695887) (lf 1695887)) (node (lf 68726792478765) (lf 7305550241306580729868) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51129505521691) (lf 3309929) (lf 8781496945983028166692) (lf 51129505521691)) (node (lf 1368215) (lf 9150539907251877609496) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 16577232932) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910173) (lf 1116999920441557020) (lf 8781713137456840015942) (lf 106113677910173)) (node (lf 103916399599773) (lf 1008892085954936860) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194654) (lf 135804585640030) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68726792364093) (lf 8117414147233648443406) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355786375) (lf 1157564759124410560) (lf 122059079008326) (lf 13355786375)) (node (lf 128105521160357) (lf 116561655914580) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276495052932) (lf 1117010368754810966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 9445453616455050592264) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161240211) (lf 3195197) (lf 7305649331493499338784) (lf 14161240211)) (node (lf 16040452239) (lf 7822131139562495524888) (lf 16040452239) (lf 16040452239)) (node (lf 14698586323) (lf 1112477078286237708) (lf 14698586323) (lf 14698586323)) (node (lf 138554371768492) (lf 129751768203276) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 121508719730829) (lf 3424627) (lf 990900781484572742) (lf 121508719730829)) (node (lf 12416622761) (lf 1134990677303492632) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 16577691740) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114389) (lf 87970459942926) (lf 16712114389) (lf 16712114389))) (node (node (lf 8265006124671624773784) (lf 878307491728326696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298010295745849426076) (lf 1144024267119116318) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 1112519962998456388) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224653501) (lf 9445723835731228196878) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 92919001325703) (lf 3326217) (lf 140753058660456) (lf 92919001325703)) (node (lf 15772016803) (lf 1135023667417153620) (lf 15772016803) (lf 15772016803)) (node (lf 128106595147973) (lf 1144050658216755320) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044840) (lf 7305757404690416893960) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 18143619768329) (lf 3227975) (lf 8560136014899087638560) (lf 18143619768329)) (node (lf 417811) (lf 6862963498122637312024) (lf 417811) (lf 417811)) (node (lf 120960574963908) (lf 1112477078420455438) (lf 120960574963908) (lf 120960574963908)) (node (lf 140203773452463) (lf 8117288045344570212364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52231030431771) (lf 3539325) (lf 8117450201319434911804) (lf 52231030431771)) (node (lf 16845873339) (lf 8486258964412544385052) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218709) (lf 882790193923776538) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 8117261024846317568014) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 109964250415148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 8486529186987256873000) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1153057310265835630) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 129752707727386) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))))) (node (node (node (node (node (lf 155655) (lf 141304358887647) (lf 103364830920736) (lf 155655)) (node (lf 99517413531813) (lf 107213927350316) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1116985074618597416) (lf 17114325151) (lf 17114325151)) (node (lf 57731139018789) (lf 6051162634893771505672) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11342651529) (lf 3293453) (lf 6936696432321592819738) (lf 11342651529)) (node (lf 128655344124076) (lf 117660831318102) (lf 128655344124076) (lf 128655344124076)) (node (lf 15638012101) (lf 1035944470044786772) (lf 15638012101) (lf 15638012101)) (node (lf 136904835915977) (lf 8191237149027105013768) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715631349897) (lf 3195211) (lf 8191237162221244547104) (lf 101715631349897)) (node (lf 1482805) (lf 774702706307989528) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 882783600276701198) (lf 1761367) (lf 1761367)) (node (lf 1144045712696787118) (lf 792723703766220812) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 122606352326799) (lf 3473791) (lf 8560280145480326545468) (lf 122606352326799)) (node (lf 35738222026805) (lf 6862963500321660567580) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008927827197329564) (lf 999897533902471194) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141303956185273) (lf 6051252710184853962766) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597603) (lf 70927023808609) (lf 129753378816036) (lf 1597603)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 141300197630113) (lf 7084387492795500675124) (lf 141300197630113) (lf 141300197630113)) (node (lf 134705812644037) (lf 11812274184) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171471) (lf 3178785) (lf 7231970438291049119770) (lf 1171471)) (node (lf 15906218125) (lf 126456924340326) (lf 15906218125) (lf 15906218125)) (node (lf 128657491869890) (lf 1135043453861691504) (lf 128657491869890) (lf 128657491869890)) (node (lf 16040960235) (lf 8781650052977196253192) (lf 16040960235) (lf 16040960235))) (node (node (lf 120409073885339) (lf 3277151) (lf 9445804910420125663264) (lf 120409073885339)) (node (lf 1515699) (lf 963880281621315608) (lf 1515699) (lf 1515699)) (node (lf 8120967255) (lf 1153057303823384590) (lf 8120967255) (lf 8120967255)) (node (lf 2007267) (lf 8117414146134136815628) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749209) (lf 1135014318682636312) (lf 8707908145663846449220) (lf 35736342749209)) (node (lf 33538661785629) (lf 8412580074508629049372) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 96768030072868) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816731) (lf 8191093037137563779086) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 129754989428796) (lf 1105927)) (node (lf 57727112224777) (lf 1144021520219095098) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459221260487139394) (lf 1135012667536048192) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 108203214782563847118798886) (lf 8559982879317617229832) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587981) (lf 3424565) (lf 8707854079378573721626) (lf 11879587981)) (node (lf 11879702695) (lf 900805697581842456) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 1152996279987888136) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314408036) (lf 9445372553860781031436) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 51129505521677) (lf 3342701) (lf 8117459195324550135844) (lf 51129505521677)) (node (lf 4362543157) (lf 8486511163792654336024) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 12616958003) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 8781641047976964751372) (lf 8121131109) (lf 8121131109))) (node (node (lf 123708011454623) (lf 109964250300446) (lf 8781695135152958406748) (lf 123708011454623)) (node (lf 139101174472885) (lf 1035913683719208988) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510338141) (lf 1112496872717058108) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 8560172033800502018062) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13356032135) (lf 3162371) (lf 122060555403356) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 13422690371) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 1035953272043389028) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 8191093033839028895752) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10268893331) (lf 3473729) (lf 8781388857392947822624) (lf 10268893331)) (node (lf 106114751783081) (lf 6641584554839210524696) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 999897532962947084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856897071) (lf 6936669403027247153164) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990895282853224588) (lf 3408249) (lf 999920075367235676) (lf 990895282853224588)) (node (lf 16711688377) (lf 900806797361922076) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 16577790056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 108861181181966) (lf 16443547861) (lf 16443547861))) (node (node (lf 15235063971) (lf 1008913530189774888) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 109962437984296) (lf 4362592287) (lf 4362592287)) (node (lf 17248821469) (lf 1153030368271532102) (lf 17248821469) (lf 17248821469)) (node (lf 139104127525053) (lf 9445777878926756741134) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 548883) (lf 140203773386943) (lf 122056528871456) (lf 548883)) (node (lf 125906229469349) (lf 878300895061114926) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 8265006130714777223212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 107598678076773038304280644) (lf 7305541231908302716936) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 106507) (lf 3244303) (lf 8707583863400931000346) (lf 106507)) (node (lf 33538124849165) (lf 1026943873429831776) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044945627757707400) (lf 1035951067114553440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 8117459179931387346952) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 101165338640520) (lf 3490133) (lf 8117459193125526880288) (lf 101165338640520)) (node (lf 103916265447589) (lf 8264925054926368129048) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 990890333842407438) (lf 122609976631495) (lf 122609976631495)) (node (lf 70926084202605) (lf 8191093036038052151308) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 122606218043535) (lf 878287699444989976) (lf 8707755023276515573828) (lf 122606218043535)) (node (lf 33539064504365) (lf 774704905331245084) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 738678303241830432) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 7305631307199385174030) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483101701) (lf 70927023611969) (lf 13288996934) (lf 2483101701)) (node (lf 15503532199) (lf 1135014320561684532) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595480224) (lf 8265006138411358617658) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134706081079461) (lf 120955406614536) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9961593105864873598986) (lf 3326241) (lf 7305793443383040573466) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 136352529055856) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 16040943843) (lf 9445795890026731372552) (lf 16040943843) (lf 16040943843))) (node (node (lf 981871590655615122) (lf 3375461) (lf 990888686051360804) (lf 981871590655615122)) (node (lf 2023609) (lf 1117002668952191000) (lf 2023609) (lf 2023609)) (node (lf 6510256153) (lf 10737836064) (lf 6510256153) (lf 6510256153)) (node (lf 2023651) (lf 8191237151226128269324) (lf 2023651) (lf 2023651))) (node (node (lf 53328528777241) (lf 109964250284060) (lf 8560280150977884684358) (lf 53328528777241)) (node (lf 106115557187765) (lf 954873082634993692) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025097375) (lf 107764153450564) (lf 123710025097375) (lf 123710025097375)) (node (lf 2072701) (lf 891809492772634638) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764803079) (lf 141304358969537) (lf 120959433146436) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 1008913531800387648) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377215173) (lf 9372081002112122585152) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777063) (lf 6936696422425988169736) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1319049) (lf 3359031) (lf 8781650062872800903194) (lf 1319049)) (node (lf 131403519221927) (lf 702645112269930520) (lf 131403519221927) (lf 131403519221927)) (node (lf 1843407) (lf 1112467182681440268) (lf 1843407) (lf 1843407)) (node (lf 139104127639781) (lf 11812306956) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 103914654638235) (lf 3408241) (lf 1062952877964492860) (lf 103914654638235)) (node (lf 4362543145) (lf 9371954879332323426328) (lf 4362543145) (lf 4362543145)) (node (lf 14967070931) (lf 13154803780) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8781650055176219508748) (lf 8389566549) (lf 8389566549))) (node (node (lf 12953329821) (lf 1116999920575774750) (lf 9445804944504986124382) (lf 12953329821)) (node (lf 139100905971885) (lf 7084387480700872769566) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338081) (lf 1112510067393658948) (lf 6510338081) (lf 6510338081)) (node (lf 139105067180253) (lf 8191246159524894654478) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1188963496369373188) (lf 3326211) (lf 140752253354076) (lf 1188963496369373188)) (node (lf 8560118009301034107016) (lf 139651400097918) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127008023044231) (lf 126457259884646) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 882802293115224072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10671546515) (lf 3195205) (lf 990888685782925344) (lf 10671546515)) (node (lf 11879686313) (lf 7895963151853741735960) (lf 11879686313) (lf 11879686313)) (node (lf 6241820741) (lf 1153057303689166860) (lf 6241820741) (lf 6241820741)) (node (lf 69826438291503) (lf 8559982881516640485388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18144022421519) (lf 3539321) (lf 1044957171152650334) (lf 18144022421519)) (node (lf 9150449853405299277976) (lf 711654510547943452) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 16577822828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 129751902421006) (lf 1040503) (lf 1040503))) (node (node (lf 24741763391523) (lf 1116999921246863400) (lf 24741763391523) (lf 24741763391523)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564941984) (lf 1062970470351863900) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513899808129212) (lf 11812421658) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 9445881518900173848766) (lf 140748226822176) (lf 1204357)) (node (lf 125905692565637) (lf 107214061568046) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664571351072) (lf 1135017068803883052) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 128108474425541) (lf 8707493781512778776584) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1206980094170578948) (lf 3391763) (lf 9445471640749164757018) (lf 1206980094170578948)) (node (lf 11879686309) (lf 1117015865977405536) (lf 11879686309) (lf 11879686309)) (node (lf 876635) (lf 1144037459111051360) (lf 876635) (lf 876635)) (node (lf 1117020816129425576) (lf 8781541966586139164680) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 32437673631771) (lf 3178845) (lf 9445624766435030515744) (lf 32437673631771)) (node (lf 1098981675520925874) (lf 900822190256504856) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108007568553951430) (lf 999877190588547086) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1657395039200723048) (lf 882802293383659532) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 8191210140627843104918) (lf 109964250251288) (lf 8560280149878373056580) (lf 8191210140627843104918)) (node (lf 68723570860077) (lf 8412526031313100505116) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 1112497970349654048) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615675) (lf 8707583856803861233678) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 70926889525345) (lf 15839133804) (lf 4630814725)) (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 1144024269400817728) (lf 581699) (lf 581699)) (node (lf 9003074085041039229092) (lf 130851011411976) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 927837191354310790) (lf 3424553) (lf 8707745992987516633114) (lf 927837191354310790)) (node (lf 130304812884109) (lf 1144050657881211000) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695943) (lf 1112479277041090568) (lf 1695943) (lf 1695943)) (node (lf 2056427) (lf 792711609138135052) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 3408231) (lf 7231970443788607258660) (lf 1286173)) (node (lf 1564839) (lf 8265096191712208519192) (lf 1564839) (lf 1564839)) (node (lf 1549304248956272664) (lf 11006271524) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056403) (lf 8191246158425383026700) (lf 2056403) (lf 2056403))) (node (node (lf 10625756967207516225564) (lf 1026927927893983260) (lf 8560289158177139441734) (lf 10625756967207516225564)) (node (lf 103916399665325) (lf 1144024266984898588) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579551) (lf 135804451422300) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 1062946278613024782) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 9597689991) (lf 141304224555201) (lf 130855037943876) (lf 9597689991)) (node (lf 101716705222821) (lf 1116999922857476160) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276696404162) (lf 1008923977697722454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870068535266394310) (lf 8191075019440519381000) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10109185075051814371347) (lf 3391803) (lf 792723705108398112) (lf 10109185075051814371347)) (node (lf 16040452263) (lf 6346391613663047041048) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 720652909616037900) (lf 5839167571) (lf 5839167571)) (node (lf 130307833233580) (lf 120955675049996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 121508719730843) (lf 3539313) (lf 1044942877501489220) (lf 121508719730843)) (node (lf 8120639529) (lf 1035911484695953432) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 14764703795) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 9445795892225754628108) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813465) (lf 878297596123529256) (lf 15100813465) (lf 15100813465)) (node (lf 9298023808194401697964) (lf 963880282023968798) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 1112516664463523908) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719069) (lf 9445624756539425865742) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1188972293469052932) (lf 3211529) (lf 140752387571806) (lf 1188972293469052932)) (node (lf 12550774947) (lf 1035944475614822484) (lf 12550774947) (lf 12550774947)) (node (lf 8486466154191170060422) (lf 138551887888496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 1044931879700856840) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14429642887) (lf 3342661) (lf 7231970441589584003104) (lf 14429642887)) (node (lf 434227) (lf 756688307798474776) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 16577052686) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773485287) (lf 6936696424625011425292) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 17044242358287) (lf 3391869) (lf 1071984266475061352) (lf 17044242358287)) (node (lf 94905178124558541550665754) (lf 900812294920142876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 16577839214) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 792718206342217742) (lf 2089207) (lf 2089207))) (node (node (lf 55528894308389) (lf 878300894926897196) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 8412724196293774934056) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 1062971569863491678) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726687) (lf 120956614574106) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1335431) (lf 70927023841393) (lf 108862657576996) (lf 1335431)) (node (lf 8412490009117514285188) (lf 878307492533633076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 1008900882047959084) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 9445372551661757775880) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10537246853) (lf 3490077) (lf 999895884635029530) (lf 10537246853)) (node (lf 11611185293) (lf 125357412712548) (lf 11611185293) (lf 11611185293)) (node (lf 1925327) (lf 9150621013826612281444) (lf 1925327) (lf 1925327)) (node (lf 1117020815994978472) (lf 8707854069482969071624) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 85232590957989897477251082) (lf 3293533) (lf 8560289137286418513952) (lf 85232590957989897477251082)) (node (lf 466983) (lf 9150422813661565763608) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 1062947927880466446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007699) (lf 1044931879969292300) (lf 1007699) (lf 1007699))) (node (node (lf 1318945) (lf 1026927927625547800) (lf 8560289157077627813956) (lf 1318945)) (node (lf 68723839311925) (lf 900825489059872796) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 1153009474127421472) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599019) (lf 6936714440123032567822) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074117765) (lf 70926621089857) (lf 108864268189756) (lf 11074117765)) (node (lf 22542605918217) (lf 1035935129162006586) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 6936669400828223897608) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1450127) (lf 3440943) (lf 8560181047596826542106) (lf 1450127)) (node (lf 61027123585039) (lf 6346382606463792283672) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972615) (lf 1112510063367127048) (lf 14966972615) (lf 14966972615)) (node (lf 68727060930661) (lf 8117206980551277395980) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 33537051025421) (lf 3178861) (lf 7305793448880598712356) (lf 33537051025421)) (node (lf 2023591) (lf 9371900836136794882072) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 1441843) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 9445624755439914237964) (lf 1728691) (lf 1728691))) (node (node (lf 10805829785) (lf 1135014318951071772) (lf 8560289170271767347292) (lf 10805829785)) (node (lf 139100906021037) (lf 9150593952646429409308) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161129118) (lf 127555160834099) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419804) (lf 8560136005003482988558) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10134610055) (lf 9482770506747171569856) (lf 127556637229126) (lf 10134610055)) (node (lf 128104447385737) (lf 117661167542358) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 1144031966519083094) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 792723703497785352) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 945853788618670227) (lf 3350935) (lf 8117306070738196004896) (lf 945853788618670227)) (node (lf 8781505959783715618958) (lf 8264852997332330070040) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 135801498337292) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 130851279847436) (lf 1957999) (lf 1957999))) (node (node (lf 846764701413228684) (lf 3473779) (lf 999907980739330118) (lf 846764701413228684)) (node (lf 12416622745) (lf 1143997876692451352) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 14899634270) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))) (node (node (lf 1335331) (lf 109962437615656) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 1008893185466564638) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 1153057307447263300) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224522429) (lf 8560289127390813863950) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 110511187370119) (lf 3178765) (lf 130857722298476) (lf 110511187370119)) (node (lf 15772115119) (lf 1144030866671910996) (lf 15772115119) (lf 15772115119)) (node (lf 110514274869385) (lf 1144052857240010876) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028456) (lf 8117414143935113560072) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1677910025) (lf 3260743) (lf 8707709967489032486944) (lf 1677910025)) (node (lf 1482931) (lf 900814493674995736) (lf 1482931) (lf 1482931)) (node (lf 134155184283858) (lf 96766553677838) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773255855) (lf 8191075021639542636556) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 52228882882575) (lf 3359103) (lf 8560172059089269456956) (lf 52228882882575)) (node (lf 12819325083) (lf 756690506821730332) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928797) (lf 882790197346467866) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034793) (lf 8559982882616152113166) (lf 8658034793) (lf 8658034793))) (node (node (lf 88255274414894044026257412) (lf 1008913530458210348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325087) (lf 1026913081534218280) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 5239505895649074839560) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634616894) (lf 130852219371546) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))))))
set_option maxRecDepth 524288 in
private def p40355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc9a652c38ef64b0a9acc1e504414d5e22186b5094d4d5635b9350a6a707ac01453518d6a1d029a7c2dd264d4b7e2a392de915f237c457534da696129a960c77b25814d2e35886af0e814d26145801f016d4d1e2a98130a68b07ac1455343865a0cbc28d5341900e1c1a99fc7590fe14cbe01f932ea67b110c3a0533b83ca0a0a99cc1e5043523764b988dca66f0d9421453358b9215aa999c01702654c8601f81e526414cc62a981349113237c444532f853e0292996c8030e0d4cae4a588aca6531acc97fc28b25fe0a1a48cc97312314c9e3598706a64b488c2b553238d66129a990c29f04354c7e2a385bea637151c403931aa63b151c98dc5dd0b7d4c6616e93178d66499a98ac7630fd54c4e359828aa623154c097530f805a0262986c77b0eee170a985c77b0eee16e2984c191080a02da983c1e500514c16199873d0cb124f60188607048e24f42255303805a01c2980c37b026122764a5889ca5ff079415c47d983ca0a2a3e6c7cd0fb21d0297ecb330a6631f297dd2f501314be63de829502961b2c8fa809aa5ef0c141818028a5eb47d436552f38c9a11f423a52f18452474a4a2c929128917061b481108b7b170424e85bca5df127c25285baa5db03c428c527f8eee100493f48158eee2052975c36b04d94ba63ca876f103e1ba43fe52e785fe0d7c18b52e580de222e445897110e94b8e77a814121dd4b86196832903394b7e2ef8588921b243424c52358eea48d296ec88300e221e64b188788f231dd43c8494192e62502904c77524114a06940830aa5b70db490452d9828e42721bbc2f9022e0dda96bc2f906ed4b561968329032525fe4c0897ea5a715140bd811ca5a30ce421852cf839e10ba966d2bd01314b2e44688ef92e623ba964c8f9127d4b1e44c887ea58b10d495fc035257e025a91ac69324694b0e07a92c189b6146a95fc449257b222446f88f6a57723f44b1888e91d323a4475897c918f25ac46348d59302235295cc1411fe538ee0a08e3aa56f08bc32d52b5a0123b4c09c8ff2a5673b7c958c1391ffd4abe30a8740a55b066418552ab8eea1a3c3c5527b8eea49ea954c7370fd94a9e2028704a403092c1929201116948f60c08325247a228a466c14b208921c643888cc86170bdc18552a58eee1e7440852a385fe0f1c1ad8765062d4a860bd8fea9173255445c529f8ac2045c7fb529d91ca25a64b58968a5371d843f6431b85fe0c6a94cc79d0fd54a5e45c895512d94a5617f835b062d3fc609c8ff0833323144b34195832a0ce40cc5293836a4a46440897311514a3e7f8814120814a363b287eca51721c4474528987f610c2943d0c51e8604e488d52858eea1d6c941832b0f1525663ba875f06c21e2a439c87312b21c82941c5f30cb54a0647188c592f2231293fc7a91029233e43988cf064949f647288b792d622da49ac981126949ee3ac878a92a725544a95279828e3faa93bc769063149d60a08139201949ce18087770f521d0218ac2ff06290c6617f8318a4e345643d99152a4df1e5c1bac2f906e949b649a8981116949ae3ce8812a4d31ab4933c1e5050949961b492649613039c0874b01961214b4580526581da043a931cb0316921b045a2526189b614023f9c54d025d0c4e17f83128fdf1fcc39287eea4bf1dec07684db0a3149763ba875b1685496e39a8636a4a31dd492852598ec61fc292bc3e524ab1054929c3252402238291bc775246d18fe3bc82330bf2196231cc7250e6e13fa219c6390e4e18fa089c4ef1ed1042e089832d021510be2198329085d49461b5875d0f1d493e6218c97107e326a926c36902220cf4135524b86520cdc1355249988a329c4118ca8a48f1d9c31a524586d209b249ec8f50cf221b6436893ca487250c478c96311e149061b38790922323bc4b98910a47f010422d523d92d6234a23ac43f08e948ee3ba923586d61e42282d2350672205a27ec4fd0e521412460c955118148d63bb85190e6e2042137c22f0cb909a6134832b04dd2d0e1b5878e967b48d459e8b430a422d2a91cc36d0f2148de1b6878e97eb48dc5fa8bf90a422fc291bd23717e6148c5f752378a4e14b45f65235966a2d042918b36966b149c2968b34a467178c2e05231846e17cc32c522f8eb61e22916c0f50b6e101c28c8737102948ae1668704a45310d43018031089521ae04c888310d623c4225522786b610b2912c8852447252c48e5221886a1834225521f886a183401b844aa43b00bc1238070a4371ab42535219804e12ec90bc6a7094d485615386d6916324a445852138a9e1d02908c6a70dad483e2a984a6a41b1ef43664099811e0262905c04f00e148263ac878c815b0244056520786d60992902c3650861480e4bc895a91f325c447c52019302233a8ffc0270032116a8fec055015947ce203879d23e547ee43f91f992e2222a44cc971113147de44d8973111947d64a28929110d47ce3bb85b1109220528f8c4c50e1147be3bc822f068547b620087a9070547ae26480b6840308041088028a3d30f9c0d58414a3cf0d940ea811099471ddc37e8c07846e197a602cc07194619c46024c078cc6199c60351e58cc631d28f1c22f0cb1478633185f10c21477e17791dd81460ae28edc34705ee07e41cd8308a3b303b428c425584c209541a151d780ca11e28eac347070e103a8e9c5f10c8d) (ReplayFast.packedGroup 6 0x1fb296ed2dd013950a602f8342a84f136c28c54258a7a15a29f6c53d27d9508e47b94219112025aa0fd41d0891505e3039416a83b23e4476541b8c0e112aa0cc5fd0895505e225864311da23e423254158c4a1b5aa09c2bb24d150461fe9386a81f167ca06c92711fd19de33e81f50ced502e47d9397012d50263b187eca80f23e443a54058c461b5a4a1c6c9128623c42255403900e16e2a00c7ab07054ffe07780f300514ff68fc80aaa7f7227444880aaa7f31ebc36653f78ece18f29fac73b0c794fce3268470a41f131490753f1857602b29f7c7670c6d4fb62e38568a7d74f3422553e98a1621d447c8462a7cf1294380534183ce4d029f2c035131313bc22448db91b626229f1c6530bf54f8624b856aa7bf187c3198740a7bb1d6c34093db8be618da390d28b0e414f664038860a7af22642a193d7023926161928984a7af003c44b53d58c8611929e9c4650de64f264a68900a6d708f40385363805a025a9a7c03508914d2602480aaa683186432485faa65b0124037531b809202b2979c50708c54bc62618063016d4b4e02a92c58a16118a95fc17b12c6001c05552338c9a11d2900c0631259479602a8462a3ab012443f91f90159474e02e843f260d2cd62649348931700b49004981811e4afa4bcc08f26c525de21a936a92e7023c962486b886a21aa4b8c6b1265925ae262934092c7024c96949618ee24bc24afc76b0a01257625c92328a0b1ddc282495b8a662cd23c0c77123a5191e3b88646889310d4224444d886a1132223c435088d112e21a844a86e70be41b9476d8eda1e023ffc76f0ffd1fee3b787fa90031dbc40047fd8ede1ff208dc0930235047e049811e88c310dc2304465886e11924aac66523c90476049811c815f0244057430985ee0c22186c2f7061902a604880a88163024405840ab812202aa231c43708c5252e1f191d4812f023c04b409b811e026a04ec08f013924c6264934e925b130497948eb898a4c6a46dc8eb11b522ee47588ba920f25ac483432592d60c9246fc96b1261004e46f80129167237c459489591be2252468c97311a1243e496890e913f24b444f493392aa24ca494c97912b5035e4bc80d6924725e44bb48d792f2235a45ec981117922864c088a0922b24a44c5491392962452434c96310d1242e4b1891291fb258c47e489792e2225a433c97110cd24264b889228e432584390490792ba1c82482c95f0e411266485849891a7242424c48d1920e126244bc90509310c96469832490df234419240d7912e035a009c86f002521a6434801290cf219c00951fd895e02448fe52ed807a116a96dc77525b54ba61f892e8a56f1de495b52ab89c64bb2935c77724d54a161b592aaa5071a0494252418ef24a0a916c777245948e63ba9238a45f1dd491752318eea49025a1c7751685476e3bc923084df1de41374479887e11e2238c43f08e1475e21f91d690231ddc40848198eee2062409c7771025139e22084e68f1f1dd43c7478b8eea1e2a3c4c7750f11205e3bb881681bf0c1406f478d8eea1e3218bc2ff062d196e3bc865a980f1de4603465f8ef2197a32bc7790cad1d563aa91daa3c71de48f146598ef2196232ec7790cb911de21f847688e710fc23945fb888617ea22bc43d08ad117621e845c88b710f422d51d98ef6476228bc77b0a2d147e3bd851e8a331dec28c451d8ef61472982c43d27911cce3999304a4d30a84934525d8d1e497291fc43d247d4f462748586924f252c49353cf852e499a9e6c8ef10ed4f2e14b821e9dd7096410f4881813222044b98eeaa793010c27c863308b94f1e26084a6a78b1fdc654539f8a964e7a983c03b260d4f0e2fa8028a783142c24c8463120e25cc47d494d925225329dfc29704394ef630b86270e814eee3fb86f485a70b4c382486b806a0a4c306886aa7731e8c144405b80b2016a9dbc6410d31016e02d8342a4034c0c037835524014ed63218676a7670c94469896b117e0b0a9d8c4c50a8e177c2dd526da4da092a9d7c52500dd21f646f887ca75b1d843f553ab8d660b3414253a98f7a15aa9d3c04f26054e9608085d50371480e027937e844b0c94390920311a10876112801904394e8e3b087f0a74313742ac539f8a921d028f6d1ed269d4db601a886aa67f218499f8862913725cc44d48ada6da22b29a2c6b526894e761a1806105aa02da9cdc69f0d3a17cc32f4459887a1162773d0a91dee3b9c09e8f26a1534e6c09c814721514e6e87d8141210d4e6643b939792e622029cac20b04d14e4e22084a6a72310f4021845aa30745f43d99182a71f0c048f6491d923a252c479538d8a8e161a9c5c52f0ad94e263d38814a3d70ca40874eeb90ee01ba1c1c30107fe0e0a771cee3028a04ec0a48eeaa1170b748f54ee3a116052c0a18ee2a1173bf409f908aa70f0c041c1538585ba1acc142451b8ef6146a9c1c88112e64e0643b937f820201ba9bec6b70e814dee14f937983ca0a2249cc96b12714dde3598286a6eb136c3a0495b92b61c829b9c0b7003a04d29b8c01f043d4d2616e86b32691229649688a4974714ac5d1536fa6ae1d029b6c94b10f54dae01a860310d54da62ea8568a6cf040403a4077820206d203ac077000201d29b2c48709a54d8e27792c4a6c30ce4214535b887a4d6c2c2535f89f213dc9a5535d910a4cac0dc535b89f2)) (q (ReplayFast.packedGroup 6 0x7c00c80f9046157a6324939e97c72f8caf48c690ce631d2af4c6710cea31aa5f1cbe717d219bc5f155e78a163c72af2c7790a92151c28c8335273e194c28b55e38976134a9fec04927fa21faaf0c1690b755466a8c8884abbf05042a1811cabbb48942b455db80ba11caaecc05508c9575e25281290515575601a9560a5eb4bd404e55d38aa6060c2dd55d1854e573e35682888adb24742b655cd89de572e224891d0ad157260168049263602ac981806f07de0384113898aab8f04ccae2c0230511570e0278462ab830504adfc035012d56f61bd8132920b22e448255bb8452199c12655b9902e204419495b78e4a1e32adac693168556ce11b8658ab63119c96095af867a196a118c02925ee08c41a1527da4fa1052ad6c79f0f42129aad5c1bf016a066aad4c3f10ff9569e242805d2465569643188610eb22d0aaa1c0330c0a550a9b6c43526d9568e35993ceab431e7442487e8ab3f1e6c96b559d87ea4e1aacdc74f0aca1f0a0e9c1d3078a10b2accc7950ff9565e3b287a3270e0ca41fe92690629565639287290b52146419c8814ab270f9c20855918e461cc4280558f87a24b9aac6c1210705562e35386d8ab131e7440a5587802a11d299ac53d266955c6048817b0a8a2434055522191064e5c47892212ae2112aac2c547098a129aac1c04303ca18ac7755581806655fe1498098aa9710dcaa5557d8a7a16728f8c80723e155eea0093128cf319e4abcc86d120155de2038818aaeb1ebc36c5573893e4bbc2dc8407102555c6027887711f601bc038846506aa49b2ab7c8b9119155b62a39546aad7129436b556982a215342c355678fb62192ab2c5dd2805558e0169561828e025aaafc8792405500e2629402aabb4ff443a555ba446159aaacc7750d2d523636e86d70f3e5232aabc869110555563119210a9fb4fb429e94fcaaa71f6c2f585892aa3129436a554f8d561aa4aa6c4f909ee1d024a3c16b015522ce4598946aa974f54351951c81af035c43755498fb61612aa3c4c70b75551601695438d9247d404c55418806066aa9fc43f0bea17cc014847708ea12fc955553d897e497aa9dc4bf08e954e68fc951eaa6f154c0cd553580622622486c89512194b2e965844aa70300c49c0553389ee1462a8ac7692a2951ee359947aaa631e8c9c3552f805e4fa2a96c0312a5713bc9b4891d089154a643e8070aa4f507422554f98aa253e2a92c5510a9e53faa91c0370c1a1132a8fc0552a3d548625a80aaaa3f12bc055551d91fa234aa8dc91726d15466911936892374da448b891b113223c408e80030891545e44a94c0aa2b085418a54f5820253d2a50c48b2941544e2cf850708e554463d985d70add543e1a6876caa1b16242c387630f3e1d02a85c4e9089154263d484011025541e49187c0aa0b244c47f5253a4a6103aa81c4db09fd22b645681b4aa03155c2aa94ff8c3618b43a042258a820892a7ed223093153eea1294c1112a2482a7cc6b7094d53de0b593489123224405754f580925322a79c62b044153c62a1936989de4da2a77c50b0b3d53b607a851c922311244888534a9d71d8431b54e98a8e486aa73c4b1112d5246a48809ca933051ca4c54e58a4a06d20c7c18f03220d0aa71c4e30a3550962e59424a9c3537490153e9a406013c25593e8a9bf151c2c254dd90ee4e5c9b154db8a22139aa6cc50f09cd535e1028028a9ab0ca40cb54d382da151408e54d18c7e11e202fc05f00c20d0a9eac4ad27a9533ea4784a6a4db08a49368960a70701249c153fb8a8605ac9fd811ca93310dca4c54cd919e22d412754cba732480aa36c43f28d953260b985cf2982531e0da8891a6562242a62c87523f25302a61c067068553062598173015551ce3569472a97f0154257816b027252f605591fb012d4f2e0f293caa41f1a9c90754bb8c62513aa5cc247241552de1af8110a96b040499654b3806a180ca58d491012d52be359920ea95b0a14144822d07fa0b7a919c4c1246552ae02094a6a953193434c42b5856a00fc05254a7854e0292a52c65108ed528e0f585faa8e31d7ca3854a18c464bb2a4fc50b292952762858c598c863162a4dc2c7050952662778980a92f12cc0bd80aea92b12b43218460a9270264a48d2bd0895523e355948d8d521d029e2c77f2789522e36c84a70f5e14ec2b654898ed20c6aa43c8ef283152160f5863a8cff1dfc388867ea907119415d86410e09520647e891aa8ff21b433f547da73e1d0435584a6a8f70b741455479887a129aa0bc4ad282d51de2ab8381026551d6259931aa8e70a6c36b544b8966512aa38c3610f1951be011821ea8db1a9c9e3546b896a504ea0980aca89b18c49c853a7a89a4e9aa34c361062d519e2329465a57647f2a31c54b0a9a4e1aa30d30f27324c0aa2fc6ad05360a12a2ec28d0131516e016824728364f3498154598aaa1d02a2bd3990131515616e9268a8a71b549c9c7e10f9e4e7c9c98740a8a34e6404b544f8d4e0aac36b544da7324c3aa25c17b01555126356829b2809511e35686d6a88b10f422d8459094e186c31684dd0aa21d02a21d397013951063ed86d4a87f22349cb809aa87b0d743b58316a87720644305439809201c2a1bc87f013950d6021863108b950ce43288630f3a2062a18c1bb016d50be20087a910314abe31092aea85b17cc32c542b908e) (q (ReplayFast.packedGroup 6 0xb3416b849d094a15342a58159190615248fb8289051a0ae410485fd042e578c06792eb08f657fa975c5fd2bee4f7caff52e18092015470751d7806a52c28a7c4a5268218ac9cf8cd1190b321401a8d4e9aa703c401442099ea608c416680f302b2056c25291f705120ae4146857b23ae12742a68c830af2453c1048221002a00ac6a994a30dfa073c4304d53857605642bd8137273e354c0e788649aa70c9c2a485470f1e0cd428c92e10c9a354a970c49d08f2354e6688c85813a21fc8fc8d5319e5082616682d70a92151c25284a1093a0824642939f066a0c9cafb92f704da193497086930a3211c2970c69508d22cf2642c2cd05ae4d04a5192eb1909453e7a98231059a03cc0ac815b094a47dc14482b90af6475c8a791eca3ef0c0c0f5939ea3db079401d8220a3af4a5418b836110c9453e12f84a501e600ec7a982310af6453ca518b431909453e250939f00f64bda118c23119153d4e2a6854b01e6056c2bd938f2b3a2182641c2dd2862007c989830123d903ce05e80f2927b194c23c441d886a24f2118c4a5093a08363bc87770e1503ce2a6854704624b8420e80f31906500421187df07be3d4c2c6820d22531dac18c4c8381e610742a3854d04624b842528289050e0c0c0f281e903d60b3416d8267033a0d049cf87d70f06320a213cecf04ef09dc14a8293225109de8a7828f226503ce20e85470a9a08c4079827723ae109a13bc5470a9a08c420e80f325c20064104931305ae0b34041826481e74b84250940107fe09dc14e8299033a0cf407980ef04ca020c014441d846215342a384a1083a47dc9a983ff04ee4ffc0ce5353a3ee107411884270fae583c2c644278a9a151c2508427033a0d0407980ef191609c401451f7883a08c42a68547094a3d4ca008289050e0c0c0f582db033a0d049cf91d78fae58342c64f538a9a151c25084230fbe0f7c1ed858d05fe1dac1ff819d068203cc0779353273d10762a3854d04624b8425280192c2e067420e82892802108c3ef83df0b1a1dac18c82191ea5107600c82310a9a107414c82cd2af5107620e82310a8e153400c9617033a4b848eb84230fbe16347a9c341066a1294af188650eba5794a51939e9e233c443068f52a3af028420e91f70462151c2a680192c2e067407a8341066a129424e94012626554c37e82b923ae528c01d8043273e1f5c2c6875d0d2e123c62b441d8462151c2a680192c2e06741a0833525c2129424e82172c324e7c2f9841d0c2a1c1416682732be2108c3ef831907b110762a382310a9a0064b0b819d06820cd4b0c939f0be6127407a96110bfa0a3420e85490a96129438282bb2c2a1f6c15394ff0b1a13a40159606ac2b5854af156198fae1d9c2c651f78462151c2a680192c2e06741a08335083a05a4252849d0e0e1c0415d91f70fae4e7c3249619019e38cab0cc28d0056028476d809910fe47e47b68049015147de252849d0e02151c2a692e10b1a216c3ae91f7273d585e20183ff2625318e3ae878e98af315c62e8b290a4e2cba62ec52b0a52318a62bcc57164e14cc62e441d8a8e153411884a50942198420e858d0fb61f7c3eb9401084e067419a834101e603bc9cf8c8b03d600a414495e32c2a528c37e866125c21e3c0e18862ac2b085c2298432884f0cec2018c8a883b08c4330960f083a15dc2a3854d10ca21843c78809065a067220ed60f0aee08c42a5854d0a8e12942508423083a109cace819d066a0d0407980ef273e07ac14480292c02010402184552aa20ae2b09c055095e02c2b08c65323ad583e2bb82312c1b1d74641c1c310c908c60648230960f00ec0459358846307742a6854b084656742528427190608c42c684f90ece554458381e505120a3427496039d9e58148164b918d7e2e42583d037205a3b3c4359018960b2c2c58386bf160908c664182312c06578aa87c74b2a1d582e3a883ab06161f1c438897cac07129436a858d089e580a5e3c66d178d25d646a8974ac1319d43358c70ac0f414c22688ed11ee47e444480991eda47f479c5605806a4b3422455fb894a1274afcc7790eee1c02af9c055009239c2af7c4a5014a006414455ed80ca11d2118c1dd2bda57bc641858d0a9a152c211959d084e10742128549094a127442d87050eee0b5caf98231051257e4afd85fb273e581434a86970116082424095f6ac0b0bfc28080430442116c045826cabf716342a495faac071634b00c5490a0157fe767936d205957f6850909912ee3b9275bcfb51d6e25dc7d655fbabc6113c28055f983ba108c21380c9057157de25083352beb01a497b55f3abde216c3bb854d0a96108cace84270a92151c25284a12be6147c19a80f701e24e7c0f582890bf600a410b95f0abe757bc42d87770b1a15342a584232b3a109c2a48547094a128424e95f32556146419a80f7273e11d40f582890bf600a42278217086557ce2a48547094a12849558519066a03dc9cf81eb26820a2401495f181420ae2af7c4a5093a213c38055ed83ba1094641854d0a96108cace877919163214af195e58d0e1e3a8fbc6490f1d258ea4b91f712c5322e989934506064e7a642c6fd10b5320e0ee84a5093a15dc3eb885510961c04af28b3d967a256c640cc810a5214946424c81990614bc645495b8a62256c2958c80abd71a0c9204d53a3fa354a118c4a10046) (ReplayFast.packedGroup 6 0x306e0ea8c0d8112042a55ec547097e16e2040c7e10ba20202460c13f257d17460699036813f010422e40818fc2230404f8080809b0134467409f8bb2404a040c7e10fca411c3ac87e50fae1d843b187e10eca230404085d1013e1d0c55e8c0d183610bc6104c1b8eb21f943b087630fc21d9446080810ba21f5c04f8c0d0e862af460d8b89184330fc2988c3898371d643f287610ec61f843b288c1010217443eb809f181a1d0c55e8c0f18360a3c813821d04b20bcc83c8c3f187619bc61e4c1b81963b72607cc210a62306a55ecb4516962c5455e8b23107e2d2255ec34d259e2e2417582f316062c3c57881f3044e19cc55e409f826e03ec823809f02aa404c76e840d037222a49cb95bf20aa085c22e90270056239a04fcc0f013d30569ac82b8813f057c04f845d20a9303e07d9047026e303480981b9115222ac9cb88792b7e303c06580d1017e385c7628c11806252d2607c42f185630fc61e882518864e3c617838f181e028c7904c0d881a404a604cb9f17122e2a2e8c7e50fae1d8c3f088c1010217425d0c1f322892e5e1fd8b96957b092cab7830c91bb0bac14245d18b0e404c823840d0a8e15348398ffd0ba204ec0b68ba516da0fe40cb832d0859020646087650fc21d8c3b087d70fca1d642c08081181230340689013208e103421788dd157a2e842988baa981b033c604c765010223043f087610fae1f942f48c08981710fc9e34c098b02302480990471c6a10340808abd95862b142178b8905e62afc55e821d03e6409a604d013208e38d40a28edd0202032c8099047081a10bc2688b2097d304e4adf4be580c6130c2394ba789824fca040c7590fca1f5c3b087e10eca23042c087af0102075c0854b9786ca10b25c6c0ed0a350eb619c8329022102060eb901301124bb4040808703ae03ec2e28b8d075a1a7c5f19188971b411c46ec145018a3b721d6c40d037222a49cb88dd16ee0eb45cb8ba717122e340f98be4875b0eb45f28b89173d2f96052821d1e2656fc8a243ad83ea07dc1d641078092041a5c4c2f1085d2e1e0118220970b12bc8f24b0982f64d22473c28f013923063f087d7210122062be87630fd11e162d88407102d122e0ae80a4884b146ca9d8518874f146459e4231a7be085e021845c83970e841d38395184d03060608159170a0e1c5c4415981820e2c1c88c0a820b58245f4866917c903ce024955d00e103ae6098c110cde3052060cb8718120e74606407fabce3c6203cc15b07b5016e07581e500fe1f7c3eb81050182016c03c815901e6153425295fb03aa4e7c431938f04620a2437e828d294617f4aff4107805a2202075c07f0fbe1f5c07581058a9a129424e82cd041208c2075c07f0fb603043eb87df0a96153425282b901d657ec8fb40eb83960a12063c8c111cd0306060807f0fbe03cc2a5854d018e4e1c19c91ea818f01fc2bd932f018e1f6c0ac80f3229e57ba03fc0f302b20754432405b80fe016c22895e280b701fc27c857700b605640798865084a043c1a091f701d501fe08380c900fd03ae25080e781d6039c014407f80f21f5c10b87db190615242a5854d094a127403f845d020a57ec9ef4217894a2c24afd939e80ff1f5c3ed854b0a9a129424e8019008601fc3bc81cb191608269c7870683970b3416d82b9270e0a22082c63703d617cc03fc7010e0a4e3c104405b81e615242a684a1020a00f406f805b08ba116403f848b260e00a40f581070fb61f5c31b410782b203cc2c681cb10c9016e2a6854901e6041406f803d020e01e40ac857709f2216c2508777101247dc02d802880f303cc25083050606085c8f6803d00f200a210bc72b060208c416e8303094a0a2439e833302b203cc3c289632bc6033c24081d52bee219410b87db0c794d06018806e9d6f00d404c47858e560c0411882cd060612941448327066a0bfc18280f31d6e043c2a4878526814b9602492e501594d0606082b90a02320a8f6cc8501e5453e0ea80c910ca1f7c15c4c85864e0cd408742d785ae0b6c1a14c8382b61f7c2c649638c6a0a8431d415992c603cc1b687750a9212943c7815902b6108c3ef88610b1a1404584939f24e60bfc1ec4b098c2e320a0acc96301e60db43ba91f70a9615342508c8502b203040878b09067203ac9c38029014257ba642c36d0f1e15242a391d90eea47dc2a684a5093a47b434686810e0a11c438082cd271e0a248a782dd190a4e7a8a7d3410c2a0ae2642c28d094a12743408701108e1c1415d87750a92321415c862b229e140409b858c990b152431185010b1a04dc6428ecea3db0c5c8fb84a519064e7c1828301066a08c4144810f059a1e1415c8eb78fb65542641c6492945258e07987d70eba07242c64785a60e01f48f6420985120b3415c40f38a9a151c252849d01e604dc2bc815b0af60564641820901a6073c43288610f061e143af875b271e554499482bb1d6e4c14a4b828d12c53ade15c84270512006422e8963a06e57f4767902d1d6e258ca59916ea60f128498352bf913247e425992bea92f07949338223043a0b5c01d826ca5d7475c8294f538c06112a104c0f30af23d4c11882cd25d608242bd95510af2056497581370a92152c76785fd23ae40b46a094fea86317f48eb53538c2a4e7a4b1d49712c622340019442a5d71dec3ba8b3c841303cc0ad8f530462)))) (q (q (ReplayFast.packedGroup 6 0x13c43f88f92589530e25994c2ad4312dc90d569f807a11fc22c540188f6134a094c129280124ae0b984b30b9614f4495569d896602aa9f8d3f1050954a6a9488f6ad37024402a954aad33136c28b54e78a7a539ab3ec6a30e1a1b2246dc4bf098a195a384c3ed0f360dd446d87fc8e071c2424f8702833359f40cc950ea58b12ac962569781da043237fc6fb0dfe129aad1c2cd2b451f0e3cb87c2ad2b1d343cb86bf0f813b9e7718ee6ad271dac973569184561b9c3c0568f8e8e19ccb46c3570ed95a2e46a926ead133fbc0a08ecead0f1d74ada56858e8a19d43b65683844e092ab40c751061559fe47487c0acfb1d2c184567b86b659e63b28314acef21541b39208acdf056cb3756758eb21e22b39c7650fd559c63cb92d6ac431e543ff53fda47608829b1d3fd26c51bd625a86f4aaff00d4abf92bd2a454b1e2a19621258e026ab37c7df0b115376016804929ba01c2b36c76b24c159ae33891d6a88700b4a215669890248cab32c75f2cd10476b32811ca4fb0d3c93e824aacd30d843c7566786c21d7c18a5483895e520ab32c4910155598e3b59294acc31f7436c565f855e1b62b2ec7e70db1596e47888d2acb310fc2208b8cacaf211c9045655846e0b7a0c4c80b031216fa495c92b0b3d53be29e94eeaca7051c04d411b82d604e4057888d272e226c04b80030235096e01d830f04b6086a245c2a3091559462a695bcac9f1f943a056498a8e12e4b2453018a9a055c980404d80960132b26c0630051592e187825d043559262ed85be961312cc584564785460292b22c87926cd590e19e8264ac830d7c18946f58dea02b2b1fc05527a958f6251802880a301440b780aaac771d7c973555daaba01ba9b8c01526e11bd6449894d0de958e600f863f08e952e601794b8ac6f12b42325635896e120c02e8474ac6717cc32b492b9256225405556318fee1dfc63e562f850658b60118132ac57150c0b5811eac5304d40118282a417013c905940727a9589e003811cac4b0d74189562380c648cab10c1410239587e2b5961da44a026ab0dc2b30d5a35cab0bc62f0c3a1d02b0ac4b7091d4bd63de86a325e958461e587eeac1f05c49a4560d86f60a1a8f2c4af23c958261509378a90701548fc88f9290602b2a8bd2d300aa545c4815607809e142ca078462abff150c09e811cabfb05242e5853d2751554e0a2809caa9300c4224551388f6115aa61c53d121247e42e594c102e6011ca8951e591f247e402a91e50156141caf0545b809257240fa9302a3db0124a2d4d7383ca0dec1444465809e1192488c5e909a51666a6191ed095216644888e370912134c2ed9552922347b44888d72a107042c5964d738b3212a46b98edf09a611ec8414d738b324054254802d1ae6025c441887909a611eca22d20320c535ce2cc901523da12a46b98d77026e04e47ff854d28f2161c27b86b52a19166680a91ed20ae166483184ab20ea151c2ed94451dbe00d4aa48e37009e4dfc43b939711de025c22493d1826e4f42aa4c59920c612bcaa454458b32420e83184af01723dc22ccc5991dbe032c81c4b6191ee21f403a4599a02a57f471b9057021610fc8f684a90b32120426989118bb651122ccc101006247b4254907b207257fc83f891102723ffc2a684a70d561662488c031012e220c43c937f009202fc7b84599a0f647b409b814520920abc3f386dd0b1616243b384e90b8a176c2f38789122241d440890830b321dfc5b055ff806221aca59922912ee40a409c814511ee0a347ff904910fa0dec9bf81e5050601241658f70abfb02ec24184a923da3dc425990750bb6134a8f6d06d23da418c2578f71017602e405e8e371dbe4054af8c02d29c3051ca7055e78892577648e8566aaf723d44a286c6aaa741d4259954981763dc2a9dc4db2a5b03d428c51eda3da5116a229074a92f189436e544589663dc405f9038a60f11ec22c51eda0da47b483f9307288a525ca58c0d12071525ea4b94b108b2415aa58d49709de54b2a4bce37090211ec83d9057245213bc47989132a75511683f94970b8a178c2f0901521061ecca588edf0072010401f8e370216415c814810109de1834a228b39090210caa58c02b0922051ca52c56b284350844905497a92e13bc82b847b2949525ea588039008200fca4b848101925112a4bd07f2052415ca9188f3122641ec0649496a96300aca589029008600ec82b844911e6244ca96848120f654eea619496aa5b5114a61c0d3207152c60f694a5090611ec02254a58952134a983d1ed20fe41b425484e909fa11eca5284730a1e13fc3b3845b247e00ac0218edf20520a4c26985c50bc64c1c80a54a589fa11ec31c91ed20fe41b4254805d1c6e134c2f185e1202a042c841888102021ecc59854979c6e405408585d502022cdc29c85e10efe420aa22d0151c6e042c0808b24a7e7037427353078922051c98353c78bc2134a983d5dd01394b3e3b184fea3db10fc2548d731aee1ab425391ed08f6511400a84730b4a134a8f6c4a9087e1ab425385531ffe41b482b91ed202a032476f814112f147b6248813d2a5a4da471b8921018a2224ae08edea3d723c422351898a8e1774aa4514f828e322eaee809a8ff71e543fd4c8380ce529261dc065298530e604385c0985f4afc43f4c2b831a04d2613c0890392042a610c10b1679) (q (ReplayFast.packedGroup 6 0x53c1bd9346af6b12d42cc498b896a012443f888323f221e405580ad131601babd7c08f11ea23b447b8945112e2224366855d013948ce260864d246657b4bd78254af67516409a52f5911e23f496952cb82964bd237ac049006a1a8c25a92cb0de95ec62779604a5974c6c36092caa467130432692330d3a57b4033878706865ebe16888090e05262e07083ef057a262abd6d31b05765eae14b82f4af531304326922aaeeb5dd447657a7a72e23bc9e857a58bce578abd1c06308e54af601a85850b1213a409b92bcaf4313bc806579f8ede1dc4378579d8a9a055c2c45445806a511480a56bd809e5af29bec28b268a4df2a6fc5db29bd5e6e1499018af334e3c59a53afae46013c9d754e58a425392bcbc13903695abe2e596aeaf2b108c43050ff827e04e487f4f53806a3d4abc9c423029e0772bc8c15f0b192f0e3398bc28cbb08dc32e578f8a9a04d21b7c7610c790c3e187836eaf1b056c2c6578b8d6e0a12bc4c35b06855e1e477921eaf0b57ec98657838272404a049c4b1012504c66b9837b029e12940985781a43e3892bbfc77b0eee16f2bbed38f26515dee425926aaef308b4133577787ee10aa921c44b24861b32bbac8f92d4d5dce35194e6aee317f4111576f9136534abb6c6a3095a225abb5c6a3095a2342bb4c3fb102d5d9ea9a9030aecb16aca86576383ce17eabb0c23d26cd5d7e32084748d971a8c365575d8dfa11e2a0cc25d061e592c10e802b28315d6e1dc8588aeb30f3411055ff80062264aff575787f20f2421457558e7618d2ba9c60d0c06438aba8c0d900515d3e17f830304415d3600195feae97081c1ae83cd06255d2617f83030e561cf431a8220ae8f0cdc0cb459f8a16167aba2c29d2631246e2778543027a246ab98c4c32e615d0e9558028ae7f150cb9f574182aa4cbab9fc13d0ad15cf606c8342abdf07941bd829d0505167e0b685450b3d4cce151837b02a657bc99980a4ae431f3442e409381265c82b9dd50d094d49e61fc842880af015c031848ea4eb49d493c8ff6a9af0864a6b546f802e51bab9cc2ff0606088a9b5c04726d64dc2854cc07090219627f8c1451fe13b8e04a8ee321515cde2a181410ad55cd60a2972eae67129436c57318ef21dec0318478ae5f40340a59006ae5b04fc71052bd813a4af4224572b89de3562b88c2af2e215ca63bc8478ae4f0abcb2e5425828e5092b92c6d5094a1612b91c4ad2b855c862a28896ae3f0c141808132ae3b437c0a09084ae371ab436a571983ca5c3ab8bc7670a015c563219636ae27179c2c257118fce1b72066c0cd1a7d51662ab9458ae1f0a24a088284ae1b088cacb86daab8b1ab4ae2570b804604b2066c0bf01995c2600d802704355c1e39287350c75355e0a38d56ae0b1dec07a8342aab31de4aac5703878e0872b80c6d70c761d8436c56ff8272475ab7ec6ad05125824a4253bb89624eea652c6430e221fdc65256fb828a475ab4dc14723ad03360668cf0ac0f12b4b4d52f5852a4bd2a9fc72f2a7d55c62599570a7f704f49fd53d781264f5a963c141258d545e2559606839712bca8b415983960562aa1c2932a85505e01b9416ad0b00c49bf52f9811e4be20ccc34d033158ae09e962a831317940c455f790625a12969c4af25a5554e016955292b703ec4ad45eb866657da02dc5eb00b5074e1ad81d2ab57100cad5541b806e506ab7cc02f28355bde1559414ad8f0a94b6356918cc65a42aecc4af2bb15bd625c93c69ae70a746b9493d898224f2af2c75d2bc9560e14b9582ab2f0eecacb559f87da567a4b0c66712c14c262639308878b0f14b31567b878e59eab04c6ad2c115bce0208458a9471ad4a51512986be44a2ac7c7652b1d5bc607692c0a5571dec95552858eb64a12188c7410622088ab77c31704395bb621f84a6add712d498d56e38a9a5a82a35c4bf087e53a2657c3f705bd033606696e3195d21a63f382a50db103360668d57006a10d404882fd05f60124433887f261e0a344348d3705260a3c6b48d470fce35c635686d890d334fc21a803501220bf417d804910ce21fc9878869111e555c0668d5728d635a414a8d472b4635c425a86a30156234c0b48119260234a2a35d46b2b4635c2a35c04928d5033601a843501220bf417d93e511da219c0248caf12f2051c69780cd1a7d5ba629e859eadcf1a8c36086f2ad4310fcb5056e5828e5466a8c95d4ab8b0decae2812c8dc71b8c05656e381a234fab70c7690c695b7e14693aaadbb0b34b06555785fa0bec01a95572b7d4a9e9538700adb717cc34291e2adb3151c2ef8586adaf0bec17b803303fd4f469a793d12b7d5b5602080a4ada711fc97656d189124bb2b67c5e709a54b6e42992daa683013c9a056cd8a9a055c2c556c983065b22b65c29906f20b2414156c98aa6053c09756c78d5a0de41434bd78a162f5ab62c5cf0a1612ac2cf436d86da1e32b61c4b708e55b060138284ad7f12fc25356bda75e118ab5dc4ef27d95ae647688f723f221f4ae4552180925482b5bc573094d5ad62749604ad67141c29b56b1809253025c8d4710d3d2e3e5c88b8ead5f14f42b5533d88824cf2b22d64511055ab647b887d2405531602494c526fd5aae3ae8788ad53520c43a534d887a13dc2b8934c8c57121c315522b8d6648aa315c62b27215a9e02792c4ad4b121c311845aad47) (ReplayFast.packedGroup 6 0x136605f88930f32136408c8035013a220c478978089b30464069814510d6398414c84d891270464bfb479982325ff226cc7991c95046626c80bf245223dc43e88ed23f200d4a598977051a0a544498d3d023204e46a3932d03425ed49a44d479ec657bc7ad41199a7a1984301922911da23dc43e94b312ee0a3414a8893026e47e447a894501a61ae40478445086a351c0249303047a355cad193cf22021a8425286b52f9a12d408c87af0156225c84381690aba04bc87d946f248e162a6abd229296623b40698435011e568caf79015009204647f54d47826e3e2cad193cf2bde3e6435084a51eea5f340a080930f5e3e447c985db0b1134f691488ed11ee222443e94b312ee0a3414a8893026e23e48fc80d3006a0aec69e9563027202a47b186611ed233cc7ad8cf72b460b1c164837b1ae64c042a68f71093e1ad409997150cb2007406c80dd1ece11e4bb2819a9a7b0aec91488ed11ee21f4a598977051a0a5444991f901a65ffc98d84b52fe5224e43591f901a610d469e8893026e3e1c86c8049260608f46a3837b2c1a0a0c252962c9a8f023c842971d0232439c25d93ab2fb61acc99380270842561493f8286823347e435184b50156046444b4d3d90d6034c01a82bb1a7a3d7c054c049265a06840544d3d85763e1c98d82cd096a439a69dc4430bee129a69bd2090f1a1d742c546f5890212dcb6744d9817e1bd426c8d33006a0264441887918223db2699c0d320211bd637a84d9006a0264441887926da17f4ad1829726d6305c05f8035090234cc04c888310f2040490197bd1ecd305e2fe8259052e087417f81e52b46556434c869f18261d7c1b086bf2dde305cb6592a307760bd414482c7093e1ad435b8343180e1d0428984729a6700d404c888310f221fc47c960501a61204a2293af201534be0a390208deb00d426c809910d61bd469780bf1f5134be43580d321c6220c43c8c108deb02fc37a4b9185fe5e2237ac03509b20264441887910d61bd460880350132220c43c936d0bfa21ac5c88d2f2ec21a7a697c03510d60264441887917221df46978047009e3e8c25b84730a0e242c08085370b8a134a697c0350132220c43c96849a530b349894b918902480c7d148938f32406a37ac0d3006a363c6c88f872f76439c91097a921b9136626c88928d77153412c821d28de04cc1dd858909a2179c5c845ff90fa4cb226cc0bf0d76568c26c8f6d0bfe41ea26cc6bb03ca568c26c8295026e04e40a38f6d1ff641a46b1907b208a359caf7837b0a9a1bd4b6582c70266095cb9e46bb817e568c26c8295051a00d404784351a52025c8eb898110fe220c35d91f910f234bc02485ff2aae35d42cc945a9a5f220c43c887f006a10d408995a31ee23d8c2ad8d2f1a66055c7ad4d2f8126480c7b58f671a5b12e46974d2984b2568c26c8295051a21ac35c8035026e04e40a38d331a5241246a58d471fe2410425a97c913161534477844b08924f442fe84e90bce0874a3794770b1534a614684d904b2051c09c81372b4634a42cc906d1a6e3ffa694c1e52d960a3426c8259028e04dc43580d3096a1bd493a8d571ab2356c6ae95ef1ae60decbe482c7094a04cc47780d928320d0a37ac4b5051a136409c813710d6034c01a8d371a5a34a44c586f49a6f00d4af7837b0a9a0aec099931b28de521c44646f5896a1a8c146886b006a023c21a8d2d1a525f2447788d10896112429d85fd09d24f4410e97c70bb6179c15d8ff920021fdc37a4d3383ca3d8c67b8f5b1ed233ccb65964a912702fc4358893204934be2ed89058902134a449c4d9052a0a3443580d3006a3d7c80d8d371a761e6404b97d3244240a4bd4901e8f3334f469c81370272051c7f6902106f64c042a681330046036406e96cb0512066c35a85db2a1917fe351804910d600d404784352aae025c8eb86c10bfd1826080955c89b302fc069901101a60a54bff84d9200d17fe443894d131612d4bcf44d9afde568c12c80d3202a5fbc0f2828d10d6034c01a84b509b20aec17a8283075e08742fe844b11da23dc8fc887d1a5e34ccae444d9896a1a8c024886b01a600d404784350dea4c6c972876f111a224c44788ef11a2253443c844b089213643cc93030c1217fcb738355045234bc482824aafff034c7ae564babde0dec2a682c70266005c06c964b06855ff61498e24aff7201c993c2cd264d5fe6b9188f910fd4a469488096afef034c4358e4aafeb04e471495ef1c415fcead19014af8f04dcbe395ef24e95fc621082f4afdf21acbf6c0d320055fae37388f92c6d5fa6180830305155f9e35186030e1a250abf2c53b02695f8e3da86caaeeb5dd4a9a52438c1a490abf0c64d174e57b438092a70a321cdc40a57df8966225abeec7b30d955f6e166829905e95f6614c93aa88ef017423b57d7857657babeac3bb0511584e15d9612afa7262c04b57d18f5e5f3a363c6a30e1e1b1abe7c5e90b115f36351870d0d8d23364669068af9718343019024aabb0124aae57b5ab465ed2be4c877111a5722be3c1e505060eec2c557c5852a0a4c80d57c385fe0c041ea57c1829641babdfd30f1c4946d627791b4a9531204a545221806a4882b39c54723c951dea3b96728d971c3c3655221895e4882bded30f27324cb2bddc98b261d524e2fe9492af73119c59e57b78eea1ddc43141838306))) (q (ReplayFast.packedGroup 6 0x602631b8456b00f1da43a04b6196c248a2c02c2992c1d570e912856eaa4f549cae153538c424d4a137c26f2c6618fc10f5803827242c2b39d6731201600624e858aafff00bc9bf57fd831a02daaa3c553031a551abfbc7db0db9532ea659552afeb1ab4a3c57f38c46115abf7c4ad0a165a9c3fb97db91fe249c2ce57d3ad5a54d2be3c553031a04ba905c02f24155ef69528c78af77013caa5c4ad2a95482e123920aaf6b10dc29e979faa3a5a9aa2bc02f28ad5e26a0e97148d8f1ecc36356378532583233cc6430e1a091c30286792c6d4b269ea92c90d915e061bd8166aecb0d5c12557618f7a15bab07c54d02ae583abafc53d2a2d515e901829328ad26162058984ae931aec15597488cfb21b433e48b391661b22b9ec4ad0fee173428585a291cf00cc473573593ee07dc500571d8e6e1faab89c3b102655c3e14a8293226d35be7698033203935ae6b78d6b06850b2e165945eae03110c2519700addb13bc76b56eb8fee3c52b73cf2902763c02954c28f208d4a3e39492a89fef4a3c09f814b1fed5b1e09c8ffc9a5f34bc04b43d7a4ee0f5ab61c14720cd59ce4a686f0aca31f9cbce564f8b561462b25c7df2f3958be3e9964e9feb402c09c8ff4a76f0a641424fbda76e3e440a28fbc9ab7356c0a381391c8504160828c7518de19b45f350ff8ece13ec39d863aa15b43fc8568145211d58b60a3906aab73491c39d8500aaaf0154a0b501b81a2406a9e8d013028a411a9a8d4450bb621fc47693d0a03704649a880d3203638d401a8097110621e408c804926fe404a80dd35101a6046471a80492f0600d48098ffd028e555c8354d69896a5572128c25704a20d0a6a5c6412455004e6b48d4b0026406a9c6c4d90dad48860688e32a03741a40699011028e3e626b4c0131a96034c8088d75244241126a6c05d09065b0a6a5c013023241e2009c0d10025035e06e8132815356e463c40139ad200d49c680131ad202a4a3985fd23ae355c0698e2281530a34009962d1ad200d406b85fd0896475c47688f723f221f4a1c823d0152034c6a4d72f2e6a07be0a390408153034c93a86ad2dba00d435680a92c1a405415d96ea81af51cc6b440139ad200d49c68d69002635d4b174013806a35a4a3985fd089623dc43e91d70c4a58b4a1c932d1aea004c14781452fd9004e14694730c4a1ab436c87cf06aa012401a85fd089623b48fc88f70c4218540668435011e35346a58d492036034c3a0939f267a07bc11f900709aa486c00980fd0952035ab16cd69006a4e34b1694730bfa475c7b481472ffd58be714828f0d5a5bdc71250e78dba5ccc8738588ac5b35d47b1828f1ebe584e31294729ad303446b4560f86f658ba6b4c1191c6a034c9a88119006a35a4bde8d6d8202404a6b4c119202635a40a3960f20d535a66b68d69006a475ca6e80970bfa07d411e93972fa65f2483f84af29524182b07c049023200d409c8ffd2aaf15349bf887710ea4e5c47791f927a253042ed9072a6a304647b740798a9a056c1bd807902661f4c3f2802301ba4d4414444d98d5a1362a43c1692c2551de0a092bea8df4ee4b87545bac2a5bb424754458972176cb39543185361b62a0cc2af0dba1f8ca4653b7828e052c7c553358f6e4cd2646c50b0b9a1fdc6464d0d9a1634343a0538d8132220c4789084a6e312942c540d7a9ee583c06b536b83d20a2a910c1451f3143ee259955ca1cf04dca1844d986f61b643f196fc81531ab4a3986d90bfa112c47688f723f221f405482bb09b20bd2871c5db2719421e0a38978a10b112c83dc5fd28e53ea62fe93ea9f3350c4a394f7585925b1a740c4a5051139f643e937e835f06940d7955c9c7755ac2aa92ae9b231f243a04d8f8fce1b6a6bac6ad2e4d356e71d8e54982f05cca8f42d187f61c1a167c2cf05a12f363bc87750d391aee17f8303043518660b4951e8233034408c42d185a20d0a26cc3b5050d046626c86190d7604645c794b289b302fc30c86bb023213646ab94b289b300d430c8603089623b48fc86bb09b20464a5981391c3a3884ad193012bde38dc0b482bb096a02ba30cc0bf0c312e3e0a28e289303055cb2846198c3204647194799a3fa1b9caec46198f321862449c145028e39fa30cc4d904b204640698035012a023c21a95a3052e079430c809d10fe220c8fc88f1089617f410e9371182e38dc3518e1d096a224c44b84d1057614ec17a828325460ebc5c792bd02cd224e2408e1d23fa38b230cc4d90232034c44986bb0c320514bfa48939aae388a30cc13709b20a5c08c86bb028a04e471482eb0c311e6608c87991c66224c14684d904b20bd414a811901a602540f282831302475c2fe86c10d8a08741d792a302ce2f324c0cd571c9e3954af78e3a9127034c08c84d9051a0a54711825905ea10d40f293cf050612941fa97f523ae26042fe84e9043a0d6c1d792a32e2610b23ccc6bb023238cc26c95a3057604643cc8d5709b209641468119006a224a6abc1471c5d351e73e81cb1d011e6626c82592b460aec1468119006a0bac3cc8893812e475c443887f0bfa25348fc93711c6e17f444984a9099a4edcb734d3dad9e1e3434f48939c3a47f425a8e2d2dce1204baf4799852a0a3409b81391c521866be18cb30c32388235dc0d30232388a30cc6bb1ae615341bd86290c321adc09980dd0e81) (q (ReplayFast.packedGroup 6 0x3e06969941d243d167e86681731f0115162e7854502da12ac2cf940d124a001cbb757b5887e10f42475753b1be442292dc72524b54f8639d87350ab14c9648c894127c1490e222975331be448a24bd21f248623cc24b9324a48700dc92150cb89565ed2600c66b1801327621f98e0980705cc0b590ca97fb2ff464e8bff0cca300a64ec6730cda32725fec6750cd219bc5fe58dfb1be4394303910ab1c7198c38b58e1896e129ac6fc6030c0a436ac6ec689256d1c5e372871688df4aac014846f01ee1472c6dc6e90e2f1ff438b898792a6261ac6cc6e70e2e254449c89690c8e1c743b658d783ee4092c6ac33706520992a67c43d2a4a533ac69d5252ad51b46a9286d128f1634612394dca81700b4a0595d8b19f1a9c2629478b19b1c1c38082370cb5632ea61887f2ac5632609c92bf10fe2fa2c63c16d02724a4c5f458c5805a4fa21bac8d506e9630e08781dcb183151cc0758bfa3ca1294a4158bd8bb662ee25c84d2b1731d8c93058b780de5e9c43b58b58876078c43358b38aae15549de525589be13740994975a87221dc47796f891d320e41c6840f11d25a523e3c7970f8225d496b47c586ba59e238dc7c50e361f1a20bc6812859104e3b8834f0452495218ec417063a104ac58c1db0851621625e84d2a4931d2c956950e99575c049248cab189161a621e861b28f954fe01e953e915b0404456467d8cfa2402babc03d08fe017404657018fea61a2ae2c43d2e0106f60de9756a1530a94ae24c81846e42a24adc95b1901603e25d980eb0871d5cc21437587da0dd2bc2c4c52f095b7635996dca92f0aaca4b55f786ae57daad5c0e92b55538e07a988481e303c4a71550d894a5432c57c7a5094d62b610f943d044562ae2ea8c8aabff05ac2ea84ef0a864da4ae595ff122d62a69c19562b14f200c38058a58ece13fac51c5932085628602a8807098a519e383870105761904a33589fa3f6558ac4ec4b3012247e444b800b2981626e2f09042aedb10dcbb653d7828212d40b593d710fe5584000800327f5603e21e9322923b1854c07456b889624742b5523388fa48cac4cc73b0c6d625e38092a72711625602096a4b12717b4af15891893e1b52ae1c4ef028e57542ea95c2b11f1cec39384feb07f0a4c38786a3307d623624395e2b1171204af14609805a1822c44c471310f57b4a1358858b56509ab6ec2992db9620e3de904aa6f30a749bc515ba2b2455c389915ab1031dfc3898c74b0ff052c47353c9a5762e12379d63f27921c3432186a3095a1bcac3ec3b3051161ee84c915502f63eb2bacd759043d61e62028812a5734ae482758778a3a315ac3ad6ed1da561ce39f851ab0e320fc63c586f8a622cb2c36ccab249232b66558cacb0d361b49248cab30d161b6412882d103e312ac35c40305bd32b641c8cac995720fc4148caab0d3209440e8c46995720d46555867866a1cfc28c4f11b0ce3c42a11c03528461132c33c6030c0e3c4ac27c54d2f4d1be637c82370bed53eea12814729f6248400096c591125582a9fd6d308fe0174a9f984ea81b4b14a0696c4a10b23bc84258658bfa027ac2dc03d25da11643b3985ab0c7059c9a356bf8aa610fcb5f5861828a25cac2fc01500ce50b422d585d8d5a616e35a8636b0b306342df57fb898a5fea9ecc5e527b1615ea9a8e7d8062012473e88f6a6bf4d7cc1e5855856e614e3ee958ab0a31784af1584fada64fbcb4f575d8b665d72c26c02d013917e611985f90cb5612e0b5951eb093026c4438885128a488c9f0d3e10d99503e259850b281e2e12a81c75d2a05611e33a950eb08b0d9c3ad88590f19610e1a5830c99371cfc39584fa973718c4b684b15827e3d6a0accac9163a0e4458a40c1818205645cd8b9307122e525cdc39b071e2e6a621cc43308630fc4168c9ab08720ac4218c4c988720fc41e88251885610619e832b021d504e0249412b07f1ecc97d52c38a8e500c96188eab07b10f4ac2583ba02241a40a38eda86eb1e6c1ba45ad8b5a169c25358398282025ac1bc04902d64fec001955c89c7138c07880dead3b0124b4e58358eba1e32c19c3fb07ea1eb2181c30306020a5c14154f380860964a79583180c6130c23a582f8a0216127d4cfa90d2d60b63f3978cac9b0c0c182843f2c9905460a898149ad71a9cac2404d809a238266ac33306620c9c19a8d6a999b33340b58cd4810b206442d407d810a01f4014582b8c461b52c14c28d2b9d609e15295cf86060c04ae75825853e0696199833106060c0414182890d660b7a0d0c1a5035206845d241a59646069456255d186060c04ae8571f85760a0a6fbc301060a5e3a6c5c301060a362c9988df69a530c0c1808d2899ab05a41808305199a33540b981350aa6339aa9bc331066a0c04182812d2a6e5c7aa9cd53910fd608e18083051b064cc46f5582186060c0414d95cea9e70c0c17f94f29d033a0409a581f88fa5fcac0ec1553029606e1a383872502252a5d6cbad07262e6ac0cc1573029605e15b80a4b02b1534b8f58138146059ac08c2a90fce525ac07c62128f95e8e09c90baae870bd4195833708595bae03184c3087e5baa007c139001d5baebd196392e85534eb758f0ea7f317f49fc8584915b22b403a400f9132024c00794d2aec30524bb0580d852a5f8ac05c2930d995ace320866d2d6611e22fbc5f70cb1) (ReplayFast.packedGroup 6 0x50e623d944ca7d700c49f59438b0d313dcc34594f86520b7a033c0670caa11d2c32c4c930c9474e27191d2b29b039c086594b88422172c32c57f0af2160c9ad58238d4e5c9a964c6a30e1a4b22bf7c293261d5f963599482a69b13e49a6547f8efe51fc47a57df8e1a550abdec04924395cde983801508e55ab602796a900e157d6243845aaba700d40a085432b95566e3de94a4ab27091c87255378fa21d02a98c55b24e9548604897dea9e70fd442b83b508595386202879d2b1249ac3f68d6b0fd525f61a988718346564a38fc753061621c44be88cb121e566c924960b0e3e180c27a436d8eba0db2946c3d1251951a60e89812a663102442e986d2095354e3af946886c31d7c1b0831881ef03dc6a948c9926623228fdc4db084937de1e095309be363ac95286d89bd713a4c324de18dbe206c38887f72f79363625b848309a5362e2e697ee9b0f09ac6688d4e99ab1ebca524cd19a8260846688cd49ab30154ae94d398cc2004a698c57d09f533466a080cb1a8204646684d2b85e2219268ad6ad243d342e0688d409963520c43f426b9a8203446a0826b1962358ca798d38996332c46a080d31a8209ac6b180bf1a16652267ccd1502e605b46878df719f1345668a8deb02d637dc6c34d0b9a1634c40808d2b028e558c2ea8885265606d467981731abd34ae19a8331033633cc6af8d5929ea37dc09c8d2a9b070a4c6454d0b890e1cac1938335097262f426985c50bc204443c68d831a6200cc6c58d0f29c2342a6c5c1010b1e00cc6c58de1095e55740b4816b3045360e39583270f1a34c42e2803306020c140808d831a1e348c0a3956326ba22149959223036a05a46c69737294a5f9467c4d8d907220d45ad4d83820217146c58d8d026e04e4a9b8d829b1b04042e2858f1b1a05a42d581b5174e229c6f891f92a413636c11816b15b5362e024858f06020c140a395631106221443c932b31c206d411e816902d61a7c2fe86231b160a4cc2487b326623632615c301060a154c615473da3f65a72135cd41329619841358d290e6509ae39583270cc21e3c199873d08f60414174830304d51cf639583270cc21e3c39e83352be91cf63308333064e1cf2a06c53d2819652e05f8d408e7b010c135873d020957d621e83332be91cf6244848706660c9c021845304d61cf2ca4c0cb19a1313eb80986d189d1cf6330873d0e560ccc193847b0f1e196c5fe5947a03641528ead1d5261d651601a97e6b287172cb7459418a3616f2c9fc34d249164f623d923eb277010cba75939925a005423e8ba70d62116422d84db2779533e31694ceb26f16cc9c44b77976a2ddc33a8bb2a59b00d4966844cb26b110421e85890a0564ce3d6933ca11f5b1c8475931887a1b6431e580387ee0bac21857a3a21e5e8c79a4f2db0063cb2c97c3fb102964b61fd884f086164aec8f8ed2b25349d4c908ed6b24f3c943d98f20b24b1cc427f5923a01204f47f959219d9604f4764591fa09e051c804563d8d8a41aa943c60522ad47be8f781e9046a0a0a8f7c1e92c7a0a22846c4a100513bbe34f91ef0d292de69438b791dde051c8464b79b23e4a1a5b1cb6316f1600ec019104b23f04f40a08f00b23b382478f82471e0d41be83781411dc10dde1f58376b2370e643e15919936e00a25c1c9af00512d8e5c1859516c5645e0358110b22b1afc4c3c9870e29644e1ab82270499644633a968c98cf008c145495592aa319a650cca1208d4226c889089220a04ec8585911a2fa429c09e90f6a11305240a19088af1f0754bc7590fa056052c0a18ee4b21b3f2c0098ec6b217051409f9088b21307a41414ff78942161a650d0ad194131a67fb8c691da1641e12a869eb20b0a5c99d56e788ee11cc260863ea15742acb738eeea157641485581452119641609f813921f931c63ba877710b52f26312869e978f2f1c8c19046978f1edc3da919896fb2f245e38b7d0cd22dfa5e3c675178d2f265c08bcb0cd62f22637c217091d25564aa8c710cde31ba602c08923cd30062fe8c0518015e3e1af810c9de3059cbc7815e99433bc409d8f0298d704648234c699fee3b240a18ed698cf31ac633866918d1327e013828a980b19cc33789ec980327bc557867115412ff65fe8c051942300464f4bc18aca158c539449782920a443de849697770a543de9848977364145dd8bb90b362f025ddc5950b262eeac82cb6d16d616445ba586b88ce146ab5dc22d016a61aab21c3691872021cb2155d3ad76520496252f3a5e6574ac81d1e510e96406ac09046b15300b4c54540f82e6172c29e940eb1ff12942e192ef0df610142f08812ad8b5b1449058fd8bc24d929c5c54327165cdac7dc5d30f665cdaaf0c09123f2225c055853b2bc143ee0b990fab1f347eca6058f7895e2e14c508507094a500ac7ad68531e7511443a53518a8e4d42c78c6ad054258240f286d70db218bc30e946f0f464cf43a08555094d519e02a84af28cd1e263c4922f0eb21b529aed563028e4d729bbc2cd26ed1f1610387c4b1df1d1c337876cb1db53b4955851709c204d2c75c7a5102163a602181e5279e0a5cbc586b531cf4f7c11887410ed6088a90bc4c9242d541e3a5950f2a0e259ac72c6ad050d36466c8948f0faa188436e4d918dae1b6431086151b216386017806cb1bf44bc8b482471ce55dbe3068605232d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c4659249039a1ae4636890f0cc21354394873b0c6a111427a41c1906a1d141a994e318be0c74afb98ef2a1e2fac63686610cd214ac1058c73166608bc2f996db0cb6070492684c12bb50c761a992ac85832edc08481b118fa30dc1a98c79107e0c541a18c5505820c749248c2c863b067c41f8353079e5a4c8258b330bca0c7447289690a5663bc62f8c6d284e0cb4a8a4343862a20fc1a987490eda259c4b788c525160c2c61683cf338230e481543158cde0c543b08c6c858330dc63e8c79107e04240d883530afa1d8c1608c2d24920c5633086750cde19a45f58c6d18e6082c36993da858331e463e8a6f33920f3cb498beb166619d40d690fd0d3a1a7c2959515040a317c19687370f3e1e8428d846d094d073629885231666317c2d591d8821306c461b8c7d021231fc0e68bb7058215f462a874918f20e2c6188273184a0e7461699c917d60f941a9883f322225b44b788b92516158c20a81ad16650b060848c7f071630c41398c25073a30b41f287a3070a0d4cc38820518f231b4c7796f112da06b445c85631665081636993a2839b31f461b83850362042463f81218b0251a2084c38506a620d41d2839f071a2edc6168c3102122ccc090962517d504861c2812118da1da410a831a82430d4cb47896512de22f494581cd065a0ca445083e5044e10540cf81a717ba04840c980a705810736b47896f251625b445c8673070a0d4c1398c2507ca5a0c20a81ed034e0c545ee87252b19042617f8a6f039a0d7cb2095152c4a07b4109820318da2fac073968f0ce604244b6806b117256ecc898c73184a0ff41a141b198fa30dc1a983e1185a08144b688b90eaa0d7c0d88c1907420e14a8a8c6d0ac631fc1d2838d176e30c4ba5964117d607b433996831141158e1af83852a2a31b41a9958f339259e45db8beb03da0e2c33988c6874306c460c83e1185a1d5463e8c6507420f3cb49894a874306c460c8c7d07c230b41028967124630dc632884118fe217c3a2904b076e0f346188bb70ac61f0a0d8c75518fa0f84616820512de4a2c4b288d5186e319442083a1225231fc42f904b03622edc1dc8c3123d30f8c93751298742563c5db81b183620c721d0c3a3074231fcac78bb698730b946124755a5fa3192102cc65338e30dc63288410a5a31543b58a6f06be44a4b49838518722facb478c6d040a0864293994d18be06fc0e484db24be1d5496f84fe9873149c61c8c5e929714b462a43e198fa319461b884107c2149c62f85331666252c5f58c39810e49924a5cc7d308e31e21f0cc7d186e31942998b3333861d2c420835312ce25bc462928b06120f845db81b110e210445ee83e507c6309461880e9037e30e45f581f333710f864b7928b18fa14cc59999c310820d4cce091e9063a103c4a58c2517ba067c1f08c3101d2048405a8192b3870e741cf8bb718fe14b462a85270b061d8cce159c58a6231543b5857f338901f61b480e700fa043a1ffc12107fe37dace4c3cf0f8958961039624b38f14cc59942ed86c60bb421459c58a56670e27f84db18bd67061f2840eb37f19d4cdec1f3033166ee1ad83c3085166e61398c18ade30d4c20a929d31dd231eb418c31114309cc61247558ec62edc20485c5033e2f740ee83e72de2317c2c980e50a4e31f41b6923710360c7447288e1118e22840c0811718620efc1dd8c19185a0bdc3aa8c6d24ba1a045f5841318e55bc63b196f124be136c25f931f09fd66de2a38588ad0330ec23c405f80be02da1a5c34b2d01038608b80e0b36b263c29789b096372c742938b1a914b075490240e181c22292b45d68b11850d0e3bc8237068549e696a9278b3671c0411b8706b36318c436b59af82923b42cd6c033051e02629b7d4f926dd66ae2fc865b088600a2a66c3e5044e0d3ca6659a98d4e1c02cd3d1bb31924302bb7d1992ede4502cd2c7c90da9668e25c84b72319668601e8458b33f1a9c26495f9267a4e7c90b599db30a485accdd99b02323ff2ccdd99b01a649d2ccdc0d31fd635d47f859998b92665e27795e6b32b324c64a88351879664e91796ab08b959ce32196732e294c5e14e931690d31ab4434573b89ee4e7cb9d59918ef61de42384905896e2412cc7c5490a964ef422b84f9093a12949cf864b0bf6007c23a598dab46424acc5d39f09ee4d2ca3c5989865a0ca40cd59878d9e129acc2c549093a2472cc1c7dd33030a94ac558cfaa4a633acbfc5470bba4b0c2c2597d8aaa585acbdc35b06c60882a2ed45d0db165e6cb786d8b2ef0ee414458a78946110c220849b0c521a0cc538740b2eb1d8c27d59738f921f5499e59718d021c02cb7c7d10fc64cf2a26c6ad1ae6513298ad5ad262954b619b832904d915ae36c86d70f5e17f42b55493806a1f9cb2e86d5051a524a2dac5b52a5965b61139764a5af11f427b8456845708ac3778780914b0fac96b8181114a2362cb5c3f9033565a60a790a8b2cf1a9c3c4566f8a8e59babefc6a32fbd121629e94a4811b0174242808cb2cb51bc36c5963869e103acb0c84f1025657e1b1822d04c965761e4842cb29f08b4ca7826cb2b74c1c23d84b709ba136cc0796db08e10c4602193df0621656635b837d26f1655e25c854f094d54de31095370db165562709616b2a7143c2f759518a86174ca52570d89ba51e2a26c6ad2c12079431880432e19) (q (ReplayFast.packedGroup 6 0x33426684a70bfa475c36995cf02821c7c3d0999b1fdd1c7e6a280d30f3d0f860668631099a354400d86cf0da6129c1f095cf0f410f86318846d04324ae400d86cf094e14ec1f088c70e3e00ac3d7904f294a17242eb915501a6441a38fc46d042200fc00d86310d9e1b4c25c84a70aa61c7c95c885f2b9e232242fc7790eea5dfc5be81bb02c11c7e367801b0972129c01d802b002a1b4c2fe95cf08961c7c46d88c90f0223b423c88f919663554b8a8d76843300fc36995cf0432334c464421988da00fc318821919ca24e467042198c6200fc76986d308da573c1f08219007e252c42f878112723d0445e80d3017e64a40b081951771217e463846d043200fc00d86250d9e217c64e9633127225f24a5c6d32b9e1e844a5497d9e823d1c6528f3492970334367801b099a129a49cc8c7007e00ac3d78ed90a7a6662463c03f118e3b82464c01b0d9e252a463c46d007e18c436785fd20b2475c83797c1209635cc80047a18f4265f21f0c6d30d9e18c423680cd07c2573c46487790b8a006c26584a72b5a14ecb0b85550bde034c49c897d2572231a4bec46d00561ebcccb9030927311b400d80cd09961b4c1f086cf0bde034c253853b0b8a00ac49c88bd0ad6231a49cc46d0036033426586cf0bfa18c4253853b0b8a00ac3d791d7294a413a464c0cd0076006c00a86310c4a1b3c26584a70f0211e4247479f828e34d21f0c0cd0076006c00a86310c4a1b3c36995cf0e3e132c253848f0b4a11e2066c21111920334369893910a60414ae7879e83df0f840f7814502923b5a49cc8c90422189436786d32b9e1e7c3c481048f3f1e7c934490fb3664904380479f8c3a1894ad982370f3e4902464c0cd08da00fc00d802b0c4a1b3c3d788c9121e24e46748ceb1297655c25c95ad2c2d24e62e284b90bc6129cc1d853b2949243e236862520d12326066846d007e00ac31286cf0f5e41a476d85c520e214f4a5284a9828223346b98ffa819b00ec01f802b0c6218940f685fd119238cc76d988509a612a482980cd1aca3db4b5c844a8f3f1b3c60595fb0f3d236e10c86cf0e3e236a3cfc6cf0f3e302c3d0961691b7131438048cbaf12112a464c46d0c621894367876109fa23243ba878f0f120cb419387c92c2e006c00b84d332ae127425b851d09cd23261088625121e041238fc7790036187431286cf11b6129cad6854f2c2d16be2a8961688db1b4c10888c90e3e232c08287790c3a1d8431295cf273e1b3c00d84a711b611b42d7490f89a612dc25d96328b5f0844464871f119604143bc85af0076187431286cf0da61d84ae7939f121e302c49c490f8cb6610462b48cb91961de400d861d0d9e1b4c3b0890f094e573c9cf490f921e232c30e8625098224e6ad99268921f232c10c861d0c4a1b3c469c65b2c6612eccd948cb8e3e16bc46588c90f9e006c31886250d9e1b4c2fe893911a6129c2a495cf1ace585a469d053093a12a401d803f03da3b6c06697a7121e234c7e88de52f91234e24e802b11a6013c62e98b69273232400a84b708e9243e70a80131ced234e254952688db11b4ad7851c8b5f160400d86cf2d6e1f9c00c80170da6234c2d787f328dd234e3f380190d9e1b4ca3785810ae6232c00b812f038a1b4c36785730b02499c09983fd025e15f4469819b01ea139a469c5810ae61f3c36786d3302a04cc097961724ce0ff41a0819a9197232400d86cf310a12f4b5b48c98da61b3c312863100761f9c00c945b0a9a51ba450cfb500263f1a38fc7db0c4a1b3c3c442198da6573c3ce87770432084400d861d0c62189436786d30ec217f4b0b99570e3e217c24e88a124fe5bf2463c03f0c623c5a45ec03f1e3522863bb87dd31e1217e25d84a68e3f1e743bb803f002e1fec9529577103250bc3ee87db10965ecc38f816518d203045be917f1e521f6c3ee879d0eee00fc00b9577285e5ecc63491d68ff7211c93d832924d51f0e3b096fc8f3f0054260847309c251b23c0c77b0f4265523aac44327851d2e31d82ab0c691c7e19b88090cb11c6e63381328bff5a9c2ff89028d3b5c6c15c45ab88fa2e9a2b1c4ad27a50c862f88939120e0c843c044f58f3a1d6442387ea89ab0ca419580b533120b7c2c786df0ff5070641b81c0882b4a74ce0441183aa4cda158c2b12da9096e0f2829d04b50f86b978eca87431e8c3f8435f960214bc2998c1c86871d9cadc41ef868607bccd78f2686875cbc77b405980b25d4218ec553098e6162173d1eb11a509361aa824d2ade610a160c75103e60c24ab7968284cf0b9ccaf41cd861223248f041c18abe1c6a0d8c839081d048607a964e821306c40e0810918fe0f4c090410984ce073461681c1021231f461b87af058230c41de9330858320d4a87896511aa47a2133cc7d039a30b40e0810904ce30dc1e98c7f077a30c41f1968b05810c56c4793ee85831d2c61b83530615099e0848c3718fa31e418a9330839b07041e68109036231f461b93312b1e671459941c1821231f461b8353176e0b0463f8745106a07046168c7926620edc61883e3039a1db44b2896712de2354491928b2ce2646c09e8410839b198433a866f0cd22fac6368c7306ba083c3b4822f0be6099c1578636838331f40d88109176e0b0463f8c79186e20d43a2835303822f74940897c838320d43a28353038231542b2830b2c16) (ReplayFast.packedGroup 6 0x2a9c95b865b18020ccccd98a9f18fe29a42688c249967319c1658d870936128cafc8249088610fc65992b70cb63004cd98ce5154231fc61284d119c132ce24d84a32bf21c04659958b18fe4842672c249106219d44f48c7f13e13386535867513c131fe251844309364e4c3ce929a98cf0b2c12484a3087a126c6338dd718fe332eafc8ddc98ff10f421f8dcd0ef2302e3218711154d0b2e12482cb1816319ec138c189817128c15786d90eea1ddc6058bb915662abc4148a5498170ed46054c5d93da07dc5154c5582d252f2616c4a309420d9cc19842c973b2e745588aaf106a2952612cc25152e2a644188a94984b3094558883d1569309641b8833155d29865308a6d106e29a2608ca25105e28c2165c249182260841654c118196128cb7b843d0eea1ddc6708dad1b8e0a3c14d8a0d140e20945044c0b8946009c14d828897732ee4416883f156d0b2e14d82ca9773296c4128a56973b24e452c883114ad24e641f88391569232e41f8a968597128c01384411859092649c8b9d210240ec46582490cc2009c16580128493232c5ce824918ba128c013844119da33bc6168f569197304462e8c0b1c3600c47aa8b9d1eae33bc676843f17720924251844109361b5c36c95c50bfa585c3ce890f11963d62605d03b18fe302c05f901a98172ee46688c55009e00d412484a309361b5cae285fd089623b447c93d51816309262acb9d1822092424d8ccb1d5e5714612cc1931e12e7621e9059173a046481d4c1d82e652f25ced03b0492317421e802700363ccc5ce85fd0c0618347aa8eeb1e292e7621e8c5d1e66304470d8031089623dc43e843d18ba3ccc5dc8c111c3600c45ce92031e093046068903a877b0ef44da424998ba092477049afac5e5b321dec4d1135d0926608843f077a0a3449c9605236a0a3449c960509d210fc1de8fd71bd2379c62a824908861104b1796cd29be669a1dec3bd12720924152829d1fd221ac7d543bd98aa0a3449c8eb710fe47e401a8249297e547c0b483bd054a0a74869886b212d0ef625083bc982302fc81d42d3a576612a0d4c1a9139606cc4e24249a0760b9481d80d1207602fc1248c11183a319c825828d173a10f41698c25221a3a347e591ad2aa621fc639d1f911f21e62612cc112076004c33097b485a740ec05f824918223074633904b051a0bbc1698eb7110623c401a8013184a2782169cb9d087a443474691ad18e62844bf5887e8493304481d8c6720960a3405f80d119ca40ec60882d305ca02fc251849b0e0a110c21f92b7173a196c1958337085a33ac06889e1149209245084ceb81a25ed2672cb9d094610f424d910d1f9632c46394c7f817e004a169c2d3182240ec633904b051a31745ce843d0cc2034405f990d002657648868e8d11f64e5caa942e1a5764c6a169cc112076319c62e8b9d094610f424d864105a61c1415d82e118fe19840688013321a443474684af0202332601692e498ff304481d8c1d087a31fc00991a898ff110c21e86690cd6198c4f78c7f13d1304681d80d11821331e334866b13dd32ce251849b0e0a2aa4170867513d5304662e903b1c36304405f8ec69823319c60e8cb310ea3042659cc5d0946126c8fc88f929061e647ac4c1198ba2e74782843d18223cca63fc75b0e9531ceaa98eb71d193076633904b051a31745ce903b017e2e2417782e501a229544f68a1718e609247828ec71c3612bc0188a6909a22a540d581b32ab90926113834f18ce412c1468b9d1d6e21fc8fc88f90492367c6d08f5d24ae547c0728b8484930a3475b888311e221fc8fc822707ca0d3c81d8145183a33246638e1f095e014446794cd116a506c1244c1d851a3adc44188f10026406c60e941b05563eaa639cc5d173a10f48868f331d1a00b4a654c67851a10fc62e8f3f087a464c01a8b9d222e412c0a2809d110623c4633903a98db08bc32f4c67817e10fc21e919318ba3cfc009901b28360aac8a44c6587820a223e2ca33135a04741c887c5143d317ecbb821a98bb032c81d4c55973a405a61cca9f13d219d45504c37805e55721c7cc3713f60e3c50f4c3787120e1c4fb41a98352069c5274c31a7724cf2616c6d70db24ee49574c0b8946126c6054c258ce2112a60ed4dd2816199c8eb4c1989460abccbc4c0babf237f25f5ca610a4214bc5eeca5f2cb2265a5dcc43f20c92eb6297853117f12e76069903a92871a8cbe5894294f729cc53d8b01888210fc299852713322e34538497d887a13f24bac7610c69258e28585c71501252e27795d2927310f482c48db895e52f208ec9ad14660e6452c400d801a002444c91f90239084e12389748407080c109802891930cb49684535aa0a14d2463c03d0a9e4bb4c528458917b2eb41c3839f1739217e2a6946c8f43151c21e84f909ee4dba3c0c7292e390ef6012812f077a04d238fc37b054a571a367c6a709761c1a254c2ab0db10f8630e862f0c6218944b18d70823b05ac08e4305860a0374b0b42198a325afc28d40cd819a1b4c36795cf04321f7400a84b7193a1e041f040cd8c4a18c4066803b091d11b6b8a8f3687c311e43bc98f0843300fc31282191db6086431886250bfa4bac23686250d9e12a4834421988da006c06684cd0bfa1b4c36783e12b9e129c10c91d7007e1c7c42f8d5d0f41217ec94879f81a640c238fc6cf0036))) (q (ReplayFast.packedGroup 6 0x317c11e89e7196537f67fd8c5f04920dd46fe89391bce20e46b282cb088610f4013801b2eb21d6c6f2cde50c693fee62f82491bfa32ce49c8de710724932632c027003632cc111493992720d8449c8c5f079a0dd416582491ff649ec2c08765253231927fdc4a3004e4b9249ccd65049224e45ce893918be0f341ba82490b02232e6bb88cb152935de4218841155d31966328a9b10522a5a632c841105e2ada49ccc651272279e1ba83cd0b02317c1248d7713cd3bae559882f1529279e4f6884313cd37f63ba83cd08861104608d62f064e482249ccc650eb20dd41e68581127217f462f82cb049210f460887391b561fac1e98e1e98231d643ba8443087a1104b17933d09ea1e8c60881f7226e0e1c51d882f148d319649c8c65145e29b46fe923513e137f662f83470596092421e81f7228a37f4812868715622aac387926c9bfb09243898ab098cb24e462f824918ca20e421e8eea98cb317c124883925b524e662f83cd06ea0b2c1248939088610f42c08c6506de2a3c4208aa098cb4a745478843153d24e662f824912722a8c41c8a9e9273092421e82cb0866359462f929d1272379262fcd6505960924221843d18be319431e84330ec237f2632cd6514a2317c1e683751aca0b2c124843d14aa319452c8b9d0d7e45147fd89dd03ee07d450f92ad13f53fee6b292eb247531962518443004e11042c08a4f105620f452d8a570eb213d4939925698bf0dd4013801b18be31947fd83d107a6088a632c43d049235946328a59059641543da903c9ff7359462f8249173a3feca38926a9ff7009c00d895927f931961e683751aca0b2c1248581149e2954415883d14b613d452b4c5f879a0dd46b282cb0492317c63285810ec21fac527879d19c3296c4158a5498cb359416582491bfa296421e90550f6a110c8bf86350eb61dfc52b4c5f86ea317c1e982a91aca0b2c124843d14aa37f48ad4c5f86ea35942518c5f18ca0ee49bc4c658492009c00d821b250a2e7262fc4a307824de21e6c37518be128c6b283cd18ca29621e6cd650596092421e8ce1079a10cc5288ffb2edd0f3621e8249059633849688bc71aca49bc94e8a5125d627740fb81f507994bae3498a48879b27ec1e68a1e99c349bc12482cb087a2f1c3d784a3004e3384972c3cd32ed33866b28a55059610f4013801b24d6456c1548ce1044549ae1248027003637f452486930441317e1ba843d04920b2c9358bc718be0f34937829d087a092416592d110724a7454f8a2b03ee4b6e92689eca5a345143d99140a49b48d45344d55888210fc6aa4c5f849220e41658c5f24de4a745038a9f0d8a493262fc43d04920b2c5e384a3004e006c62f843d04920b2c5e384a3004e006c937928532ee088a937c2490f5e49ba935c4a324d60dd4632c2cb0fde0f4c0138c64a4d749ac93d52bb8ed218f293dc24924df35945ce526b86ea49ac9378de724f64ab61e69666a4f7379c93d8a2f05964a7455189f103ee4ab295cc75d09f54ab621e901ca53b110c21e929c9bcf0b2c221843d255a1d6c6f38634a55b009c00d9471044249ee91a8a6ca4df49ac165843d004e006c505926f24f62a8c111821f12b2096455886c122b149ee013801b250a51c410d526f86ea0b2c221843d24f649bc94ec75b0c7949ee251802732ee599a937d26b1546282c165843d145e07e48a286c1156149ae1ba82cb0946009c3f787590fd21e8c92bc3d30511493621e905486eb35941658249135a493492b89bd06ea20ec41789bf13821d643ce87e886eb0dd44d4925728e226f21bac9b524ae26f49268d65135a0b2c21e8441068e49ac4df87ef0eb20e1428187e92b4226c43d189c10eae0c2c4d58375118549ae92682cb049210f484052658f66413a92bcd65135a495c124524d9aca26b4124924d137a495e41f89baa49b35944d68249249a26d442189baa49b35944d6924d25b6263c2be89b10942110421f8d37065a146c29289b2a49b0924250843d088226fc2c58835137a49263ae8500a44f2abc559881d156147ae54a8aaf0a5a29e28f4c827155d46d63b18500a35329e429789a2a32712843ae9934a293353cb174d658946009c8a4828505d635928a4c2f11ac90f1e1e39226a253128c24d82d187ee0b4287ec0272755434e1b383fb2b6e204a84bc6bf140142068278ffb8f6641527acc01b05e202927abc4a32d813cfe2d8927e9e6b1c4c5038c39953e1b145584c01980230e2794d2b91da53c9e1da8288875f0ebc14440e1939626d451d80e113393bde0ed84309dd728ac0fb901c9c3f5cd40f981f5144d37f6524868d1739379e3468a6c9bcb2e743468a689b9b0f3cbea4da18a462a026cfd273051135de1b592089a631d8c6984d71977229526b3c82915650b2e1658d65887a40b26aec40724d535562d485169a972aa43378a9c998f076c612466d998e19b45574ced8cc6199c4f64ceb8eee1e7499e455f8abe26d2672c43d087e37343218ddc98ff2ad41d18a5698cf10f421f917b0c864602605c75b0c750b2e6c38249059631fc14d95c51816319c24d98f0981710fc2218657087a37346eb8c0b1bb93386013801b12b232ce942821a8cdb19b44f64c7f98ce0b2c251843d093610fcafc8ce119663754a39890f18fe50c2670c4a30f1132ce24d8d4b0936128cafc8c6705960924221843f1966) (q (ReplayFast.packedGroup 6 0x53650989e91402289c08ec349058103a61248a61055a038408b83670492093408e992d19a20fec3ba84a30942110424d843f029a48c45c6878d0d0e1c94c9788130b761c1407482ce829b045c1b3983501c20924126811d07f610b4013801b029a0c244ac83c30d261a3410f83608613289441b8a2a829b0c1c070811706ce0924126811d325a1dd41fd842d055a334460c84a10b0a053454a830917821ecc4da995d06ee319494e902703f22a3a184d06b0d7e1c4c547868d20d1053641b91a8822f0dd4124814d06ea134452440e186ea03841248117029b293c41b8a54822f03841ba8117079e093452d8d55149a075c5258525132503860ed8117049a1284220849b087e038419c833107f60fe41fa830908322a6c52389d30b7e1d7c28f8a31151a0e4cc5140e1829a045c1b3842b0946128401380e105120ecc2c4830c86ef27fc41b8a06861b128c01383af09461b64124811718ca4a748c9830d106e281c4dd8a9f178258f2186ca95136a2a3c5e086bf20d503860a6811706ce10ac1e49193094216241d88249049a04741c2819f038622943c68725325e163c1868a3b0f2e0382186c025094204cc41b99b5148229e494f89cc829b0924126811d0836045c1b3814d2b6e65820a6c4a321fa0b8c64f8249049a0474013950905e24eaa08ecab3106e2a6a08bc249061a20cc12683750f6a296c527811724fe16a4526852b03ae264a08bc249061a20cc1ba87b5149e07141ba87b504920c344198a4f033e07441ba89c514661e5c21e89ad023a0ddc08b88d9113e05342ad856509fa292a3daccc7049118461058432861b09241ba8cc714ad0c2625184a106760fd4c9942f7887a11044af424d849a09243fa9227104a207c55a424d8492009c00d882310420f3c17b9471061228bc3ab9231308a19841268a6c8613092441083cf05ee1d3c40f8823004e006c91898450cc229a4126d2350d0e088412642f794fa207c53c424d849209345518ab1145e27c4555834903ee1b944b08937118a0c32126c7f50936128c380876f103e1e545158a9f13da2a9c17b834903ee17c4114824d2cb22a1c26b8873118624bc18487b50c210936515834905ee1dbc4d19843049a40a446187f901fe233a410c939103e208454a4939956220ac54c482386ea092452c881f14a9177e9398a4486eb0dd412485df09a229b21e7c43d088249221bac375049220e42688a6887234a0c38243758bbe09221b6c43d088215fc95c42cb887a11043b58502855b092421e82cb06ea04dc1c882ad06da273c82a83cf24ca2ae21e7c39104920db449c843d06ea04dc4e783cf1aca208c517839d207a0f641bd8c5e92730dd409b839106da273c6b282cb049210f48408a5886db0ab46b2824906da24e44f3c9e719c10db652183910eea110c2208c1106da0e443ac8375026e0b2c250843d004a1fac3d18133207a3fcc09d9008973b40f47f9813f1da524e61568d6504920efe4f38a4e86db17a452142ad879e35941b682ad14b20e441ba813705960924221843d0882273c5e383d924e61d745258565209d0db61c88375026e0b2c25087590f3a33ac3f483271a6d0ab61c88375026e0b2c250843d12720db42c582ad06ea04dc1e7839112720db4250858b087a28bc53e839d207a413c2b08a99077e317a49cc93906ea04dc1c889cf059610f4156c2ad20a9273e250843d088249242c542ad84920dd41d283cf026e3594165843d230635dc1ef992b055a49c249cc375026e0f3c0128d65087a269c51781ad073a40f480483d924fe5b2496f8c5e8bbf177c55888431531177e41c883b15290f3ea3883919aca09241c88b9c877f128401281331e7e04ba1c8cd6504920efc1c882ff0eca33ac5dc8d6705fe1d946758375026e359416582490036296c4138a4f0bbe02941e787ef25ce15f44c985311495177e6b2824905fe1d946758a5b104e293c0128375026e128416583cd026610f4220843f1e524ad449c857d0bbe264c52585170a4a293227dc763087a110427d43919aca273c50f8391087a13f452585310a46264cb2c8a4c872309246b283751bca0e446b84de5887a353a1c8c79d0eee04dc2508443087a1104012962f267a1d8c2c391f3207a04bc1c8938f1465273e124843d088220a48da89cf148535de1ba81370942009462f81332d9249fa521c2cb0fde0dd409b843d0036290c16587ef06ea04dc25080252b79317e21e81370036290eb238f28939f0dd409b8249094210f42c389cf207a10341ce838b201228c450e85df24fd273e221843d088235448a443bf86ea3594221843d0882295c1df8a43145a0e746a88d4f139d290e1ba8d6514ae0b2c221843d08820bfc1e68a43071635444e7d62f207924e63b282ff088610f422092e71aa258ba1e6c7650f460eec3f543bf85961fbc12483751aca295c6bb8137094210f400d8025155e2ee48f9812f079a3ca41df80a4879b10f48278137094200940998a431fe6648c08b81c5139d0dd649c8c5f079a0dd46b282491bca2e7441f88410b022a526f2c93918be0f341ba82491bca16046bbcd77152d379649c927a9967110c21e96e0927337f462f83cd06ea0b2c12489390b0213d44f3ceeb108620b454d493993ce24e462f8d6505960924221843d004e006c65982211bce1d6c41c8de4996737f46a949e78492) (ReplayFast.packedGroup 6 0x7b4bbc468f932e14c453543c794d2198434a8a710dbe1c5210ac249107e292417981db06c64a22074c0e914de213407090d314d903a60de836b01d229b4429920881d306f40748a6914ca1b943d780e1103e1a3c42c8a6314921afc33183e9130e56620deca6913c206f453583c714da038440d8859109a2924537879507d208546d7875194ca19ac38b4215837a29ac1e38a6d01c22164524884d14de0fa43ca89e114d20d3c40d8215036223844bf92e90ffa284437289c514c9085653489e1078e29b40de8a6b01c22164524884d14de1e541f487511442198440d83850746599c4fe82150d32271449c8a108ea30d3c3a8839f250206c21e3c1bd14d629a4251802710a609248698a6f105a29240ed8367300653cc14541bd93c229a4013801b0efa19d40de869f14c625445368969049220fc4128a4914de076c1fd83c71442359e11098d692d329a440d88492d1e29bc6d789651ace29924a8ca6314d219d441895f70d7e0e864b689530e3106f64f08a691bf60e840de8a4912a2215c4b495f714d937ee534824901c220945368a6f0ec213566688cea837b29a44f0867509421104012843f10360e8452481db10ae21445368a6f2bee25944bf92e914220bac1fb85e10a2e297c3d489fd1bf6271c05a84d5032a62c40de97129bf70fcc2cd96208f531b0c38c43a1903627841ab8a690cea110c2208cd10f5229b43b0884914de0fa487e896f2516103c6fd99730e821f2c1c28761225228846a583a113fa0e2451a4dfb94d2128c24d87792bf22f346fd86e514c944a61c28761070e0e6c51a89fd0da60e8287ec76d0e9234c452e47a988120d5c3be8a69088611043d795f7185a21744b3896f118a4a2c4e78a350f5249cc4fd8767144229741cf830a97bb148c2988bdca1a71d6484bcceb21030c9cb2b468b888610fc345506b85fe1d943a049f9873627e27accf5914f53fee3ce87592855295e07a84fb133124be52685211495232e4658a4f14ae20f452a43bf925e0efa6d0c99b14f659646d04f59952e14845444da18a5a3682773c44308821f3477387409e7f1d1c332876c9e6b31a44d84eeb865e0cec2144ee7894200943d187cb02663b9a415ceeb1056209454b4eeba3d22a52698c43d088234c25cbc84b172d37f63b18dfc9c3f1d8c6754dfd887a11042c185029bcf28ac0f98a069bcb209441e8a9a9b5f110c21f8aa10cad28066d78a01156536be37486ef154d35de19f833332e5274654885271509147e2c785950b22274428f8a8a9ae335c494390549ae3181c30691749acf24d437289609acb29f435f8a789a97085461c4c5f98be26fa67cc4a30daa545436c41d983b24812670c2292ec9331e01a9490995b2ac4515839f14a9327e33689eb154e19d45544c65977207dc51586bf145d2ee64f886bf13d92a86251801b0042126c012843f336666ac3804a738d1a262a513c0e11036110c21f8bb90d7e2a8451381990cc24adc5394bb9888610fc5158aaf0332198495b8bb898bf009c00d8021004a646435f89ba9873110c21e92ba93f7110c22082ff300d27de4fd839f13ed30b63ba877710b9302e5398aaf177329cc5538665153d29ce6a586630cd22a82347c68f177129c6221843f18d91a2e117868b0cb52696196833d04d9266e53d899b0a6214bc54b499b933a23644d2499994e2266c605899894e329c4605852914e529c6540852f14e1309607a8c11984a30445408533151130964ce89a50a4e266a07ac4a10882126c21f85170a3603d42df451f888210fc07a851e983301ac2474c118a5614a454b4c0b8a4a14844ce4bc787fa58221bac37501c22962126c0e1049a2ae25dcc4a3088610f44c5875b04161b6431a4b0194c2282c84b8a0694c330e4522c6c30d822a8a521c3e311d12896070881b14d628d45108393327d28562c98a8c94031b9c55649e78dca28524e7c34f07c60e340d849c58cc2038440d8443087e301c34086df14c664543fe49b587c60e3420749ad953e19ac54e498b888610f4605493987e2636a49bc4a52ae524be2e289e691b314b4580400d8272003238fc6ad0e3d1d5e35599a486171d5c18548cf8882655a461c67532d9227e0b48cf890e70abcb3048238bba59ba410c05d2dcd0b0620482c08ff320b465647b5897263f23afc035089516d6159944c8acb0ba4b5d44d98912668220dc4e10b69019e260806688330fecbbd439199a236ba070c7af01c10dde016898a86c312bcc50430d854a1362184c4c12fc101e60a88078859f2f349cd42c1ae0261b20fac13d2bfd074e2ee92c2829b10dcbb540e9888610fcc6e40e1849203840748c24823b128c013811681d3134407080e914d5045e178828481d309244188a6881c3045c1b3877501c20934221843f01d230b42168331066e0fec1fa9129267a51c45188a470cbe1d0c3ad839314de48d40a640e981d2134408e41cd9c3e27a44ec81f913a9053655989f3155a2a9451886bf069207dc0e6411d849a29bc1c280e9022e0d9c3ba80e1055a09241fd992d19a23064179814d1eb2028c0e9980318ca4a7408e8f35204e181c531414d81c2045c1b3992d05e61dd41568cd118320e14251849b087e02fcc0182f1246219848698391055a51c400d8027043e053208ec9fd1422278408e8a20829b053453489fd2036278435f81f51e25)))) (q (q (ReplayFast.packedGroup 6 0x110c21f8c0b256e30020ddc3bf010e13440dd8763049113ee5478a5114ea06ccbd04249888210fc6d08a7b13362a5c2908b8d151106ee1df808709a2110421f81bb078e33ac19a851b049212346428c108493110421f83350a36128c250843d09f506ee0dd83bf010e134425184a1087a212c07a824909f7516c0448c1084930efc04384d10376212c07a824909ab37f46d08f5884930efc043848d049213440dd884b01ea13546088c05075a0cd41a0868f1dce032c99b44d581ea0ef44de8527136509261df808709a206ec42580f503aa30420ddc3bf010e1344124852309aa06ec1df808709a2092446585230ec61f947fb81cf172e266a0ddc3bf010e134412488cb0376128c01387ef2c223c9a20ac443087a25d21dfd6770eb2425c20a8249060e0efa20ac4150eea110c2208cd10f9910564d48853103610540dd84f510564cfc3c984fb2056128401289c702661d6424d84d30946295c91b86610d0e1c041f689ab136e27043728950925f24bc52749c194b60e2c52349b794aa0e2c52049ab94a60e2c51f4951a2da050c85243ed938226ac4dd83ed137113ee3ac89a910a6126c26995b5105613ec0dd84f501ea18d420a89c712a2563c4cc49518376128c0138951051120ae3ac81bb1352214c24d84d30c6a10544e3877500361f2c4bf834b064e1e3c349974f105625440e6838f1b5120ae3ac89a910a6128421e844110551c5e3468086882b272490481bb19a225fc4e484150f2602fc06580d301a213d44e387590942126c40d88530f96134c31a901b0f1e03d433086870b7226dc09b89d313ee27bc54a8a3b15220fb61f6871693ef10fc7ae8eff1df6356477e49ef8b9e384c76098571e81274e07a8a9b14fe148454649b7903625fc3c989c70eb21dd477389c1135626ec4db89b907da638a20ac4152411272606889a90946128421e849b10a61e1ca2d84d2935306ec27a8249060e26a20ddc1bb060f134404341bb93921e740dd908112fd06ee0dd824913921ddc25184a10886126c01288cb19a2387c08e939332de0c1c06481cf038604bc8f58c69077a20f44de41bb93921e743bb834b0886110442587db0faa65cc93984fb13a60e3cb9581bb1272292a4e9c7db13921ddc42387dd32e613ec6e484ef14f527264e487c913a633444bf49d38936272426987db094211041e389d3091a03d427d85b919a265cc1a091e7074d274e4e483c71aee126c26987dd1b5e274ccb983271396327c6b149d39b5e0f1c24d84d309421dec1a0832f2616272c64f8df3074a070c77580bf32d5272e04582f304d9272612485231352092231ac443087a1a3431a49c786021e8c4bf431d863a057a4d4d677077d265e17a82cd180d261e7f7902b028640c24bfc7750eb24cf24b4c3cb17110e3e1c78a3313f228721b7c443087a0dba4a8c01b07a6028c60a4939927226a41c58a1c92730e741c389aa905714042c343a398ba2a7a0ddc777094200941e980a328d205940b381bb039e3fec09a88cb060265cc124439b8942126c40285b884570e6c52c822b143d0e6e1d18a2f0736282a1d1c3a313ed1ff62198cb32e111f060a998168e2b0e7418542f785ee2ad2347c44308820cd41a087cc8b2b0734812452390562adc6f28ab2882b1f2c27d43c79196218c12443a587422a6c50a89d287430e844e5859113910e862ca859b15010e7e4f7993f13b10e26250849b01ea16e21b4cbb913d10d6677b83748697110c220906a860f128c5c486d70fdd0bde55786c3141108ae18383a913ed0856651828484170ba414241bd894206f2102c74506a610543b641bd8ece64d208ec76119d5045e175811681d30bac08e4087810e126c2694087837a03a45358087040a0d4c1ac834d1492265c51082f72f1e2974076852314bd08165358a6914de2094124820b040a292417981db10ae0d8c53687450f2a1db44b2896712fe248c9748a1107ee10a41c287c10d8627f4cdd83b1144908165358a6914de2094124820b0946102442e90fd12ca25bc49a928b042a0e141a58a3506021e8c1028a2106ba59e41b482e9279d08161a58a350f460e1453784a3004e006c010849b004a0e741cd8b8313fa160413982050e0e28445318a71045629921b4ca6914d6082c22184410eca0d74b3c8741041e0d0419d8eef1b850d2e1c38389144267244fe421587d22094207408794d206f40748a6b0416085440d884910a229b4524874506a61db44b3896f118a4a2c1d083a5010e0d741b48a21132e0e7c1a543a5804e006c010802503a207145c189c7074a21c21d0c2ef05d227f450883a33381082e221843f0cc219a495b8a64810f29a40de80e914d6128c221849b087e1a3c043820b256e4914532822d0cd21c1450886e722ed082e3478a69037a03a45358215109229b44288a490e8a0d4c40d86610eda0f1c1d086c313fa082cb2143c794d61d141a986610eda25b44a983c714d11a3e0748a6b14d206f410a885114920d4c4248a6d0e8a206c3478a5d0e2a19843b6896d12a61ff41e3ca630d7e0f1a3fec0e914d629a40de8215109229b43a2885114920d4c40d86610eda25bc945844308821d9c93989b514691c56536874514d2128c221843d087e4adc53286690eda25944b6893512661c545318767248e18ec10586d88e2b10fc22192b714ca1afcb4891e11422) (q (ReplayFast.packedGroup 6 0x10f42ca83758116516a0ecd95913f506a6220843f03b22e340d48991133a06ac4c9436d839216221b4d813071d0c1e0a38c1c85f3280450b8a0113ce286a070c0e114ba0be40708a5d17d629a404382ad103621644268853149229bc53683e90f2a0c1c92e89e10ea21a046d74307810e0ab44298a6d109a29bc3ca885914920fa453484a3087a126c36a8a630d7e0c1c8d38369138a284438386e923550da65378a69010e128c21e849b14ca1c04190c6e523550c1e53486610cc636bc53242f997ba29aa0ddc087055a10f422087630a061f2c99e41798ffa269a08bd18f0a164682072c6e51bb903864be8087055a126cb674087860e039408b81bb01c20dd421f808710ca5a1c045869318de13ea072c117037603841ba8443088210fc38b88dd0f060394183886124e605e45c683c5125e0d3c17c8a8715162a0c5218a3885f306ec07083750e2e23743c18c2d06d20394183817919a24cf43c9843f08822e341e2892f08862184939866110360be438c894f12ae248c94583210a4213bc27987bf15310c8653e89cf146d0be61b68a7882f303840dd8375060e218438b88dd0f0630b4220843f19a24cf44028517078a2662072c307037627c408b89e90e9a03944e180e113ba27b438b837511ba1e0c40d8443087a110404388610d0e49cc0ec89eb13b627943b885f105f21e5c1c6969512f6241c26b83e281cb1c5c0dd80e106ea23743c1843d088205e419080e507c714044f1432182f203841e28a4a81cb0d3c1f180e50642110c0dd80e106ea1c5c46e878308820c1c4309273010e1a1c1b48c2d1036334499e879309da0be42c9838d082626d43a6967e88270f9c08b81bb01c20dd440d8a8f08262a722c9c3e7037603841ba881b15562a64209c1ab082513b61f380e50946045c0dd86d501c20dd440d8a3b147e06ac2c98df508250f8e38b81bb01c20dd446e8441087e0c8428b84430f060c1c4309273022e2a1c5268a8b13ca2a0c51c83e7069e23a2190c0e103760dd4183886102d21c5c46e8783185a1284220849b087e16ec0bec8050a360cd499e417987c605e40dd80e106ea23744268441087e05f42f0851682fb13cc27684ef06d2237438b8661022e06ec070837510362a1c5458a83151a1dbc3ca80870f7e1a1c4bd8a850dca0c820bcc3e309d205a41b48717037603841ba88dd0f06128c08b86d5185a206c25084430882009421f808710c216143439273026a13bc6f78ded218e4cf44028517238229344f28a8502f205b40be841287c713bc2748169060e141c1b481bb0946045c36a84a1093610fc2c285bb2362142c8e0436d8a422a521b4c369078a10fc2208b8d06da0c1c08b8a751506148454743c58e2e06ec070837511ba1e0c1e2436d86da06ec1b48d650376128404384d10b0a03ec08b8a61087a042c61380bd0192157c0899875020e38ba1b6c3690112021a1b4c1bb0e2e03841ba88dd0f0630b4220843f06d2145c28d8335267a20142f0886086d30da446e8717022e177c1f1836d0452267c35f89a91539267e46e871713522a9a1f1c11701c2295435f8a5086db177c1b481bb01c20dd438b88dd0f06045c221844106da0fa41f189a30d7e2a949398a3c86d3045c0dd836886db045c2ef87fd022e0db45418529010e1344547436d91ba1c5c33081bb01c20dd440d860d0d7e49f454381b3035a149454a899f06da35922efc117037603841ba871711ba1e0c330881b14b227c44d38aa3151626ac2ef860d0a52149493e8a9914fa06b41b689be8bbf110c22083e907c6177c55c49ab837627c446e871704522aac4d4c687010d268e221844107d20f8c55992731481267e08b81bb18bd0ef61de8ced154e19c44f54717822e10f4013801b08822374b328221249213ee25184a1087a021ca2d80d10112033c268811703761b5427d97cb206d13ee0dd84a10b0a045c07084fb133d045e08b871711bb06ec07088dd06e9262e4f68ce1154d045e0dd80e106ea045c4c588dd810e0f3e2688864859707cc514424d80aa24aa08bc087037603841ba84d110ca1d6c1f0863481d312842c4897c81c306ec18380e9094210f4070858909f9038625181bb01d20f3c3b386d5060e045c12680e10596216c1fd80270a3e2374013851f039e128cc3e843f082220ac4c7d2c11821147e0e7801b05e20f2405182ed18290f3e07483c5887a110428042cb879e03a2126c30701d206ec25184a1004e006c24d8a99049a2ad43ae83671562021cc1a95e52d0e213c3c78117155627c407a8ab90b721c043468a2f0442147c3728aa303ee4532126c1bb060e2a64220843f05962a2c5c6824c85970c1c0dd85271531093629989a683b3110421f85b70a2d045e25083c50b120b2a074c1bb049a0fec08b80e9131e21440ec8d5501c22a2c55a852b134d263e08b899b1836021a452c3c930251ff64d186bf133d0d6601388dc822f09340dd84a3004e045c42780e114fa0d9c1fd8359114a263a2cac43d0ff9158621e9709086616522afc55f14fa26fc2b08a988abf2f042af89b0931f269c2978a9892a3128c17886d8849b0c1c1268086919726f44c78531136120ae19693608d1f00d476645238d1a1b521dec9ad13d109360dd84a10b0a093460680f51331093612684a1004a03240ea8423039e070c0978c691e6a263c29783bc877f) (ReplayFast.packedGroup 6 0xd5c11498d8840f066435c8443087a081c31e8767049703842688248840f19b40cc80e503da081c5048a0b13aa57dc114835712da22e4125420781c2021c15684d110ca081c21183c9181a099a103c087055a0384268885b10ca0fec21f8411040e20ac133898f05db12842c288a484cf038426881bd1335081e07084d1010e128421e80250192070c0e7812f173a06f446541998c8208ac0cc8267040e1a5c1a9420796021ae40708087055a022c177820731aa0ae426880c905da2192103cb01040e2c0435c80e1010e0ab4250843d004a134442d886507f6147c17680c9038604bc5ce8c5e86a72c0404382ad087a455c1cf8d2a84cf0664043843d04ce0d4c6e284d486a7099c1ae819904561ae432080e1010e0ab4251843d0936134454f835310961c046ed84d486a717c45578747078a03945038087055a206c52a83c706a61e7479f834b12ca25b4515893512660e744b08613137627b40f691de84cf0d740cc822b0d7203943208087055a206c21e8aaf153e281c2f8874704ce1a5c4f68dd5073e5a3c4b689330c2607b41d1967b0eca33ac1e342678e8e1b7c04382ad1036128cce48a2b069a543c4b6896712de24cc462928b0c2607b48ef89bb04ce0be4bf484191c3e295438a8a7884cf03840458087055a206c13382730aca26dc52a887113990d7635c80e1010e10f41ae86e50dce0ea46d9839108290ea61158641004e006c27682e505e20bbc5098a1b07521a5c4eb879d0696359c50744ed845603943208a0d13ea1ddc3ce82e906961a5c2b0437581c2128c250843d06e90d76320822b03320d7426ac0e1078a10562688413837609221d7c02d2d590d760708087055a128c21e801b0882126c21f82ff06020cd419383331baa376c1d78dc50d2e1344246870104ca146c425973909aa24e43e2419986ba06621e7cc9b04910f1604384a3087a126c66543af810e128c21e849b1baa376c34b82e90e090d7604382ad088611041ae84210752361c3e643a981c2021c15684d12f6d0d7604382ad088610f42208db307221f320ccc641045606640f6820b810e0ab4250843d004a2c04105835d073e21941e484230266162488490b5232e04f462f439f89a203821aec0e1010e0d74156420b9602038404382ad04160d761d883ce84171a5c070808b0946009c0ec8267051507660708087079e0ab20ccc3850456190407084a3004e2c040ec90250d2e0bbc045819906ba0edc132822d0515066604382ad103606620eccb01070a08ac3208087055a206c0ec8697040e06665138ab5033228ba0eccb010552021c21e915681cb0a3407281d90416298417bc43d010e4152105c0e504560a340ec864103e61a5c17b828d010e128c21e80270416456217bc28d0946009c1cf82f706020a2217bc28d0946009c10582f6873f0a3404384a3087a009c00d822304b236cc1cbd3b906950bde04382ad088610f42208db322561f34148902a8457190460541f3810e0ab4221843d0882375c6ea91a70f9a45fc14a915701963cc20ecc4a30dad039614684a303b21b640ec80e5047a0a3404382ad087a006c22087c903e619b435d86251bae585a0f9c087055a1f743e4828d094610f4220849b2b8a60a4957811d065e57e46ee8dad2cf207cc6f386e514610766072823d051a08acb8482f7072e0e7c0ec828d010e0ab42518027075e30b21cfc28d0946009cbea42f7873e0a34072823d0642190404382ad0946110c21e844109362abc17b811d0e022adc3728ddd0f9a460217bc087087a0bdc82a439f84560a34072823d064216540708087055a10f41c28397155e0e7c63f82f71bb24564c5382eb23561b9c50c439f851a0e141cb8aaf01ca08f411597090642190404384a3087a009c24d811d0e022adc3728ddd277227ea1cbc28d01ca08f42ca822b0c525c240f68321078a08a404382ad10360d5c12588b5117624d44b7876d0e3a1d243a28647072e04741cf8a790dca29fa1cfd6931a6230921cbc28d0946110c013844115621b946cf8ab884570a341e280e50452021c156881b0946110c21e802706de18f461c874307525a344b688b9072e08ac14282eb010e10f4bb2829122b10e5e1d4839f072d0ea61468087087a0bdc5d08a2c873f021c156881b337e5a34517896d12a61ea21cbc087055a206c55799bd14550c86221843d00361cac35d863c81cb0a3407080870946110c21e801b0826039420a83210e563754c9886910d750c8607284150826038404382ad087a0c8434884d110ca0bcc8ab432181ca104c04382ad10360c841cb8c39073d0e5e4f6841513e21b0c1909047010e10f46ec828d03b25c22190c087087a27b420a89f10d863764146859501c20ab4221844107520e5c4ec89db0ed230e493998a7064227ca20ac28d0c82038404384a3087a009c00d849b082a0dbc3b086910d7627b408e870113e61b946ee8c3081cb104c14680e1010e0ab4251843d0db203943488dd51bae65ca072c4a3051a1b64c1489ed0c82021c15684a3087a126c08e99730e0203944f944d7810e0ab43ee843d1b8a371ccb94413851a0f141f1c661010e0ab42518443087a110424d866d0db257143b087dd041e0f8cafc8aa132e6212c939838f1b890f8e04382ad0fba35dc33080e119ca319ccb98301064e272c1c743c58cc20a3407084a30942))) (q (ReplayFast.packedGroup 6 0x2a0c54285c70d7e17c43df860f11be25ea00dc117010e10f400d843f05fe372cba78dd11b56142c0de417d81ea00843ba8087055a0e6c6c3933c81eb00843ba8087055a110421f851702fa03d20ccc1170042038404382ad09461284221843d088210fca2d80cf0332145c07a851b100e213c196865703521e3c884875b0779066621e8021033211049248998822f0084070843d087e022c349848e804f0094010877501c2021c15684a3087a009c00d843f0d1a1e0c36a8221267a0e6c08b9145227e450c28581c1950e2a2c35f8a82822f021c15680210eea1e0c99e839b01c21a3421e8441037a140408b41bd94462a0c0fb89e4822f128c01286d5010e10f421f81bb18ca045a0ddca8f0a4229d2012c02101c2021c15684a3087a006c24d884710aa214c3ac80e9071203d4ada81bd0d0e1c0401282ff06620ccc6ed974f1ba20be46d583a5039a02d417282de804b008407081bd0d0e198404382ad10a6211c07a8389138e21543ba881b0942110c21e8441004a25fc3e681bb0f261f2c4cc81c105f256ac1d28135232a42cc821814307da58ec0e483688383021c15680210946211c24d80e1037a1a1c380885301ea0e2421e843f233646444b191a2837b021c156802110a6211c07a87590eea06643c78999064e06ea0ccc0e10946128421e808928b503a60108759138e1dd40708087055a18d43e484d70da60d2c1c740e5952a2a6435f8a8e8043039401081d881cb008407480e509ae066452981bd05fe0c045148387147d06f60728199073e2a440748087055a1f54250843d093665cc675877b26162ab454285911ba506660748087055a1f6c070877932e61344115402181d2021c156802110ae1f6c0cc87790379066604382ad0042212c07487db10ae066417582f904560f14cb94199810e0ab4010884b01ca2ab407487dd0fb6215c0cc81bd845665ca0ccc087094210f424d877b26163bac6e981c30741008607480e1094625440f986d90daa082c10a81bd0042066464f402183e6128c0748087055a1b5410582150db221443bb84a1088610f400d8021004a10fc32b99ab10060ccc99e82070b0a07042af904e837b07cc25180e9010e0ab436a820b042a1b6442887770942110c21e843f1baa06f432b8803267a081c2c291970abe07060e782ec837b03a404382ad03e6082c25186d910a203942218441155628a40de83ab072626e451f81cf24e6081c17641bd81ca2aa404382ad103603a40f9820b1452543c4b38923155621445488aa709461b5410a86d90d7210f40e0917f14ee0f240de421581d21ae407280e1010e0ab440d844308821984310868324e62aa45558a29147e1e5c1c9950684170d6c25186d9078633e20f9c0e1010e0d5c15640e981ca038407481f304161a443458aa714062a7436082f6841707cc07480e501c2009c00d820b0d060c8455389eb140608543618aab06de086c95180e904160c8407281f301c21a0c5018aa713d6085436183531555085607086831406021c15684a3087a009c21f8dd9231e456410a98a7235612b405f8fc900aa5764481889527e10856043843d18720b2c8a2420b83e603a404384a3088610f424d843f0d2e082c580918f042a3d5c603946705ba3f2210ac4a30886009c21f8214841703a40f99559004e128c1cb80e90036009c10f81cd03e61a5c221843f0416265c07484a306b1082e043843d225507ce0748087055a110c21e843f06ea1654600824b03e6375c2b08b010cae36bc401834a83e703940748a03154e0efc12581f3148903a60708443087a1344074848d0112082c923899a841703a406880e101120314246808b09a2021c221843d003630041258dd71baa099c1248c11160e30540dd95b1041503a621f80e9087a08a2074c0e106161de42688087055a10f4341834d0722099c12481bb10b621941fd851f01d10d360708087055a134421e844105e221948da82488617038426880e515522a44220843f13a214cc5c689a084cf10f4220895f0491092e043843d077e469a115c43d079d08a624780e0823b00b496e40e581ca08a408e80e1010e0ab421e84411a9e414c6a899731b22134425186d50c42021c15684a1087a110443281cf305e2292072c087087a039482a42298456198407083e30cda0bbc0ccc08b272904760728087055a128c21e8d4f1aa24154cb981990239081e25187630ece1b520ccc087055a0384268808903321f243ea8c8518365edc99e419981c2134425186d5037a092a08ec2670da903960cc86b901ca021c156881b088610f408e8aaf140e352c515834d040e19b4a878967118a08a41b7863d0ece29e41858ab114560e1465683ab05e247744dd42298c821ae40cc811d155e03945038d4b040e19b45158087055a206ca87896d117208a21abc4d110b508a60f6898a840f038421e86910c2104760cc80e1087a10fc08e86910116123a08ec1990c82038404384a3087a126c103822906ae0474380835d05f213441e28ddb0825047621e839102390d7607084d1078e03d41e583f7082230421abc1990d72081c07280e114120c8408e8a0d0dca13441e289ff03762362114c1990d72081c070822905d60b941a9c321023a13441e3422983321ae4103836f09464f3a103c66d01ca038404382ad1036081c268886505d60bc450489d513ea) (q (ReplayFast.packedGroup 6 0x104e0e58e6688231dc43b9846087df31cc43a43ed8d5a48521f1c2dd05090f8626295f924260d3a1efc149027a38fa1e7d7d71fd50f262628358878f54242e143c585525fc21e1c2992fe10a1e1be8286877f1de43ba869a877b0da42ac41ab83561c12101d39f06e9006e00d8202876f006ccc343b180364dba03ec01b00f90eae00d93148753006cb5b43a580364ffa07bc01b01ed0e8e00d94e08743006cca640e78036039a1cfc01b242d0e7600d846e8737006c9074397803616b21cac01b12390e4600d94d6871f006ca3e438b80361bfa1c4c01b29d10dd600d932286df006ca57436d80364bda1b4c01b2b590d7600d958486b3006ca7c43578036522a1a9c01b2435080600d8200869f006c2534029803600a21a6c4e908b90d2ea4188ec869323bc3af422780361a9c90b8227330a1c9c32491f70bf50c8600d8d6a8617181c1478cc685fb15b422341fd8c0a4b22008c011092a22cc0fe42fb8d660d8217cc54f255d0bde020848a85db006c98284c908b6116430f9865269a5cea165c6ad32c90b0e9c79376855b1f7ccbf424984924422151c013220d099e77e824f80264412125c3fb10965622124c0131e010916403890e848302043f542398a9213dc9f942338a8e5592115c6310db908a60a593a8844f006c35384c9333a514a110c7290ab10856356828a84170bec17e8866835708bc3429240834705ec2598141297906860d081ab034e068c56442078ece4dd20fbcd4d2c6a5b4426c96db24be5d5a0f9d3cd243d077e81884ef205907662bf857d07bd06ee02a84af27f6000ca5f41598a962d240dd8b4b0b121e743d187d30f962d3c58e882502b2412a0ddc54b03b22d3c0dd8b1d0f4616220ecc54b0f3a16220ddcb4902b20dc439b872d0e6a1ce4a86854b0fea1eb43e987cb209620b4b3b8b2282b30dc439b872d0e6a1ce4a868ac9070a0e2c1cc839502b22c8c5a68b032cf667241ad95150f3a1f2c0f68af1168a2d3c0dd82e3161e2d240ec96771695076641288c3252e5a3a0ddd7770fb106c61a781b08353006c1198239005105fe19b8067103105e600d9389315e2052043c4c70f41016621b853d2781009604380250532389a012c29905463b3c6a68025053a0a6414680bb02fe01640e0902f02f23d820ccc547118d05e60bc9091027206a20bcc033297e3fba02cc299053a02ec14681bb03b201640cc824504821814ac0888710fe220c4a288b123f223c4b6b8f531f5a36c4b3e817880b3006c0ec819f06f60a646a082a5053a5b4401e84d90ece4fbc397873b03d64d1402c81df311e550498041df803612e42a9936e83b30a640e041cdada20c5426c41c1819e40120dec01b0972176c2539357261654320ddc299205d06a6a1f984a833325dc8954187830e04e496c4187a5c63faa0bfc299054a40da0bed76d205d05e625780512a3e47f40b893b2804b021c14c8e77004a45dc0bc8d4d22c105e6152829922ea1a8c1518f1f053a4094019828d0132221c43f894523f223e443591572da202ec2fe8fb50f321b22012c2a305323c7c14e9025010e39dc152917501763ed4012817790fe5602012c2a305323c7c0438e77054a45d414e9025004a458402e84c108e611fc08b4025a3f21b7c15182991e3e0a748128033010e39dc146809923fa547c44382bb044e0fbc45882c3117e22dc127834f06aa0d2401240e9ae160a2a012c6b3054a0a6414680e9051600941d88b11011230a2074c1df03fe17f4b688d70810f0a8c14e8299051a01acc8e8087204a37046df823f048605e436f817d1f6a4c3c43f91f901d245848fe951f095e0fbc16188bf064a05fc0bb805122de42840c190f281d30a8c0358299053a6474152808722ea0a34987888311e205e425d80e9204905f60bc84bb054601ac14c829d323a0a940439175204a00b41468099110623c40be916101d303a490f915682fb0a8c0358299053a6474152808722ea409405e945721e505e614c8087053a0a94151806b323a05e48b0828d22ee12b4027843722ea1a8c812802d011e515c879809910fe23e4bb696a70a7645bc25c85e32bc216ec0c38fb482f30a741528299010e45d4151806b323a409407a811790d6455a07ac4b708f611ccc2f847081d311ec2398471002a194c98393ef08b5021e14c829d010d039687180e189721e82043c2472031009e8b782472261009614583b70509008614292672909006e012801b0e86038401080270d7218d421e84410a02006c0438aa30ea629f2043c01b0e9e03a2013c087055a0084072884d004e009400d874301c2128c221843d01ea468436a86d90d1a1d2c8aa40f580361d0c0be40e581c2134407240e98e9a29d2072c027004a006c3a1802101c2021c15684a3087a21841c483672342148c3c74027804a039425186d5087a10fc043918f0b1e006c22085170a16009c54540e581c2006c3a1802114e618d41f08021010e0ab442a80e8804f1d34541401b81c2134408b80250042038404382ad094610f40cc868d0f061b5407a817d0036009c0bc91a103820094072843d088214844af8d65037505e6251802101c20664012868d0daa021c250843d087e06a4285918f01ca14a42e385cf02f2462c1b691028353021c156802103321e0c3ba80e10d1a03d40be801b267a1e4c3438661004a206c5438a8b1502) (ReplayFast.packedGroup 6 0x130432687178d661c5a4f1c8c30155023612f808c93c312acbcf49dd866a0ccc034836c93b713bca7d49d989de507c96949d78b8e579a4eac86507f6216a4e9c4b3060f00b418349d18e4664924e7c6052cf92736c9c8308939714ac62d49c980ba137c26d88210051271e03480288453052cb0e8228938b1ca4c4c49c38ae2315a4e0c101020d215629e885489c71a54636869e8403017492f84e304025d5a4dfc47d0c9a1304c4385aa937b13dc9aa49bb8c72081a4dcd5a722e526de9aa947880b7016c1ba47f18fe24964319845c84570aac115474984d60aac9828748936b1fdc4da47498c621d24a4649b58b9a1c924ccc62d0da91c9640d8c972ed24a94392883092c712d4a7b4811b1d620443d3834e92b35ac471b47a38f464a6a417c2a50d5a20bc9c6473d8e7a4c3a253c29b094d1ede3db89988c2766b49128612918f14ec09746e3896a47e43719520905f053c38fc8c70e3d0d7e1af8958844308841a748279886258c4138841105e32a2413c963188631244138c449367610492240d7829e035a414cc3318ea20a463c49b1894a152c2a496170da926b635682a10db11c9640b881106521c943c54835893a625a2b2c2a10ac906f62a381bc895b12b4b394187812a061a102c835040926461808990907348bc41c4513894a144a07cc06501f1081e3bd820693570d8c4e5454f8a9e53624cec54f13391ce630e873893531854a9b49a78086639a4d1c58f1bc1234e2f988d2934311f4cc74303860663a24cfd2432ea50e9624f98fe833b0e940ce499d81b6536a4cdd4712412097410e49998296529239ac7270e6a1fb24cbc32f067e09b23a2cc5330de31d2264c4c90e89264e35383e089cf423427347659e321d948ae49918f5613943a0498f8a2e2cf24c5d66d0b0925666078b02918b23147e2910702d642ca462c8c31f1a05b47bc45af8a9e16ba41cc9592476087241bc8371071210e01880351c0120fe41f8843179621045d448439086231241fcbbf177a20fc5d2497fa0de4002289c7ab2e3103e628980f892c32584825497d8f5225b2466c8cd1db522f62718028907b2b145d18baa907320f44218c4a906366544188c99107e3102418c839106e20c461f438d917a2e4c5cc838d172925ee203817892df1decb94496da2d23c7cbd89156923b45a478f9157123a3ed24b5d459025d259e1b4929a8bcb201c2f2886292cb2ecc5cf883f1769258e621924f192620a461e47a98f52258c33a8bc292c72f2c3388bc48a632aec5b4853116e12586be08ee08ff35c046278cab0ff220c4626495fa33a475c7a4435b87ba0f6c1ad927685fb13bc17e488b911602b24abc7e30e81254e203958892a342445848f9c929f18b49cf4939ac8a5582183c049060d24be4429223265621fc484814702e612cc4979424926b001ca5e47c189f2662a01cc0390f8124cea7296e8925f5394ca149238eb61e3a48ed0a122de050461795c08adb0aec2b6490d9ebe241e147902a91cf052c473922527d923aeb838795102a243a474c4f109d6241a46fcb151ec523763038cc691b313842ac48cb8a9a0e7a463c5571c75231641e8baa8b270a9ca5380190b25230e0b992a0914b015445248bf873e152c24a861d0c5e667a45dc141271522e690483292b1122de07b851c916b1a1c59e48b3829e1c7a452d2f5289521c601994be90b360e4ab08fea8f870f043e14855828e62aa427d707109d21462728028909f4f842ac87290c7520160448b3c8ffb1e7442487ec8fb35b4426c84bb0d4e18b4b8684fe84430da411087ec8f971dfc3e2cc9309a231d23dfd501069d1eb612391328f532dfc5bd866f17011e662e5856a8d770c9c199826d0d751e5e018952908951e5619b9241254d1e4e714814b1c5d1dce14a902a8ee30504710476f828a41123b6c16b1fe51dae2a38d61273d1da6beb902a8ecb052c8154753828a41222d6c14720d9079e0f385ac8ea3052c81e474f81e22cf23a6cec902f63b623a5c80d28cd1d2627b94348e8f0a84a234745802e2e1a2afc6ab0abd1ce635497628e6f13c427589288e5f06a4cd5472d89c2145a38ec2a518d11c5635687148e33623c32b4717a54e05e43804715854a5832119c8eb046605a428393c92a3d1bfe146809a87c70a3435982dd0dfe0f8a2efc5df1fd91c1e2fe875e8dff17e438246dd8a960d3a34dc29b2b151a4e8238e491d4a154c21f4691887e059a253c4a7288d1a2e14992a88cdb21ac81b4647af3224c231ed5df02d216f231ac183205513263b584fe840713241014629af0204d2309c14b26691846353896a8c1f62cc9f993bc8bf715f4c1545f181ba04d22efd029204e0e6c81145ad8d5e17ea2cac547098a4c2c9af42138062084a2c9c6ad2cba0b2a2c8d34b069d15fe73186051d1515b61b898e48acb079416545618a760d3a27dc60309f5091626282448abf15441a74523898e5ff228fc2eb10c5140e3598d7289f713bc22344f38aa65fd2276c1cb1db1064e1a0833b03264c3226bc4c906e913560e58f0e844f132435395f9044d129e9a98352894715341a944a18d5a0a946c7449b8a9a0dd224ac6a72881122e2a3837486bb1acc1ae446fa076103481544618a8e131c1a7444383963d2a220c2910f7a0524992443f85320decb14443d8d660f86262835907c1105629e890d182d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b66ff8679048e3af449d8b611d7507ce0f9846d096e29b424096cf1c020404269819f02161e1401790fb0202120425b96cf1e9a3d443878b2c8f0b1b7c7898f0f1e2a534c0b9870f16be1e145704a7790222d7a536c46d03e6067c700810114ee11ec0858ecd005e43ec7a6802f21f63d2c3868b2c87bb1ebc1ee446d83e611b426a8a6d14f20404017932d21f621dc79797871e9929e670b8e0f1c1a3e047094a6da5c2067c243810b1c02040451fc02f00de2cb487d887518e63cda236d2e109aa28fc080802f00de43ec43a88f908d928fe9708e0f147e384c2858a6d02e6173c2f38bdf29da322226ac4d51e1507ce0f98d2d1276380453bca77005e52d443b88ef1dba487c7694a77a04a381c7848f1314eb39f4914493b8bb611ecc5d41f3927662f424392e10bb612e42a38a7514ee47947078f3b1e5607ccb424a7790ea23b4bff8e17243e383253ad2e11c0e3c24c7a8f0a9277176c49d848f317529b670a8e171c364f54302877f14d924ee97085db0972151c766893b147e00bc9bf887523ca3ce43868f3a947f38543868e169277652476a84b90bb63b34a2288751276151c98586df26ae1e8432b858529d6117401594b51c2a385c3028a3e94e703447674a718d5a0d4c9a9945281c3038426c4a6f8bb666da536c90110da4ed2265c4cb13450fe67a586f31e990f761bd8157260260144c083dd07b60fe416380d9172129ae9da95792c7d29a687199b70ec629469308a5094cb43b445290f094a329442dd4a6194ba2982531c4b7008203d423d93072c7213dc07b98bd0a3129867658a5f81964012076d6352d3e5b4cb6d85f301da5d5a52ec0c914b7034c7674a558c06056c52a4a598e224f1252ac4350d4629549144a57a1c64b7c27487af2af6111a52ac8f511da251444b97cd0a765f42529d93d01ea010498389bbb11e26ea528cd5d0b71293e2a384b906a52936b1f949f1d8128fe32193b5190e14b464741858bb612e42a396490b720614960851b147e1e04a6f49fda10e45b24dcd73119c52086053901a88ff26e48af447782d65e5a0dcd29103710de614c837926ed0e86ad3953e81db11fc01e882107425a5c076832b0cb227f21d0c3a108ed22f626188bd2dd52086b1c953d10411cde39b886e874350b419583a08c7f18fca4d942c93f70a4c81042d993f6081a0c8c19105b24bc245ed831117a476c2914a4ba5ae13e423e47bb8f7624a2524c553069d1b6e15086ad09421b6c3f096ee948f5d741c54a4582024052260c64d09822e9caf68518936f13144db4a43adda55224a3d60924d20d4c1fe946287bf31ac7054143912a251a09dc1431cfe395409d8e428287050c1ef8e4e948328d470d49bf9eee35ecae4442388464f624dbc8070e0111b62368f4a8abf47e44a442f98abe0fb417c835292a34c1426086b303ca0dd42a58549273e4f7c9f142b1856240aa496d1f912a111f623e9991134226da2d5c92d0b5611f400a877b08b24d7c4df4a3f82b65b6251ed4491c6928ee14a8e60810313e4040858a947305aca6394f6939731d44e58b2c8b3f05ac2cf4a37ab463c3251ac7db143914d6b53850b0a6928ce19e9746946304047654a2f96662c343748b2c945b2cc440f8b3294574c2c3d0454f88fa12fc3d0835908b2115c00b854f277928a614982952271289e1498295227903be9808981059203ba512c293052a44ea511d50308e525be2c5980112de4e7a077c0ef03352526461969c913b040487a41438292050c7f5463d8202401224cd02b054a22ca10fc04324d218c415081e5329e087a003c4370a86023c3518499113a05344a488fb0c86552ca4a86f1000e141c3fa863c91374e5c44d974d2ac12886ad18e0691670dec35688b332d20a2424e841b003e534250fd8d32fe92876356943080070a3c0014a1bb322284238dc627277a62cc9aa83810e3528463168a10943311f4c0f86232a061a7a50bc2bb0605285614d86ad3361284e07f923c8e431ec43904a11a91e1efa507d6dd21b12836ac99122939b2834260847d33222732506c4c508fa16ac32699910a2a143cc9c8701254e203412a93bd0d31273623e92331399282e14a82289413568c7664a0788fa48fc30b96f30b5626fc1e482069407154c1a94a018a7a62724ffc29b31c90f5e15286ad2cc107aec1382a50d5a1c541bd8289004607a40f582df195e0cec19484032f661f8c1eb86da93fb11fc02e847723f65a7a4fdc4bf06b1186644a861893f35ebca9149f7852625da4fac4db0b0927ceb0c96008e4717f4a1143118fa21b6216bc5d30ad10a7635682a52959071ecac81c70e461fa20e3c1e5053a0694cac87e90e521c9c188413185ae4c5a03cc29d02b61534098837b01ae35cc03c86b5038e5432211c423205524d65e39654800705049638003126922f62399639117926169fc845c811b00ec04642098d6608249944921807a528423f969f2da618b44e484fe915f58cc32b988f08b91d463a8904e8d4b0f641ed82b3063102164ea80848b9754e404d43f1908e24c2029c0312989014625985cb0a7a57f402889170d466272028c1730a7a57f40a48917124247e4484989d115e530402880af0b421a940db80532b520fc44c249f182d25e4a4f7c70d259527b68b495a722d927ae0a2917a93d30b74bbe893093cf04e4c8590a693cb) (q (ReplayFast.packedGroup 6 0x1b7c36590370c4619e49b28a4f0d5a6244a2084f7096e40cc952903b0a2e323481746cb8bd212d414997ef110e21fc4a291f911f24d240b48a6d20766034365902b0f5e056c98092df1fde2c248194a6d8f6a4d9481984b714c75a9c81749e3838225d43308a6113c6034c526c0132011278e25a8487317a034c8018e23201e0124a24901305265fbc443887f128a47e447c931b13c65a9c15d900b300a12dc80396cf2fc6405a520c70f0fee29da51dc293020d25d64ba903512ea070453084b51336389c01690192416091c81780f30d5a293c64e90330a9a05ec7f7499ba0325f7c81b497583825fb44ba8d331b0e29840698e231a6a47b4905900920161ab4a398a1d096e186c9c947258dbe3a4474c87f70b9a1c443924975afda34cc53080d312ab5f7c8094943947639a20e0c0d1038123f6876949d21e107f602a829303f9223e0099108911743dcaab90f89073406c804474fa0861e2482587110efe1ad62e68c9287f30a5404e411194c2024c0a180c502220fe40658155033e042c80c86b5005e106608086df205a014c8198d690972176ccdb8169263e10640d046b58196389a1fcc0c507f1044635a981d02aa1d3c06584872de613dc25a81bd022205cc819474f8196406235ac0cb096a40647f7816b022304447134697820238920a1c1430d2e032c7b04697818a10ccba083f9819612d40cf902d1c4e3fbc018863d07f110ce21980cb206910ce36f8a6301965d04817963f12063fbc44a984a8287032c0a18f608713040470e41438196050c0628433204a39dc8ab86b50092014cb4284b722de21dc1c488ef243e45d2219c14308661a5c3a78e2700a6293c819474f9cde0404017920b21f64544a3591548d2f10cc72f912b00a6293c89844338d2e10cc134874f0426389a3a7ce6f22b2091c386860517fd1a5e8998e5f14ea44aa0a1c6df0082031453189dd02861ad48124143a03257cc817814302aa1a5a35ace7722c20404017952f265a63cc8b74697a416072c65c80e51ce9050e25a920b2c7e38f40a1890285a70b4cb1f465d8e1a00dc4a143f982d655721d6c04911165a12049c0931dad0946a5080d483e712dc23a9889002a4c1a088c101186d024e53080931d6229cc088819f01a90446088819f0dbe0aac0f982590c4a525cb7b98112fee266c3548bc90d2e120412841f387f2044453981f3096e21a44a341f383e60eb4018865d1e56072c797465d99a61d221fcca4f0221094664097430cbd04467588a73033e03545398251022218ac1fc411184a2044453986df06860fe61fc8657809208448fc96b11db10d0e25b847b2722010c07a93070c3e136c28c82d9867a1964af64251822234b4539811105b20fe402485db0a8e12dc25a86df042247e49a480ad02d2333415d931f0b76145428785db0a8e4c2c14b933b0762542420087d704a2537c4c58343277d0fe65398e0085b31b7c23d862b2722010c07a930704d6187c16c4111822218ac53983f909da383c32b8f3687f30444539862b079b4b8410894451da9084643a8e012d0a3b4a088ca73033e035453983cd317a044497084b5052e1d3c10882bb07f205cc058888f11fa2934707865780a63caa108c65d0bce1b7cc5e8a4110220a5c41c81e514e604440cf92670d6a195c082895504ae0bcc108897501ce1fe451781011c352906267865db17a044432e849f09a5197636f93cf057619741fc85cf18c2190c76a43f987f23cda3a7c1e5033e4c149c8804308b209ac45b810b09ee110c62b8571099e51e466993548887599492e9338879b29cc247826b1d9e29cc0cf874f079904462218f3881cf039c08843cd891e010c36f81e5116e0f162688043078a0f34cc982e9102f079414b804327964ce42278b3d01ce52da1e6c2c9052e0ba417593392cca50ca1e2c1e5052e4c14c8293cf2f1650bc25283c5102e0f3422785850b0e0f043f543cd8086085c111943d079a5d6a40bc29700864f2c99c844f079a16121e2c3c505e656921e2c29700864c1499c82f5078a4a523a7ca73091e067c36f83ff8bb612e42a3930b00864c1414b81e507621e84072899d042e537c1ff82c9058e0944034933900525994a5b874e87ff12e41ac85db0a8e4c2cc8283ff07824c7c9d6880b08320944bd547858bce592a1e8c5db0972151c0f28359069e24dc07b851b25821ca4a6f90e30fd60f441e99338852305cc14846ef890662f2049ca61033e29cc06a80931d6119e624397f2852305ac77640939c02024c148946b08db3b34017810107bb43ec76c42918522293c26a802f075b040425a819f0dbe43eca5a8f3710ea47e447c8c7323fa1194377810b146a0a6c6f88b5e85234b847038e0f03e6293c70994491c1a4b1401b908511f507ce70792e11c2a4f5447f8927149e384c0b9973d1481024e0cf86df03e63ad46ff8ec5020211b476085cf0cf212dc04984812d9e3b1c38787f714ee0eb440b8c788127067c0f98eb51d8a37fc080846d1d82173c33c86a3005e333c76186050e1a1e1475d84352fce48a4146829111ea23b475c894501265f341ee8eb28f0b067c23d90828cf33b046ff802f0dbe3af42858679009e5a9c76188fb11fe240c477891310fa487c29b80731d761df411e8487059e042c19e851d164d11b66ff8101005e11b476198bd0902121c75e8d151d75) (ReplayFast.packedGroup 6 0x1974376d44904a119763da8f05090e12e478184998e1e1eccc5d8c7706d21fa4440862708ad060e92a837b03dd016625c801102f601640c190030932197433fc67f21e639348f690ea8cff223c01986770cfe13bc8f68607089a23cc47b9223111261fc727947305361ab41868d5b06ad19fe72898d102960504a3990f7061a3faa33bd10523da395232ec65d111e29b480d8e50893305ec00880590306400c24c80d121e600cc8758607089623d4476886d11f258fc87686ad090658d4b5f96f50c82061c81d867711b919f627795d314063faa336c11f221a1c443bf907b14d5126641c865c853b13bc33f418380b200440bd81832006126414e80d485af393490590f2853b12e436f866d05ae0a7423d80f531761694bfa429d9b0e12e46cb829d28e50b5e6c38033097219f46ce82d71cb119f66c3963f11f6240c9cb887d30fe5ef47278cb5055e287a336c0330cda19f423d8955224660fcb7a91248cfb278c889466da02258fc47d8903128221f4bde8e5b0526273a24cd11b1b32366c72a920b2fbe43bc887911d28e61ab4a928c9c85af10447f594730d5a1efa0c1c0d103050a76a9297f483071364b68876703062484a9f41839b2643cc6c384b921da6174467834f299e14ecb0390f480b300447798f0100b23be408b82131c09045e0688ef480b33bcc77a8f0101a2381412380591e0a1c443bf81171df611ec5f3923b18e9045eb1f86430cf90166b7a847b24163bea008c17b01a600440c180590cc212d46c381172062033c14e8033205a126425b848133220b5c29e85c70cda134c2f6903b0f6e40ac27786ad054a55d4af3467f886a00cc35182930c1a27e216bc4ef12f25814435813702820b5a24cd02d006657cc24c89d91b6a25e40d1886b0eca426c4179162893313bc0198dbd1cea457c4bc9605082221ac09b82d7851a241c84f871f22e10a768958e5f1b4e3694b5c9534822f02440498f1d1e0e337c78b853d0b8e00dc21a84ef13b23c6425b80cf1c1254d447695cb2bce539c3d786a10d463c841a786d90daa0a9430a862128b2643a02cc6df019e0a7481682d700b2406408b867f0a7a171c24c896d123a0a344598906893313bc01a86df23da574cae58e3d0296126233fd16f23da39d216bc2d7225d0a7613480931e3a647478f8f071e2e382427785c70c0e54d447a886d053a17b433f903a853b2fdc87f8bee83070a742f1801101a605ec6c380cf1d9e40b4376901909de5ec44b9890703065a22376c4b91b6e44bc739886b22d624143568359069e233c8ae92af2ad60a34539429d8022034c0bd80cf053a406408b82d70bc6077c27e86ed0f7640b2493c1831c791eee36f97b112e60a3448388b32d111bb624796f52076174c6284117822e39dc73c8e6f0526651216bd15322d247b4739429d9e3e3c1c78b82131c110046376848702f6034c16b8ecf0dbe033c80c90332062249c25b80112076184c81587bb0c465a948ff801508e60a7450c47bba0761fdc3dd899b206d249e2e384b513be389c817850b124e5a9a4efc53d0122277c817809121961a8c81b49df9ce239e4bb68176933712dc24384b50d460a4cbf7870f110e55144a685fd0de257d432095868ddb05ec06982d71d9e40c4067826900b211ec819853d2032389c81a86e38092091cbde89df10ea1b8c5f34059896a57cc02c899b0a7a171c376803314fe39c48b08247034603cca6e909b02d204dc854876494ff171c25a850b124e58fcb538e76924f14f447d88ff272e249cc3f859d20561fd43fb903b0bda1f74bca46ed896a409472f912d05c329ec286963f0dda0b824cdce7522be44c4905916e80b357cc4cd853d14fe01648b197df22c1016625a809125a6016448186a310fa45d4bde8e7894ff409489996072259266e4cd916e94fb1944a138a19065a0992008c5ed26c90016002801090df3c7c78c807f18b10b5e2f184b926ca0b5a3ddc0331cf260fc81d42d7819e034c13487bb10de2a0480c82d70bc612d453f90350066091cc6880f3026e052c0a08169205629f4854909a85af00cc25c80cf1b0e39dc65c97f50a76154ca928e3d0ee260e443f888511f2488cb1f8e7108f6544cb7a84e905ae40ea540c99b206929fe019920b00e210448158183214121be06782690bc63c1c437991d1e3e482c78c8a7d88f65bd45f085d3207521be0678e088f7705ec81846ebabba1132322c30d28e515b680d91988a1319e4a028509305507f6810906903fa5f7c90591b083fb3a3c0fe8e9e8a1b12d4b1f850b2fb5142631c82af2811104621b84b50122150c0a09839281621fc8fc88970dd64c6a038c033012261fc43f8055086e082c4429223110621e447c91f9051e052c25a931b2e46119403893af00de0af415f84110a12143429486450486322c2b7886f0a821eea08fc055282e004a058d1f9113202c42b6811e94f712d404884372a3a58fa45dc8bb00dd19de388877f0ced29e6330801321b529ceb02930f020e1494bfc465da1e6435c87590f505261972536d1ed2fbe442a4f1d7df2229045e4f1811722e9278e8f697df22b125d68b79161114a4282365d12d2122229489841c1805a55720bdca610382278c3658e272032401481685e910d640dc52788692066241c39e960502f613a4ab48fee8d97278c0e0897514c2389c80c80d50bd2))) (q (ReplayFast.packedGroup 6 0x52b41fe893505be1ce419e833f0656610436d862f0f1e4e7c64e945b30ed01e60648079033e062453080a7203640da03cc19f014e00440c4843500b2024435180cf01a601e481994e711da54d4713407983120d5415f8661033e298435181ed086a389c0249571206234fc6a18d451fde0ddc03c818486ab389c0cf8a61031212d404883b12062295481a42bf80b240ca0c4c0c90311082e36f89b480b3032402c41818c4a1d1a055c4b90d5a0a84ae798f1119e18d202cc189093213bc055819f014e296c02c84b5269e23b48fc941301a603fe0678e268157029c0cf8a5b031202ac69c8661093213bc01a843500b207b406784b501224d3c47688f723f2222443e8e27009225e498d820b3072052c15d89bf2bde40aa055c19f14b6033c0c480d3093213bc01a84350b1e12d4048934f11da23dc8fc888910fa16d4024931b041602ac037930330720af415f835501fe06044518d43064916d621a84b5012239e473b86a3328a225c3b98543124d1266053819f14b6178c0c48007019e016424c8d390cc207b42da84b52062350c69f86028b6b029c0cf8a5b0312001c0678059093234e47134189833e029c0038188838f16d40e3471f854a1c7a0f5d61b03d51d9602187f08de310dc4f0465db0421972376c033307d129ec1084a682a335b471a407982a201e2371c4ab29dd07ce23d81f281f3129441a40db81b603e206bc55501ad19fe25d99a88cfb15549f9463593521b5a176c04305d9132626f84c8893306240f684b50bc6034c24c8e7722d237046df86038a8e5e9cbe4449981a640c424c8a4f206d126635183b10c061c340ad8a56876300d43b997e720690626069902c800f02b452d80d3000d06163b9930e822f428cc1c916a800f18ac36f8007022e1b7c3158343019e40d4713902f096a58fc3218901120640cc81b894d112a1a8c38696070de2165cb4e40078c561b7c2f180cf030a156c081821f1c4e00b425a9037206a40bc386800713de18d47f74185819e18ac36f8189043e178c25c86df0c56134c23d80cf00860d64818818507a254b44094189819e18ac36f821f019e12e42f18043031250044ee41898972178c021818908b219dc81841898932079406784b90bc6010c25a847b20624c142a386772616161c2c2947907620624ab481371bee2674016936302d24bbc078802900d247bc146809d10fe511481746778a8e28aa24cc4b906b2033c31580430dbe12649c884590bfa187c10380f50ced126606784b90c5611ec24c82170bfa19deaf98e771cf239cc73888230ee64b2224cccb90f4239ca173c3690fd10a8e3218c90849f5aac9178216845301540248e2c82f7095c99c41179736087a081c62b008611ec07a93072722143c31984fe815b05ec0088059022e040c05682290eca093c15190f105ce402427788e7120a17bc1eb900685cf00cc17390ea8547093c081817b0022016408b80ad0eca00cc11486611b0e0a8c0688499096e1204cc889050bde19dc02481a31fd61ab414d8c9d0aaa364233bce5109de0f5c4738e4e893314f404880132206394486580711b161a8487b88732219093e081817b0022045c0568765045212d412790eb053a404a127c17b0022045c08180ad0dd908a6330824f21dd02b6081811700b200440bd9003201a02b4311867909d2512435690f10dae239c1529006815b05ec0088059022e040c80686df093207dc06a84992006403c809853d096a121c25b84d30b8a024435182932b0208a443f91f928ee539c7f5800b015602b40b482bb200e19b6b1b84a5087d126624c900f202602443518e232196402a16bc23d0785047e25b84872bea115c8ff8015050611cca8182e90d3d045e02c801102f6040c08b82d70932400c33f84b7023e19dc88d449981a2401208fc033023e447c88489d92225047e019811f21d643c4173c9d921d9047e01984b50122047c29e85c70932440c21a860709de579c47382e70f5e222c350965e893314f401989d92c7e19b453d88fb0d424e5c439987f21ed047e883811f22210b8606890ee85af045c80184990cfa404417082d704d243c472690ed0a7a11ec37142e18dbe0b8431fc47b03e614363569473053618fa170c033096a1eec1708e530092091cc6881a301e604dc0a58feb02d242a487c42e18b8e14f4b1f82e114f6143447d86a10fee4e5c72e987f10e6393a3ddce572416444233ec1172006126401984b5223636646cd91191caa091c356920b01e643bc88788c328e6540464e44998dbe07dcb6896330932034487944998dbe07dc26c96990912034447e42e1896a0b8208bd00312aa4042081c0111d950166008817b00b2126408181170f76035408b87bb21de12e424684d30b8a19f487547bb8cc2361c0098d950cb91d9653c90d6822f12d408b86ed21d643bc14e90f48ddb045c33086ed0f7612d43b247bb8026442a3b2c29d20111bb6330824e822f436c872811921ad040e24c80590022024c66e8ef319b23be408b8e051dea040c781865d897251cc3568359119e4aba081d53511ee21f447691f9009200dc21a8cd719b6163c25a80910d46225c2a19349015a01bc15e82bf0206284a08bc011022d126602c80110dda05ec00880590cba12643da900d202600ccc1f901689331ed424384b921be43a424c90e48cbb0164008817b0126) (q (ReplayFast.packedGroup 6 0x121c7418e8b288a05da164c18124410a260688e24834f0a641bd93011302583c0ab835b0046036407882c90fa615f43ef8289126e066a0c0c181082a104c0d38661002202b425a86ad05360344a398c9d143a17f429d87af0ec25bf401083710576167c84391d70236390c18688928b3f398c7428033028e1754a524181834e10542098661002202b436f86ad053628d4a3580d1096e51cc4348a1d0f1237c41d485fd0e9e5bec0c044158826069c20a80110b3e00cc33080ad012a001c356829b28e628742fe87af0ec218ec01082bb0aae18fc8eb8145028e5e8c18691848c7f462c0a385d5294a14ec29e99a326ad167e3308011015a1ab414d9473143a17f43b080210576155c89f969b228d165ec5e80d1091d104e0d380ad0022001c36f84130b2e167a188c2af0621167e25b847b09a6198407a80d104d602543498d57002a11d419d95130c5a5b6ca1691db06561e3c5bb816702c20abc50d97f132a5165e0d3841308f6198436f98bd0c7d132e23d84b73322115caa785711939104e00880ad034e1054068826b0d5a51cc20980331c5a09ac00880ad2c7e072c47d93972ac23a6c65f807885a738b405682d31c41104e65b80790825105620a854d034e034433080ad149e28d450e83531c62072c74c84cb0e49104e2098e64882b069c0688011015a001c36f8661012a51cc2868a3510d228749178b8f02be1f3c5be924b270e0ba44ff43498d465f7c8a093d72125069e0d38011014e406c82a97df20390cee3308455311e540c8f18be2834f09ac3308011015a025400380a70dbe0ceca9f84b708f603d408596390692069c20a868b1aae1a4c00a847509a61a5c1bd81610b3e2b3c2f087110b2d1a5e14486f90505167e0538161032a2b3c55d870d0b3d1a4e23d93071376116a345c661096e11eca9f96cf0b2e1c443bf8b5b245e5aac22b45979d5e5f7c73644158cc211eca9f810b15fe1a2c4a141a78216198404a86df05322e3c0d343ef84d61b7c072881105ca2b5456786e91581069e14c847b034e059c56343498d2e5f7c0a841a785320a3425b847b2c72664407a826b2d9e0d2400b801508ea069c2a69357069e196413c833d066e04d4c5e819a834f057c0728c09158e06540d38b66869311ec25b9991260e03dc3d0953286770044056833b070a03441a482d32c7e072c481889523fa547c15d81690d265f7c712433b802202b40688b8f069258fc19d88fb12864e5c147990086933a54bef8e6486770044b1f88fb272e027401997be815b00441f784150676025405380ad000e12d49349473057617f498d888d069240222abd4652c7d1056008833b000e104605388388677004404a80a7015a2854208422b845618c4a1a82ab0e925c44bfb857d065e0cec3ba87771b4610b441344118022025405380ad0c560fbc00386df082a01648069011005a025405380ad000e404c805870d25961bcc20883cf200d10560088095014e02b431583ef005a01ac6c380070dbe12b41ff8557082a40422abd1211ada17fc88a44ad8c56010c25b847b06864c1ccc887a0882b1c3400886a3012a029c056862b07de01ac6c38007096a024436f83ff2016403cbdd9715095a240c2cb889526910fbe00380d11c450046065801084230fbc9014011842200440538093082a615c76943dd8aaa155cb0b956a8423032c1088a15042200441ee84148db7143c07a43ddb292040435694731d9a00bc669807907b9105606584148423032c10844418f7a05242ea802f296a21dc48c84411bd615ba108c2111db9105e9ef9390842300441088415014e024cc2b85d50202001c2ad806b021661d4c9584fd16762cdca7a870f082d18be08586028423084400884150c56029c04985d5020201ac003810b0c061c3476d45b1a98e4d22275d3550431102e09e8a38844b102c27884eb0c02089220bcf330bc23cba08fc7b50aa612dc269999105320ddc1bd9357023e189c9de87e90a1e0374641847108e65ecc20b801f0b620a0c17587f886e7156c0b381ef0fde2b3c569870f310508463178007002201ac08580a7012602b4080855b042212041b998750d0b13f459243739dba001c008806b0216029c04980ad0baa040431782110c06156c2da84b5306e1c3c77085d50202120459486030f6a0dcc0f943e996561afc598437388422c841c2829915fe1b0c3608b3116562124429868516662cbc57583e932c666fc4708b1311aa0eec1b98b168423029c056810101261754003806b0216180cc2b804904221b6c770870f1db908461088c731e551b6e24387b5014e02b40808049147e1352317c007002201ac08580a7012602b42ea81010c063b6c3868edc8c072cb42688b488b6b059c0f78499958e13445644415800e3b2a1fed89b209502c644c962701610ec625c8a0286ef12e41ac4189886e024420a40798972233ca6740598c56040c1a1401181a2032c7004007896a029c0cf8079000e297404a801103120164a9a88ed23f2504a02cc18914ba00d40038059014e156c27780d300f21b7c0f680cf0f2607ac3b843558fee38e202cc059019e38c20f6d42127d906067448e8d14b23a1a003c0d32062067c0538a61012a004403c81810bd2034c067819f014e298404a8011000e01e402c86df03d90afeb0494730f4626b20f6c6ad0542573cb04926903ca) (ReplayFast.packedGroup 6 0x5a40ecc1b9002e006474041b9890e57d422c86170c4e274427f84df2f65060600880ad2c5a121c00380d1021609ac0bb8101005a025425a8167159e084483084b70302134c2e281a794723ff20c0d62d29ea121c08084b709a617142d881690302005c98890728303121c25b99912bea1a4c30b862708e600744b54133a38a5c548d840f7896e11ec07a9307332258e422d80f709b61d9c275410585320a1a00fc105003e0604243801104d602b40bb8101005a012404a8007096a1b7c05381d9317a095c901806d047a2f34099845908b613e427b93bd26aa09540d3838103720aec145871b004604dc62a8ef084ab00440168049015a001c25a8ff529ea52f40b590bc826705dc02480ad0202004401681050302121c0ec98bd04ae01b411e800701a2042c25a813304a9095e43b8875272e47e4bf796b12045095600c810104aa06e415d8285051a041a12ac01902024edc0f4c2bb199104ce2438bcd317a127c252813283b3001c068810b020a007c0c08487002209ac0568177020200b402484b50dbe083c15d825708b2116c4e88639277a137c12a81d9047a01b443b93972fde34ba0ecc29903b20f0c17a81e9083e60d41674257896a00440568177041e0aec00380d1021604040168049002e006412a829903b20a0c11e837b00da49d4a284255800e034408580110d4602b40bb8101005a012404a84b50122059c6a4898d159e53d4a5e809704221c3c0b4816b10fe28a444b8abf0a760bc409781a1217a1784860420fa636627c13741d985320a0c17a837b076a0ecc93a8ad3159e1b0c55f4181802202b40bb81011476409200fc47b096e0764cc8826b015a05dc08080d10022001c36f810b003e26842a78c9d03e61adc0c093bd2db613dc0998458830311ec25b8a4b08ad04ce00b86b72d9e134c2e2802d012a12d4053813303720aec0c0828d04f24c3c43f91f92d624d248218169028a3bc41f741b9af8a47520c0c019002e0bd4141840907ea567421699890fe604dc0dc4133802e260409982bb23aa06041498fec82670a6400c82f50506107c1da83b31a6e162c22a869e803f11ec25b81d909a6664413580ad02ee04040088007096a0954983845b0d2618e42fe93bd32b6137426f820f04de0aec00f85ef07860a5a00fcc9d096e11ec23984d30b8a6644351826b012a12d436f87b5003e0a3414c82792a8a059c6a481330e1e28e4864401f803e0bd414183f52a1230ec2e1841f02d235242d84255800e0344085847b096e0764269999104d602b40bb8101002212d436f8017002a006423a84730ca2192c10782570bde09bc15d829705325b2cbf884212f16098412a868910325c1406d9720852f3524a7a906684df27ec8ea4257896e11eccc8826b06ee143c28a93bd0e82115c3b1875d0d3e641c17796cb144a2c12107c00701a2042c23d84b709a6171400886a30d7202b4080802d0092025425a814731964d749eb9563297a1024443887f110605a44a291f910f24c6c03682bb047a0bd414682992fba059c1b983fd0f6a282c4638ff883b3041400880ad02ee0404016804901a2001c25a90252fde0a4c43f888323aa47e443c82bb12c65ac49a4806d02d208f436f81d901ea09ac080809502161a4cc1d8017041e17549ae86ed08120bd414c8167159241c498885e121a1083e86291bf2622154c34841d9927641c2082c01104d602b40bb8101005a5f7cc5494b521f621dc9cb90232042025c2a385db097204dc33b858681cf05dc31586b904d603440568007014e1b7c08280e71d3a3a4c1ff81cb1d4504163158343095a11ec07a83770a1e32fc20b40e7820a0344717800702ee0794068804304ae039c14b86df0c561ae413580a7260a0ffc5a188b705e609bc163939108b2315c10781d8858f18ac1e2426f82ee079414b83172ee20b22082c17700864f2c3198297267207940688007014e041407880f7072201a4169832b058e57bc18b41058c560a5c02193cb08861b7c13781050c560a5c02193cb0886134440b42c981a200440568b8f05920a546a342c9813647d4b3e4289828a4a4c1fc418182d6224423b417782ee060400880ad014e0a2406882c9028e17541aa8415090a00ccab088852446167c50e87af0ade5abc2778e87197a19722cfc0131d15121665b8e691cc6197427794fb1ccd10567548e8928e613bc39143558baa051c51e826b204a330c75480330d5a51cc50e80790f5e121475142c9814e3a7474f944906a90a76a3983b714390a2600880ad096a03441648289082a0a7471544158baa051c73184ef2baa53eca1188851cce488ca8897610ade39b473086c50d7e178414c8c1e85130b2406882891c4a004405695810d4621fc50086ed1c621ed471c435580263a12164c17701a238ba144c0110d4605dc0c080ad096a409474e9581053a1bb49eb887f1d123aac7238a011d4612e42a985e109a611ec8f28e9282ef060414482c902ee120425b84d30b8a664425396cf317a03440088e3106aa560471a4355815a05cc25a887f23f22424a60804708e6141c1aa85a282ef004405680a702ee004c36f8a4f146a0a6c6f88869289203447468cbd1d0e39ec2ec87f7094e0a3c2678c2282ef0044053801302ed104e02a835bb1f256020bbc011015a03440bb8e352b0221fc8fc8e2d00aa53047184177b17a)))) (q (q (ReplayFast.packedGroup 6 0x3bca5a8cc921f6557443a82bb02d623e4b8a90bd1bc608e418140ef8dbe029c00380e5000601c4068826b142a12b41ff80ad0202004425a80ef18060702077c6df04d6000c07284ad03ca010c053800700e2034450a83ff116e02b40808011096a03bc11c876f29ea33246f98a1681cb01c40568101002200b400184b50dbe039409998a9296a332487d955d10ea0aec0b588f91b0a430cb8a83030db642ea099c0e5000e01c4008809516f212d4056802d0092000c36f8097297a220c0b588792406016485f40e580062854021826b00e202b40808011005a12d436f80f701ca62a4a5a8cc910ee21d415d939711f257bcb8a8133230a05141fc40e581ca62a48e240e5820262a4664810705760a54af7918680e302b40808003002212d40538661002601c4ac1876d038101c60019613014e004433080132b0641540018071014e004433080132b0600b405680e5317a1204a5a8875288a4132072c071014e004433080130006560c056800701de4144080802d0b9e05cc144903c80e300440538661002612d4056800304b201c4ac1904e80e3558c00f887f081247e4bd6401f820217549ae4003815a05dc0808011005a12d4053801f000605c403880e50026014c109955d203605ac527909481cb02b40808011005a001c25a80a72aba05ac4628a4f216d01c60388171003e05dc00880ad096a0464072816b21265f7c85a40718006007c00880a70cc2004c038816f1aea41520b7c0a7002205dc330801302e2000c00f80ad000e12d4072816b118a424cc5e9457090242ba072c02d00924d24a5e888d02724e5cbf7909280e3029c00881770cc2004c0b88003003e02b4080800713ce53d4072807128e6608414d8a4f0c2a374c0b78a7082e3000c05681770202004425a818102e207a4c0241818006153405681770022012405380132d0a084c80d88750d5a23e464e9715203d05c60b881810006153400f80ad02ee0404008802d034e52d487d887511f25c54cd1835300e1069e8bf91a7028a293ca7a919e8303007c0d341718006001c053817130320a5a0b8c0a7002205dc33080130006153400f80ad020200b40c080710d5a0a6c5278353193a05bc2ff89eb29e905be0088177005a02b4821914333460a3c10884cd182501c60169145208e0a3c9c195528007007c05681770202004425a8071000605c414c816f050e1ab4163416f802205dc0168049015a001c25a8119069205bca5e816b216905c60018071003e05dc0568011034e0a1c356829b28e61b6416587612909000e038801f015a05dc0808011000e12d405386610026083c001816f29ea08940b883d70cba469446285d90b6108960168049096a52f404b816b10fe220c84990b123f221e4376931b00da42e415d82d682df02540a38f2c800712d40568177003e01c405380110cc2004c107800704aa05bc001865d02e1083e0808dcf306e3602001c0a7208642cc8ca9143118a000a0b8c101233260dc85b416f8022001c77180ad02ee04040168049096a5c3ca5e809723aa05ac0b8816f110a0af484990b11afa35fc85392230baa4d745058bbb044a5d82038c01f02ee02b4008807104c2083c3228286841f098400f8177015a004400384b50232647c107426180e2001c068810b003e02b40bb81010022025425a86df02ce352413081a729ea0a1c356850d2d7e2b3c56690510dce0eb2038c01f000e02b40bb8011096a029c3308013323e53d4038820f20a212e42a9829d20a9083e0168049041e52f415d81690cd90b1ea3986d90ec207a40104287814e62a42b641a7815a05dc080801102320392038c0a7002205dc3308013003e02b425a81a704aa01c425c85530539095618394f5028a45f2038d4730c2a1884c1080a7002205dc3308013003e46548a190431ba601c4a2c99a30539069e0c080a7002205dc3308013003e02b4c5491988303029c00881770cc2004c00f80ad02020396b878106803f02b40bb8101002212d4135801f03020954163828710d20a64b6381a70a8e176c25c930b0f42537c0729357078253ac22e80192e3e3322143c2c7000e03440bb801f0302042c13580ad0202004404a80a702be3fc414394f5093a15242a381fd032a51cc30d862d071e2aec0b58d88858f06041358007014e1534143829782ae260407780dd03790a1e00380d102ee007c0c08255021609ac056810100221b7c143829b146a293c1a98df1099a12d466482bb145d0a1e01681fd0972176c98587a129be4d5ca75951320c2640ca5a42558302007c0bb8011015a001c0539449090e62f40fe80ef2d8e069a077c0ef300907f69e881a7a9ea41ca0c0c0ad02ee04040688011012a001c36f810b0302069c143927502c209540fe86ad0a1a3dd44398311159e2b3440986e515a909560038011012a058493a80d1021609540564287834e0a640c0826b015a05dc0808011096a1b7c1bd826f03fa07a438a41fd82ee03440568011315207f2137c4b708f658e407b86972b0d069e0c0800701a2042c05681770202004404a81671a92069c130c011000e3524056817702020344085809502ce12d436f98a919922b3c0fe86e70a1a2b3212ac101034f11ec5634181803e02b40bb8011096a5124243962d29ea060412a81a70b8a1754c5d91c0834f58b408081a684ab0a64135837b0c12) (q (ReplayFast.packedGroup 6 0x4122073c26b13990386750914b28ae46ca058d5811cd6558c8a54093aa225d8482590430f6a4602046c46311fe244c29b407f82d6226c4548476801b051c44c803302d658ac00681b7303607fa038d7ef27325ef2003c1011475000e0038003200a02c4053807f0126023415386ad00e2000c0628e7301c25054088407f8006039c0d3808d00fe111410881df149e3fbcc649032834f04e47f740e7811a000c03f84450dbe029c35681eb030240ac0a295bf10fe23e407381df0a9a40ccb5092d3205d039e03f8003011a029c36f81eb30c240aa06cc1471d9d02c6073807f09de17540468003034e03640e680b081b303640d3c08d0d5a000c03f84ef030204f60d78ece816312d4772813d02d6150cb9f8917054a02c206cc07f09de1754046800301b207d477240d9a0560524aea9423110a17f4911856f0f5e5c6a046c0e7000640dc053820f0ab6024c001807f088a1b7c04684b90bb6151c1a780d9026e0514871858920560da43b187df24c224da06cc003041e02342a384b9069e176c053855b012601fc0d384450dbe52ccadf8887128a036401d821109d2537c81a8369091a5b3c12f893703d2474c1e841e98a8e176c25c86df2076603481581572f3a1f9452890e281b3029c107855b012601fcadf8887128a0234351800312e613a4a6f90190f5e1834c05408d814e083c2ad8093034e000c003808d027205147f7902b13024c0406c92ab0336353420195ef03d10236053820f0ab6024c0d3807f000652ccadf887f110a23e499590352066173c0b992d3036a40bc43580fb011a4062108c97300fd083e0018ecf000640c40e6d08700fd046e24684d280ff01fc08d419980825a94c9e8a53260e18b439f84fe81cf03140d3407f834e031403f40e1828639ca03fc07f01c212e40d3848903325fd2070c6df01ce07dc001810280ff000c03f81cd034e35048188d4501c1073600186df034e07dc081d033039640ba03fc07f00061b7c2ad820f0972069cb688489039a17f40cc8103069e1a8476785d5028e4f5c0019037205e40d47f78bbb0ed2155a107c07100061b7c71396d109b212240fb963309d25a640d7886e80ff000c6a08007014e035426c807f0126083c25c90310bb619da107c62b00061b7c0fb81e9a06e40cc8178413203101fe001807f1d9e1ed481d862b206e1bb480c407f8006029c00380d51a825b4430b84d90ab618e41038d4d00fe000c053800701aa136427481afa9f640ca03fcf1900fe093478e41a780e2000c7134181897229220aac885265621fc48481470baa05cc49994fa80e3000c003900502aa01c40188049000612d4053810130ae014c1d696852aba0aec43b816b272e23bc0c081a724d204420d3d167076242720c0d5bf269e40c4819813702df13a487141558006001c80280710006029cc2b816f012640c4003806b021601c401884b5020255740b5844500063fbc0aa841882df001c035810b00e20124b42887711de4e5c25a81010062000cadf930f0ebe40dc0d786c10c0501c6003807100064012099c0a701a901c6038811b800640b2072c5d50216077c27e80ad82362cda038c0ad0266625403580030dbe029c10f80031a8202b4099989500e21b7c072816f22d244bc9058a5322b905bec4a806b000609a46a08101000e1b7c2ea810b14a6180c0b7901902ef091c578817189a22baa099c0ad00e201ac00186df014e04cc015802f2d4a087c7834133820212d403880a7012660dc0018ee5015a43ec78e80f7897213ca056c133015a18ac2198003206218ac080806b0006001c2ea810b0c0605c40019034815b04cc03880e5008204040358003000e1b7c6a080ad01ee17540858a530c0605bc0b8c70d206d05be001902522c200bc10840f79a8201ac25a86df22d244bcc6f920b005e03cc8ae816b01ee4272056c0032062010424384592bea1d9c27f84dd0c2e000c6a08639040e02b2099c06b01cf000c053800701a90396053855b022102b60019019096a04042ea840b00063fbc2ea80410006350408084b50dbe4ccc815814929ea16c40b481b9088245c425c87b5078d01c60358003014e001c008c09501a9000e0538007002202b40688071000603940b781332036039c7cc413380e203940688e2a81cf04e45c782971c41039609980030ab601c4073400380e205dc06880031d3e03947428011015a51cc2fe8d5723ad046e2688b248007004405680d1000601c4072817702e2421c74582ab197a05bc25a960924d21ab41b882bb0aae046c7418e4107ba32720bbc0a70022034403880e50d72406c7154171814e0044068807101ca004c715416f99a232ea072c00300e2034450a80e51c6904ce0018a1500e2034471a40e581ca000c03880d10dbe04cc02c82d28267004403880e70d461c3497c86610006010c13580d10dbe03dc7168e292fae155a077c5fd17750396001807101a218ac7194071815a0404008802d000612d405380711992557415d816b24d2406c7f98003002202b408084b519920aec0539269203600b4a5a8877272e0394038980520aa4c3c14a903c81cb01c40568101002200b400184b5014e62a4a5a8cc92aba21dc15d816b272e49a480d828721624c3caf7829522f901c6038800303ca02b40808011005a034400384b50dbe029c1358043142a039425683ff116e) (ReplayFast.packedGroup 6 0x19048f88edb0e263b82070c007005e02042ea80930202042c2da83850976652424380e72bc61ed476a932d10ea520c350815132420382017c02f1d9905462578101079226543308091265a557443b887510f605a446891f911f24cac489978523fa2e1428381510c1e115a0a8c1010baa13a444085391662157410293a48127001c700810b0baa001c040810102a206bc0dc8a09005e43ec04941b98baa12ec23d84d30bde07cc210846d00860aa49c884590ece13a427f84dd193a1be437b82f524ba652c3d78ed90a7a530c48b8566835f18ac07384d5035e54bc76a41af82021754049d6dd0125054608085d50b69024e79b8eed095e102a040c0cb001b000c76f4007801a001c81b400d814e406c0688007001a076471a400d801a001c049808102a23a2c2478101005a43ecc5e91a082a3001c0a884bb04d606bc7248cc51d2a15340e594791d4a1ac42ed823303d209049ad41af8976630401694b510ea23e408090fb237237e48669483170a1abc28387c1047226bc0fe415180063ab48de8101005a43eca5a98f323990206049800d000e415425b800704d611ec08581512d9e66440d798bd09a607cc3298e3503724d3422c8043010207f20dcd6c729ea4332040c54d02ae4d340409808835f000c75691d1005a176487d8b290bb64732049c00d000e024c0d78e8b231e00b4c62920331e646820d7c487317a38d483098c520e5024e00397a9000641fa006c0d1001a05ac00381b90126001c23d8139022a0254085815101c30584563409381c2175404940e19d3e46c42578608812706ec1128e94801b034400380e1000e06e400681af06de024a0d7c00702a2042c00684bb08f6134c2e28095035d06e61438e8a835f5b742da40e19c9262a486340938126072c8e098a91d49024e8d88e9513a646e2006c0031d5a62a48e44007800e00d40708093001a06bc09c98c9297e52cc0dc916f0dde45820dcc00308fe176c0889038835f001c0708093001a000c81c80b11fdd003601a8003001a04e45f494bf2966221491194f113da4572006c1af000606e4006908722d242744bb85030ee50036be5800d2d3627b44fb912e837306e4a4c9030837306bcad3902e801b00344359499225d00368ae800d225906be00189fc81c30254053809301a902c625d849a81272084003400d89de55fa003c0b1000e03448164007816206e40498007001a0764737400d8372568c0dc80930162001c09c84bb001a0764731958110fe4afc2458e86801b0384bd4800c81c3038474181bb1d0903860168225297e17548c5400d82d604e40ec8e631d0a3a2401982932b0217542a1889b294a15fc443887f11520032003d0991c82001ccc640b1837212ec049826b016200f4b6884d9091203443b380e1035e18ac30f81cd1a8a1f020e6c4ff206227240dd902e835f024c0dc80b101c205ac09c80d10912136425d80a7035e5e9481d85d9039a616cc1e9479032a15c42bc8b6c839b13640888571301d06be26c84e901a20e840e685d5035d0736897887122b906be09c81bb0a86360c89640e181a23fba058c1b90126073405881d91c4d02c604981b9039a02c4ad1855b097607640b5813901c2134c23d8e25045238b401988da81c304e471281af185e5602058c1d901c2039c23d95a30161038671781bb1c5902c625d81d90272134c2e28e2f1c4a02c414980e0839b09340d381cd1c79093671095a3000e3fb2112c139020200b49488476801b1ecc3dc88b10019084ec548e44841f1d9c25d84d304d6039ccc893ef269617cc38081f30b5211c20dcc0930372083a108c0032071083e001820f027205ac2cc93631c6d083e0018ffe80ff41b400185d500fe3ffa0ecc139039b00b49c1809682231234af1409381260734088902d01a2024a088c11103b207fe068903083b35b4426c87671a16156c4e8988f28b2603a0e6c0930373000ca58409ba0c6072c83a40938126026c0dc95a3205906e60dc95a31c4d06e6c5495a3206204462a6980e8137000c0778e3700061664088829519925f5c8244093812638ac003901c812709ac049809b03720734080802d21f5073625d8e2f1c4a07342a685ab08f651e471997a50d42076471c41cd9c4a08a41ad41b9813606e40e641e982ae176c2ca90e283b31c4caa141cdb01e0dbc2a68e9a837300b4a5a836f04ad06be71785db1c61055600b81b881370254053809b01a9047e31e8e26813702c404d40e19c4a38cc718860530a261243d98e388163051c259815529ea5604712409badba1754c07836f0a76282c821409384d6000c81c800301de029c04980e101360a5c05841118006270471b40b1800641b204dc0030ea6289c04d85cf02e6047a04dc003144e1d4c04d888310f2044443f80b108f6041c74b94451d4d0446001914b1d425ef48e340e1814e121c05880e1052e044208fd2930135044600185ad29ea3a82070c4870162029c14b84870162000c07091c30f6a047c8e540b180061d4c513809b10fe47e483698bd12b241d2049c00301de042c2ad85d5028e02c4442892f265606d40b48093022206dc0d784b90302154c1bd8359087e04d407883a4836f000c83a41af86f60a6413741118ab602542da40938006156c0588885244624bc049837b05320762077ca451c6d024e24381470baa024c274845701de))) (q (ReplayFast.packedGroup 6 0x1a9c25d95f9069e15542a6813d0072031402080af08ba4c1c4ee8a10815f4b3c4cc84fe807304f401c80070d4e12ec1a7854d073607d406280af20a2615c71840af8292175435384bb069e14ec0b994f5015e546c7154225aa5600dc2ef41f5818a419c7178053209d054e2fe9210827b00e400386a709760d3c29d813d02a605240fa822505120a1c35384bb2bf20e6cc548cc11d221efca41921110fe1bfa143c6a709760d3c2a68555073611ec1438d5f14350a26003839b0d4e12ec1a7853b0aaa153409e8153007205240fa82250baa57e47098ce70f7e1b543d782871e6e520c43a8917240615bc015834c850f1a9c36a92cf2a25089600394f5000238020fac6a709760d3c2a68555018504f601c80070d4e12ec1a7853b0736054c0a481f5050e04f4a8c8224850f001c1cd86a709760d3c29d803902a607d40a482872a324142143c00703ea034478e41ff8bfa513a0fac1490baa05cca7a800103fe07d4706400182e61754a7d892f015e5584453800129ca24aa0ffc14903fe034478b41ff82e617540fad369015e245a0a9c00707361a9c25d834f0a9a054c01c40af896647e448480af0b420aec3fa86ce82a70e140f781ff20ce53d4717413d9c26615c79740c3ada2136431684fe8073001c01c80c3027a17540a980cb2055054e08586a709760d3c2a6855507360adc065815330aa5b54ac581df023e17bccba8b36827b1a9c25d834f0a9a410435384bb069e15341cd82b70196054cb6a8e7322ce014c8a940c38072001c35384bb069e15341cd82890186410c0f794f51c51030e00386a709760d3c2a685552bf20e6c061813d04d61efca0c9032827b042c00384bb0d4e13f4143813c8187001c35384bb069e15342aa95f90736029c061826b0f7e506406a40c38216001c25d86a709fa04f4a07887303ea17bc07c864d0186134a144c039000e1a9c25d834f0a9a0e6c144904303de53d473f4289800e1a9c25d834f0a9a1554afc839b051209ac3df941920610a26085800709761a9c27e9031050f21cc15785ef01f248442698683091e030ecb397b88073001c35384bb069e15341cd8d0b050e0a24061803920550a260ff80d1027b077c09e42878d4e12ecafc87bf2da109be87185db097220ac42585b9317a05dc23d92c084c31224c5e42598baa41b20c4c00303123d3a0d9c0fb036606b212bd0d5239e63248d6425582d605cc867424d85720d7a120c4bb085e20ac93c88070bc261442de85bf09c261ac9f34233872e16a437b8470845357d4afd93bc844b62a47434205828e08140dd918c8397072c148891b1e5e503c79541cb9dda072c7744205814e23142e590ae835b2b7c5e881ad16d9038607096f283eb08a476a905d1c5a051c08094c883b324bcb2941cd8bb2180a0dcd6d109b203863b380e0835f24ec4ee4177a1c662e453741518ae20dd2017c5db0221001e0018007207205dc0e68007035e06e4017815103b20bdc81641d9814e0654085811f2066074e0b981d30bce11bc2178ad883a7173c0b98ade839b001c0dc8e2700a640ca0dcc0c5035f001c0d74051800638da003c0cb00a2001c006418983963cf2028c0cb01a20142046c50b0efe0232028c051005e001c0dc81891c0106e622285db079a622c7008edd14ea3b6a0c4c4450cad05de1ae802e80a3032c068805082a302c40174051800e040c085802f014e02c4769805108f662f40ca829115b50146003810b005e3b54028815f09da12ec2ed90e3336e13e40e981510fd5040e0808e0080a30144276845f0bb662f424782ad288a21d47008101240600ac7708edb01cb664c2ec877f1695014622f84ed317a121c1e6402f80a240c4017800700a20314767402f80a200bcc2b8e2681030b3435993b70bf248aa028c007005e034402880cb00063d147a38e1100925a1443b88ef243e28da028c0cb30ae000c70c85d503ea380c5108e17092e5b741ef402f80a200bc81840518372031401781b900a239bc08080e480a340dc001810b023e020481c81770206076440d8e272066350c69f94f500a204dc158410383d2040a0bbc4bb008235042438a072bea189cb7984ff09ba0d3c350902f095e06248194081800640e40e68177023e042c04081d930a207f623d902e83b340ec12790350e261dfc5ad4177839a07a4134810b0baa02047389161225a04040bb40818972076481d88070bc202020f4c041327a0c5498341d98216175481a8713023e180a0e6c3c90082121c3da95f50c4e1fa481d87b30216047c59841b9805e06be0038ece81c313fc26e980e805f03440174093992659d464a402f819600bc0038edc805f00bc82780cb005e001c70681010baa042c27e9875015900be065802f000e3b5a017c0cb000e00bc700408186c263dc25289030c3216fa017c0930baa001c0408101021616d401782a90086040402485d5035e3b5423d930730a218e407041af855212ec257815101c2201c2f0842106c2218c252877d0b72141c04641518d621d2a070c603008603842689263160618cc36187e916990386c5d845915fe22043618b30805f001c04085d50126040408580e1005e11ecc5d98510976180c1e481510d5e194c1cb870082a311ec0a8951329d62cc43d98ee082a322049f783e8805f3b540178101265a21d447c91f90baa180c8fe95d90576) (q (ReplayFast.packedGroup 6 0x1ee053800700a200e40b09929027a06b4044807b01aa001c04486a7027a12ecafc865c81070e34825407b8d4e123403d80830daa48243ac832704c61a6432483e081071854310878d064e10f203dc4bb01a2123408886a72bf20d3c1e488cf072e16943808649011603dc908869f12d2020c03d825f2c8620f41b6895708dd03de35384bb2bf24a6cc1392ae811712ec06881110d4e57e436a92af066a0c9c19880f7021a10ac237883c8113029c0038039027a06b402884fd09761a9ccb380890216022caf18b3d091e119c2348701148e1c12045c0890442001c0538039027a06b4028816109761a9c06a821306d20e5c90886cf0e021d8494d82eb0be65f0c1f040898442001c0538039027a06b4cb38051325205840449211057a578c4b4808b058f20fc3d4907c857b001c0288039027a029c0d699670112484411084bb0d4e0d3c1cb85a533661c046a6865b05630a9439a4221800e029c01c813d035a659c02886a72b161b54044810b01aa13f425d86a70426578c59e82e5091e119c38242138d4e0b941cb86ce811313f425d86a70426578c6c68089121e2cf42d9834e842712ec1a783970b4a1c046a688d2835b12ec35386112dea17844038701035a046c343851f01a906b6b7a85e1100e066c3ee87d509761a9c38086112bf206b406a848f05d20b943298467242218eca0180cd2e9216ba0d6c8070bc212ec6c680d1319a090439d88630f1e0cb496a9940833712ec35387010daa218442d868306ce248a09ec05109fa001c25d86a70072029c0cd85ef2bc604f40d6811b01aa084c90882af04410a461de834e835b001c02885ef2bc6029c01c81953252058425d86a732ce06b46c6808901160ab40ecc5310f52300a0d6c0a700720654c94816102160814298413d800e01440cd85ef2bc612ec35386d5027a046c109419b814e0a4406a800703364844148810b035a07640538039032a014427e992902c20bc417286cf10923fec0d0853083370a4408581ad0336029c01c819500a213f4c9481610426578c42981738a6205ae0b581731ff10a4600381ad0f921ebc0cd81d9014e00e40ca805109fa64a40b08111091a0344429885710921b3ca08902b05321a7c12f96430a6205ac0b98291118a570c86142998c4a1b4c112d489018106b600380a7035a287406a42138216029c01c819500a213f4c948161000e12ec353868d0d06072c2988705092205ac0b988c505760eb472241cb800e18940538039032a13f435c80030d1a14c40b58173118a089486141ad800e1a9c36a819b0bfa562c14680512b4e03440e590308337076401c805109fa001c25d86a7027a06b41a787c909761a9c9f0855909c23534c6688491ff6066a0d6c0a700720654c948161021608142988abb16d2214cb3b852f035908160b581730522084c861413d800e1a9c36a89ad02790766cc18006839700e40e581d92d36081209ec03900a2001c25d86a7109e0d3a028c0070642001c09e82bd014e00e4028829902160ac406a42bd89761a9c33c85fb26c90ac6cb382ab0d350ab648787952b110aae25d86a728f20ea40bf85490aee263a14cc6a7092a1f6c2f397a501aa113cb939790827b001c1908051014e035400386a700720144434815f033204f410c80a709765bdc022829905531f84afc834f13ba57a407c429980a2001c353813d2dee011401c886902be066410c80a7052f1b54143c6a7097657e41a789dd26a508662408308827b014405380d5000e00e4028886902be066425d86a7027a123caf183a909761a9c25488eb0da904f6003803900a221a40af819932ce042c09e817f89761a9c1a783a901f215dc0a8d7b92bc504f634d800680a312ec028848909b20544af14051800e0c84068855b000e1a9c25d95f90072000c0538195027a057c0bf8199085e11bc1a785490a9603e40288111075215c436a83950d020c0419a83270662227c0868815179e14c45ea8bd30ff20e6438440518a92145c2a584bb0d4e659c02886d50ae615dc0cdc8052bc50146028890e833312543ed85e700a505fe35384bb2bf2569c6a684832c6a3634c3397a50ca6659c217834f07524e7caca87f920b23b8480098c920ed04f6434800681ef0bfc180832706623bdc1ec40538b1227cc2c64051902a03e419b92408073001c0bf8051007204f4065819901ee000c8b69173281e4592028c039000e066c09e83b100060144029985720ad014e0018053233506de83684ef20ad066e062817f850e001c07b803905320aa4006800301de05fc00185ad052e0154a6481b682ff00e414382a9001a001c053819b01ea619c0bf419b800e000c33c84e920da53ec83a417f88f612dccc880f50d26005423a817f094a1554a8082192a260cf4c47865882ff12dc23d80f50d26005423a92ab3322327435586a90bee0cf4195833702fe14640cd872912d604d43c7816707660f0442e85ef09a50aa601c828705320034001800701de0aa414b805505560ab42679650855b000c3a994c920e90aae2a697f485535b8c0034299800e0a1c07b82988137000c04d4299850e00e400181f701350a5e001906280a7014c8e142898006415c0018e370006014c83a4287800e00e409e83b10006415c001906d1dbe276c83a413d807204f400184b70972026a09ec54d06a6001a01cc007014e) (ReplayFast.packedGroup 6 0x46c380c30b564042019c35d1b0e03bc03f802f006602c407980c309761a9cafc847b09a607cc2658c9d0ca6253a079cd8701e6030e00080c31fd503ce00084bb014e065423d97a53322404c079829301ee254487040f79186405c3898bd881e70004987887f0abe403a019c001014e395c0588feb032a03cc72d822b3046392c7278033051e5cb4460943681e702c446180011fd600044528e5308f65e945ec87131cb903be1ae807f0002029c077866101e602c47f580f70026299207bc001220e229488140f381de622c2f389e481df029c000807f01de442400990f281df029c017807f000202c425d80ef01aa3facc1180f701e6441c82191ed027e43840ff91d681e700b425988c3129203cc446824711de047c4a390da823f1cf43af828d02a503dec118e511c9e5cb418589471c9503be00080ef1c9a43c425988c31292070444688ef21d648a444e40ef80021042017c02f016212ec245848909b212ec07786a72bc615c4a3c40ef814e065424484d9000203bcb4c900b201e230c5eb40ef89b25b441d082011a99028e2a6834e805f02c401780a301620c8406880ed01a2120cbd29967014e065400090f321e240ec461877f17b500be068802f2b4e03b60008a651fd5030e000900f114a402a051c09b0002029c41c807e81370004802407f80023b2a03dc70108ce2af2029c6a7069d014625d837480730ba40d5400d854a4842003c6a724220f4c36a40018072000c0008051026e014c077800720da3ffc2cc8e370baa28e2003c007149e0144006815d00720004029800301de042c05381950196074c83a4053818a00360288039000e029c0b0815f0fce014c006807b0972151cc5e94df03261144a3c81af2a9d01ee01c800100a6003400180ef0216029c0ca8255013611ec56d4053800e00e4028816100020034a50848901da62f404d400d800e00e40288161149e000401c8003001a3ffc82b98c920e9014600380512956000401c80032566014c03d80ef00fe003203dc0390002000c959805300a2001c490800d20da3ffc0dd906280a7000c000805301de042c0038039149e029c0ca82551575014e02880010072000c24498bd001a4ac400080390006029c0ca825516cd0146000800300a20314029906d20ae615c71b4053800e01ec028c001000e000c029805104b2001c000803900a60144001800d20da3ffc4a5905680a312e42a380510bb629a2029c0390002001c00180a7032a095402980510006095435680a3023e0d3c06184b70afa03dc0c4411f80a2000c12a8573001a03de12b92b10bb22db2061c587099e0d3a051c6ad0512000c36c86d5051a17f405184e90ece49846a68189259a415a051c05100060954c008811001a095c9588b6f16ea207c5b94053b25213f40db8b6880a31f6c2f3858900a65542000c039000e029c35384bb00020d3c0288041312a030ca5580a302c6022415b9855013e4c1c156958a8187010406286a709760d3cafc85470112027c98385eb319d022626e80ae80a3001c35384bb00020d3cafc80390112151c46784fd00a2058c15b9855018a042c06195d10c69030eac580c524221a9c25d834f2bf2659c08687010222032c01f86bb0b5d014600386a7097600041a780890a8e13f401c80a701960144061811f0d4e233c1e484bb069e151c07b83ec823f032c06180c502161a9c46783c909760d3cafc958b0daa0adc31092af04820c9c3c68d79021a1fe2061c6a730aa5bd42f08807136e0904343886280a3031408582b50d4e12ec1a7854709fa030ccb38051021a1c041f681118ec217cc31d410d8b4e0442028c0c501961a9c25d834f0a8e562c15b824108de261c02840c38196031425d86a730aa5bd42f088070482123c380819b10c6028632987d50f1e0c9c4c94089800e1a9c25d8001069e00e404480a10146058c15b9855242217bc07c86832bc5028e35384bb01460d3a050c001000e12ec04480c502161a9c1a780a7014213f406185ef01f20864af186870e5a2cf2061c0a7000e000404484bb018a042c05084fd00720654353834f30aa043406187570ab2138408f8abb16d614945b4411f807205aa061c0a7000e000404484bb018a042c0509855021a1a9c1a7853b0396030caf1884d32e1043600080c500720432061c0a7000e000404480c50216028427e8039032a05ca050c6a709760d3c2a4819901f2086428b80a1075215dc45a95e281430314353958b0daa02841434089800e1a9c25d8001069e00e406184fd0112058c15b985524220314ac585ef32ce03e4156810b02a1022606184fd014e00e40ca80070d4e12ec000834f056a0314065884f021609a490886d5056e0da42ac928f0112043609d908930ae07d2044c1d910a659dc04440c3800e1a9c25d8001069e030c051c57b0146562a061c007000201ee01c859280a3042c08f8ac48003001c053805100f6022c00080c3021604340d080d532ce04f20d0c6a7119e02ba09ec26b0d4e12ecafc834f319e634c22b82e509a21b3c088c5b31679043625d86a70c225bd4403847b01aa1c0446982e52421030e35388cf0185022e25d86a7090e5554311825126ca60ac177869f10a61422000c0a70072065403d80513252058400384bb0d4e1f64085820515760d3c08081030a7638bc0008e308113068455d81b316c9))))) (q (q (q (ReplayFast.packedGroup 6 0x10601790330186026c017802101b6012401680410a7a171c0d18a0b205601c48b090a12d4e140c03388fa80e3171c29e8a0b205600b402481a30ab612ec03880e720761ecc80c877f049e01fc26880e081cf171c29e80010bda3fbc281912d0bfe545c07d89f0808300046c380e71b8645a4020897481cf000403890310bd2016c81d80e1049e4062070c77f0e261ad206dc0ff0001010625d85e90081030e01080a50042030c039847b005e40ecc40903481870084000847b3125029632681f2813700bc767407f849e4e4463d863305cd01f69d0930680b7016c0004073ad5648bca894067a72e5fbc8124041aad200ce05186af0f81008600080d3205a000401985e3014e000c020901b0976019c039916326a20bec010407380ce029c80d886b00e601fc03e901880ff00042f18031097623dc4819535269e457425798bf10ea5af2039d351205d019e053901b206e029c80d886b06ba406400085e300fa23dc9149535311645a2019c003008200cc053901b206e00044358067225a44c436597752d4e44bc47d85e9309d019e033890314c640ca033c89500cd00ce05380030082406c035807300fe44cc8f6803322e901fe03980a7203600c421a800110d644c403f912f09de54d4bd885c70a7a23b4af386bd2a4101fe43580a70bd2622cbe5875f11da02c44964073814e406c81b800100e601f447b976680fb22240c295bf2062140cb4440738bd2622c03e888d11de01ca03ec06711ee01ce914903480cf22240c29317057651d4819404180060104033835d0002178c25d8ed5317e23b452140678082000c25d80731dae54d40338ed480e700042f48003008200c425d8ed5095e019c22484e92ad25f9443a96bd120622543a6951e80cf5f94476405b8976016a020c0410006012400080730bc6622c0188f11089623dc43e806680e70104001806b000201cc0698033890200cc01d84c080e7010400180311e22112c47b887d00020124033c0d31e0e487478f40558bc662ea020d5a31d9d00fe3d787bd084500ee39493f480671204033864d2952481c34a402f81a60002001c0030002034c7134021806a00048b1916b207612bc02a84ef1312174c47695d311f24bcc8514003819e00060018001202a00040108033007600bc065989521e500be01f80a701aa029c01780210066022c35384bb2bf2361cc0782cd264e0a6ca398a1d24561e9ca2f98d329fe092c00c85f932b60bd201dc0330d4e12ecafc8021005e00ec0659479054e0fb4ae898d30f7e0104076403b813601cc01d80330d4e008425d802f000201f4b5494b880fb361ca5d86a72bf23bcc86f802d290621fc42c930f0f7e0a34908407380e600048054073806600fc01084bb014e11ec26980d5059a4c9c50e89ff0466212493f40418d4e12eca3c804101124c1a019c00114be00ca01dc001007e388a019c073000200cc80980a7000200bc01f86b300fe388c805807d0076035401686b3097648aca41864110fe502cbf788590296283a01dc03b21bd01f600080210c564042019c6b300e600fc25d80010cc200cc7818e5b222a43d4ad18a0d075d00ce00080730cc212ec017803300fe01c403e90df21ae437491580810c8243640a5940a80fb0004ad190048067000401f86b309763814729807d0066392a03ec03f014e01f2039c021005e11ec03980e1327901ce039803f0042000405380d501ce4042039c021005e198403981e9004211ec03980cb2de664f425d9991014e187c359980f304a0a7c0f2937b09ba1eac4d34073804211ec01f84bb005e029c052845708b647fc00a84732a0601ccb6f80d4814b01f4330925b138a603c23d84bb09a60354993922b041e08cc9ee84590ab20064b6e93ab02ce07bc1778b7680fb568c06a407397c6035417780ea807f008401781b8807712ec019ccb12b01008601080012011008635984bb000200ccafc83750a7600ec06582a72ba20314ac587af004200fc06182f909de3934878803113ad00fe06580f6804300cc01d83ed054e562c3b087af0bfa031406584bb06ea14ec359802f0002198401090ef09de00fc17e8447022204dc4798701014a488c00a85670b8a171caf1848f148e43c201dc0a70076035401d80330976568c0399473143a48ac330811080771acc03e803b01a2030cad384bb00023bd4876834b27c9030e00090f2807701f42778033097600bc00080a70cc2034401d86b31dea435c9a788f311ee488c444987f20560a949088357061a061a01dc2a1034a00ea03ec001005e0b8201dc3750d6657e415081e5135a00ecc78960924220f746e683690ec2660c08f861d0b5e585c0ca933913220ab403e80da807f12ec1ba86b3000200fc14f81e526f64cbc093851307724c84111823d0bfa4fac71140338066032c04d403381e600cc0998073897600bc00080a70492099c91597a90c82004c7028efb2a6a12bca0e84648067026c33080f3097600bc00080a72b464c9c061901b006648ac779899f0fea13ec7028641006e23d447688f70092091c20e886d121221f4039867b0e2614ac2998f052ff63bfc259957c81e7031400080a701e6026a08fc25b026103de017800121dd03ce80d8eca81df0f741db40c39e06406c8854033a20a406c77e402f8136032c017800300024052017c02f02660d7407780330162) (q (ReplayFast.packedGroup 6 0xfc00184bb0d4e00bc02086d500ce49fcac492a7080a026a033c0030d4e00842ad803f005e010436a921109760ac4c66403789de579c01b868e808312ec35388eb055a26b2017c003007e659c010855b09fa1a9c00080cf0082019c36a958906720ca4087802f000e4a3c0e883a6805f000c35384bb008200fc03386d52b124a9c32983390002033c194810f005e54b4198824b12a61e743d7927f32ce00842ad95f9014e07742e284d117c603b446687e30e82035c48e40678082000400180cf005e00fccb380210ab613f435384bb2bf2029c033958b0f5e1e74ac4895304961d8419c833106524a9ca96810f0ca604443a080cd01de020c946821b2432138407540838bfa156c0ee85c509a2020c794884309de11341a788f30a76556a033c0410002000c067803f32ce00842ad84fd09761a9c03380e902ca0d3c0bc855506720ca428c810f01d7074459e40e9800600842ad803f0082000403382b3029e213ca3640e785a205e2033d27f09761a9c1509707102a0dd4203840501d2213a020c0210ab6000c25d86a700021b3c38080eb242203cc02082a1019e01141388066808300fc02080210ab603cc94780030d9e0004017996709fa039c1fb842b065a0d940ed83a681cf00fc02080210ab603cc00180eb24221ebc25d8001019e00bccb382a104d20dd429d80f70b8a13445f188cd01cd03de413903a81e7000c075800c81db158407340eb8082000c35384bb0e020004067802f2bf21b4c08880cd0d7663c4020876100061b4c01780210002029c07680eb076a5bf2076c00300821b4c3e140eb8d4e12ecafc870102221b4c06780cd0d761f44b0b80ef0ec217f43d7865333661b3c2ad84fd2c1207941ba82db073a0674acb89910a76086c273924508d607742e280e71e52210c27786ea81cf156c04994a5005a00d4715409389fa61d45d740838ab62ddc48e404180061a9c25d87010d9e0004067802f007e659c010855b09fa562c36a89ad00820114a4482db04e609c41ce806700fe10ac1b281db167901fe3fc89610105019e25d86a7012611ac024c1d12bc50106cc08002807f000c35380013126012401f868d00821b5201fc003007e484400080d3051a00842ad81df2c0500fe010855b09fa000c00085ed019e012448286a70976019cafc85fd0c4a188430a804500fe1ebc3ee824b06ea14ec01f816518d24e3c14c82fd2079038619e98410a3a2cf2033c86303aa2cf439683748093000400180cf31261a9c25d95f9091e019c90886d50f921f5402488470f1e1b3c33f82a106ea0c9c138865308d6011442887408093000c35380670daa1f543e487dd24220a340009893019e17b406980210ab612ecafc804904d203845fe896c81c3123c329848f09fa19542338b3d0392321492287410cfa31a44be40dbb12617b433f886308ce030e0ea8b3c80cf00040019893019e123c2f680d3004217f406d8067108e1d6c3c7958b065a0a34150863b0e76146449e804701865ec481640c39c4e64743cb8f1680cf000c00080d30bda624c06780db0bfa123c010855b09fa12ec070958b30a61ebc3ea80c3008a09a4088837500ce5bf429d884f2056049c073814b3239039e17e8b7d20a5030ec29958b0d4e12ecafc80c281c3200cc4985ed09761a9c3698865038607540e78b3d2556119c3828273025a23641a740db8d4e12ecafc819b0cfe1f7436981110187033435d98f0813717e410a409382ca0d3c0928028812313f478698751c22091c5f8402180421e7c000407f8bda2414c4984bb0d4e562c36a86830d1a1c1443281d5167a09c445b406789760dd435386d3022218ec42796fd0e0204ac7fd875508d22fd202dc90f0f2a05e2024c2a12421010642386870cfd00fea2c8555066a32141d34021800612ec3538001014e2444067805b007e0114010848105521a9c14b40218976033c488848f32ce00841ba80410ca603e2010d96709762444067848f0d4e17a401081c906ea03e42bc97b8807f000400186a7007e12ec051856480831a9c25d95f9272632140bf40218bd25f3c36a80210b1900fe2f4982d0fce056cbe786d500431524b8b400380060324000400380820124033802d0042000c00085e3311a00fc03f836f01a6458c851916b022e12bc17d81410a8621fc4418885207623e443c92230ba65af42b440678042000c00085e3311a026a024c0210006000406785e3311a38d401fc00100060dbc069804100fe026c048802d007e0124033903a8093000c000836f008201fc04d8091007e034c2f1903b0efe1c4c81887b30ba6024a01fc0490002034c17d802d2136457401f98391106221443c92231175024600180410002033c03f85e301a60dbc04d80c3098a024481d8e771c7a39c473987130efe63ec2a18437095e1ecc2e9891f122e225c48a91f911f21a844228b852bb21fd428386410b7a521c38540c38002033c17d8e2c8137030c01080030002033c2f180d30082026c0538f1f1e361dfcc9385d301b648ecb3a824f323a2fea06dcf1b324e32643f781c704d264745fc40c39dc2026e001800100fe034c17d8f1880ff000401080030bc61314a004067a142019c8b44071802e1a4c078406782821eccca8404180426304001c0030ba20002001c02f20660104061809b005e0084001862b20325fbc43f88f914c5) (ReplayFast.packedGroup 6 0x578c23d95f92b161b540cd862d08a6200c3c789dd065a0caca7f80692bd6139401482710e0900be35385ed0f120086017982a801b001c0018001014e008401f8041001a0e6c35395e3019e60f403d80490d4e60f425d94790112578c067807b24221a9cc1e84bb28f20e6c23d936501a650d413482a50e6a63342d9810d17ea075403398de80f711ec35384bb2bf2114c4ee98ce801b000c01f8001001a072400395e308f612ec353947900fe01ea006c0030042010425d8007007e578c23d93650d4e0ab4908800d0002033ca3c80f90e5a01fc044845d167a038400b81bf0cb604b49f0407f800612ec003803f26ca578c23d80410d4e51e407c85f900420ab4908800d0002034c15581d505161bf407b40418006001c01f95e308f6000425d936500421a9c3ee87db00820e6c2f28245100e0bec0e799b3135631a43d4905e8083008400187db000e00fcaf1847b00021a9c02081c9301e01ee39680891679010601080030fb6001c25d86a728f2022400180a7000e008401f80010976034c067804124220a34af1847b0d4e51e43969365286a256c1348bf5323a041c7134041abc611ec35384bb28f21f543e487dd26ca57e4318861b0da6114c487879513ba092ca2c902b270e089201fc021000e000c000802f8bda178c2f484bb0d4e51e41b484d103b6074401780370112115a01bc4bb0d4e188c02d402f81f21a9c25d95f90ca600bc0449512805f18b4369929b2f865164a7f93a109c25cda010c00700061a9c25d95f90002029cac586d530560084af180cf08f6114c227890f0f2a51e44ee87a70da2205439680c310c9008600180010bda178c2f480070d4e1b54c1584bb2bf251e402d81db03a211ec36a863101124c1c00a847330ce138428c94ff065a1e9c3d5927707b201fa003c0010192001a006c27324fe1b3a003c0030d4e000400685e33176033c00380210d0e1a344db86d524121d6419394a308790086c5d9967091e201c0cd80a10cfd001e0018001001a178cc5d839b0976008401781c9064213f40b280070d060102017c0a70002000c0068021005e178c48298bb01a612ec353803705a2070c0ea803f09fa2cf403d864f2bd6484436a83cb08564a3c9a1407b800612ec020c6a70cfe04341a7403f82ee4ec201bc0a70002000c0068021005e0e6c01b921106421c740008003001a029c010802f0bc6034c0204037819e178cc5d86210c2a1a0c33f832109fa01ec642843c805f178c48280cf31761a9c25d95f9100e26dc0cd86490faa02ac1ba843d008a17aa010c003001a0e6c01b803f0092000c353803709fa000400685e33176033c247802f0106000c01f9211006e13f400680010d4e178cc5d80cf091e00bc010839b01a601ec4d9871d058d01ee0ee922d167900fe01b84fd001a000400186a70bc662ec067848f005e00fc0e4807a807f00dc27e800d0002000c35385e33176033c247802f007e020e0ea807b821a51b201fc00d0002000c2f198bb019e123c010839b01a600fc033d689008100fe01b800d0002000c35385e33176033c247802f101a008401f929b0da65f0c27e880f01a612ecafc834f021a64dc2d79841248a637c5fa403f8bfa00dc0008003001a033c2f198bb091e00841cd80d32b164e5401f804112fe174c4184041907e40ea01fc28d006e0004001800d019e178cc5d848f00420e6c834803f18d225fc79482b30efe4db4048403f907e257a01bc00d0642000a017c5e309761c0403d846709fa2cf40df895c80430d7440384fd01b5003600186a70042156c01f802f001a00dc02088b90da90106353821909764a0c38b403789761a9c33f868124221b543ac8369054a1fb2006c001000600bc067803f0d4e0864010855b0976029c00680372bc6034c0ed85c503a2075c0e2804124221b5434f828d0f5e562411e98d50566019c767814b0f264e9c81f40678ab60d3c29d961f01250106af1927f0d4e086425d95f90c4a188430a80450082019c36995890ffa0ca418c83d480cf49fc1a793890bd60ca4a2c86a518d101062fe84fd2bf214c41a789dd28b261ec0ef94231d9d00de01f800d24fe0004001802f019e1a9c10c80210ab613f401b8041097603840e48717167a57acc768049800e0592020c0010006008401f802f001a074401bc6a70ab612ec07380cf0d4e086427e84bb09a2038438b95eb0daa56244a983390652630a006c003005e00fc35382190042156c27e84bb0d9e19fc320806724221b543d7800d251e010417182d108560a841ba832d06ca14ec1d385c5013600dc3a88ed28083000402080830091026e01b8d6f294a156cc3a8f2b0ade5204aec4041807e000c353802f0432019c36a80210ab60004006928f0a2e484427e80832bc6075c0e280408107000c01786a7007e086400184bb0d4e1344a33882720c901060208961021220a441688251869010600184bb0d4e0102033c02f000619fc367803f0042156c25d80010c4a1a0caf181db03a2019c04189672b15020ea4486d304e601fa033c003005e19fc34180012bc607440ed85c50c4a1a9c25d80210ab657e4152958b2f861ebc38f834f0a76019c01b8f2880cf00bc001867f0d060004af181d103b61a9c25d82a52f8657e431a834f09c2075c0e2803f043200842ad84fd008314c45db9467176225942cd91ba805f))) (q (ReplayFast.packedGroup 6 0x432c62d86e101dd003633c84e903da07640a3821101a60032053c163036e0aa412d80f900aa12c429e802d0b8e029ca9a807f332e23dc35087af11125172053c05502c60aa412d80f9014e05cc0d085c70cc200b406980db1499029ebba98c5038e034c0d04055843203e402a80a70552096c0b182e30cc2156c0c486ad119e030caf881c68313004ca4c81c880ab029c154825b04320b8c0c4816b028e25e40b9944900a9062615484bf05c6120406a99910cb9029e0b181b70552096c0c480a705c60a74af88152853b0b8cb8a88fb272e558c10840a7833a029c0b74189831208e615482e301a9062625b845f0552096c0b1823903120a7413582f108f603d4cc880d305aa029c2f085a90a1e054c0ae8073003e103416081af0fa253fca0c42d5805a06540cc824712710a7622f81890ab612dc14380a703265be447b888928e60a6c50e829d30fe1d84427904306f65bf211cc45f0552096c0b19439050e029c0c9953511ee2224ab180d30331062609880a7204904ee07a847b0122062409d80730a0a58c20abd6cd02ae58bc11c80dd29da1fca169c53d05a5094e4bd927f166908ee197833f04ca2f32114c179126101ee31584bd301e0b7426e897100f6006411441e5831a17c2030c1e500c2094c16a823a85eb17643e542f381a60382178c4b72801058e0b180bf1c4d0bb62f387db0589048e0918b3485d712f41a742e993965a643a242e788f2141cab18883121621e42ea810126ce14dcb598675191d040e2ad85d5020661d459b42e583021be429142a3848e435a0fec247225907be8438150814f029c154825b05c6421c10840a7837e156c05381d883d307a412b81fd03de174c3bf82a285c702f4170c0d301e50b7e2a384b92616438c26d950c85b71e044fa42d78202405a169c5c72b990b3e32d8702859b12f425283a50116170a104c4bd05ba5d1410442cb886e12aca7e42c989b61464c4782d88113232c353839f0592022422e42c9873e006416e95d721150b1ec4282a901a90b16873828d1d6e4af444184a511e21c1c36a42bd897a204215bd551073d0ad62e384bd09720862159c2ed0d250ac623d8063008622f49c840e581ca40ea0ffc1ff02de273c0a140ef895603ba07dc0fb16bd0ab605c82a885572774a7f40e9812a03a2154c0cb01e5061e2e785d9030d0a9e12d80e903850a7e39497548533145c28e8729065a1e3a14bd6752d56537a14ad6c528490a3e3b39868800300041c4428b8002237a144c00112190a1e00088a0850b00047de427380023432089c0010225099e0008d1e84c70004684425f8002340a12dc0011d6109660008d1284af00047c2425580023f6a127c0011ef909260008d16848b000467f424180023f4a11ac0011f9108ce0008fb6845700047cb422580023ec2111c0011a0108860008d06843f00047b9421b800233ca10cc0011ed5084e0008f5a842300047ae420f80023d8a106c00119e108160008cf48403000467b41ff80023f520fec0011f0507d60008f7683df00047bd41e980023dfa0eec0011f69076e00082c483b300047b341d780023f320eac0011f41074e0008f9e839f00047af41cb80023e6a0e4c0011f11071e0008f8c838700047ec41c180023f720dfc0011ec906ee0008f6c836f00047b841b380023eea0d7c0011f7d06b60008fb8835700047c541a580023e420d1c0011f9506860008fac833b00047e7419b80023eca0ccc0011f2506560008fde832700047e2418980023f820c3c0011fc505fe0008fae82e700047e0416f80023f420b5c0011f1d05960008fd682c7000470e415d80023f9a0adc0011f8d054e0008f9482a300047c3414f80023eaa0a1c0011f4504f60008fa4827700047f4413380023f0a098c0011f4d04b60008d1c825700046884125800233ea08fc0011a49045e0008cfc82230004693410f8002343a086c0011a0904260008d18820f000468d41058002348a07fc0011a4101deab18885265601da07dcb5d103a2d6a07bc0d101ed03e60008f6e81ef02ec079c0011ec103be28597db258903b60008fa52a863afa075c0011ed1039e073834e81d3050c53040e7926e16e4045c5510f4a0d3a010c6a7311a00840454055890e015412840e18d5a49a4b0482a1135a2f1c36b87dd0f924e1c066830501c1024e351809281c349a40f28bc7005208d416f40db828e0206b50829b0101035e50a821e818719e4967982a8157664425340a78cc203d4287847b04d61a4c00a8515084a12dccc894cf0676544a050c6a3052a483204dc4450b2d024e38793ba812300047f240838296566a040c53b19aa5cca03fc08f086a596ca9a40778baa01da03ec041301e12ec99387a72fb25b74040801900f9010625d932724561acc166820d1a5202c4020938f268a4dac98987c10cb60064983404189761acc040804108f65e9203dc6b3050a4c4c15c837d06f64e82034c6a72bf21efa029c54d00a5019e3d985d730910126149912c80834c9c1668379020a205201fc2af2b1500be04a949312e6057c0b7400dad4a005431584870cf2528425b890508ea11cc48885e314f9001e2f684d28007121cc5d40018002034c10880010192000c0068007014e000401780cf007e000c0008007001a00bc35395e309764d94cb3884728ce034c0fe403f8d4e12eca3c936532ce) (q (ReplayFast.packedGroup 6 0x5c5490581c911f60034bd38749038d012e00998bd0096293c119404b88f6293cca3401f8e220bd2009c013000606dc0b1802d05c624ec0ec800b0421004e00980f280175c54a039202800700140018225003e002a003c4873179000e0058005009601342ed8003000d013612a812b0cba070a025c00b09720b8c00281b702c60aa4351825b005a007c0d281c302021ed431584870006070409e870f05265604a2b92fb110e075c3d789450d9217f4afa8457002a11cc08585a92a0603ea00fc5db000606ea005c005036e08e400582a904b6004e08c81be8017002c00f81330552004c12d401f8bb6032c12d84b90a8e4c2c009865d0469002e14382a6800f293c0484005836e0aa412d8007000a002c122801f00961bb408c807e803f002c171812500aa06da005c01f00960b8c040800d02c60aa412d8007009a071c0db802d13de002c38686a3011e156c02c816b009e552c3218543079e158a040c1b7003e012c1718055800e1c340b185d5020218ba026d229023223dc44482e32ac60722025c2a904b60b8c02582a904b6001c002804d0102051c02a903b03ba1ed44bc81a080ab058c154825b000e0014026808100aa05742f0811902b662ec23d95f102dd0156154825b000e00140268081013a046402a409d82c60aa412d80070c5604640d185e131761204af88172810304c40ca819b0c5604640c9404d836e001c0b182a904b600b40269561028e221c442894524461b1ca8880f309d217f408c808102b6085c8124081810207542438456810318ac0df404d85c6012e00681c902a618ac526401f836e001c154825b0dda0aa412d8007036e5f7c1548007003e183412d811905c65a6c0e4401f800a001c0b182a904b600b40db804d2ac2221c4a2809d01020284300809d009a00b4ab088852446220c43c81470baa01dc9b3937f003e020cbb083e7047e090c02585410e6d027612c80ff02121ed4086408182c60aa412d8005009a001c0db801f04b61a8c149802d009a55844438945010222c404e8323063e08fc0f0840f250207ea04ec25b009a051c03683e700ed02063dc860b0d9901b60169561110a4cac4418879110e22c40a38293010200240368243081e239447183250baa06d4071809d0f621504a52409d811e558443f98b5028e0a4c04e88e9229d0276149808f092614fc43381e303e224a43dc9848809b01340cc80d30335013617181cb02a61ed40e3400980120134121834703f50136026840e81030d4407e925280ff092408f82210f6a04b202ac131029e40943da81d4801b0b8c0a8400b85c606aa002c1b7000e0aa412d816301e6003402a800501a6073c29e802d0b8e020c351808f0526560443f8883110a539c43c92230876002c21c820d042208140a3810100ee007c42a81752d5e01b427887210361001604786a30a7a1bc402a800503b2073c25b84870d46023c2ad82932b02221c43f894529ce1b2450285fd05de115cafa869f002a288a002c08f0d4614f4378800508f601fc53394e680ff21fcab1807f0526034c0a8407f90fe4c3a002c08f028605bc1498605048e07fc0029773127d015629e858f0d46023c31583430b8e1bc40b7870d00aa5dcc43f956301a605aa006c00d037d015654984d114cd0036258853d0d4601fa003c1630552096c01680f900aa001c040800d03420b4c0a081eb03e9003604081b70552096c07c8055001a001c0dd858f013a12dc23d999101ea0bc4a1c9867255603540e885ed038a09a40398be316ee18b430d814112d607d204ec1bb07ae0a9435687890b1e37c436b88d3013a329481d409d94b20592040c1b701f2015400680070376163c2ad82af01021ab41eb98270a1a51cc50e8df106221d8404e847b089e186c053837b31da19f4a7f8273194a0442053c0810ab603e402a858f001a001c2869473013a11ec1eb86ad0f120abc6f881b70552096c0dd80d30b1e156c0ec85ef2a6232940f485450395027650e87611eea609c35682af2c2a123c186945b2dfa0a4442784e107761cc4066817b2d01020607c8007036e015400681bb07ae28744d1821e800f003402a81630552096c040800702b600b40d7814b05a5001e154825b001a02040d7814b00aa03e404e9439204a184c003815c813b0aa412d800d010206bc07c805502c605bc06b90252d4661fa040c20f02c60aa412d80c300aa00b40a580a70102034c144809d110623c406d96f90341036e16981d48103096c0b18081110621e447880db03de075206dc2472df24d9c0e340a7855203e40538163036e096c061814b000e00b406d80d30512027443f88f92e2a05fa06dc25b02c6020443f88f92e2a0762040d56330fe0542003c16304b600b425b847b05e2001c2e2808101a9030e05380f9001a015429e81630552096c016855b0d5a035c15095cf0186097c0d682f331e20a1415a856a81870a8435695cf135a1ebc29e802d0296030c06980db31e20ad4a5240db8a7a098c3cc81168187088c07040a7843e0154154825b036e058c38880a70186074c12380db035a5be4303947e81b7058c154825b00aa06dc061800d0a7a1fdc2c78d8b0efe06cc25b847b00e6204463e40c38b9214f401687b6814f03e42ad82bf01e5003607c80550b1e0aa412d8163005a023c0db80a7090e19e4006845f2d32013c29e85c70a16) (ReplayFast.packedGroup 6 0xd6038803480b300840009087017e40c2025c02f20610106000836f007e16a401780390aa60bac05d82e30216058c0c6934730c604dc1c286ad0082077c4b9404180020634017811505c6163c80484fd0202077c56e8b3b167e2c641f9879b2b3e235c4c187ff10021c3c8ac403f8002154c175818d098e551c2e182cd0bc254249b9403d8002018c172983080730004c3a802f09fa02ec171810b02c600f426880391e3500f65188b248073040c765403781e200d631497c6805f02fc00040218002007e05f82e32009004600085db00ae6212006c0010bb6131c2a38a6f02ee1f7c073400593d20002001d39f2fe9000600f82e30422008400881bb02020014001821f0bc201ac171810b0baa2ca400081bf08f60032000c001088a044c27e8b368007175c008881b000a01ac00182e30002042c080877f0c061c4c07c82a90736659c12d816124ea2b42008c011004302440b1401185c60844008800d83b257c40064011800a0b8c035810b00060844080821b00021204b348ba7002a1a4c03c8684800b0034008801f000200d40108005043214f42e382d3332e01643d780f3007e406a010c011003e086429e96e5019e084200fc00101d5004600080eb037e004400f82a90002008425d821b01e651cc993829b00fa01a4161401f801a00bc0ec801f02c657c404d402f8432171c29e80f9003e058c05282a904b600b4041820f00fa03ca00fc0010371004610c81bf000a07dc26c9699007a12240008011036e076407c850b294222bc62c81ba802306dc2e3853d000a136400096d10ece13fc26f84dd03ee0aa412d808f002204dc0a081d904260534097892502d21b8a008c2a904b6023c351800509b213a40fb82cb03b1000600f8011000262342f484bb0c5600bc0528201043608640ec8211039e54bc0b1934d09b1000602081d9007206ec01b80112da2179c2f485c5005e058c02782190422087c2558001011900e600881bb006e5b440b18041005e0b8401c825b04320764c62821080730044b6882e1005e027cb4c802f021608640ec82110a16173c0008b40806f010401b802f003e179c25d86b300b500de00f86b30022007c25d84d30912010422989dd089e00dc01795f9014651e402d85490a9608c401c804b0eb618dc3c785f5065a0cac06f89c6809700bc008801f00821cb425d84d3089e012c6138b3c8097004400f84bb09a61224227858d29d61f7c2f98b7d0516096c0648c20807300e413440378082007c25d8011005e1a9cafc94790a92152c01b84890376012c22982aa8097007c25d86a701460aa412d80112422125436a99670fce15ec2bb828b286a1ea41778268806f12ec35394792f4a578c01b857108ad010600f84bb002211eccc880410d4e578ca3683a90a92152c36a826b29fd0106020801108f64e4430f8043260e00bc00f97a500e612eccc8804b0f8201740828267020e3214c33871313950106008847b005e007c25d80652de60102032c04b002a019422d942727de194c238404bb32211cc23a98670ca61f02020c01f00220e84017847b2f4a01cc25d845708b2271400a847308ea476432994eb00960354008801f005e0102025c25b0bd2034cbc682770499007e0068011005e012c0fb82e10216026c0b1810108f612dc0db8095013a035400f96cf0cc2061c301870d0275027604a8011005e012c0fb82e1013a007c12881ba813b03e40178219009612dc008847b005e0b8404d81f702c6040408596cf036e290410f409b85c20842025c2e1042203dc0b181b705c20044017804b0cc2040408580e904b600b4005866101d2096c0ce85cf0c061c34120801f02fd012e07b8163036e0b84017855b0136012c153409b81ee0b8408581630022121c0ec8101002200bc10c850b318a096c59396992de50046079801101a60842008c1bf005e08640cf85cf0552096c048816300026314c6381d90426035480d885f0021014e25d805281230344079402f8972151c1ba800304c206fc1718211005e096c062854709720dd40014081aa16438a017c081005e024404d80f28123058c2ed84b90235020601786ef02c500be2ed854705c601ac00197a710ee04049a081d901e6406c353885f30460a2c017407f96a219a45aa4079822606fa02cc0eb0296083a02ac7590f1d013639d87270a01007ea24801102c600b400181b70096013402a816b020228d40ce801f02c90156905800b022e1d240a8404d899a127c0b180030022512402581b7021628d43c482e90e22087a025c16f032a63140a94011800606dc0b184b7002211ec13582f12d9e042c26581f30c46186c8ed922f01ea0b6428294270e8a06ec38882d7145d004625b8011090202aa008c163036e000c0088219146a0a1c08085cf096e007c0d198c70946095a00fc7f70e22007c91c8a76802306640e38a4d05da19840e587f70b9a1dfc388820b09a202a43e2400380060036154825a8007000c1718005036e058c016800d034a004400581d68023004400282e3001a069404a84b9000619840db804b04aa406c351870d01da04cc23d93c727220704917801e80970044002800d05c60694095810f0d5a51cc0c085fd00f2093cb7f813280230b8c0084013805a002a006c04b0026000c0db8163149e0b8c2ed854709724c2c006802d00160902006c22b02d6)))) (q (q (ReplayFast.packedGroup 6 0x29e04f8eca814304dc0c1409f805e43bc0f690f0800f000424384572bea005425e8095016e001ca9d96d1017202f4315809f014213e427b80a7021647fc05d830100f2270c17540bb805e0854141937d05720cd41989819032d029e19f80ba81431dd4c1a8327012201e4051409f8002001c05e84870bde6212003c0010172001c00f40958002121c00c84bd016a0284b6780952c92022cc3c4095800212f424380a12d9e115c05380c5013e15c469d8094818b000425e848701425b3c22b8019180e025205dc02f065e09941df40a78002121c22b80a109f213dc25e8be530ce11f2050c001005e121c22b862b017a0064b68988f0082027c2f780a1180e08dc5f280bf2a060cb4132869e814300bc34c8695045a1e1c132409f8002121cc4240958d321a541b5983480b7016caf8807d236d016e017805b22cd0226017903480f700bc8194075805e1eb48ba4071800201e42bc82ea80cb14bc2948bec806700bc213402589ba4e7c27f4019800202f403d809f2da2058caf1847b003200940198065021602a401a8aec80cb058cb4c810b0152011e5778af90a4e2bc2019c001005e00cc012801900f60254af1847b055a623404f96d102c612f413489a5132e1704021821709d2011c0f380710f8202a403a806510ee031cc1d944280e30ccc05340478002578c95b80bb0d5e21941758577311d00ce000807b2bc611ecc4684bd07c50096000801900f6578c23d82ad311a027cb68823d004a0a3401985f917fa4c64061403380020a349c24025805e08f400c807b2bc611ec156988d013e5b440b18025009e011c01981fd0185011e027905f005e013c023823d17fa07f42fc8043042e13240144025800200bc11e8025003201ec04a95e308f60ab4c46809f2da2058c25e8071323a010c10b993b09d200cc2648089018a31c44ea80a1018f3d0c7808f4b1e7217540808534818b0da43b283cb2e0502260178001047a6474c9d821710ca5edc43183690eca022440492cf09ba042c1a7830f0dee017c5fe81691e863c047a5940d1e7100ce000993b042e006404a807b097a4c1427b803310ca5edc2bb85908067010c01992a326b100ce000802f042e64ec0128095055a01ec25e8c7100660822050cbfd0bf265ec00081a928521cba044c23d0dfa0e2c37d8bfd0186085cc9d87652ec613743e6407182c600b404c888310f202a4037405ba7d246ba012c001005e006403d80952bc611ec156988d013e5b440b184bd24220e7c3538495056e1f74146805b04d20b7449887050bf251ec9c7812701120054023845d09d20094c8e802700b201f4c6f4025804a51840178f1b2056052477a4025805e1ea408e8f1e8033000404a801907e20ada00cc001012a0fc4b68816300f6623415695e308f602a40859665013e00649288025043a02842fc8071204a030c5738af303f22b8a012c02f012a01ecc46801918c60d9c1a292512bc61144b688163055a11ec054810b013e0a64b32881b182a00041c286df05ba00945728ae907ca670406381da803300bcb68816300f6623415695e308f602a4085809f0532085c22e82690032028434e802500732bb401c8af0812b000403d988d013e12f404a8791065208a204ac0af0002025403d809f097a00041298826812b000404a809f049624c205fc00108f6544ca138be4812b000403d809508f6621204ac001015e01ecc46809f097a020c05f822907ee0fec04a82d0818700bc0b1991d004e0164c629160817f00bc1958337086102ee11789aa815f00bc81d40ab805e058cc8e81a700b101ee00080b900f502a6017863c80ff00bc13481630c7a01c481a407b800202f4000807b00fe15d426b407f80f6059c0b0800106f6048c26b407b81561acc000802f0152179c2f696d105d613742689391015e4b3c27f872b0eba01fc03d826917c641e203dc001005e027c03d407f800200bc9c8809f2da201ec017810b02c609a45f1983b01760404808406580ca2d5c5ad866516a50196032807e81772b2c56786bf15a502a605480ab89a2115a054c09f05c617bc000857109ad029e01780a6813f000405c809e814f0c9c136974e813f027c2ed801e813f029c04f835d003d029e00080a508f612f422880410b2a151c19a987306da02cc2dd40a5b10a0002050d385000101660178058813b00bc767409b805e3c9204ac6af059d024e88090430126412a048c32d29a9023640c87a50db9020e4188837010620ec4198c44810720dc6238841194d01f6016829480f313e44de407380020cb419c818b00bd01c6039807115ea19c45a8407396ae2bdc3338b5280e3198c3358af280d3040480740658cc619bc5ac405d8c62188c134405ba8aa000202cc2a321e5010600080b9003d00e62908aee806b2be42968af0803f0004171803502c264a400f80bb017e058c51880391e3500f6000980f311a169c498403980020b8c05d810b007a2b242ea8eca806b000400f82e3031a30ac2a9836f007e0ab401a8038806f03dc0b1401f8002007c04a82e3009600dc0b080f702c6051c2ea82e300d604040858498807b1344563403780020254171818d0aa60dbc01f80370002012c05d816306de00fc04a8059098e018c01e84d108f6119c24082e720a500f6000818d25e2154c175803d310a09fc00085531856063409a81550081) (q (ReplayFast.packedGroup 6 0x4c3cb02887f110623e443c96bc80070ab4001809c800f0cd4c394003804203dc0b1802d033e001c01a80030c66187c318800b1b0e0284013801f00ee013c054806f2be2004cc628877009600643b5807b12821f04004401f803e000a004c035069e1a84010819f01ee042c0058003008600242ed94df01ca26143ef80f08007000c07b81630016091c038400b80120222001c02101ee058cb228003001600ac013401f8012007c082402b9b0e008407b8163005a0024003802b01fe026404b861f051a028409b80fd018e6564aa690e3020a055a005c02101ee058c016805d2ac2012a001c0350042002407b8163005a001c30d862d00ba000cab0802f033e042c054804700162bac23d807c808f03dc003802f1b0e021c3bd87750226011a043c0070c5a186c01a939f051e0edc0898584800755846c380b90006021a02ec883004221e402e400b816a361c00598c5319e02ea089c0f7000e00bc0b8405d81ee4d9c0b1402f805e0172002c02f0009000615e800080c3018400040e5805e0392088c02f058d043e1758000821b07940004109805e4bfa083c461000104161588000820700bc13740ff805e061206cc02f01b103f601781a681f7064400040f99372000207ac523000103ceb75800081e300bc3b940ef844e0002076c8bf000103ae323800081d300bc23740e7ae8a0002071d39d0001038601788c880bf017c00040df9856000206dc02f2055035e01781de81ab60c400040d3831e0002068cbe50001033eb98800080af015c00040cda5e20002065d30900010326b118000818f4c6400040c5aada0002061c931000102fe59a8000816f02dc00040bd805e45d205dc02f22cd02e60178dc2816b00bc6db40b3805e3c6a055c02f21dd029e017902c814300bc6a2409f85ba000204ac02f0851023e017842e810f00bc8b4407f805e0ae203ec02f22b901e601790ec80ef00bc8174075805e0992038c02f203101b60c6800080d302cc0004067816a0002032c02f1e45018e0178f1880b300bc77a403d898e000201cc4c3000100d625e8000802b018c0004009805e000415680070c56121c01080f7097a00d481d96cf26ca1ed42e28039206200bc0cf81630c7a08ec06c809d005a5584442932b036a05a4004804909d2116400a802f007a0004016956110fe023c02c908b00310166017853d02f90026000802f26ba00b4ab08885265606d41f38169244621fc48484090bfa2eec81d8d410c4e185c900983117ca1a0428392ab001214f4b57816d0f5e21743fa942f0b3a5ecc25890a4801300bc0169561110621e444388b1226236e46dd8293001201b411f98e0809300bc03e803dabe2457a01cc02f000e188c81b4035805e000415680070c46121c01080f702c600d401c803d1e4245ac8bc802d2ac2588c441955f22c500f601c803510360ab4003862b0042067c2fe8049311a17bc31580070bfa00841568035007200f4024c02f226a3c8c8b68293028e019a01cc02f006a40e4000802f090e350400386270c2e18ac07b823b040500d601780070c4640dc01782ad1d9e00bc38786a3000e17f4315802b110e2514bcd86c8805700bcac09018804f00bc81b401f8002010cb98847b17ca59341594019805e40e2005c02f2be2004c8b64007800200bc00380bd01720064b68810b003e13a410b84572a2609a4268800b004e00ac14c803900ca14945f9402b80020104a6f90e3052e1fec3ef831c804f2eb401a400b800200bc00f84e908ba00aca898217000e02f400c96d102c6016401381fd048e002c89a4027805e001c81a401f800200bc05e96d10216001c05c8163003e009c2ed804900d2085c13480710152647402c8b3716722cec2ec867120764584812918928ae01d2038c02f0c7a2bb2034c001003e009c2ed84bd0a8e4c2c000802f1a82021a024c001003e009c2ed84bd0a8e4c2c2308007003211ecc1895130e6601e2013c001005e007c05e96d10216001c05c801902c612f4024973108f603d4c189513017e0ac4c33953b06720cf44d2808d0bee0bac05180710ae2009c03b8a31323a2baa013c02f004e01a4575407782c601dc08085cf159202ac578407780b23fac5b1813f20224054803900309422552024c001017a5b4400380b90032058c04e802f205e00bc016804900b640e4009916e80b700bc8784049805e4fa4802401f800200bc05c8ecf000200bc05c801f00ee02f4b688163005a0124053900480930004b688163005a02e400f80bd0092027c01785cf0baa459a024c0012da2058c01680b9003e01dc05e810b000e00640248043272222bc268807f02022d1c3018b450cc6016a03fc02d013d012600096d102c600b405c801f00ee02f4024809e80ef00040038019097a11ec07a82c92a250126000802f2da2058c080800704d202e400f80bd021601242688603168a2bc433880c28093000400380bd00325b4422b8719021601fa003c001005e02f405c80192da2058c25e84870c5657d422b8015005613a404a80b702d2001c3da93652d9e54ec2e2988f17ca138c3c1878709fe012434c823d04ca28cc03b80a1115a027a053c1472d864fa482d407782c63b6476b975f1da9012600084ff09ba54ec5f2988f02d213a432f8a332fea02840b180a7020206d445488ab272e21e49018ed5005e613403b80492361) (ReplayFast.packedGroup 6 0x106c28c80cd01c209ec13883da8017034406a8651000e176c95589810c96033c6c3800305c600dc004827d26e20334b1787e5012200ec03a8086800f176c2b8953b021e09f40664005800e0b8c01b82ad1d96040400f8009012e005c015802f00163b642e7860315922ca400292b319423b543868481215500be1718037055a3b2c00f8101012e005c01580070062000c01a80090a9a028c05885890b0e009427487630756037492a812f06fe09e4140806900520114052802f28660254b318363043a17f414f844d0dea23dc43e93411da900be6a995b5043a1a3414f402b85c6179c268808f01d22c8200bc2e3006e025c00382ad1d96040401a80170a9a028c058878526022604408806701ba019401284d1145d009601a93571b0e000c2c395912a19005e1718037012e001c1568ecb0202007c00180350012002c76c85cf0c06005c07380c30046179c3ef8b4d0b1a01349fb8b451e221afc0098f3a804725ec93f80be802f00dc15682e31d96040404b80071db2173c01a80171022026c01284d1158e008c599402595922d3c011c7f72565005e01b801f055a0b8c04b8ecb0202001c76c85cf001603e46c380030bce1f7c2c68159010a1624026875d0049001e00f82ad002e001a00dc34f0252042200bc2ad05c63b2c00581070bb6003403d801b0dee00e476a400b806e00c490193e910ee23bc0408ed8801321a452780170012002c011802b005e5aac3c5875b2e4900be0158021033e002c0478017010602ba015c02100161344074819f011e00dc04b803702022c82011c0210016002401a8017065205e40cf808f2e3648bc021400b806a00840cf80170bce002c42d89d52ace023404a8053012203aa005c5e7014a00dc00b80090006008cb8d875b001618ec2a485f30f1e0cb428c80391831008e2f38c711b0e03b44d8810f00561aac011402b98e226c463185848013005cb8d80090eea1854015402386520d9ca1d4017807e1f843ed803500060b8c03b808f004600bc004801700ae0e8c05b8d5d0642254a017c03f0fb60b8c03b8d87006a1dd4b3a86870079008e3ed80ae8013008c17180a5055a01c4c5e808f0d5a361c0778001006e0b8c00180350752043c3fc86d90daa15d42b89077051a188430a93530116002467798c5008d008e01180351b0e00bc2f387db18e200f601e8a70805f1344017403f8ae6002a017c2e3011e361c001803500460ab401e802f010629c46ef82c519dd00be0118d87007a00d4017832f14e100f630a94a2805f0b8c01b8d87006a1ab40839393069e0d043988577322e0e9a011c779004600ae01a8d8714e1008e325801d805a00da004cf05221a449c88b84b10011006e2a3805c802f13444134011833e00dc0088101006e000c27e9875012e02b2008c5d50b9e3d02003c037000e154c036804901be0dbc08a82e3002201ac09a805b2c92025c5188017003a008c02c80cb1026041c01f80f500361f5c9aa401b949e206c083964900b2176c00194df13160134930820704ea1d0cc56803315fa2b5c57d8b0b07d60e4c58287c68023010400380030aa601b402480df06de0b8c01e96490bb6025c51884012a12041c9ab803f149e09e413f80cd00be02dc03992c10656004432f878706be007c019806300624d0412e8fa8800f010401b85db000e0b8c01e809702be28c4cdb807b06d200bc062838316362c7a003c04105c6006c00383350a22057c0de401b80820b8c00d802b005f151c2ed805d00a213d200dc0410a8e176c0628099009e041c01b807906e20b8c59e80550b061d8c6c3806900ce4d5451884df004200bc18d801b2675014608385470bb601743d280510fb624da017ced1005e20f41c38ac280ab0b8c015c15f14dd001e050804106e201f400398352412537a003ca4f00aa151c2ed804f00e2120434380072582537cb2b806f0056034c030807e80ab015463194de80fb01042a3803d26ae041c050803700f20b8c04e80a700fa009c67440a78a8e176c027803d00e2218c24085b71016001c071409d86ee041c3598a4f0a8e176c16d851b01f6204c696809c814301042a3810705c600f4193935700fb057c03e409d904e009c7aa409985c6025c01b407985c601040af82e3011e17742a38103336d01ae0368078808b01ac022409780d6042a03ac06b00e9022e00a896e810f00d469e400d8006003203ec5db05bd01ee001817680f30b8cc31407781ee0442039c33500e501c601a96ce80df00f498e405d807a16e202dc5530219016601e808a809f00f49854049807a4c32023c0cf1bd100e600a803908f100ae033990901a5009e010804900560b8c016806b0202051406d8047021603f43c280af0bb2180c3898711004e217c00c404780560ab40234049855a0272015c2ad013a007ca5980270cc2007c010810123ae56fc441887926ce19ccb35804912e6111401580d6809302bc2ec87c52472180a023c0d90095010e42e87f9015d00be07e809c805b00b417182ad003e00c401780b300c65f4c02c402f805a010401682e3003e00bc02180ab2eea016a021c01f0062421c9f480ba805f00b4171801f00fa01e42778048805b01dc010801f009e4e0400f8021055a00c49cb88ef013a56fc9a7813709d2438c9f4807a80570bb400fc003014d004e24080c880171ab408740098062))) (q (ReplayFast.packedGroup 4 0x161c07896b4801300dc080800301620b8c04b80090bb61344000802b145e019c9804009806a000c051854d001216242c38025075603744c0400385c600dc04b800700060ab401a8009003a005400d800b004200347ff810120021c3c0e6400d8042002401a82ad0006007400a800b00360b8c01b8097000e001400f8023001a00645f4887f02721a8c00790770e1e04045674023803e00840028be9110e251409c8009006a0ab4001801d002a002c00d82e3006e025c003808f01b603a456282d7301a2912005c09f0d66039c005401b803a00dc37a8017804e0222005c01b016d001e00e800b01a201ec003400b803a120401b8009004e41e2003c03700120b8c6b68097003a00140688ac725564f44bc18981211d000e01b8003000e12040164007800a007c01b8009004e005c8124003814a00d42ed85e700160ab40018037000e007402280f2802f21ac05e4007806e001c016400b8046030a003c5db055a000c01b801501a2004c955800b002e001c0228028800f179c004800704fa4dc406687810241005e00f800500120ab40198eb7110e253403f85e705c6023c2ed80d1006a0d3c051854b0a92106c28c80cd065a0aeca088313171603047f880932159002e06a80d10bce176c1568003006a0b8c01b8045073a002c1a783a90a92) (q (ReplayFast.packedGroup 1 0x5c01b82e3000602a404b801b015e00842ec8603005a004c2408b29317a16040008a2c8007008400180b10032000c2a68007000a007c00485e70f0a) (ReplayFast.packedGroup 0 0x10082008400f82ad0006000400840038042421c0258001806e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40355 : (runProg 6 (evenMask 217) (s40355,get4 s40355 0) p40355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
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
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h72 h74 h85 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3237,(R (R Z7187 u10 10) u74 74),(R u1 Z3 1)⟩,⟨Z913,Z4348,Z913,Z913⟩,⟨(R u91 Z1592 91),Z5405,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2548,(R (R Z6714 u10 10) u74 74),Z2548,Z2548⟩⟩,⟨⟨(R u72 Z178 72),Z3373,(R (R Z7291 u10 10) u74 74),(R u72 Z178 72)⟩,⟨(R u85 Z1086 85),Z4624,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 Z1850 104),Z5789,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2675,Z6834,Z2675,Z2675⟩⟩,⟨⟨(R u44 Z583 44),Z3649,Z7442,(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4957,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6124 u24 24),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R Z2853 u120 120),Z6942,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z747,Z3881,Z7695,Z747⟩,⟨(R u85 Z1493 85),Z5085,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2371,Z6256,Z2371,Z2371⟩,⟨Z3074,Z7065,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3267,(R (R Z7209 u10 10) u74 74),(R u65 Z27 65)⟩,⟨Z933,(R Z4432 u36 36),Z933,Z933⟩,⟨Z1647,Z5491,Z1647,Z1647⟩,⟨Z2578,(R (R Z6748 u10 10) u74 74),Z2578,Z2578⟩⟩,⟨⟨(R u72 Z285 72),Z3460,(R Z7339 u24 24),(R u72 Z285 72)⟩,⟨(R u85 Z1128 85),Z4684,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1898 101),(R Z5857 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,Z6872,Z2700,Z2700⟩⟩,⟨⟨Z647,Z3749,Z7480,Z647⟩,⟨(R u27 Z1368 27),(R Z5002 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2224 44),Z6165,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),(R Z6979 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z778,Z4104,Z7760,Z778⟩,⟨Z1514,Z5139,Z1514,Z1514⟩,⟨Z2406,Z6347,Z2406,Z2406⟩,⟨(R u121 Z3137 121),Z7085,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3283,(R (R Z7242 u10 10) u74 74),(R u65 Z68 65)⟩,⟨Z993,(R Z4500 u120 120),Z993,Z993⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5736,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,Z6769,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z390 72),Z3540,Z7369,(R u72 Z390 72)⟩,⟨(R (R Z1169 u21 21) u24 24),Z4907,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u101 Z1996 101),Z6010,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2766,Z6896,Z2766,Z2766⟩⟩,⟨⟨Z680,Z3811,Z7525,Z680⟩,⟨(R u91 Z1392 91),Z5029,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R (R (R Z6186 u10 10) u24 24) u74 74),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),Z7022,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z810,Z4188,Z7834,Z810⟩,⟨Z1536,Z5177,Z1536,Z1536⟩,⟨Z2433,(R Z6479 u24 24),Z2433,Z2433⟩,⟨Z3180,Z7128,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3314 u120 120),(R (R Z7262 u10 10) u74 74),(R u65 Z126 65)⟩,⟨Z1033,(R Z4564 u36 36),Z1033,Z1033⟩,⟨(R Z1786 u36 36),(R Z5769 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2647,Z6795,Z2647,Z2647⟩⟩,⟨⟨(R u27 Z518 27),Z3614,Z7406,(R u27 Z518 27)⟩,⟨Z1228,(R Z4933 u120 120),Z1228,Z1228⟩,⟨(R u121 Z2102 121),Z6064,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2808,(R (R Z6916 u10 10) u74 74),Z2808,Z2808⟩⟩,⟨⟨(R Z719 u74 74),Z3841,(R Z7656 u24 24),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),Z5055,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,(R (R Z6216 u10 10) u74 74),Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R (R (R Z7041 u10 10) u24 24) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4276 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1553,(R Z5375 u36 36),Z1553,Z1553⟩,⟨(R u104 Z2469 104),Z6578,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3201,Z7164,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3246,(R (R Z7192 u10 10) u74 74),(R u1 Z10 1)⟩,⟨Z921,Z4360,Z921,Z921⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2558,(R Z6719 u24 24),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z185 72),Z3380,Z7297,(R u72 Z185 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4640,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 Z1857 104),(R Z5819 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2682,Z6844,Z2682,Z2682⟩⟩,⟨⟨(R Z612 u74 74),Z3665,Z7449,(R Z612 u74 74)⟩,⟨Z1329,Z4963,Z1329,Z1329⟩,⟨(R u44 Z2172 44),Z6132,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2857 u120 120),Z6949,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z760,Z3886,Z7727,Z760⟩,⟨Z1502,Z5091,Z1502,Z1502⟩,⟨(R Z2379 u102 102),Z6276,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3099 u108 108),(R Z7070 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3271,(R (R Z7213 u10 10) u74 74),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1653,(R Z5598 u36 36),Z1653,Z1653⟩,⟨Z2582,(R (R Z6753 u10 10) u74 74),Z2582,Z2582⟩⟩,⟨⟨(R Z321 u8 8),Z3470,Z7347,(R Z321 u8 8)⟩,⟨Z1132,Z4700,Z1132,Z1132⟩,⟨Z1958,(R Z5870 u120 120),Z1958,Z1958⟩,⟨(R u101 Z2732 101),Z6878,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z660,Z3756,(R Z7501 u24 24),Z660⟩,⟨(R u91 Z1379 91),(R Z5014 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2230 44),(R (R Z6169 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2933 121),Z6988,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z784,Z4140,Z7765,Z784⟩,⟨Z1518,(R Z5144 u120 120),Z1518,Z1518⟩,⟨Z2414,Z6358,Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7091,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3293,(R (R Z7246 u10 10) u74 74),(R u1 Z89 1)⟩,⟨(R Z1010 u24 24),(R Z4516 u36 36),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5749 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2621,Z6776,Z2621,Z2621⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z3568,Z7387,(R u104 (R u72 Z394 72) 104)⟩,⟨(R u85 Z1176 85),Z4914,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2000 101),Z6027,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2776 u38 38),(R (R Z6901 u10 10) u74 74),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z687,Z3820,Z7538,Z687⟩,⟨(R u27 Z1396 27),(R Z5038 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R (R Z6190 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z7026,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z814 72),Z4224,Z7840,(R u72 Z814 72)⟩,⟨Z1540,Z5184,Z1540,Z1540⟩,⟨Z2438,Z6510,Z2438,Z2438⟩,⟨Z3186,Z7134,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z139,Z3321,(R (R Z7279 u10 10) u74 74),Z139⟩,⟨Z1038,(R (R Z4576 u36 36) u120 120),Z1038,Z1038⟩,⟨Z1800,(R (R Z5775 u36 36) u120 120),Z1800,Z1800⟩,⟨Z2652,Z6803,Z2652,Z2652⟩⟩,⟨⟨(R u91 Z544 91),Z3619,Z7410,(R u91 Z544 91)⟩,⟨(R u72 Z1233 72),Z4941,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2117,Z6086,Z2117,Z2117⟩,⟨Z2815,Z6923,Z2815,Z2815⟩⟩,⟨⟨Z724,Z3860,(R Z7674 u24 24),Z724⟩,⟨(R u91 Z1428 91),Z5064,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R (R Z6221 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4292,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1560 27),(R Z5379 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u104 Z2476 104),Z6600,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3205,Z7171,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3258,(R (R Z7198 u10 10) u74 74),(R u1 Z17 1)⟩,⟨Z925,(R Z4384 u36 36),Z925,Z925⟩,⟨Z1629,(R Z5467 u36 36),Z1629,Z1629⟩,⟨Z2563,Z6725,Z2563,Z2563⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3386,(R Z7308 u24 24),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,Z4656,Z1113,Z1113⟩,⟨(R u37 Z1879 37),Z5844,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2689,Z6851,Z2689,Z2689⟩⟩,⟨⟨(R Z616 u108 108),Z3726,Z7456,(R Z616 u108 108)⟩,⟨Z1351,Z4980,Z1351,Z1351⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z2864,Z6955,Z2864,Z2864⟩⟩,⟨⟨Z770,Z4056,Z7739,Z770⟩,⟨Z1506,Z5100,Z1506,Z1506⟩,⟨Z2388,Z6295,Z2388,Z2388⟩,⟨(R Z3103 u108 108),Z7076,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3275,(R (R (R Z7232 u10 10) u24 24) u74 74),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),Z4468,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1657,(R Z5671 u36 36),Z1657,Z1657⟩,⟨Z2586,(R (R Z6759 u10 10) u74 74),Z2586,Z2586⟩⟩,⟨⟨Z326,Z3495,Z7356,Z326⟩,⟨Z1138,(R Z4716 u120 120),Z1138,Z1138⟩,⟨(R u37 Z1972 37),(R (R Z5962 u10 10) u74 74),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2740 101),(R (R Z6884 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3778,(R Z7507 u24 24),(R Z668 u69 69)⟩,⟨(R u91 Z1383 91),(R Z5019 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2239 44),(R (R Z6174 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2937 121),Z6997,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z793,Z4156,Z7784,Z793⟩,⟨Z1528,(R Z5149 u36 36),Z1528,Z1528⟩,⟨Z2418,(R Z6455 u24 24),Z2418,Z2418⟩,⟨Z3166,(R Z7112 u24 24),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3300,(R (R Z7252 u10 10) u74 74),(R u1 Z99 1)⟩,⟨Z1016,Z4532,Z1016,Z1016⟩,⟨Z1753,(R Z5754 u36 36),Z1753,Z1753⟩,⟨Z2630,Z6783,Z2630,Z2630⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3574,Z7394,(R u104 (R u72 Z398 72) 104)⟩,⟨Z1183,Z4918,Z1183,Z1183⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z6034 u10 10) u74 74),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2786,(R (R Z6906 u10 10) u74 74),Z2786,Z2786⟩⟩,⟨⟨Z701,Z3828,(R Z7643 u24 24),Z701⟩,⟨(R u27 Z1400 27),Z5042,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2316 101),(R (R Z6196 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),Z7030,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z818 72),Z4248,Z7852,(R u72 Z818 72)⟩,⟨Z1545,Z5261,Z1545,Z1545⟩,⟨Z2445,Z6550,Z2445,Z2445⟩,⟨Z3193,Z7141,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3339,(R (R Z7283 u10 10) u74 74),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),Z4592,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1812,(R Z5780 u36 36),Z1812,Z1812⟩,⟨Z2660,(R Z6820 u24 24),Z2660,Z2660⟩⟩,⟨⟨(R u91 Z554 91),Z3635,(R Z7429 u24 24),(R u91 Z554 91)⟩,⟨(R u72 Z1241 72),Z4945,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2129 44),(R (R Z6101 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2827,Z6929,Z2827,Z2827⟩⟩,⟨⟨Z732,Z3866,(R Z7679 u24 24),Z732⟩,⟨Z1447,Z5070,Z1447,Z1447⟩,⟨Z2356,(R (R Z6225 u10 10) u74 74),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7051 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z887,Z4308,Z887,Z887⟩,⟨(R u27 Z1571 27),Z5387,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6666,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3209,(R (R Z7177 u10 10) u74 74),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R (R (R Z7203 u10 10) u24 24) u74 74),(R u65 Z22 65)⟩,⟨Z929,Z4412,Z929,Z929⟩,⟨Z1635,(R Z5472 u36 36),Z1635,Z1635⟩,⟨Z2571,Z6729,Z2571,Z2571⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3441,(R Z7333 u24 24),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z4668,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5850,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2696 u120 120),Z6855,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z622,Z3743,Z7474,Z622⟩,⟨(R Z1357 u74 74),Z4993,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2219 u108 108),Z6153,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6973 u24 24),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z774,Z4088,Z7756,Z774⟩,⟨Z1510,Z5125,Z1510,Z1510⟩,⟨Z2399,Z6326,Z2399,Z2399⟩,⟨(R u57 Z3117 57),Z7080,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3279,(R (R (R Z7236 u10 10) u24 24) u74 74),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z4484,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5718,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2590,(R (R Z6763 u10 10) u74 74),Z2590,Z2590⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z3512,Z7361,(R u104 (R u72 Z383 72) 104)⟩,⟨Z1147,Z4732,Z1147,Z1147⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5984 u24 24),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2753,Z6890,Z2753,Z2753⟩⟩,⟨⟨Z673,Z3787,Z7513,Z673⟩,⟨(R u91 Z1388 91),Z5023,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6178 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2941 121),Z7005,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4172,Z7788,(R Z803 u8 8)⟩,⟨Z1532,Z5165,Z1532,Z1532⟩,⟨Z2429,(R Z6473 u24 24),Z2429,Z2429⟩,⟨Z3175,Z7118,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3309,(R (R Z7256 u10 10) u74 74),(R u65 Z116 65)⟩,⟨Z1028,Z4548,Z1028,Z1028⟩,⟨(R Z1760 u102 102),(R Z5763 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2642,Z6789,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z443 65),Z3595,Z7400,(R u65 Z443 65)⟩,⟨(R u85 Z1188 85),Z4926,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2070 57),Z6042,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6912 u10 10) u74 74),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z712,Z3833,(R Z7649 u24 24),Z712⟩,⟨(R u27 Z1404 27),Z5048,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R (R Z6210 u10 10) u74 74),Z2325,Z2325⟩,⟨(R u121 Z2973 121),Z7036,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z822,Z4264,Z822,Z822⟩,⟨Z1549,(R (R Z5273 u36 36) u120 120),Z1549,Z1549⟩,⟨(R u44 Z2454 44),Z6560,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3197,Z7159,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3353,(R (R Z7287 u10 10) u74 74),(R u72 Z172 72)⟩,⟨(R u85 Z1077 85),(R Z4608 u120 120),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1817,(R (R Z5785 u36 36) u120 120),Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R Z6826 u24 24),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z560,Z3642,Z7435,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4949,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2160,Z6106,Z2160,Z2160⟩,⟨Z2845,Z6936,Z2845,Z2845⟩⟩,⟨⟨Z737,Z3875,(R Z7685 u24 24),Z737⟩,⟨(R u85 Z1475 85),Z5081,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2362,(R (R Z6230 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7058,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z901,Z4324,Z901,Z901⟩,⟨(R u91 Z1585 91),Z5400,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6680,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3220,(R (R Z7183 u10 10) u74 74),Z3220,Z3220⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3239,(R (R Z7188 u10 10) u74 74),(R u1 Z5 1)⟩,⟨Z914,Z4352,Z914,Z914⟩,⟨(R u91 Z1596 91),(R Z5408 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,Z6715,Z2553,Z2553⟩⟩,⟨⟨(R u72 Z179 72),Z3375,(R (R Z7292 u10 10) u74 74),(R u72 Z179 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4628,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z1851 104),Z5793,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2676,Z6839,Z2676,Z2676⟩⟩,⟨⟨(R u44 Z585 44),Z3651,Z7444,(R u44 Z585 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4959,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2168 u74 74),Z6128,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R Z2854 u120 120),Z6943,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z754,Z3882,Z7696,Z754⟩,⟨Z1496,Z5087,Z1496,Z1496⟩,⟨Z2374,Z6270,Z2374,Z2374⟩,⟨Z3089,Z7066,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3268,(R (R Z7210 u10 10) u74 74),(R u65 Z31 65)⟩,⟨Z934,Z4440,Z934,Z934⟩,⟨Z1648,Z5493,Z1648,Z1648⟩,⟨Z2579,(R (R Z6749 u10 10) u74 74),Z2579,Z2579⟩⟩,⟨⟨(R u72 Z287 72),Z3463,(R Z7340 u24 24),(R u72 Z287 72)⟩,⟨(R u85 Z1129 85),Z4688,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1899 101),(R Z5863 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),Z6874,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z648,Z3750,Z7483,Z648⟩,⟨(R u27 Z1371 27),Z5005,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2226 44),Z6166,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2930 121),(R Z6980 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z780,(R Z4108 u120 120),Z7761,Z780⟩,⟨Z1515,Z5140,Z1515,Z1515⟩,⟨Z2407,Z6348,Z2407,Z2407⟩,⟨(R u121 Z3138 121),Z7086,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3284,(R (R Z7243 u10 10) u74 74),(R u65 Z71 65)⟩,⟨Z1003,Z4504,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5737,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2600,Z6773,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z391 72),Z3563,Z7383,(R u72 Z391 72)⟩,⟨(R (R Z1170 u21 21) u24 24),Z4908,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u101 Z1997 101),Z6016,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2768,Z6897,Z2768,Z2768⟩⟩,⟨⟨Z681,Z3813,Z7526,Z681⟩,⟨(R u91 Z1393 91),Z5033,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z6187 u10 10) u24 24) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,Z7023,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z811 72),Z4192,Z7835,(R u72 Z811 72)⟩,⟨Z1537,(R Z5179 u120 120),Z1537,Z1537⟩,⟨Z2434,(R Z6480 u24 24),Z2434,Z2434⟩,⟨Z3181,Z7131,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3315 u120 120),(R (R Z7263 u10 10) u74 74),(R u65 Z127 65)⟩,⟨Z1035,(R Z4568 u36 36),Z1035,Z1035⟩,⟨(R Z1787 u36 36),(R Z5771 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2648,Z6796,Z2648,Z2648⟩⟩,⟨⟨(R u27 Z524 27),Z3615,Z7407,(R u27 Z524 27)⟩,⟨Z1229,Z4937,Z1229,Z1229⟩,⟨(R u121 Z2106 121),Z6068,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2810,Z6917,Z2810,Z2810⟩⟩,⟨⟨(R Z720 u74 74),Z3854,(R Z7657 u24 24),(R Z720 u74 74)⟩,⟨(R u91 Z1425 91),Z5057,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R (R Z6218 u10 10) u74 74),Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4280,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1554 27),(R Z5376 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u104 Z2470 104),Z6584,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3202,Z7166,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3247,(R (R Z7193 u10 10) u74 74),(R u1 Z11 1)⟩,⟨Z922,Z4364,Z922,Z922⟩,⟨Z1618,Z5432,Z1618,Z1618⟩,⟨Z2559,Z6720,Z2559,Z2559⟩⟩,⟨⟨(R u72 Z186 72),Z3382,Z7301,(R u72 Z186 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4644,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1860,Z5820,Z1860,Z1860⟩,⟨Z2683,Z6845,Z2683,Z2683⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3666,Z7450,(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1330 u10 10),Z4964,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2175 44),Z6134,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2858,Z6950,Z2858,Z2858⟩⟩,⟨⟨Z761,Z3891,Z7735,Z761⟩,⟨Z1503,(R Z5092 u36 36),Z1503,Z1503⟩,⟨(R Z2380 u102 102),Z6282,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3100,Z7071,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z35,Z3272,(R (R (R Z7227 u10 10) u24 24) u74 74),Z35⟩,⟨(R u27 Z954 27),(R Z4456 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z5601,Z1654,Z1654⟩,⟨Z2583,(R (R Z6754 u10 10) u74 74),Z2583,Z2583⟩⟩,⟨⟨(R Z322 u8 8),Z3471,Z7349,(R Z322 u8 8)⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨(R u37 Z1969 37),(R Z5871 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2734 101),Z6880,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z663,Z3757,(R Z7502 u24 24),Z663⟩,⟨(R u91 Z1380 91),(R Z5015 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2233 44),(R (R Z6170 u10 10) u74 74),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2934 121),Z6992,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z787,Z4144,Z7766,Z787⟩,⟨Z1519,Z5145,Z1519,Z1519⟩,⟨Z2415,Z6362,Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z7094,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3294,(R (R Z7247 u10 10) u74 74),(R u1 Z90 1)⟩,⟨(R Z1011 u24 24),Z4520,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5750,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2623,Z6779,Z2623,Z2623⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z3569,Z7388,(R u104 (R u72 Z395 72) 104)⟩,⟨(R u85 Z1177 85),Z4915,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 Z2042 104),Z6028,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R Z2777 u38 38),(R (R Z6902 u10 10) u74 74),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z691,Z3823,Z7555,Z691⟩,⟨(R u27 Z1397 27),Z5039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2310 101),(R (R Z6191 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z7027,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z815,Z4228,Z7842,Z815⟩,⟨Z1541,(R Z5187 u120 120),Z1541,Z1541⟩,⟨Z2439,Z6534,Z2439,Z2439⟩,⟨Z3187,Z7136,Z3187,Z3187⟩⟩⟩,⟨⟨⟨Z141,Z3322,(R (R Z7280 u10 10) u74 74),Z141⟩,⟨Z1039,(R Z4580 u36 36),Z1039,Z1039⟩,⟨Z1801,(R Z5776 u36 36),Z1801,Z1801⟩,⟨Z2654,Z6804,Z2654,Z2654⟩⟩,⟨⟨(R u91 Z546 91),Z3620,(R Z7424 u24 24),(R u91 Z546 91)⟩,⟨(R u72 Z1235 72),(R Z4942 u36 36),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2118 44),Z6088,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2819,Z6926,Z2819,Z2819⟩⟩,⟨⟨Z726,Z3861,(R Z7675 u24 24),Z726⟩,⟨(R u91 Z1429 91),Z5065,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),(R (R Z6222 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4296,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1565 27),(R Z5381 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z6654,Z2477,Z2477⟩,⟨Z3206,(R (R Z7173 u10 10) u74 74),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3259,(R (R Z7199 u10 10) u74 74),(R u1 Z18 1)⟩,⟨Z926,Z4400,Z926,Z926⟩,⟨(R Z1630 u24 24),(R (R Z5469 u36 36) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2565,Z6726,Z2565,Z2565⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3388,Z7310,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R Z4659 u120 120),Z1114,Z1114⟩,⟨(R u37 Z1882 37),(R Z5847 u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2693,Z6852,Z2693,Z2693⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3727,Z7457,(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1354 u74 74),(R Z4981 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2211,Z6149,Z2211,Z2211⟩,⟨Z2870,Z6956,Z2870,Z2870⟩⟩,⟨⟨Z771,Z4080,Z7740,Z771⟩,⟨Z1507,Z5115,Z1507,Z1507⟩,⟨Z2389,(R Z6304 u24 24),Z2389,Z2389⟩,⟨Z3105,Z7077,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3276,(R (R (R Z7233 u10 10) u24 24) u74 74),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4472,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1658,(R (R Z5713 u36 36) u120 120),Z1658,Z1658⟩,⟨Z2587,(R (R Z6760 u10 10) u74 74),Z2587,Z2587⟩⟩,⟨⟨(R u72 Z331 72),Z3496,Z7357,(R u72 Z331 72)⟩,⟨Z1139,(R Z4720 u120 120),Z1139,Z1139⟩,⟨(R u37 Z1973 37),(R (R Z5964 u10 10) u74 74),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6885,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z669 u69 69),Z3780,(R Z7509 u24 24),(R Z669 u69 69)⟩,⟨(R u91 Z1384 91),(R Z5020 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2242 44),(R (R Z6175 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2938 121),Z7000,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z796,Z4160,Z7785,Z796⟩,⟨Z1529,(R (R Z5153 u36 36) u120 120),Z1529,Z1529⟩,⟨Z2420,(R Z6456 u24 24),Z2420,Z2420⟩,⟨Z3172,(R Z7113 u24 24),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3302,(R (R Z7253 u10 10) u74 74),(R u1 Z100 1)⟩,⟨Z1019,Z4536,Z1019,Z1019⟩,⟨Z1754,(R (R Z5757 u36 36) u120 120),Z1754,Z1754⟩,⟨Z2632,Z6784,Z2632,Z2632⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z3575,Z7396,(R u104 (R u72 Z399 72) 104)⟩,⟨Z1184,Z4919,Z1184,Z1184⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R Z6036 u10 10) u74 74),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2797,(R (R Z6907 u10 10) u74 74),Z2797,Z2797⟩⟩,⟨⟨Z705,Z3829,(R Z7646 u24 24),Z705⟩,⟨(R u27 Z1401 27),(R Z5043 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2317 101),(R (R Z6198 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),Z7031,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z819,Z4252,Z819,Z819⟩,⟨Z1546,Z5266,Z1546,Z1546⟩,⟨(R u44 Z2447 44),Z6552,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3194,Z7142,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3341,(R (R Z7284 u10 10) u74 74),(R Z165 u36 36)⟩,⟨(R u85 Z1070 85),Z4596,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1813,(R Z5782 u36 36),Z1813,Z1813⟩,⟨Z2662,(R Z6823 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u91 Z555 91),Z3637,(R Z7430 u24 24),(R u91 Z555 91)⟩,⟨(R u72 Z1244 72),Z4946,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2131 44),(R (R Z6102 u10 10) u74 74),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2829,Z6932,Z2829,Z2829⟩⟩,⟨⟨Z733,Z3868,(R Z7680 u24 24),Z733⟩,⟨(R Z1468 u21 21),Z5071,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2358,(R (R Z6226 u10 10) u74 74),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7052 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z894,Z4312,Z894,Z894⟩,⟨(R u27 Z1572 27),Z5390,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6676,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3210,(R (R Z7178 u10 10) u74 74),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,(R (R Z7204 u10 10) u74 74),(R u65 Z23 65)⟩,⟨Z930,Z4420,Z930,Z930⟩,⟨Z1640,Z5474,Z1640,Z1640⟩,⟨Z2573,Z6730,Z2573,Z2573⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3443,(R Z7334 u24 24),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),Z4672,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1894 101),Z5851,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2697,Z6869,Z2697,Z2697⟩⟩,⟨⟨Z639,Z3745,Z7475,Z639⟩,⟨(R Z1358 u74 74),Z4994,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2220 u108 108),Z6154,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2915 57),(R Z6976 u24 24),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z775,Z4092,Z7757,Z775⟩,⟨Z1511,Z5127,Z1511,Z1511⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨(R u57 Z3118 57),Z7081,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3280,(R (R (R Z7237 u10 10) u24 24) u74 74),(R u65 Z64 65)⟩,⟨Z985,Z4488,Z985,Z985⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5732,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2591,Z6764,Z2591,Z2591⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3515,Z7364,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5990,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2760,Z6891,Z2760,Z2760⟩⟩,⟨⟨Z674,Z3793,Z7516,Z674⟩,⟨(R u91 Z1389 91),(R Z5025 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R (R Z6179 u10 10) u74 74),Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7006,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4176 u120 120),Z7790,(R u72 Z805 72)⟩,⟨Z1533,Z5171,Z1533,Z1533⟩,⟨Z2430,(R Z6475 u24 24),Z2430,Z2430⟩,⟨Z3177,Z7119,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3311 u120 120),(R (R Z7259 u10 10) u74 74),(R u65 Z117 65)⟩,⟨Z1029,Z4552,Z1029,Z1029⟩,⟨(R Z1761 u102 102),(R (R Z5764 u36 36) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2644,Z6790,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z447 65),Z3596,Z7401,(R u65 Z447 65)⟩,⟨(R u85 Z1189 85),(R Z4927 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2093 121),Z6043,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2804 u102 102),(R (R Z6913 u10 10) u74 74),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z713,Z3835,(R Z7651 u24 24),Z713⟩,⟨(R u91 Z1421 91),(R Z5051 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6211 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z823 72),Z4268,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1550,(R Z5274 u36 36),Z1550,Z1550⟩,⟨(R u104 Z2463 104),Z6562,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3198,Z7160,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3355,(R (R Z7288 u10 10) u74 74),(R u72 Z173 72)⟩,⟨(R u85 Z1079 85),Z4612,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z1845 104),(R Z5786 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2671 u36 36),Z6829,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z565,Z3644,Z7438,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4953,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2164 u108 108),Z6111,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2847,Z6937,Z2847,Z2847⟩⟩,⟨⟨Z739,Z3876,Z7688,Z739⟩,⟨(R u85 Z1481 85),Z5082,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2365,(R Z6247 u24 24),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7059,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z904,Z4328,Z904,Z904⟩,⟨(R u91 Z1586 91),Z5401,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,Z6696,Z2537,Z2537⟩,⟨Z3232,(R (R Z7184 u10 10) u74 74),Z3232,Z3232⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3240,(R (R (R Z7190 u10 10) u24 24) u74 74),(R u1 Z7 1)⟩,⟨Z918,(R Z4355 u120 120),Z918,Z918⟩,⟨(R u91 Z1597 91),Z5409,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2554,Z6716,Z2554,Z2554⟩⟩,⟨⟨Z181,Z3376,Z7293,Z181⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4632,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1854,Z5799,Z1854,Z1854⟩,⟨Z2677,Z6842,Z2677,Z2677⟩⟩,⟨⟨Z596,Z3661,Z7447,Z596⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4960,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6129,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R Z2855 u120 120),Z6945,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z757,Z3883,Z7699,Z757⟩,⟨Z1500,Z5089,Z1500,Z1500⟩,⟨(R Z2376 u102 102),Z6272,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3091,Z7067,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3269,(R (R Z7211 u10 10) u74 74),(R u65 Z32 65)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨Z1651,(R Z5550 u36 36),Z1651,Z1651⟩,⟨Z2580,(R (R Z6750 u10 10) u74 74),Z2580,Z2580⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3465,(R Z7341 u24 24),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1130 85),Z4692,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1901 101),(R Z5865 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2708 37),Z6875,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z651,Z3752,Z7485,Z651⟩,⟨(R u27 Z1377 27),(R Z5012 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2227 44),Z6167,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2931 121),(R Z6981 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z781,Z4112,Z7762,Z781⟩,⟨Z1516,Z5141,Z1516,Z1516⟩,⟨Z2409,(R Z6353 u24 24),Z2409,Z2409⟩,⟨(R u121 Z3142 121),Z7089,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3285,(R (R Z7244 u10 10) u74 74),(R Z87 u74 74)⟩,⟨Z1004,Z4508,Z1004,Z1004⟩,⟨Z1712,(R Z5747 u120 120),Z1712,Z1712⟩,⟨Z2606,Z6774,Z2606,Z2606⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z3564,Z7384,(R u104 (R u72 Z392 72) 104)⟩,⟨(R (R Z1172 u21 21) u24 24),Z4910,(R (R Z1172 u21 21) u24 24),(R (R Z1172 u21 21) u24 24)⟩,⟨(R u101 Z1998 101),Z6020,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,Z6898,Z2771,Z2771⟩⟩,⟨⟨Z685,Z3816,Z7528,Z685⟩,⟨Z1394,Z5036,Z1394,Z1394⟩,⟨(R u37 Z2291 37),(R (R (R Z6188 u10 10) u24 24) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z812 72),Z4212,Z7837,(R u72 Z812 72)⟩,⟨Z1538,Z5180,Z1538,Z1538⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨Z3182,Z7132,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3316 u120 120),(R (R Z7264 u10 10) u74 74),(R u65 Z129 65)⟩,⟨Z1036,(R Z4572 u36 36),Z1036,Z1036⟩,⟨(R Z1788 u36 36),(R Z5773 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2649,Z6797,Z2649,Z2649⟩⟩,⟨⟨(R u27 Z531 27),Z3616,Z7408,(R u27 Z531 27)⟩,⟨(R u72 Z1230 72),Z4938,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2109 121),Z6080,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2811,(R Z6920 u24 24),Z2811,Z2811⟩⟩,⟨⟨(R Z722 u74 74),Z3858,(R Z7658 u24 24),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),Z5062,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R (R Z6219 u10 10) u74 74),Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4284,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1558 27),(R Z5377 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,Z6587,Z2471,Z2471⟩,⟨Z3203,Z7167,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3251,(R (R Z7196 u10 10) u74 74),(R u1 Z15 1)⟩,⟨Z923,Z4368,Z923,Z923⟩,⟨Z1622,Z5443,Z1622,Z1622⟩,⟨Z2560,Z6721,Z2560,Z2560⟩⟩,⟨⟨Z191,Z3384,Z7303,Z191⟩,⟨Z1095,Z4648,Z1095,Z1095⟩,⟨(R u104 Z1863 104),Z5822,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2687,Z6847,Z2687,Z2687⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3670,Z7452,(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1331 u10 10),(R Z4969 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2179 44),Z6136,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2860,Z6953,Z2860,Z2860⟩⟩,⟨⟨Z765,Z4051,Z7736,Z765⟩,⟨Z1504,Z5096,Z1504,Z1504⟩,⟨(R Z2381 u102 102),Z6290,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R Z3101 u108 108),Z7072,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3273,(R (R (R Z7228 u10 10) u24 24) u74 74),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1655,(R Z5616 u36 36),Z1655,Z1655⟩,⟨Z2584,(R (R Z6755 u10 10) u74 74),Z2584,Z2584⟩⟩,⟨⟨(R Z323 u8 8),Z3472,Z7350,(R Z323 u8 8)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨(R u37 Z1970 37),Z5872,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6881,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3763,(R Z7503 u24 24),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),(R (R Z5017 u36 36) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2235 44),(R (R Z6171 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2935 121),Z6995,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z789,Z4148,Z7768,Z789⟩,⟨Z1526,Z5146,Z1526,Z1526⟩,⟨Z2416,Z6364,Z2416,Z2416⟩,⟨Z3155,(R Z7108 u24 24),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3296,(R (R Z7248 u10 10) u74 74),(R u1 Z91 1)⟩,⟨Z1013,Z4524,Z1013,Z1013⟩,⟨(R Z1737 u38 38),Z5751,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2626,(R Z6781 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z396 72),Z3570,Z7389,(R u72 Z396 72)⟩,⟨(R u85 Z1178 85),Z4916,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6030,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2778 u38 38),(R (R Z6903 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z694 u10 10),Z3824,Z7559,(R Z694 u10 10)⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),(R (R Z6192 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),Z7028,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z816,(R Z4240 u120 120),Z7846,Z816⟩,⟨Z1543,(R Z5188 u120 120),Z1543,Z1543⟩,⟨(R u44 Z2441 44),Z6536,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3188,Z7139,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3326,(R (R Z7281 u10 10) u74 74),(R Z162 u8 8)⟩,⟨Z1040,(R Z4584 u36 36),Z1040,Z1040⟩,⟨Z1808,(R Z5778 u36 36),Z1808,Z1808⟩,⟨Z2656,Z6805,Z2656,Z2656⟩⟩,⟨⟨(R u91 Z548 91),Z3632,(R Z7425 u24 24),(R u91 Z548 91)⟩,⟨Z1238,Z4943,Z1238,Z1238⟩,⟨(R u44 Z2119 44),Z6098,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2821,Z6927,Z2821,Z2821⟩⟩,⟨⟨Z728,Z3862,(R Z7676 u24 24),Z728⟩,⟨(R u91 Z1430 91),Z5066,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R (R Z6223 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7049 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z883,(R Z4300 u120 120),Z883,Z883⟩,⟨(R u27 Z1566 27),Z5382,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2481 104),Z6661,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3207,(R (R Z7174 u10 10) u74 74),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3260,(R (R Z7200 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z927,Z4404,Z927,Z927⟩,⟨(R Z1631 u24 24),(R Z5470 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2568,Z6727,Z2568,Z2568⟩⟩,⟨⟨Z247,Z3390,Z7315,Z247⟩,⟨Z1115,(R Z4660 u120 120),Z1115,Z1115⟩,⟨(R u37 Z1883 37),(R Z5848 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2694 u120 120),Z6853,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z618,Z3729,Z7458,Z618⟩,⟨Z1355,Z4984,Z1355,Z1355⟩,⟨Z2214,Z6150,Z2214,Z2214⟩,⟨(R Z2881 u24 24),Z6958,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z772,(R Z4083 u36 36),Z7754,Z772⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨Z2392,Z6312,Z2392,Z2392⟩,⟨(R u57 Z3106 57),Z7078,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3277,(R (R (R Z7234 u10 10) u24 24) u74 74),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),(R Z4476 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5714 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2588,(R (R Z6761 u10 10) u74 74),Z2588,Z2588⟩⟩,⟨⟨(R u72 Z334 72),Z3508,Z7358,(R u72 Z334 72)⟩,⟨Z1140,Z4724,Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z5972,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6887,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z670 u69 69),Z3784,(R Z7510 u24 24),(R Z670 u69 69)⟩,⟨(R u91 Z1385 91),Z5021,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6176 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2939 121),Z7003,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4164,Z7786,(R Z799 u8 8)⟩,⟨Z1530,(R Z5154 u36 36),Z1530,Z1530⟩,⟨Z2421,(R Z6460 u24 24),Z2421,Z2421⟩,⟨Z3173,(R Z7114 u24 24),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3303,(R (R Z7254 u10 10) u74 74),(R u1 Z101 1)⟩,⟨Z1022,(R Z4540 u120 120),Z1022,Z1022⟩,⟨Z1758,(R Z5760 u36 36),Z1758,Z1758⟩,⟨Z2639,Z6787,Z2639,Z2639⟩⟩,⟨⟨(R u72 Z400 72),Z3589,Z7397,(R u72 Z400 72)⟩,⟨(R u85 Z1186 85),Z4920,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2064,Z6038,Z2064,Z2064⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6908 u10 10) u74 74),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z706,Z3830,(R Z7647 u24 24),Z706⟩,⟨(R u27 Z1402 27),Z5044,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2320 101),(R (R Z6200 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),Z7033,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z820 72),Z4256,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1547,Z5267,Z1547,Z1547⟩,⟨(R u44 Z2448 44),Z6554,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3195,Z7143,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3351,(R (R Z7285 u10 10) u74 74),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),Z4600,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1814,(R (R Z5783 u36 36) u120 120),Z1814,Z1814⟩,⟨Z2665,(R Z6824 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u91 Z557 91),Z3639,(R Z7431 u24 24),(R u91 Z557 91)⟩,⟨(R Z1249 u120 120),Z4947,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2142 u10 10),(R (R Z6103 u10 10) u74 74),(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2830,(R Z6934 u24 24),Z2830,Z2830⟩⟩,⟨⟨Z734,Z3873,(R Z7682 u24 24),Z734⟩,⟨(R Z1469 u21 21),Z5072,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2359,(R (R Z6227 u10 10) u74 74),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7053,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z896,Z4316,Z896,Z896⟩,⟨(R u91 Z1580 91),Z5394,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z6677,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3211,(R (R Z7179 u10 10) u74 74),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3265,(R (R Z7205 u10 10) u74 74),(R u65 Z25 65)⟩,⟨Z931,Z4424,Z931,Z931⟩,⟨Z1642,Z5478,Z1642,Z1642⟩,⟨Z2574,(R (R Z6731 u10 10) u74 74),Z2574,Z2574⟩⟩,⟨⟨(R Z272 u38 38),Z3446,(R Z7337 u24 24),(R Z272 u38 38)⟩,⟨(R u85 Z1126 85),Z4676,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1895 101),(R Z5853 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2698 u120 120),Z6870,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z640,Z3746,Z7476,Z640⟩,⟨(R u27 Z1363 27),Z4995,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),Z6155,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2916 57),(R Z6977 u24 24),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z776,Z4096,Z7758,Z776⟩,⟨Z1512,Z5136,Z1512,Z1512⟩,⟨Z2403,Z6336,Z2403,Z2403⟩,⟨(R u121 Z3132 121),(R Z7083 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3281,(R (R Z7238 u10 10) u74 74),(R u65 Z65 65)⟩,⟨Z989,Z4492,Z989,Z989⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5734 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2592,(R Z6767 u24 24),Z2592,Z2592⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z3536,Z7365,(R u104 (R u72 Z388 72) 104)⟩,⟨Z1167,Z4905,Z1167,Z1167⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5992,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2762,Z6892,Z2762,Z2762⟩⟩,⟨⟨Z675,Z3799,Z7520,Z675⟩,⟨(R u91 Z1390 91),Z5026,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z6180 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7007,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z806,Z4180,Z7794,Z806⟩,⟨Z1534,(R Z5174 u120 120),Z1534,Z1534⟩,⟨Z2431,(R Z6476 u24 24),Z2431,Z2431⟩,⟨Z3178,Z7122,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3312 u120 120),(R (R Z7260 u10 10) u74 74),(R u65 Z118 65)⟩,⟨Z1030,(R Z4556 u36 36),Z1030,Z1030⟩,⟨(R Z1763 u102 102),(R Z5765 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,Z6792,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z450 65),Z3599,Z7402,(R u65 Z450 65)⟩,⟨(R u85 Z1190 85),Z4928,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2096 121),Z6044,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z6914 u10 10) u74 74),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z717,Z3837,(R Z7654 u24 24),Z717⟩,⟨(R u91 Z1422 91),(R Z5052 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,(R (R Z6212 u10 10) u74 74),Z2339,Z2339⟩,⟨(R u121 Z2975 121),(R (R Z7038 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z826,Z4272,Z826,Z826⟩,⟨Z1551,(R Z5276 u36 36),Z1551,Z1551⟩,⟨Z2464,Z6564,Z2464,Z2464⟩,⟨Z3199,Z7162,Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z175,Z3359,(R (R Z7289 u10 10) u74 74),Z175⟩,⟨(R u85 Z1081 85),Z4616,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1847,(R Z5787 u36 36),Z1847,Z1847⟩,⟨(R Z2672 u36 36),Z6830,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z570,Z3645,Z7440,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4954,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6112,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2850,Z6940,Z2850,Z2850⟩⟩,⟨⟨Z740,Z3879,Z7691,Z740⟩,⟨(R u85 Z1482 85),Z5083,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2367,Z6253,Z2367,Z2367⟩,⟨Z3052,Z7062,Z3052,Z3052⟩⟩,⟨⟨Z906,(R Z4332 u36 36),Z906,Z906⟩,⟨(R u91 Z1590 91),Z5403,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,Z6712,Z2541,Z2541⟩,⟨Z3233,(R (R Z7185 u10 10) u74 74),Z3233,Z3233⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3245,(R (R Z7191 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z920,(R Z4356 u120 120),Z920,Z920⟩,⟨(R u91 Z1598 91),(R Z5412 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2557,Z6717,Z2557,Z2557⟩⟩,⟨⟨(R u72 Z184 72),Z3378,Z7296,(R u72 Z184 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4636 u120 120),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 Z1856 104),(R Z5807 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2681,Z6843,Z2681,Z2681⟩⟩,⟨⟨Z608,Z3663,Z7448,Z608⟩,⟨Z1307,(R Z4962 u120 120),Z1307,Z1307⟩,⟨Z2170,Z6131,Z2170,Z2170⟩,⟨(R Z2856 u120 120),(R Z6947 u24 24),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z759,Z3884,Z7719,Z759⟩,⟨Z1501,Z5090,Z1501,Z1501⟩,⟨(R Z2377 u102 102),Z6274,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3096,Z7068,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3270,(R (R Z7212 u10 10) u74 74),(R u65 Z33 65)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1652,Z5587,Z1652,Z1652⟩,⟨Z2581,(R (R (R Z6752 u10 10) u24 24) u74 74),Z2581,Z2581⟩⟩,⟨⟨Z300,Z3469,Z7343,Z300⟩,⟨(R u85 Z1131 85),(R Z4696 u120 120),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z5869 u120 120),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u101 Z2729 101),Z6876,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z654,Z3754,Z7488,Z654⟩,⟨(R u91 Z1378 91),(R Z5013 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2229 44),Z6168,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2932 121),Z6986,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z783,Z4116,Z7763,Z783⟩,⟨Z1517,Z5142,Z1517,Z1517⟩,⟨Z2411,(R Z6355 u24 24),Z2411,Z2411⟩,⟨(R u121 Z3143 121),Z7090,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨Z88,Z3291,(R (R Z7245 u10 10) u74 74),Z88⟩,⟨Z1005,Z4512,Z1005,Z1005⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5748 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2616,Z6775,Z2616,Z2616⟩⟩,⟨⟨(R u72 Z393 72),Z3566,Z7385,(R u72 Z393 72)⟩,⟨(R u85 Z1175 85),(R Z4911 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),Z6025,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2774 u38 38),Z6900,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z686,Z3817,Z7533,Z686⟩,⟨(R u27 Z1395 27),Z5037,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R (R Z6189 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z7025,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z813,(R Z4216 u36 36),Z7838,Z813⟩,⟨Z1539,(R Z5183 u120 120),Z1539,Z1539⟩,⟨(R u44 Z2436 44),Z6496,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,Z7133,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3317,(R (R Z7278 u10 10) u74 74),(R u65 Z130 65)⟩,⟨Z1037,(R (R Z4575 u36 36) u120 120),Z1037,Z1037⟩,⟨Z1799,(R Z5774 u36 36),Z1799,Z1799⟩,⟨Z2651,Z6801,Z2651,Z2651⟩⟩,⟨⟨(R u91 Z541 91),Z3617,Z7409,(R u91 Z541 91)⟩,⟨Z1232,Z4939,Z1232,Z1232⟩,⟨Z2112,Z6082,Z2112,Z2112⟩,⟨Z2813,Z6921,Z2813,Z2813⟩⟩,⟨⟨(R Z723 u74 74),Z3859,(R Z7673 u24 24),(R Z723 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5063 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),(R (R Z6220 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7044 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4288,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2475 104),Z6598,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3204,Z7169,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3257,(R (R Z7197 u10 10) u74 74),(R u1 Z16 1)⟩,⟨Z924,Z4372,Z924,Z924⟩,⟨(R Z1628 u24 24),Z5457,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2562,Z6722,Z2562,Z2562⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3385,Z7304,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,Z4652,Z1112,Z1112⟩,⟨(R Z1868 u108 108),(R Z5843 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2688,Z6850,Z2688,Z2688⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3713,Z7455,(R (R Z615 u74 74) u108 108)⟩,⟨Z1344,Z4972,Z1344,Z1344⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨Z2861,Z6954,Z2861,Z2861⟩⟩,⟨⟨Z768,Z4052,Z7738,Z768⟩,⟨Z1505,(R Z5098 u120 120),Z1505,Z1505⟩,⟨Z2382,Z6293,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z7073,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3274,(R (R (R Z7229 u10 10) u24 24) u74 74),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4464,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1656,Z5656,Z1656,Z1656⟩,⟨Z2585,(R (R Z6758 u10 10) u74 74),Z2585,Z2585⟩⟩,⟨⟨(R Z324 u8 8),Z3475,Z7353,(R Z324 u8 8)⟩,⟨Z1136,(R Z4712 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1971 37),(R (R Z5961 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2738 101),Z6882,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3775,(R Z7506 u24 24),(R Z666 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5018 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2236 44),(R (R Z6173 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2936 121),Z6996,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z790,(R Z4152 u36 36),Z7783,Z790⟩,⟨Z1527,(R Z5148 u36 36),Z1527,Z1527⟩,⟨Z2417,(R Z6454 u24 24),Z2417,Z2417⟩,⟨Z3158,(R Z7109 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3297,(R (R Z7251 u10 10) u74 74),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),Z4528,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1752,Z5752,Z1752,Z1752⟩,⟨Z2627,Z6782,Z2627,Z2627⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z3572,Z7390,(R u104 (R u72 Z397 72) 104)⟩,⟨Z1181,(R Z4917 u120 120),Z1181,Z1181⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6032,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2784,(R (R (R Z6905 u10 10) u24 24) u74 74),Z2784,Z2784⟩⟩,⟨⟨Z700,Z3827,(R Z7640 u24 24),Z700⟩,⟨(R u27 Z1399 27),Z5041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2313 101),(R (R Z6194 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z7029,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z817 72),Z4244,Z7848,(R u72 Z817 72)⟩,⟨Z1544,Z5247,Z1544,Z1544⟩,⟨(R u44 Z2442 44),Z6548,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3192,Z7140,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3327,(R (R Z7282 u10 10) u74 74),(R (R Z163 u8 8) u36 36)⟩,⟨Z1041,(R Z4588 u36 36),Z1041,Z1041⟩,⟨Z1811,(R (R Z5779 u36 36) u120 120),Z1811,Z1811⟩,⟨Z2658,(R Z6819 u24 24),Z2658,Z2658⟩⟩,⟨⟨(R u91 Z550 91),Z3633,(R Z7428 u24 24),(R u91 Z550 91)⟩,⟨(R u72 Z1239 72),Z4944,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2128 44),Z6100,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2824,Z6928,Z2824,Z2824⟩⟩,⟨⟨Z729,Z3864,(R Z7678 u24 24),Z729⟩,⟨Z1446,(R Z5069 u120 120),Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R (R Z6224 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7050 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z884,Z4304,Z884,Z884⟩,⟨(R u27 Z1570 27),Z5383,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2484 u108 108),Z6662,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3208,(R (R (R Z7176 u10 10) u24 24) u74 74),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3262,(R (R Z7201 u10 10) u74 74),(R u65 Z21 65)⟩,⟨Z928,(R Z4408 u120 120),Z928,Z928⟩,⟨(R Z1632 u24 24),(R Z5471 u36 36),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2570,Z6728,Z2570,Z2570⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3403,Z7319,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),Z4664,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1885 37),(R Z5849 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2695 u120 120),Z6854,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z621,Z3742,Z7460,Z621⟩,⟨(R Z1356 u74 74),(R Z4992 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2217 u108 108),Z6151,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6972 u24 24),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z773,(R Z4084 u36 36),Z7755,Z773⟩,⟨Z1509,Z5121,Z1509,Z1509⟩,⟨Z2398,Z6316,Z2398,Z2398⟩,⟨(R u57 Z3112 57),Z7079,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3278,(R (R (R Z7235 u10 10) u24 24) u74 74),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4480,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5716 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2589,(R (R Z6762 u10 10) u74 74),Z2589,Z2589⟩⟩,⟨⟨(R Z352 u69 69),Z3510,Z7359,(R Z352 u69 69)⟩,⟨Z1141,Z4728,Z1141,Z1141⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5976,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6889 u24 24),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z671,Z3786,Z7512,Z671⟩,⟨(R u91 Z1387 91),Z5022,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6177 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2940 121),Z7004,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4168,Z7787,(R Z801 u8 8)⟩,⟨Z1531,(R Z5156 u36 36),Z1531,Z1531⟩,⟨Z2427,(R Z6472 u24 24),Z2427,Z2427⟩,⟨Z3174,(R Z7115 u24 24),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3306,(R (R Z7255 u10 10) u74 74),(R u65 Z115 65)⟩,⟨Z1026,Z4544,Z1026,Z1026⟩,⟨(R Z1759 u102 102),(R Z5761 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2641,Z6788,Z2641,Z2641⟩⟩,⟨⟨(R Z429 u10 10),Z3591,(R Z7399 u24 24),(R Z429 u10 10)⟩,⟨(R u85 Z1187 85),Z4922,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u57 Z2067 57),Z6041,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6911 u10 10) u74 74),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z707,Z3832,(R Z7648 u24 24),Z707⟩,⟨(R u27 Z1403 27),(R Z5047 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z6209 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),Z7035,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z821 72),Z4260,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1548,(R Z5269 u36 36),Z1548,Z1548⟩,⟨Z2451,Z6556,Z2451,Z2451⟩,⟨Z3196,Z7144,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3352,(R (R Z7286 u10 10) u74 74),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),Z4604,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1815,(R (R Z5784 u36 36) u120 120),Z1815,Z1815⟩,⟨(R Z2668 u36 36),(R Z6825 u24 24),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u91 Z558 91),Z3641,Z7434,(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4948 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,(R (R Z6104 u10 10) u74 74),Z2148,Z2148⟩,⟨Z2843,Z6935,Z2843,Z2843⟩⟩,⟨⟨Z735,Z3874,(R Z7683 u24 24),Z735⟩,⟨Z1470,(R Z5078 u36 36),Z1470,Z1470⟩,⟨Z2361,(R (R Z6228 u10 10) u74 74),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7056 u24 24),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z898,Z4320,Z898,Z898⟩,⟨(R u91 Z1584 91),Z5397,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z6678,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3219,(R (R Z7182 u10 10) u74 74),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3266,(R (R Z7206 u10 10) u74 74),(R u65 Z26 65)⟩,⟨Z932,Z4428,Z932,Z932⟩,⟨Z1643,(R Z5490 u120 120),Z1643,Z1643⟩,⟨Z2577,Z6747,Z2577,Z2577⟩⟩,⟨⟨(R u72 Z284 72),Z3456,(R Z7338 u24 24),(R u72 Z284 72)⟩,⟨(R u85 Z1127 85),(R Z4680 u120 120),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1896 101),Z5854,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2699 u120 120),Z6871,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z642,Z3747,Z7479,Z642⟩,⟨(R u27 Z1364 27),Z4999,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,Z6158,Z2222,Z2222⟩,⟨(R u57 Z2924 57),(R Z6978 u24 24),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z777,Z4100,Z7759,Z777⟩,⟨Z1513,(R Z5138 u36 36),Z1513,Z1513⟩,⟨Z2404,Z6345,Z2404,Z2404⟩,⟨(R u121 Z3136 121),Z7084,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3282,(R (R Z7239 u10 10) u74 74),(R u65 Z67 65)⟩,⟨Z992,Z4496,Z992,Z992⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5735,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2593,Z6768,Z2593,Z2593⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3539,Z7366,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1168,Z4906,Z1168,Z1168⟩,⟨(R u101 Z1995 101),Z6008,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩⟩,⟨⟨Z679,Z3810,Z7522,Z679⟩,⟨(R u91 Z1391 91),Z5028,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),(R (R (R Z6185 u10 10) u24 24) u74 74),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),Z7008,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4184,Z7833,(R u72 Z808 72)⟩,⟨Z1535,Z5175,Z1535,Z1535⟩,⟨Z2432,(R Z6477 u24 24),Z2432,Z2432⟩,⟨Z3179,Z7124,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3313,(R (R Z7261 u10 10) u74 74),(R u65 Z125 65)⟩,⟨Z1031,(R Z4560 u36 36),Z1031,Z1031⟩,⟨Z1765,(R Z5767 u36 36),Z1765,Z1765⟩,⟨Z2646,(R Z6794 u24 24),Z2646,Z2646⟩⟩,⟨⟨(R Z455 u74 74),Z3613,Z7405,(R Z455 u74 74)⟩,⟨Z1199,Z4930,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R Z6056 u24 24),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2806,(R (R Z6915 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R Z718 u74 74),Z3839,(R Z7655 u24 24),(R Z718 u74 74)⟩,⟨(R u91 Z1423 91),(R Z5053 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R (R Z6214 u10 10) u74 74),Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z830,(R Z4275 u36 36),Z830,Z830⟩,⟨Z1552,(R Z5294 u120 120),Z1552,Z1552⟩,⟨Z2465,Z6568,Z2465,Z2465⟩,⟨Z3200,Z7163,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z176,Z3372,(R (R Z7290 u10 10) u74 74),Z176⟩,⟨(R u85 Z1083 85),Z4620,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1848,(R Z5788 u36 36),Z1848,Z1848⟩,⟨(R Z2673 u36 36),Z6833,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u44 Z574 44),Z3647,Z7441,(R u44 Z574 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4956 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6123 u24 24),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2852,Z6941,Z2852,Z2852⟩⟩,⟨⟨Z742,Z3880,Z7693,Z742⟩,⟨(R u85 Z1487 85),(R Z5084 u120 120),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2368,Z6255,Z2368,Z2368⟩,⟨(R u44 Z3069 44),Z7064,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z908,Z4344,Z908,Z908⟩,⟨(R u91 Z1591 91),(R Z5404 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z6713,Z2547,Z2547⟩,⟨Z3234,(R (R Z7186 u10 10) u74 74),Z3234,Z3234⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40355 ok40355)
