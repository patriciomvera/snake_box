import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s11849 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362592315) (lf 139654890193136) (lf 57349)) (node (lf 918828892453707908) (lf 12175328519692063621130) (lf 3342701) (lf 918828892453707908)) (node (lf 12819095707) (lf 1876069) (lf 96766150443016) (lf 12819095707)) (node (lf 1062952877965025420) (lf 9372026984762366017710) (lf 1062952877965025420) (lf 1062952877965025420))) (node (node (lf 1089541) (lf 12953575601) (lf 3260685) (lf 1089541)) (node (lf 11879456905) (lf 7449731143) (lf 136352529252472) (lf 11879456905)) (node (lf 105563720712336) (lf 131407277777095) (lf 96766553096206) (lf 105563720712336)) (node (lf 8781505959783715618958) (lf 1666398940121808978) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 11208302727) (lf 1459212463387459588) (lf 3473719) (lf 11208302727)) (node (lf 1677910025) (lf 1761367) (lf 1117009268907638868) (lf 1677910025)) (node (lf 10920940896786848227366) (lf 136905372803273) (lf 129754184122416) (lf 10920940896786848227366)) (node (lf 1515687) (lf 16712114409) (lf 1515687) (lf 1515687))) (node (node (lf 7379454313395251101828) (lf 8486430125394151096454) (lf 3162443) (lf 7379454313395251101828)) (node (lf 1286173) (lf 16846119067) (lf 9150539907251877609496) (lf 1286173)) (node (lf 128655344124066) (lf 1639370194860933164) (lf 108864805060676) (lf 128655344124066)) (node (lf 105016045559963) (lf 16980549821) (lf 105016045559963) (lf 105016045559963)))) (node (node (node (lf 548883) (lf 12953575611) (lf 139654621692096) (lf 548883)) (node (lf 9961593105863866925062) (lf 1695939) (lf 3391859) (lf 9961593105863866925062)) (node (lf 12819095695) (lf 130307497681093) (lf 129751499767816) (lf 12819095695)) (node (lf 61027123585039) (lf 9372022478413690945710) (lf 61027123585039) (lf 61027123585039))) (node (node (lf 9463472261) (lf 12953559217) (lf 3211535) (lf 9463472261)) (node (lf 1269907) (lf 16040714439) (lf 1116999920173121560) (lf 1269907)) (node (lf 3154452519) (lf 1071984270166999206) (lf 129751902421006) (lf 3154452519)) (node (lf 11215908654132681343016) (lf 2056403) (lf 11215908654132681343016) (lf 11215908654132681343016))) (node (node (lf 13355835527) (lf 8412634141899923931268) (lf 3350935) (lf 13355835527)) (node (lf 1253513) (lf 712789) (lf 131951865495580) (lf 1253513)) (node (lf 101716705222793) (lf 8855486620552901755048) (lf 1622086) (lf 101716705222793)) (node (lf 3825541145) (lf 8389615675) (lf 3825541145) (lf 3825541145))) (node (node (lf 106507) (lf 110514274869385) (lf 3244381) (lf 106507)) (node (lf 1286299) (lf 1567320846086340636) (lf 9297915703657241051164) (lf 1286299)) (node (lf 59926672416781) (lf 9298240007368016167116) (lf 129755660517446) (lf 59926672416781)) (node (lf 1126004373065261210) (lf 2089087) (lf 1126004373065261210) (lf 1126004373065261210)))) (node (node (node (lf 1597573) (lf 12819226783) (lf 3547567) (lf 1597573)) (node (lf 927837191354318991) (lf 1925315) (lf 3219847) (lf 927837191354318991)) (node (lf 12819095695) (lf 134706081079493) (lf 103363488743436) (lf 12819095695)) (node (lf 131404458762415) (lf 16175194345) (lf 131404458762415) (lf 131404458762415))) (node (node (lf 13221601413) (lf 1581233) (lf 3195163) (lf 13221601413)) (node (lf 954862087519273106) (lf 16040714383) (lf 116561655914580) (lf 954862087519273106)) (node (lf 11745419427) (lf 1621361843598295080) (lf 103364428267546) (lf 11745419427)) (node (lf 7084346957107568115856) (lf 16712114389) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 1188963496369373188) (lf 12027736550504854511682) (lf 3195205) (lf 1188963496369373188)) (node (lf 85232590831888008332066826) (lf 696345) (lf 16107765904) (lf 85232590831888008332066826)) (node (lf 1044936280432255142) (lf 1941739) (lf 107763951239216) (lf 1044936280432255142)) (node (lf 12953526441) (lf 16846119099) (lf 12953526441) (lf 12953526441))) (node (node (lf 1206980094170578948) (lf 110514207752328) (lf 3457383) (lf 1206980094170578948)) (node (lf 1286285) (lf 119861130412190) (lf 1080981568782778396) (lf 1286285)) (node (lf 15906250925) (lf 9298226494919463764140) (lf 15906250925) (lf 15906250925)) (node (lf 95509714830349899919622172) (lf 2089151) (lf 95509714830349899919622172) (lf 95509714830349899919622172)))) (node (node (node (lf 1335443) (lf 35738222010417) (lf 3326217) (lf 1335443)) (node (lf 11879456911) (lf 13758931085) (lf 13423370384) (lf 11879456911)) (node (lf 864778000343957648) (lf 1892455) (lf 129751768203276) (lf 864778000343957648)) (node (lf 12819226767) (lf 132507057856689) (lf 12819226767) (lf 12819226767))) (node (node (lf 1543626759) (lf 1630403) (lf 3309873) (lf 1543626759)) (node (lf 2080563219) (lf 696389) (lf 138551888470140) (lf 2080563219)) (node (lf 1384489) (lf 132506789404841) (lf 129752707727386) (lf 1384489)) (node (lf 8855301943827363070096) (lf 16980549813) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 110511187435657) (lf 98531217821735768159698950) (lf 3342661) (lf 110511187435657)) (node (lf 837756402579759250) (lf 1794259) (lf 7822194189957278826520) (lf 837756402579759250)) (node (lf 102266259734690) (lf 1925347) (lf 127555966140476) (lf 102266259734690)) (node (lf 9150449853405299277976) (lf 8389566525) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 774704907479523460) (lf 745551) (lf 3195245) (lf 774704907479523460)) (node (lf 1302559) (lf 6913040483) (lf 9150548947436481200212) (lf 1302559)) (node (lf 103915728511117) (lf 13503584176538449985582) (lf 103915728511117) (lf 103915728511117)) (node (lf 139100905971885) (lf 17114800321) (lf 139100905971885) (lf 139100905971885))))) (node (node (node (node (lf 155653) (lf 8523358271) (lf 1144052860462170304) (lf 155653)) (node (lf 1171471) (lf 1695949) (lf 3285391) (lf 1171471)) (node (lf 1302683) (lf 59930430971973) (lf 103363220307976) (lf 1302683)) (node (lf 1433647) (lf 8855513644349823500462) (lf 1433647) (lf 1433647))) (node (node (lf 872488965) (lf 12953575601) (lf 3293453) (lf 872488965)) (node (lf 792713258540826760) (lf 5302181903) (lf 109964250251288) (lf 792713258540826760)) (node (lf 105563586494608) (lf 128108608413863) (lf 103363622961166) (lf 105563586494608)) (node (lf 1450033) (lf 2056437) (lf 1450033) (lf 1450033))) (node (node (lf 13355786375) (lf 1459221259480481796) (lf 3391803) (lf 13355786375)) (node (lf 3825410057) (lf 14430134471) (lf 1117010368419266646) (lf 3825410057)) (node (lf 97318121824393) (lf 136905372803241) (lf 1540156) (lf 97318121824393)) (node (lf 104465954029718) (lf 16712016057) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 7379454317793297612932) (lf 8486466154191170060422) (lf 3195211) (lf 7379454317793297612932)) (node (lf 1946378253) (lf 8389353501) (lf 9150548914451132366872) (lf 1946378253)) (node (lf 1417261) (lf 1639378441399517228) (lf 127556503011396) (lf 1417261)) (node (lf 12685107355) (lf 16980484285) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 1106053) (lf 12819325103) (lf 138555110064320) (lf 1106053)) (node (lf 9961593105864873598986) (lf 1794255) (lf 3252619) (lf 9961593105864873598986)) (node (lf 1302671) (lf 134706081112293) (lf 78074720927756) (lf 1302671)) (node (lf 12819243183) (lf 132507192107241) (lf 12819243183) (lf 12819243183))) (node (node (lf 1122437) (lf 1581245) (lf 3244303) (lf 1122437)) (node (lf 1728659) (lf 13893165199) (lf 109964250382376) (lf 1728659)) (node (lf 6912548903) (lf 1044962122311188646) (lf 130851414065166) (lf 6912548903)) (node (lf 1369121227842879528) (lf 137455329886418) (lf 1369121227842879528) (lf 1369121227842879528))) (node (node (lf 13356032135) (lf 8412670170696942895236) (lf 3408193) (lf 13356032135)) (node (lf 1515673) (lf 991319) (lf 774711504548495400) (lf 1515673)) (node (lf 128105521225897) (lf 7449976939) (lf 1900648) (lf 128105521225897)) (node (lf 12953526453) (lf 17114833147) (lf 12953526453) (lf 12953526453))) (node (node (lf 122891) (lf 128106595147913) (lf 3277149) (lf 122891)) (node (lf 10537361549) (lf 17114521759) (lf 1080959578549895196) (lf 10537361549)) (node (lf 59927477723149) (lf 9298240007368016167084) (lf 130855172161606) (lf 59927477723149)) (node (lf 1548349) (lf 210015244730430) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204359) (lf 17114325167) (lf 3178761) (lf 1204359)) (node (lf 927837191354310790) (lf 1925339) (lf 3416479) (lf 927837191354310790)) (node (lf 10671595665) (lf 1099008067021611234) (lf 107761535320076) (lf 10671595665)) (node (lf 131403519221903) (lf 132507192074417) (lf 131403519221903) (lf 131403519221903))) (node (node (lf 1613957) (lf 565315) (lf 3440927) (lf 1613957)) (node (lf 954862087250788484) (lf 14430150867) (lf 117661167542358) (lf 954862087250788484)) (node (lf 15503515811) (lf 132506789404901) (lf 107762474844186) (lf 15503515811)) (node (lf 8855301943827497320616) (lf 16712114357) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 1188972292462395396) (lf 12027664488512300269574) (lf 3227973) (lf 1188972292462395396)) (node (lf 85232590957989897477251082) (lf 991257) (lf 6346382606463792283672) (lf 85232590957989897477251082)) (node (lf 1044931881915957384) (lf 16040943843) (lf 108863462883376) (lf 1044931881915957384)) (node (lf 12416524441) (lf 9372081034554964132026) (lf 12416524441) (lf 12416524441))) (node (node (lf 1206988890263601156) (lf 1044945627757707400) (lf 3211625) (lf 1206988890263601156)) (node (lf 1548445) (lf 139652608213150) (lf 1026930677478359080) (lf 1548445)) (node (lf 12684992653) (lf 9298240007367613317292) (lf 12684992653) (lf 12684992653)) (node (lf 106115557187765) (lf 17114816751) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1597587) (lf 1441187619047702584) (lf 3178765) (lf 1597587)) (node (lf 9731940489) (lf 15906480269) (lf 116561319952468) (lf 9731940489)) (node (lf 86871888822416) (lf 61029942616135) (lf 130851279847436) (lf 86871888822416)) (node (lf 16040583343) (lf 16175177905) (lf 16040583343) (lf 16040583343))) (node (node (lf 4764852231) (lf 1728707) (lf 3359031) (lf 4764852231)) (node (lf 14429659287) (lf 14295916741) (lf 139651400097918) (lf 14429659287)) (node (lf 26940786663433) (lf 136904835915945) (lf 130852219371546) (lf 26940786663433)) (node (lf 12685090997) (lf 16443547861) (lf 12685090997) (lf 12685090997))) (node (node (lf 110512261177481) (lf 127008023060679) (lf 3162439) (lf 110512261177481)) (node (lf 981871590655615122) (lf 2056411) (lf 9150359763266782461976) (lf 981871590655615122)) (node (lf 128654538801314) (lf 2056427) (lf 129754989428796) (lf 128654538801314)) (node (lf 1531963) (lf 8389500989) (lf 1531963) (lf 1531963))) (node (node (lf 918820095555379332) (lf 876623) (lf 3244397) (lf 918820095555379332)) (node (lf 1288063580368977934) (lf 15504023779) (lf 76974940848136) (lf 1288063580368977934)) (node (lf 130304812916909) (lf 140203907735783) (lf 130304812916909) (lf 130304812916909)) (node (lf 7084401006900703232156) (lf 17114734785) (lf 7084401006900703232156) (lf 7084401006900703232156))))) (node (node (node (node (lf 155655) (lf 4228243487) (lf 139654890193088) (lf 155655)) (node (lf 9961448981879698046982) (lf 1794253) (lf 3309935) (lf 9961448981879698046982)) (node (lf 10671546511) (lf 130307766132963) (lf 108860778528776) (lf 10671546511)) (node (lf 61026184060943) (lf 9372026984762365821102) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 4630585349) (lf 1581247) (lf 3326221) (lf 4630585349)) (node (lf 5570256915) (lf 7449731087) (lf 954870333587488792) (lf 5570256915)) (node (lf 1368227) (lf 131407143526599) (lf 107761669537806) (lf 1368227)) (node (lf 26941189365801) (lf 2007267) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 10134610055) (lf 125908377215173) (lf 3277117) (lf 10134610055)) (node (lf 1253527) (lf 14430036119) (lf 756690508969213980) (lf 1253527)) (node (lf 128104984289447) (lf 132506789159081) (lf 129754989428796) (lf 128104984289447)) (node (lf 4362543145) (lf 136905574121656) (lf 4362543145) (lf 4362543145))) (node (node (lf 7379454317793767399558) (lf 8486466157489704943750) (lf 3178845) (lf 7379454317793767399558)) (node (lf 4093878299) (lf 1024085) (lf 7084306414808068325404) (lf 4093878299)) (node (lf 33538393350157) (lf 13429788191944845590572) (lf 129755526299716) (lf 33538393350157)) (node (lf 16845873339) (lf 139104664527037) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 1204357) (lf 12819325087) (lf 3252619) (lf 1204357)) (node (lf 927828394321764486) (lf 1925327) (lf 3449251) (lf 927828394321764486)) (node (lf 1564831) (lf 130307766132933) (lf 84671790792716) (lf 1564831)) (node (lf 11879702671) (lf 16175194349) (lf 11879702671) (lf 11879702671))) (node (node (lf 13221568645) (lf 12953526449) (lf 3293455) (lf 13221568645)) (node (lf 810733705035399300) (lf 1958095) (lf 109964250480692) (lf 810733705035399300)) (node (lf 11745435815) (lf 1908841) (lf 1261594) (lf 11745435815)) (node (lf 1369129474381430828) (lf 16980582645) (lf 1369129474381430828) (lf 1369129474381430828))) (node (node (lf 1122313) (lf 8412670172895966150788) (lf 3522881) (lf 1122313)) (node (lf 12416393353) (lf 712729) (lf 109962438246440) (lf 12416393353)) (node (lf 128104984289417) (lf 7449960547) (lf 1933420) (lf 128104984289417)) (node (lf 12416622761) (lf 16980598971) (lf 12416622761) (lf 12416622761))) (node (node (lf 221195) (lf 128106595131529) (lf 3293533) (lf 221195)) (node (lf 12684861595) (lf 17114456223) (lf 1080969474154692636) (lf 12684861595)) (node (lf 12685025453) (lf 8855504637150434525356) (lf 129757942218856) (lf 12685025453)) (node (lf 68723839311931) (lf 2089211) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1335431) (lf 1581121) (lf 3211529) (lf 1335431)) (node (lf 9731956877) (lf 1053962173398220994) (lf 3383707) (lf 9731956877)) (node (lf 12953297041) (lf 1062977070778040516) (lf 108861046964236) (lf 12953297041)) (node (lf 11745419407) (lf 16175194289) (lf 11745419407) (lf 11745419407))) (node (node (lf 1006706695) (lf 581699) (lf 3375401) (lf 1006706695)) (node (lf 954862087519273092) (lf 8043744303020015894674) (lf 16107765955) (lf 954862087519273092)) (node (lf 11745419399) (lf 128108608659625) (lf 108861986488346) (lf 11745419399)) (node (lf 8855301943827497320592) (lf 16980549861) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 1188972293469052934) (lf 12027736546106338197510) (lf 3260741) (lf 1188972293469052934)) (node (lf 85232590957988797898440714) (lf 1794139) (lf 1080949682676662296) (lf 85232590957988797898440714)) (node (lf 1044936280432255112) (lf 16846282987) (lf 127555160834096) (lf 1044936280432255112)) (node (lf 16711622825) (lf 2072701) (lf 16711622825) (lf 16711622825))) (node (node (lf 1206988891270258698) (lf 127556839325832) (lf 3309929) (lf 1206988891270258698)) (node (lf 12684861581) (lf 139652608147614) (lf 131954818482216) (lf 12684861581)) (node (lf 15906349229) (lf 1957999) (lf 15906349229) (lf 15906349229)) (node (lf 139100906021045) (lf 17114718399) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1597603) (lf 106115691421873) (lf 3195149) (lf 1597603)) (node (lf 97316510998665) (lf 129756131000460) (lf 117660831580246) (lf 97316510998665)) (node (lf 105563720745112) (lf 13208337187768711561254) (lf 84671925010446) (lf 105563720745112)) (node (lf 16040452239) (lf 16175145137) (lf 16040452239) (lf 16040452239))) (node (node (lf 9597689991) (lf 1859779) (lf 3408183) (lf 9597689991)) (node (lf 14429708439) (lf 16443416773) (lf 963886881576763476) (lf 14429708439)) (node (lf 57727649128457) (lf 132506789388457) (lf 103365904662576) (lf 57727649128457)) (node (lf 134153036562613) (lf 16443416757) (lf 134153036562613) (lf 134153036562613))) (node (node (lf 6198790635083801870468) (lf 8486466157489772093634) (lf 3211591) (lf 6198790635083801870468)) (node (lf 981886983952629915) (lf 1794203) (lf 9297933715856727310360) (lf 981886983952629915)) (node (lf 128655344124076) (lf 1941613) (lf 130854501072956) (lf 128655344124076)) (node (lf 1414197357364871227) (lf 16980598973) (lf 1414197357364871227) (lf 1414197357364871227))) (node (node (lf 918828891648401540) (lf 647179) (lf 3260781) (lf 918828891648401540)) (node (lf 10671579287) (lf 15504007331) (lf 84671522357256) (lf 10671579287)) (node (lf 130304007577741) (lf 132507192058031) (lf 130304007577741) (lf 130304007577741)) (node (lf 9298023808194401632412) (lf 16980582641) (lf 9298023808194401632412) (lf 9298023808194401632412))))) (node (node (node (node (lf 548871) (lf 8523341855) (lf 139654890127552) (lf 548871)) (node (lf 9961593097067773902854) (lf 1925325) (lf 3482023) (lf 9961593097067773902854)) (node (lf 1302679) (lf 128108474425541) (lf 127552476479496) (lf 1302679)) (node (lf 61026049777679) (lf 9372026984762097385646) (lf 61026049777679) (lf 61026049777679))) (node (node (lf 4630618117) (lf 12953559225) (lf 3162383) (lf 4630618117)) (node (lf 1237139) (lf 1695943) (lf 963877532842246168) (lf 1237139)) (node (lf 1859747) (lf 131407143297191) (lf 108861181181966) (lf 1859747)) (node (lf 35737416622121) (lf 2056419) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11208351879) (lf 7822338331541218279556) (lf 3309885) (lf 11208351879)) (node (lf 10268893321) (lf 118211594469526) (lf 864776900026302492) (lf 10268893321)) (node (lf 128104447402121) (lf 136904835670185) (lf 1605700) (lf 128104447402121)) (node (lf 4362543129) (lf 8523849851) (lf 4362543129) (lf 4362543129))) (node (node (lf 7379454317793767399556) (lf 128106595147973) (lf 3195229) (lf 7379454317793767399556)) (node (lf 4093878285) (lf 8389304349) (lf 1080956280014962716) (lf 4093878285)) (node (lf 59927477755949) (lf 1639378441399468076) (lf 130855037943876) (lf 59927477755949)) (node (lf 138001394393243) (lf 1139548161054703804) (lf 138001394393243) (lf 138001394393243)))) (node (node (node (lf 1335429) (lf 17114325179) (lf 3318163) (lf 1335429)) (node (lf 927837190414786694) (lf 1794243) (lf 3187075) (lf 927837190414786694)) (node (lf 10671579279) (lf 134705812644037) (lf 1146892) (lf 10671579279)) (node (lf 16040468655) (lf 132507192107185) (lf 16040468655) (lf 16040468655))) (node (node (lf 1155205) (lf 1581241) (lf 3162395) (lf 1155205)) (node (lf 954848893111255172) (lf 1695887) (lf 109964250579008) (lf 954848893111255172)) (node (lf 15503532199) (lf 57731273498665) (lf 96767358402586) (lf 15503532199)) (node (lf 1369129474381414440) (lf 16712114405) (lf 1369129474381414440) (lf 1369129474381414440))) (node (node (lf 9740061028098481635332) (lf 1630279) (lf 3178821) (lf 9740061028098481635332)) (node (lf 12416393353) (lf 991317) (lf 1134999474738790440) (lf 12416393353)) (node (lf 128105521160329) (lf 16040960235) (lf 1949806) (lf 128105521160329)) (node (lf 16711622837) (lf 17114816699) (lf 16711622837) (lf 16711622837))) (node (node (lf 1155085) (lf 127556839325892) (lf 3318163) (lf 1155085)) (node (lf 12684861595) (lf 139652608213198) (lf 131954818383900) (lf 12684861595)) (node (lf 11879686285) (lf 9298240007368015970476) (lf 130857722298476) (lf 11879686285)) (node (lf 68723839311925) (lf 2089199) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1597575) (lf 35738356260913) (lf 3227913) (lf 1597575)) (node (lf 9731956873) (lf 15906480325) (lf 3539327) (lf 9731956873)) (node (lf 12953264273) (lf 1099008067021611204) (lf 127552744914956) (lf 12953264273)) (node (lf 16040452263) (lf 16175177961) (lf 16040452263) (lf 16040452263))) (node (node (lf 4764803079) (lf 1614019) (lf 3211569) (lf 4764803079)) (node (lf 2080579607) (lf 1744981) (lf 136352865214584) (lf 2080579607)) (node (lf 15503581351) (lf 132506789404873) (lf 127553684439066) (lf 15503581351)) (node (lf 8855301943827497287824) (lf 16980549845) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 1188972293469052932) (lf 12027736550504384708614) (lf 3293509) (lf 1188972293469052932)) (node (lf 120409073901723) (lf 745499) (lf 900814493674995736) (lf 120409073901723)) (node (lf 12550791331) (lf 1958123) (lf 129754184122416) (lf 12550791331)) (node (lf 16711622809) (lf 8389615677) (lf 16711622809) (lf 16711622809))) (node (node (lf 9887652997285959254020) (lf 127556839309448) (lf 3178861) (lf 9887652997285959254020)) (node (lf 12684861581) (lf 139652339712158) (lf 9150539918246993887276) (lf 12684861581)) (node (lf 15906218125) (lf 13503516619794991923246) (lf 15906218125) (lf 15906218125)) (node (lf 139101174472885) (lf 17114800369) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 873787397950718084) (lf 12953575613) (lf 3244301) (lf 873787397950718084)) (node (lf 11879456909) (lf 1695823) (lf 16107724944) (lf 11879456909)) (node (lf 105563720745104) (lf 131407277777123) (lf 1163278) (lf 105563720745104)) (node (lf 131403384938639) (lf 1085498367919587504) (lf 131403384938639) (lf 131403384938639))) (node (node (lf 10134560903) (lf 1613893) (lf 3424567) (lf 10134560903)) (node (lf 1253401) (lf 134154714497220) (lf 131955624009812) (lf 1253401)) (node (lf 57728185999369) (lf 136904835899561) (lf 1441840) (lf 57728185999369)) (node (lf 1396149973103722518) (lf 2039929) (lf 1396149973103722518) (lf 1396149973103722518))) (node (node (lf 7379382255801213173892) (lf 7896134315035445444742) (lf 3227975) (lf 7379382255801213173892)) (node (lf 981886983818403986) (lf 14698569883) (lf 7896161310237346398232) (lf 981886983818403986)) (node (lf 128655344107682) (lf 1639378441399517284) (lf 8707908141265799938108) (lf 128655344107682)) (node (lf 12819341499) (lf 139105067180221) (lf 12819341499) (lf 12819341499))) (node (node (lf 918828892453732493) (lf 876635) (lf 3309933) (lf 918828892453732493)) (node (lf 10671579279) (lf 8634112179769926238370) (lf 1114120) (lf 10671579279)) (node (lf 130304812884109) (lf 9372026984762366017742) (lf 130304812884109) (lf 130304812884109)) (node (lf 9298023808193998979228) (lf 16712081601) (lf 9298023808193998979228) (lf 9298023808193998979228))))))
set_option maxRecDepth 524288 in
private def p11849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5a42d640c5818a032c0e145598552097a298c09903260ac40484523806a0142288c0350111140e15580490125137e05480ae8927061423e4491869606141bc448f86420982245c1430292070a244c03b04a512161558049011905060118140886b01a421a444d80d21132241c2ad0b550fd615683f488c70b4c26f424184660902121c2330485096611a825881ab01b406a4251846a094212bc23504ad095611a825481a301b4068408b80d6022a042c06b0109021e035808684a708d4129407180d201c203ac06900e901de034807688c30aa42d0428189220a021d0c4930741110e24984428883123c220428188c60a02220c461050106fe22081be887b10f40df447d854601ac2bc43af805a0922132c23904c9097611c825c856b08ec15a4247846e091a131c23904c5097e11c825e85ff08f417f424d846e0932125c2370495092611b8248833f0ac40cf433f867e0eba194c237065111e6228841488df11bc2424473860e0c3c1d5446b846e09d41244455845a1122229c3cd02bd112601f8448832308840c881b6889301040e141c986960de20a0c0d300a207240a04447805201ea20cc4490831019e0a6806580ca002c033444586ae063c0ad419f808e067c0474439839a02b2206c027081910de2ed837e8863053c0e1442f880e173c204441d892210c21f3c3590ba50ed60e18047032a024a02ac13d00a90a7e248841c84fb11ac241845484f30b4417441af804604f40398589035d0866011859e842f00f4106c02b00b907c610681e8827706742b84057833a0d5c0ad40218a920a84151829f0042148c2ae810b00ae04ec07082a30a46042c07185af0a61015e2a48021053e0a8c291810b054215742ad8057027716e42884057853e0a8c291810b0b66140c01b82a10aba09f40b480230b4a01d41ea8423083a11bc2488439082a0fbc2ec8053052604f42ac80568043152401082a30a3d00860858021012a1524150829f0122067414f80950122060c13d856f02ce0f6c1b18479092210dc2e285b68043042c01040b986ae0572010c02101c2039c07285af0a19008614f85b304fa09ec05c85490042175c2f0829f04fa04ec28c8075084611bc21c8447035a060c0498015008e01140f88225091104ee2a480210bae178414f827b07b60d8c23c847d0922120c21b8445035a060c2de809280430a7c2d9827d04f6008405cc4fb079e1422010c5490bae178414f821704320854151827d04f2122401085190046176403a82dd0836107429c848f0922171c2178415017204ec24a40218a920a7c13d827906c611e423d847d0922122c241841508e6114c23585a505d20adc1f785d9051e0a1416d856d07ce0ed41d684090722145c09e8587092a144c010824c8adb101c2028391077e145c09e8587092a0cc428980210b75122613e83d507b6146401183ef00ea101c20e8391092215b420a84888bc3059c2a645d78542153a2acc3910ab1122609e8494874312241d045c187de17022e3c1db033a0d5c2eb4057880e171c1c2405580ae000402a444d857211322efc237006609322eec35b06b20eaa2edc35506a60eaa2ecc10b0b55175e0b080150125175616d83550529037616e80dc8ba7049c0b043f587ea0bd22e8c3a5074e0f9a2e7c3ad07cd173611e83aa8b9703ac03d828501b51726064805e8b8f060c2e2c2150359109622484248b870d5c0c0815c88cf124423345c1872216fe1ab83848b7b00540f845bb860209322dcc095033a02422dbc0f1023d16d61ab82948b6700f404b808c8b4b008c2d241f183e2076c2d8c35702c116be05482dd01b516b601180728b4b09ec2d2459f80e2106c20e848f092210bc20a80d1000a014a1d4c0990326023a07dc10b0b3d034e01180528173034c06a80b9075203ea2d5c3ef05e916a6016806287bb0f741f083aa8b4f010c13482608b4b168c03943cf87b605ac0738363079e01d2236c47f08d90896112822f0385168e1e783628b1b008c09e858c8b430c8413382608b3f0674049459d833a023a2cdc46f087116660828109038511fe237847e85ef0a6404042f385ee0a2c17944178916105a2cbc4290b2b124423c4487886601ca228c49108a1117e2b9841a889b08cc21ac027086a01c221dc2b3058d10d61208433884a112422c442b88be122c2154305860a0eaa109c213070505060a081bf087610d21d4c1bf075210ca208c411089911c624384708b270bec19544db81c613f226cc4db059e13621d7c3af09c50c5e1da83e7074e0c4a18ac315074a0c5a0eac1d507620f122c8c1030b1f02a406d448d806201ea23ac0f1005e01ea207c40f08e910fe2458452865300c419443a9891a10fa130c23904c10706018829900f905561d183a9057d054e0a981c102a9138e0ea83c489c3137c27082c909c5075e0eb83c489bf0b2c16784de8b1b01cc2c5c1ab0b13107424884368b0f08cc181802504851036039841f081a114c1214585890611aa2c1c34f0529160616c83aa83c3078408080d88aff00ec2bec185011115ee16e829480e701a40394495806e014a044c06b0111074e0e9815088b7123c22d443b892a10ea2bcc03b011115de20d8427891e109a2bac0c7038515ce247842e879f11fc2378422841f083c1e781e88ae30ac40494329853209220a5c12f065105160a581450385) (ReplayFast.packedGroup 6 0x260368008863b038c18e43cf80d20f3a1e3c1690a79033601580cc86b305a427c407b812a01ea101c203078d069615181a485f30cbc17c430786b20c1a0fbc1030b3d06f60fb81bc887700c431c431b853218da146c3590c0902ee05d843a84430a341b741fb814208a40dc41cd854a1442098c0e10ad903660f184e301b103f605481e1045203a404281e302da0a4c06e815f03f6057407e8015001e06ec0984151805602a40b780c901d2028403180ad039a0542080c02b02de0324074831b044204022c3c18f0bf5137e01580c909bd084e109837e85f70bec19a814a8aff0314314437381520dca17bc03105ed0ebe13483ae83c303b40f0431b8636017c2c380608637010401f80cf091601920b7c02b0b91036e01d82a3063615fa04ec02902de027403c408d81b60a2c04640b7889e11642138419016d164601285f688d708ec2e643eb806611aa16ec2dd0b210f4614b85de870f0d440ad4381805a09a412340d781ae0f420e5c387051a0e020dec1cb077206f21e3c3c707d5117e083810d0bdd0de61528378863b0b5c18e845f00e90ad60118035056a014a0e7c3b3039e0f12328c2a30911193e1cd83e306dd172e11c823b0c6101ee07f80eb0b9601ec009828301190ec61d881d68c9b04dc0d0442b87e2043417a431b88560c6a0d6c1ab038a06b2325c05f068a01721b9c1e301b102160778372809f013c0d3808486f30de404445e780760c6a216c291003d0de6216846f06f109561508254892b17ec0f180a90526037a01bc037092a179c18d46498456191e07981228203040408c464582e6190e07a807883ff03cc11581fe863b038c068424b805a092a0a0c3db0696050217cc12b05f20c722fdc1e302b9021e1518086891300ec213845b0bf6022203fc29b02fe01fa178c26d075d021e22d84270076122404382c105e1095601b82548c8305a4039463f81c6113231ec0950216121231dc3b3039e06f231cc299048d18de018824c8c6b006400780b28c670124155825e84bb0aa412e463181760b1a317c02d049918b615184888c2b185416345d7806a175c029462b841e0e120cbc1970336070a183c307063e18122ffc38d0c45151601385fe8a7b05ac29e45418a8213e60b2854489c300d40424487804e121c1204479804a11e2231c4e108c60b3416884f88c4f112403145e381da189a2d1c16906c50bc607c82f084fb178c20f420581c60b5c06841a5807609520a0c5a300ed04a613e82e8816f008c01a8511010e034c0288205016e06940948140819b0334314c1bb015917be05085ee8c4f0a1c14281e30c4b037c271c01902bd123e013807086e702a40f180de868f0d1c271436b86d60a1c1b94131803e04c40e1440d84d6010c24741d5867e075412543ad8812101c1d684e2841308cc20641e9841207a210dc2030435188e1a7836e8c43110423b8362820b0e4c082461f857a16822ecc2ad0bb1175e2eb84128b2303a42c8461d861a17b230dc2310371186604f847485030b5c1404531821614c230bc2fb0c2b0a9c1304613884e18422d2c01300c50d6e01285a480fb0a6c03e42db85b60d6a188c2db05b20c42308c03b0546021a234c46508d215cc21f80d100060902301c26d0c05022e0c2808a8afb0a942be460f85c20b7c188c30906220eaa1adc35b0529163e16482528adb03e42c74431828e10c215ac415053e15b2055c0ab05860ad218dc2a10635183611a84348aef021c2bb807086c30d2c1b0460b804e0c0c2ffc5ff00e115ee1ab857a891f0aa424746078536181a304c09508e9020601780808c0f05dc040417d8536027c0be807e8c0b049c17f4603852e0c341d740678142019a2d9c1d102a110d615c8434815f02b41de80ae83e30f340f8459982160abc2d9419f812e0ac40cf85990b65167604b803d05621672300c1cd03790ea615883a88bff10cc1214455815a115405745fd86de0a541ea82d505d117ee12a818306320e0a2fcc237052e0a522fbc2b908f117d60b8836c8ab70d3c154838b0ab517ce05582b4816b0954215847c816302d400680b0845b0d440b8815a836f03fc049410985be0eaa082c0990a62064c0cf8109020a16640a2822d036d17961a881710bc917c614d8029013601f60bb807c8bc300b42f045ef89160172185c0a1005a03242f04113806a014a047c08f0226024a182c30b060911c6141828d06d906fe23881be8b770a942dd45ed869e0e2c1b64479827a014c23c82408aeb0b5c06a40cf819e15d2105c20b03d117ae14b831106e20edc12645e988ba0a7c03845e788b6104a2f2c29707320c341b645e3887e169223dc36108f610fc12145e184d2010c02f45d987de0bba1e8c3d103e1175e21380868b9f027c0b785cf001e01e22e9c01300bd173e0b7844484bb0c8412e45b9856216e22bdc2ad0af50eee044842d0b3606aa189c3bb0625171e224805c8b7b05bc03c448d853212320e0c16f038116ee01a857c8b6f063c0db45af84620284090444b81d2163a221c21b0886112a12cc38905e60c6416082588b57009c2d2c2b90481168615d83aa89bf03a426f459f85ba120a2c4c3ef080d161e063848a8af300b4021826900c111561de81bc801315cc16b80d50012110218dc31b04a9088611084548adb008c038420d819208322aec0270481156e19083828197)) (q (ReplayFast.packedGroup 6 0x2320adc19b06ae05840ad81df03010976133825c86db136416882d309ed01960158064826f0dfc09b8384848f0a5c123436186f61012188c22b0b11001e213834b0882001c2be419187aa12220bbc38f0c45057e1f181750bfd0536188855e812705dc1a882b1033a0e1c0ae8015003a024c06b815e80ff025403f405f87260534050819100bd0cde0b4836108ee120421384250afa0004320426b808609ac0314327805a10d20c5c18b06dd057e1a8829b05290346068842881df078c0af812701dd09860a984f48097012c1938260856700cc1a885eb052e0c3412485a306da0dc415d833707be17320a3c2b30c29017e02f8041007e17da02fc05f00c2051c067422184621622105c3ef085d00de01180368373061415283ba82b3060410540f581ea123209ac4610016099c12e828706aa091c12482b308e504961a78220821310b4092813502b103be0dc80ef021110b6092842d02bd168e14b824c8b2f0a0c14282f488f7012c15485c888ab0a0c13043cd879a07a221cc2c909390196032847b0872115213cc2d704f1138e151862d09c60b0414985d8816b00ec15180b48173063c05c45838562160a07bc35102b9020607b808085ef03dc17b4571804617a40d2455f869e0ab42fc427d806609f2043c08705261942040c29b01010846096821086cf01241b3455b805a09a40218062892304f42a54099833a026206cc17501b10dce1528490842f026c1b940ab85b202aa04bc097042d09661568258843301b410c4541813e03c401785bc89c700ec1f782ad016b0e141bf8183063202d222ac47b08a9138611a85f489931184005827c8917165c24941f98b7607e421444898696168a045c2a5011511ee00685d282330324079811888e30594219445781f2112a0b5c0f30301009e013816a878f0f1c2a042118422138a17bc17305ed03be17080ee87130ebc13480430c2e0bf215ec2bd063505fe15683ef071102060bf808088a700bc223c0f10c0d10d6153804304c20bec0304263855a098a189c239046e09bc24c42fd875e0c4c1c0413382660bf4195441d81e2103e04d848c844308841c24403833a156a1dfc0e300e1034620e80d087330a6c304407f81ea01fa1b9c29901d6111a13ec29704f909fe04a829908e909f61868267049107ee14b830d06d1079e13f82e8839b184c20d401f8066007a0c9c19305620d3c1c7838281df02a40f380ee8393008c0a04179805e05e20ddc3510bf106e605480ee83630e6c2b6417982f2190a0c6c18d0459062e229820a829318ec059400f801e1212053c12502c1003e007806781ce1132007c1b9012208fc11980670376157c00780e10869003e06480a10056058c0d88149001e1154053848b03160e1a0d8c0a1036106ee07980a1019208a409141b1819200ac03281c900b9019e2a180a102c6053401581b100ce032411481fb0b8e0d040dd41b98a86152c13e851f004e090c2a282e3073208a422c8419089e109c0b18019037204e408984da837306cc0dc818301c613f40e6853a84fb058c180827d05c50d7e07984c886630e6423842e38122153213ec39907c60daa10ec2a3055a1222042c47d0a5a060c04241b1831608740d8426387de02de0c785be8133111400a8570810b021414985fa812302dc04c8091031a02da120c099031a02420dcc18f02da06ca07ec04304c50066042828f01f9003e00780150032032402e814908a905ae13e807680cf032403340b7816e009c034823303720e5428f824102d611a42a7854304860d2c152844f08820b5c181852c8483009c234847b0696153a0e4c04304dd06e612080a1016e08c4013851f0412058c0dc81b50272060c234854b0486063c22b854f08fe11bc207834b054a07241af833107d20f541df8402848302dc28f846904820e54013824308ae11fc2278069046615142a7834b054a1104171835e848313fc01384690486116421282310b5a058c120854a8607040c076837284830c0c013824308b210642278427006a01443058053017e038409c811d09c206ca05bc0b70a3e0e740a685b70a9e0a941a5802700d208cc15c82410c43113c22082d70b730b7429645b7846202842db458787aa0fa420340b7816e13fa219c0270572039c219414181ce050205bc39d065a08c4013851f090a058c0b585430b0e153c15282b9016e09022c3c18f06ae06cc2c381390a5a167e07182b489c303e40c184e08b170fc420440218a7e1534010848782d2121615c848688db08ac076811c841311a41044037827a00da234c3030a9502362c5864080430084287852d00f7023403d40218a1e00bc287809500da08cc2a68469090a16e416b853f0c8a150c01083db02ce167c2a74129857204a2234c54d0a1e025407c82d70c8a150c07283db057211a4174412982520d6a1b3c2af0216024a0ecc46d06cd0236005800d012a03fc075808c837706ec0ec4605812a067404845f78862033c03240fb855e03ea2fac34b054211022f7c16707b6167a2e6c28d07551726193826483f311441ad40b183f202c21b1c16707b60d2c1b140ef81de037a2cfc34b0c4110ce03b84330481085e06482168adb0d442fa42218506088229ec2e10211082e0af820b02b503661a880d889f303cc07f837281230abc085809089c702f40e14101814204020a0c16b0281) (ReplayFast.packedGroup 6 0x6da05dc34f05520a5c05d83e306d1023e2c684e70306023a087c41f082e044a05cc0e305ae086205bc297069e0e3c05b8171017215b405d820e820b08540d440e9881a03a2075c44d0a1d02062f880810a86143c03380eb0a8d03b623d81c281d703ac134802d02c103ae018854881d309a42f085790096074a056c3d50441026616e851c81030e341f1831080c30b7402cc2d70a3900f60ba85e3007900c6018809901020264030824f02fa03ac02c40998a1e018404c8031065a05ec2308105001d0266287803100c217940568031065a03b403080e9021e05c404c40ad806201842f28083015a00c2007c00f0a8d03b6030824f006201661c7818f02e2067c05c820f016e049402c833081d3142c007852480b30f3402c81b2810b0394286406188a6143c04280610a7d037e071827880c300c41c5806f049e018411f827101be028c26840df833a1134238848501c2038c2a18163092a14b2030c031071601841a78547052e07ec2ef83b7060e0562042c031010a180c056c5470b56113c0c9851e812f04341fa4085812e00c2030c30d0a8d00f60ba803d0bda0b7c1708304807b03b40ec40318062093c01e80610266053405680df071e021206fc5010436167c29740ad849e0a5c1f5813101d20e3c1a782030836104c0548033052e13fc01185ad0a46183c0388163017e037c0738177015a07d42a14131849e0a5c1f582a30a02086c3078023056a04c42eb4085852e0fac1848033069e0ab40dc83f30c3e09d41234061807a020c12780610266053413980850a8e06d42a180e7065e13fa0dac38f01e613bc0d2c2dd02bf038c296414d836a0182099c0610a1e0a6c30c4085801e158a030c0310a7d00f6018853f00c2147a018c085007a00c4223403d807a020c0d1824f0266024e13a8092826704cc042802d007a143c14b81ef0a86039c03a841b08b6069418c82ad01ae0534146861f0b4504ce042850f052e05940af8542810b152c01e81330a1e151c242816302ca16ac3068543089e038c21380848267151c01e803b0be2164427f40938146087201ec51f071a00f40d1821b049e09d4130403d849e00f428f824f071a0d740498133044712142a3413385620d3c0b1819d02660e1a01ec297007908760a9821b0999024e049851e8177183c05d40938a9a024c2874061849e018210dc4ff092214fa105c61f0be5022614980888407109c32886110516115a05ac3f3016900f60f7803c84030a3430f41f386a205d42fd41ef852e057a0f5c22f078906d6050838f031e05c411881b4826704cc1c140d181a218420f3c0f302390776111858a80bf00b402f41cb83da077208bc3db03ce0f3a044c03b084e116c04481170c21071e0a4820a838b026c03e419f831e02e410781ca813b03c404e414f81e2173a04bc19f029e025a0c9c34f0716087206ec29901b905661ab82ad01ae05620c6c47303170c6c15e85a0801b00342d2417382ea0aca0acc2ad0b0202ea0aac06d0501052615680d681ab001406a411781f2060c12c401180220ca208ac0110b690376008857a81af004416d40bd802217f205dc011052900f6008834f007a0ac42c1819d0276035c2d88133071a0e0a059c39504c501e60b980788127020404940af86a2062a030c1930266063200fc0110152007a02ec0e901b9016609783350b25006e009801a803b0d84205401b819a112200bc39107de0dfa008c011046e151a008c0110166005c1e0823704760afc15c84be802f0164008c0b300220d0405d4011846e08e405d826f00ba02ec0e38237002208ec00d823904e20afc0aa80af072e0e7400b8291003a03a404d80f302b1016602c8061081502ce11b823904de02ea030c0bb00c2004400d8201017a045400b406180c20b1c08b801680c30fe405d8017038a0b1c02c8011003602cc148828f076611ac1e981f30022006c0a4405d847608e40308371058e0b2431884c280b302ec00b82370472016402e8288817b071c056405d80ba02f20e3c017038b08dc11c8058817b02ec00b8237047202f402cc05904e102f600d83cb017a004405940bd847a08ec16540bb896a02f40e283f70175071625784bb038a02ee25b82d304720b3c25880bb084907161fe84b9038a07ac0f7863b095907161fe84b90406125c20882e50962086c0e281c70956128c1a183b0817b02f41fd84b4817b02f421683ff09690b2e1dc83aa851302f421d828880c30b3c1b8405d876e10d200bc2f50022005c1c2805d0b9610e417a8011002e0e1402e8061093e0b2c1a083b109350b2e25082f5070a004400b805d0b960b2c24e4201846e08ec1de82be83bb080422181dc85eb0c4c24f42c786e20b441b784a885130a2425382c909490a2616682d1097902f6147823b051208e416380bd05e90c4e1898345093107761e4820103da07721b7c2cf06dd07661a881d884430e54110448182f6193a230c2970c39012e154804a88770edc11b823b057d10d61e5846a885b12dc212c2cb09650b4e25182d3096d0f7e16b84e0877703e409d432f856a15c41978544870b08dc11c827109310dc6260836f847608e416982cb094a18c425e4329855e17520efc2ad0b81036607680ff01b107660f181750c4906e609b859306fd05860a682970491023621d8329056e0c040ec82e8800305a40dc81850002))) (q (q (ReplayFast.packedGroup 6 0x150c0b280e700ea106c213845b01b615ac0bb82a3007611f407c825303060b0416e82f307ee0fb4107846307ce187a01fc03f00521074287403f8062150c1ac806f0002060407380750842161401f83db022e0adc16880c906da0ff426e403f806214a40448568805300a429f403982d200e403940298102026c014807d00ca0204000809b00520324078864b008200fc112812280cb0204014809b0c8a00041cf835708ea0324078806505060a1413783ef0b2e0bbc091810704b608bc0cb817e8073108c01c841a8103151c2878081000212141cb808a8103143c0408001073e12140b181650a8608ac1f180f3089a07f40f1815e810300c4040408b81721532040c54d02d20822033c02d0175016e1918431019e156a013c227043e070a000c001083a000404d80290c8a000404d802908ea032416e80f100ca0a0c14282870246046c215822f020e070c2e38449086204b4097826f04ca0bac05381f103d210041d18346800314fc287800100ce0c0c0af4001804e00041f1822b080e0fc420580310b3203240798193023a03e417582ed00b6022c30181cf02ea07fa02dc04304be099402d864d0101022e077841b084e023c04581050c1a149a077c48f0a8d023e2b5860d0acd009e2a18001006216640648027052e023c15385a70ab60bec1d7408f8a86023c0b2851f00ea106c21380db89261522068c53501b614ea013c54702ca009a000c0010a7d02de08180c908d902c62cc852105ba14bc001c2d7000502661ed823505ae0554220845d08ca02da001c2a300760324079811d01f20344001857680030004287406785ba019a000c54d016204cc2cc80010a5604dc04c8543045605a403a842308fe12241ea8407019203cc08e84d505d603ba000c1370a8604ec07183030a7600ac0648337000204e42ad826b08d214ca09dc1370a8608ac0b48075084611fc237854f0912161c1b940bb8176075209bc2a702d2039c1ed80750846108423f858506c60b7429d82d705d20adc15c8567019209a42d3824b05f6156a099c59900c204dc099809981c6026209bc22b0266038c181853b030a14d2099c599060605a403a822b02fa05dc07c80c903cd04162b381330ac1018603485990a8603ac2958527046a0a8403085ee81d7150c073816900ea05342b5803b0546039c03a84210b0a106c22d858f022d02c60fb83ef01621034075822b007a16241d683e103ae156c08285390c7e1592082c169044503ae05881f707de0ab42a1806702ca03ac03a84230b3611342b2840d06ae04ec09b81830336033c2ad8139020a0eb2075c54302ca07dc0338075084610842c2859b07b602c4206804307de0ab41ab813b026e060c0cd80eb05ae0ba415b818f005a09a41c0855900c6165c10881d10759063e14e85c5038d03ae29b80cf0c1606ac29981390ab502c62a681f702d203ac115858907aa06440c7853505ae038c03a84210b0a037c17482b7019203cc05884d28327032432341918b32147a0c7c16903ee044e0af808881d705a40fb83ef055a150c03383db022614d403a82d70842161406f82e905721584064835706fe04dc075826d0302135a089c54303ee019c0b4859901121474219852507de0ab41ab837f0632044a075c32b074a0e9c2e880eb085d044e16b83db00ea108c20d842108fe116c2c282e9056e0b2412b8251000a09ec18e836501f20c042cb862e81130fbc151811300ea03e420d8089090506160c2834b0076124c1bc842907d216540c8840682fb108c237847f083601a424483d5080e0fa41b9852707be14720bbc56b022614aa0b0c14d00e905662458362829b106c213842308fe0d8c29484930ad104ee1ab862b0b85036e28e80db0a6d04ce2a884930a4904ae28d851501b6145a089c1cd00e9019604d80f10192019201cc59b08de109c01c40ef859a13c2075c1eb080103a61418380810b026c14c8381075e03a404240bb808609b419f833b08aa0bc205cc1690a1d00e60b4834b030a0a9419b80010afa0dcc249808b035a0ddc09582f90072081c0df40b78b1e0ba2047c0310a9d017e136805e800f01ac0034085848a0c9a031c0430096033c031408189da139c0d384ea80cf150c0738084807b0fbc204403188a6143c0d2808109fe019c28f808f0062152401e85470992086c15a850e80cf0e34287808109fe023c01e854700621524264821b00ce02ec2968049016d00f62878081011e019c1a780b90a3e028c075844d01c600f429640eb89fe00d4287853f0046152c10d8153026611e420a82b505ce0a7c07184cf0b5a14b41f2816301dd02e601885490806143c04084ff011e00c42a482a9043602e4247841b083e15cc20b80d3000a0674281812501f2081429640b98a1e00c42a4804901c614b407f813a816f0eec05c408f80ce0d3c0478547052e1202047c50f034a03aa033c50f010213fc01180310a92150c07380b700e2107c20b80670a8e132410d808f0226147a047c50f010213fc29f80310a9213242a5854302ca086c1c681530552012404740678a1e019c2a1413389fe086c08940b7806215241548133016e151a099c50f0a86039c04084ff004604cc038841f087e105c28f838f0226148c121855d027202fc18082b702e2063c22281b306d606f431a41338062152402483a8826303cc2bf41258092) (ReplayFast.packedGroup 6 0x18f42b0400d8a860f1c2a7800109fe008c00681410aad0036073802300ee108c23f801a800f153c00383990a1d001e0038543001a0a5c000853f09fe15240738165006e01d42a5841b061a116c1e8825506320abc06b8200801b14fc2388546800f150c155800109fe039c29f844d0a8e06ec16a816500ea10842c2841f082e106c2b9802304fa001c10d854b0a5a01540d7805301be07b406a40078556012407f8125003e0172001c0030a9e00c42a68007055a005c00682990292003c2a1801d01ba03c408a82d907b614b4072801903460134248815309d2174418b818a803b001c006829900c9003e00382f7001b005c16e800d0a86151c1ed801d0a5900362a38017009a001c07882ad004a0d6c006844f08b2106429180bf07de08ac1c88589007a047404383e10786041c0868549007e03b2006c00d04ee003a00ec2d701ca04a200cc3070319005e00b81a300cd005e003814f0059003e18a8153043613cc23485468013072c2ba40078a9a00ac0418009001e0004051850f0032008c00b82dd000e032c2108585083e105c20d845b004600d41c884e30a6a038c030835f0a85001e156852f0aa60efc1c880070835005e004832106ae005a00cc001005a05a400c850505ba136c03a841b084e11f40c181de80330c8409a8016801f002401580290a1e0b74019841b006a00741c982ad0032001e00780068067008c1df852c8033008c29a83bf083e108420b858500a202b406f40078066001c328830f003100a602f84fe8013020c004804d0166028c2878023006a07dc01485550a6e032c071841b083e108421384170b0a01842a1822b01e6048c08f84c7017e03e40274029804600d4014852f077e107c21084170b0a014403080bf0c92150a004c083007202cc00080090a0d00e60158083007200ec000802d014605a416e84db02a6086c265816b098900ee015830b09fd00e602584fa805b0004280402b8a8e1534287802b090e14fa015c50f05c6151a014c023019604f4087400788b619443168293000d0066143835506a6187c126400f86aa02d2003c3530bb60b041054003800e114c0014007800e003c00c81f909fd006600180190a82155a00cc007054a01ac119834b003218841ad4019801e13fa003c0190a8e000c00382f70a85001e00385bb0852165400dc3630a99001e007850906c611dc16e84fd05ae001a00cc53f0006027c0e085468007020c001400f8106018c0014007854a001a004c32d0125000e1ba850f0006000429f84ff00de008c2148039053e11442a685ad077e0d6c0b181650a5a151c2a180a903e6078c01981e102120682001c00f09fe000c2a180090a9a05ec01182a500320d4429680e3077e113420d8547084e116c01985e50bd614442a581830bce03dc1c3854903ca049c01683aa801303cc1148023054a01ac1a580910a8e00640b6852d05ae038c1df841b084e0024270851103b615240c1815d03fa00b41f085dc8007008c01a82a501ce15dc226807101f2151c20d841f084200cc2138573082e16142888183030e06240e4854d0bca08b4001835102e2152c09381db0bd600a415a85230a5a04fc06080df001215d421e83d907ae0d3405283a0801f00ac00d85430076153402185e5001d010e2a1803b0a9a039c05080c90056152c02c854705721574227845b0bce1524021823108be048202cc17106a20284064802b00b20c2c14b85eb0a92179c22e846700b60adc1cd80af002a18d4300820c8077039c05080c9054a01ac1a580910a8e17842a4803b013216e2037c53f0b7613fa030c3db01be014202dc35101420e6c11881b100c202f40a1833f03ba016c2044067800213fa007c32d001d019630c853e80c7027400040618736186a00dc0a10452046407980c9021a006c22f405b819e0bb42d74059852e137c08082450361012e1348043000202840b74041822206642814017855a005a01fc2ad05860c8421b401f82ae007a016c2bb015500a629e844a803b0e4c156826704ba0c8416282c3026a0dfc10983f3028a11cc1a4400d813e05e2001c17101ed000600e80f3019200a4000826d005a08ac08e8107021a10c4313800d019900060008041073e00a4001803f0a91010600e82ad07de00c4001822b005200b42a4804304d215641c485a705860a14192809707ba0194031400380520074025850f0b3200741158059000614bc07180b08007147c0208059003a093c11580d101c6000a02cc0b70039012e04d80f48083167400e80b70a3e00c4037808b022500762cc801c807f0a5c1d78309019201642ad401d8a7e00a401f826900860074030802900020e7c020855b018e012c199805b075e0a0c142842a809709a402185a701fa051c074401d805200fc00080310552169c1bd837d04d2010c06485a900ce012c20681510552169c192808505fa16cc2cb801d03e2170a032c067080901863018297075e032418485a900b30a9c0a585a680830ce419e85a705060eba01fc5430052010430180650a52059c13683db007e103c10b80e100b100fe01480410c060194294803f00c2142a032c03f00520104301841d00ca15a4075851480cb0104014841d007e180c2a180650a36056428c40658a860d64075856f01ce058202cc0590119010628f8029000200fc1cf802d0082071409540418192)) (q (ReplayFast.packedGroup 3 0x14c40044005864a0c7c13a40038006147a000c0030a3e090400380010a1e03cc04a802f00f100060028007000213fc2a784f9001a14b4011806905ae0efc20d854d09c21522006c00101e6003c00482670019003e1cf821b02a6057c273400d8c6603cc085836700820b140ca80c5004e0472004c0210a8d0016003800500fe143a002c53f000e000427f800f001a008c1df84210b0a107c20b841b0ae6038c079800102e6086c0a9854b00aa034c06180df0456001400484e4801b0034007c0d90a590036071844d0a8d001e0038543001a003c13f850e801f00842b385130aa2159403d83630a6611dc03682d709c2) (q (ReplayFast.packedGroup 1 0x56c0c081310769001615781150b320a4c008800701f6011c0248015001600141f58593033a05fa002c2d9052611cc12682490c3e001417f40078062) (ReplayFast.packedGroup 0 0xc0008605000e03ec0228047002a002c009853102160abc002829700ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11849 : (runProg 5 (evenMask 217) (s11849,get4 s11849 0) p11849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h48 h56 h74 h82 h85 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u47 := (R u48 (R u46 (R u44 Z2436 44) 46) 48)
  have u40 := (R u48 (R u46 (R u44 Z2446 44) 46) 48)
  have u64 := (R u48 (R u46 (R u44 Z2447 44) 46) 48)
  have u16 := (R u48 (R u46 (R u44 Z2448 44) 46) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6369 u18 18) u40 40) u82 82) u104 104)
  have u89 := (R (R (R (R Z6370 u18 18) u40 40) u82 82) u104 104)
  have u59 := (R (R (R (R Z6371 u18 18) u40 40) u82 82) u104 104)
  have u123 := (R (R (R (R Z6372 u18 18) u40 40) u82 82) u104 104)
  have u80 := (R (R (R (R (R Z7403 u16 16) u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R (R Z7541 u18 18) u40 40) u47 47) u82 82) u104 104)
  have u128 := (R (R (R (R (R Z7545 u18 18) u40 40) u64 64) u82 82) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s11849 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u27 Z1554 27),(R u128 (R Z3311 u112 112) 128),(R u1 Z3 1)⟩,⟨(R Z298 u69 69),(R (R u37 Z1888 37) u38 38),Z3817,(R Z298 u69 69)⟩,⟨(R u80 Z753 80),Z2541,(R (R Z6821 u40 40) u104 104),(R u80 Z753 80)⟩,⟨(R Z1147 u82 82),Z2854,(R Z1147 u82 82),(R Z1147 u82 82)⟩⟩,⟨⟨Z35,(R u80 Z1640 80),Z3376,Z35⟩,⟨(R u80 Z396 80),(R u37 Z1970 37),(R Z4040 u8 8),(R u80 Z396 80)⟩,⟨(R (R u80 Z828 80) u112 112),Z2626,(R (R Z7110 u40 40) u104 104),(R (R u80 Z828 80) u112 112)⟩,⟨Z1199,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z1199,Z1199⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1734 u36 36) u38 38),Z3577,(R u65 Z117 65)⟩,⟨(R u44 Z574 44),Z2170,Z4612,(R u44 Z574 44)⟩,⟨(R Z1011 u18 18),Z2690,(R (R Z7509 u18 18) u82 82),(R Z1011 u18 18)⟩,⟨(R u91 Z1380 91),(R u128 Z3089 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩⟩,⟨⟨Z190,Z1814,Z3661,Z190⟩,⟨Z671,(R u101 Z2322 101),Z5026,Z671⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z2776 u38 38) u56 56),(R (R Z7733 u40 40) u104 104),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1476,(R u128 Z3197 128),Z1476,Z1476⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1580 91),(R u128 (R Z3315 u112 112) 128),(R u1 Z16 1)⟩,⟨(R Z323 u8 8),(R u101 Z1894 101),Z3835,(R Z323 u8 8)⟩,⟨(R u80 Z758 80),Z2573,(R (R Z6860 u40 40) u104 104),(R u80 Z758 80)⟩,⟨Z1168,Z2858,Z1168,Z1168⟩⟩,⟨⟨(R u65 Z62 65),(R u80 Z1646 80),Z3384,(R u65 Z62 65)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u101 Z1996 101),Z4112,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z941 27),(R Z2642 u123 123),(R (R Z7149 u40 40) u104 104),(R u27 Z941 27)⟩,⟨(R Z1222 u8 8),(R u121 Z2940 121),(R Z1222 u8 8),(R Z1222 u8 8)⟩⟩,⟨⟨(R u65 Z127 65),Z1761,Z3613,(R u65 Z127 65)⟩,⟨(R u80 (R u74 Z602 74) 80),(R u48 (R u44 Z2224 44) 48),(R (R Z4764 u8 8) u56 56),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1032,Z2696,(R (R (R (R Z7531 u18 18) u40 40) u82 82) u104 104),Z1032⟩,⟨(R u27 Z1402 27),(R u57 Z3112 57),(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1848,Z3745,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u80 (R u74 Z698 74) 80),(R u46 (R Z2354 u38 38) 46),Z5086,(R u80 (R u74 Z698 74) 80)⟩,⟨Z1111,Z2800,(R (R Z7773 u40 40) u104 104),Z1111⟩,⟨(R Z1496 u89 89),Z3211,(R Z1496 u89 89),(R Z1496 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1596 91),Z3339,(R u65 Z23 65)⟩,⟨(R Z350 u69 69),(R u101 Z1899 101),Z3868,(R Z350 u69 69)⟩,⟨(R u111 Z770 111),Z2584,(R (R Z6984 u40 40) u104 104),(R u111 Z770 111)⟩,⟨Z1183,(R u128 Z2890 128),Z1183,Z1183⟩⟩,⟨⟨(R u65 Z68 65),(R u128 (R u80 Z1652 80) 128),Z3443,(R u65 Z68 65)⟩,⟨(R u74 Z508 74),(R u101 Z2000 101),(R Z4556 u36 36),(R u74 Z508 74)⟩,⟨(R u91 Z973 91),(R (R Z2673 u36 36) u56 56),(R (R Z7345 u40 40) u104 104),(R u91 Z973 91)⟩,⟨Z1248,(R u121 Z2975 121),Z1248,Z1248⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R Z1786 u36 36),Z3633,(R (R Z163 u8 8) u36 36)⟩,⟨Z640,(R u48 (R u44 Z2236 44) 48),(R (R (R Z4864 u8 8) u36 36) u56 56),Z640⟩,⟨(R Z1037 u82 82),(R u101 (R u85 Z2736 85) 101),(R (R Z7644 u40 40) u104 104),(R Z1037 u82 82)⟩,⟨(R u91 Z1425 91),(R u121 Z3150 121),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z1866 u104 104) u108 108),Z3789,(R (R Z269 u8 8) u38 38)⟩,⟨(R u80 (R u74 Z708 74) 80),(R (R u111 Z2430 111) u112 112),(R Z5168 u56 56),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u85 Z1125 85),Z2804,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1524,(R u128 (R u111 Z3247 111) 128),Z1524,Z1524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1617,Z3359,(R u65 Z31 65)⟩,⟨(R u80 Z387 80),(R u101 Z1938 101),(R (R Z4012 u8 8) u36 36),(R u80 Z387 80)⟩,⟨(R u80 Z824 80),Z2594,(R (R Z7013 u40 40) u104 104),(R u80 Z824 80)⟩,⟨(R u85 Z1188 85),Z2898,(R u85 Z1188 85),(R u85 Z1188 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 (R u65 Z1698 65) 101),Z3550,(R u1 Z99 1)⟩,⟨(R u27 Z524 27),(R u46 (R u44 Z2128 44) 46),(R Z4584 u36 36),(R u27 Z524 27)⟩,⟨Z989,Z2680,(R (R Z7374 u40 40) u104 104),Z989⟩,⟨Z1253,(R u121 Z2979 121),Z1253,Z1253⟩⟩,⟨⟨Z185,Z1791,Z3641,Z185⟩,⟨(R Z665 u69 69),(R u111 (R u101 Z2313 101) 111),Z4957,(R Z665 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u101 (R u85 Z2745 85) 101),(R (R Z7708 u40 40) u104 104),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1446,(R u46 Z3177 46),Z1446,Z1446⟩⟩,⟨⟨(R Z294 u69 69),(R u37 Z1879 37),Z3811,(R Z294 u69 69)⟩,⟨Z724,(R u57 Z2490 57),Z5793,Z724⟩,⟨Z1135,(R Z2830 u56 56),Z1135,Z1135⟩,⟨Z1544,(R u128 Z3297 128),Z1544,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1560 27),(R u128 Z3312 128),(R u1 Z5 1)⟩,⟨Z300,(R u101 Z1889 101),Z3823,Z300⟩,⟨(R u111 (R u80 Z754 80) 111),Z2553,(R (R Z6831 u40 40) u104 104),(R u111 (R u80 Z754 80) 111)⟩,⟨Z1148,Z2855,Z1148,Z1148⟩⟩,⟨⟨(R u1 Z36 1),(R u128 Z1641 128),Z3378,(R u1 Z36 1)⟩,⟨(R Z402 u104 104),(R u37 Z1971 37),(R Z4084 u36 36),(R Z402 u104 104)⟩,⟨(R (R u80 Z829 80) u112 112),Z2630,(R (R Z7120 u40 40) u104 104),(R (R u80 Z829 80) u112 112)⟩,⟨Z1201,(R u121 Z2931 121),Z1201,Z1201⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1735 u36 36) u38 38),Z3591,(R u65 Z118 65)⟩,⟨(R u44 Z585 44),(R u111 Z2207 111),Z4640,(R u44 Z585 44)⟩,⟨Z1021,Z2691,(R (R (R (R Z7514 u18 18) u40 40) u82 82) u104 104),Z1021⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u128 Z3096 128),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨Z191,Z1815,Z3663,Z191⟩,⟨(R u46 Z680 46),(R u46 Z2339 46),Z5033,(R u46 Z680 46)⟩,⟨Z1095,(R (R Z2777 u38 38) u56 56),(R (R Z7744 u40 40) u104 104),Z1095⟩,⟨(R u85 Z1481 85),(R u128 Z3199 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1590 91),(R u128 (R Z3316 u112 112) 128),(R u65 Z19 65)⟩,⟨(R Z324 u8 8),(R u101 Z1895 101),Z3854,(R Z324 u8 8)⟩,⟨(R u111 (R u80 Z759 80) 111),Z2578,(R (R Z6893 u40 40) u104 104),(R u111 (R u80 Z759 80) 111)⟩,⟨(R u85 Z1176 85),Z2886,(R u85 Z1176 85),(R u85 Z1176 85)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u128 (R u80 Z1648 80) 128),Z3385,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u101 Z1997 101),(R Z4276 u36 36),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z945 27),(R Z2644 u123 123),(R (R Z7150 u40 40) u104 104),(R u27 Z945 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1762,Z3615,(R u65 Z130 65)⟩,⟨(R u80 (R u74 Z603 74) 80),(R u48 (R u44 Z2229 44) 48),(R Z4784 u8 8),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1033,(R u37 Z2703 37),(R (R (R (R Z7542 u18 18) u40 40) u82 82) u104 104),Z1033⟩,⟨(R u91 Z1421 91),(R u121 Z3132 121),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1854,Z3746,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u80 Z699 80),(R u111 Z2427 111),(R Z5111 u56 56),(R u80 Z699 80)⟩,⟨Z1115,Z2801,(R (R Z7774 u40 40) u104 104),Z1115⟩,⟨Z1500,(R (R (R Z3234 u47 47) u59 59) u64 64),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1597 91),Z3351,(R u65 Z25 65)⟩,⟨(R Z352 u69 69),(R u101 Z1901 101),Z3875,(R Z352 u69 69)⟩,⟨(R u80 Z805 80),(R Z2589 u82 82),(R (R Z6993 u40 40) u104 104),(R u80 Z805 80)⟩,⟨Z1184,Z2892,Z1184,Z1184⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u37 (R u1 Z1666 1) 37),Z3463,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z509 74),(R u121 Z2093 121),(R Z4560 u36 36),(R u74 Z509 74)⟩,⟨(R u91 Z977 91),Z2674,(R (R Z7354 u40 40) u104 104),(R u91 Z977 91)⟩,⟨Z1249,(R u121 Z2976 121),Z1249,Z1249⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R Z1787 u36 36),Z3635,(R (R Z164 u8 8) u36 36)⟩,⟨Z642,(R u48 (R u44 Z2242 44) 48),Z4906,Z642⟩,⟨(R Z1038 u82 82),(R u101 Z2738 101),(R (R Z7652 u40 40) u104 104),(R Z1038 u82 82)⟩,⟨(R u91 Z1428 91),Z3155,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z1867 u104 104),Z3794,(R (R Z270 u8 8) u38 38)⟩,⟨(R u80 (R u74 Z709 74) 80),(R (R u111 Z2431 111) u112 112),(R Z5376 u36 36),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u85 Z1129 85),Z2805,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1527,(R u111 Z3251 111),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1629 u16 16) u64 64),Z3372,(R u65 Z32 65)⟩,⟨(R u80 Z390 80),(R u101 Z1941 101),(R Z4016 u8 8),(R u80 Z390 80)⟩,⟨(R (R u80 Z825 80) u112 112),Z2600,(R (R Z7014 u40 40) u104 104),(R (R u80 Z825 80) u112 112)⟩,⟨(R u85 Z1189 85),(R u128 Z2900 128),(R u85 Z1189 85),(R u85 Z1189 85)⟩⟩,⟨⟨(R u1 Z101 1),(R u101 (R u65 Z1703 65) 101),Z3572,(R u1 Z101 1)⟩,⟨(R u91 Z548 91),(R u74 Z2152 74),(R Z4588 u36 36),(R u91 Z548 91)⟩,⟨Z995,Z2682,(R (R Z7375 u40 40) u104 104),Z995⟩,⟨(R u74 Z1345 74),(R u121 Z2980 121),(R u74 Z1345 74),(R u74 Z1345 74)⟩⟩,⟨⟨Z186,Z1799,Z3642,Z186⟩,⟨(R Z666 u69 69),(R u111 (R u101 Z2316 101) 111),Z4963,(R Z666 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R u101 (R u85 Z2746 85) 101),(R (R Z7709 u40 40) u104 104),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1447,(R u46 Z3178 46),Z1447,Z1447⟩⟩,⟨⟨(R Z295 u69 69),(R u37 Z1880 37),Z3813,(R Z295 u69 69)⟩,⟨(R (R Z749 u16 16) u47 47),(R u121 Z2516 121),(R (R Z6723 u40 40) u104 104),(R (R Z749 u16 16) u47 47)⟩,⟨Z1136,Z2837,Z1136,Z1136⟩,⟨Z1547,(R u128 Z3299 128),Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1570 27),(R u128 (R Z3313 u112 112) 128),(R u1 Z9 1)⟩,⟨(R Z321 u8 8),(R u101 Z1891 101),Z3824,(R Z321 u8 8)⟩,⟨(R u80 Z755 80),Z2568,(R (R Z6848 u40 40) u104 104),(R u80 Z755 80)⟩,⟨Z1158,Z2856,Z1158,Z1158⟩⟩,⟨⟨(R u1 Z39 1),(R u128 (R u80 Z1642 80) 128),Z3380,(R u1 Z39 1)⟩,⟨(R u1 Z424 1),(R u37 Z1974 37),Z4088,(R u1 Z424 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2632,(R (R Z7129 u40 40) u104 104),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1202,(R u121 Z2932 121),Z1202,Z1202⟩⟩,⟨⟨(R u65 Z125 65),Z1752,Z3602,(R u65 Z125 65)⟩,⟨(R u80 (R u74 Z592 74) 80),(R u111 Z2214 111),(R Z4752 u8 8),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1022,Z2692,(R (R Z7519 u18 18) u82 82),Z1022⟩,⟨(R u27 Z1399 27),(R (R Z3102 u108 108) u123 123),(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨Z192,Z1817,Z3742,Z192⟩,⟨(R u46 Z681 46),(R u48 (R u46 Z2341 46) 48),Z5077,(R u46 Z681 46)⟩,⟨Z1109,(R Z2778 u38 38),(R (R Z7745 u40 40) u104 104),Z1109⟩,⟨(R u85 Z1482 85),Z3202,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1591 91),Z3322,(R u65 Z21 65)⟩,⟨(R Z348 u69 69),(R u101 Z1896 101),Z3861,(R Z348 u69 69)⟩,⟨(R u111 (R u80 Z760 80) 111),Z2579,(R (R Z6924 u40 40) u104 104),(R u111 (R u80 Z760 80) 111)⟩,⟨(R u85 Z1177 85),(R u128 Z2887 128),(R u85 Z1177 85),(R u85 Z1177 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u80 Z1649 80),Z3388,(R u65 Z65 65)⟩,⟨(R u74 Z506 74),(R u111 (R u101 Z1998 101) 111),(R Z4432 u36 36),(R u74 Z506 74)⟩,⟨(R u91 Z967 91),Z2647,(R (R (R (R Z7312 u18 18) u40 40) u82 82) u104 104),(R u91 Z967 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R u121 Z2973 121),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩⟩,⟨⟨Z141,Z1763,Z3619,Z141⟩,⟨(R u74 Z605 74),(R u48 (R u44 Z2230 44) 48),(R (R Z4789 u8 8) u36 36),(R u74 Z605 74)⟩,⟨Z1034,(R u37 Z2712 37),(R (R (R (R Z7543 u18 18) u40 40) u82 82) u104 104),Z1034⟩,⟨(R u91 Z1422 91),(R u121 Z3138 121),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1860,Z3747,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u80 Z700 80),(R u111 Z2428 111),(R Z5144 u56 56),(R u80 Z700 80)⟩,⟨(R u85 Z1123 85),Z2802,(R (R Z7812 u40 40) u104 104),(R u85 Z1123 85)⟩,⟨Z1504,(R u128 (R u111 Z3240 111) 128),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1606,Z3352,(R u65 Z26 65)⟩,⟨(R u80 Z381 80),(R u101 (R Z1904 u69 69) 101),Z3881,(R u80 Z381 80)⟩,⟨(R u80 Z817 80),(R Z2590 u82 82),(R (R Z7001 u40 40) u104 104),(R u80 Z817 80)⟩,⟨(R u85 Z1186 85),(R u128 Z2894 128),(R u85 Z1186 85),(R u85 Z1186 85)⟩⟩,⟨⟨(R u1 Z89 1),(R u37 (R u1 Z1672 1) 37),Z3508,(R u1 Z89 1)⟩,⟨(R u74 Z511 74),Z2112,(R (R Z4576 u36 36) u56 56),(R u74 Z511 74)⟩,⟨(R u91 Z979 91),Z2677,(R (R Z7362 u40 40) u104 104),(R u91 Z979 91)⟩,⟨Z1251,(R u121 Z2977 121),Z1251,Z1251⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z1788 u36 36),Z3637,(R (R Z166 u8 8) u36 36)⟩,⟨Z643,Z2276,(R Z4917 u56 56),Z643⟩,⟨(R Z1041 u82 82),(R u101 Z2740 101),(R (R Z7663 u40 40) u104 104),(R Z1041 u82 82)⟩,⟨(R u91 Z1429 91),Z3158,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z1869 u104 104) u108 108),Z3799,(R (R Z271 u8 8) u38 38)⟩,⟨(R u80 Z711 80),(R (R u111 Z2432 111) u112 112),(R (R Z5378 u36 36) u56 56),(R u80 Z711 80)⟩,⟨(R u85 Z1130 85),Z2806,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1533,(R u111 Z3257 111),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1634,Z3373,(R u65 Z33 65)⟩,⟨Z391,(R (R Z1957 u104 104) u110 110),(R Z4020 u8 8),Z391⟩,⟨(R (R u80 Z826 80) u112 112),(R Z2618 u59 59),(R (R Z7060 u40 40) u104 104),(R (R u80 Z826 80) u112 112)⟩,⟨(R u85 Z1190 85),(R u128 Z2903 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 (R u65 Z1704 65) 101),Z3574,(R u65 Z115 65)⟩,⟨(R u91 Z557 91),(R u74 Z2163 74),Z4592,(R u91 Z557 91)⟩,⟨Z1008,Z2686,(R (R Z7501 u18 18) u82 82),Z1008⟩,⟨(R (R Z1355 u82 82) u89 89),(R u121 Z2982 121),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩⟩,⟨⟨Z188,Z1812,Z3644,Z188⟩,⟨(R Z668 u69 69),(R u111 (R u101 Z2317 101) 111),Z4964,(R Z668 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2753,(R (R Z7710 u40 40) u104 104),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1469 u21 21) u25 25),(R u128 Z3188 128),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1881 37),Z3814,(R Z296 u69 69)⟩,⟨(R u80 Z751 80),(R u121 Z2529 121),(R (R Z6771 u40 40) u104 104),(R u80 Z751 80)⟩,⟨Z1137,Z2839,Z1137,Z1137⟩,⟨Z1550,(R u128 Z3301 128),Z1550,Z1550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u27 Z1572 27),(R u128 (R Z3314 u112 112) 128),(R u1 Z11 1)⟩,⟨(R Z322 u8 8),(R u101 Z1892 101),Z3830,(R Z322 u8 8)⟩,⟨(R u111 (R u80 Z757 80) 111),Z2570,(R (R Z6859 u40 40) u104 104),(R u111 (R u80 Z757 80) 111)⟩,⟨Z1167,Z2857,Z1167,Z1167⟩⟩,⟨⟨(R u1 Z42 1),(R u80 Z1644 80),Z3382,(R u1 Z42 1)⟩,⟨(R u74 (R u65 Z434 65) 74),(R u111 (R u101 Z1995 101) 111),Z4092,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2639,(R (R Z7137 u40 40) u104 104),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1206,(R u121 Z2939 121),Z1206,Z1206⟩⟩,⟨⟨(R u65 Z126 65),Z1760,Z3603,(R u65 Z126 65)⟩,⟨(R u80 Z596 80),(R (R Z2220 u108 108) u123 123),(R Z4757 u8 8),(R u80 Z596 80)⟩,⟨Z1025,Z2693,(R (R (R (R Z7523 u18 18) u40 40) u82 82) u104 104),Z1025⟩,⟨(R u27 Z1400 27),(R u57 Z3106 57),(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨Z193,Z1847,Z3743,Z193⟩,⟨(R u46 Z691 46),(R u46 Z2348 46),(R Z5084 u56 56),(R u46 Z691 46)⟩,⟨Z1110,(R (R Z2779 u38 38) u56 56),(R (R Z7746 u40 40) u104 104),Z1110⟩,⟨Z1483,(R Z3209 u110 110),Z1483,Z1483⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1592 91),Z3326,(R u65 Z22 65)⟩,⟨(R Z349 u69 69),(R u101 Z1898 101),Z3866,(R Z349 u69 69)⟩,⟨(R u111 Z765 111),Z2581,(R (R (R (R Z6951 u18 18) u40 40) u82 82) u104 104),(R u111 Z765 111)⟩,⟨(R u85 Z1178 85),Z2889,(R u85 Z1178 85),(R u85 Z1178 85)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u128 (R u80 Z1651 80) 128),Z3441,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z507 74),(R u111 (R u101 Z1999 101) 111),(R Z4516 u36 36),(R u74 Z507 74)⟩,⟨(R u91 Z971 91),Z2651,(R (R Z7335 u40 40) u104 104),(R u91 Z971 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R u121 Z2974 121),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩⟩,⟨⟨(R Z162 u8 8),Z1765,Z3632,(R Z162 u8 8)⟩,⟨(R u80 Z608 80),(R u48 (R u44 Z2235 44) 48),(R Z4797 u8 8),(R u80 Z608 80)⟩,⟨Z1035,(R u101 Z2729 101),(R (R (R (R Z7544 u18 18) u40 40) u82 82) u104 104),Z1035⟩,⟨(R u91 Z1424 91),(R u121 Z3144 121),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨Z247,(R (R Z1865 u104 104) u108 108),Z3756,Z247⟩,⟨(R u74 Z703 74),(R (R u111 Z2429 111) u112 112),(R (R Z5153 u36 36) u56 56),(R u74 Z703 74)⟩,⟨(R u85 Z1124 85),Z2803,(R (R Z7815 u40 40) u104 104),(R u85 Z1124 85)⟩,⟨Z1513,(R u128 (R u111 Z3245 111) 128),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1608,Z3353,(R u65 Z27 65)⟩,⟨(R u80 Z384 80),(R u101 Z1937 101),Z3886,(R u80 Z384 80)⟩,⟨(R u80 Z820 80),(R Z2593 u82 82),(R (R Z7012 u40 40) u104 104),(R u80 Z820 80)⟩,⟨(R u85 Z1187 85),(R u128 Z2896 128),(R u85 Z1187 85),(R u85 Z1187 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1692 65) 101),Z3546,(R u1 Z92 1)⟩,⟨(R u27 Z518 27),Z2117,(R Z4580 u36 36),(R u27 Z518 27)⟩,⟨(R u91 Z980 91),Z2679,(R (R Z7373 u40 40) u104 104),(R u91 Z980 91)⟩,⟨Z1252,(R u121 Z2978 121),Z1252,Z1252⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z1789 u36 36),Z3639,(R (R Z167 u8 8) u36 36)⟩,⟨Z660,(R u46 (R u37 Z2285 37) 46),(R Z4956 u36 36),Z660⟩,⟨(R u85 Z1079 85),(R u101 (R u85 Z2742 85) 101),(R (R Z7664 u40 40) u104 104),(R u85 Z1079 85)⟩,⟨(R u91 Z1430 91),(R u46 Z3168 46),(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z1870 u104 104) u108 108),Z3810,(R Z272 u38 38)⟩,⟨(R u74 Z714 74),(R (R u111 Z2433 111) u112 112),Z5478,(R u74 Z714 74)⟩,⟨(R u85 Z1131 85),(R Z2829 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1539,(R u128 Z3295 128),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u80 Z1635 80),Z3375,(R (R u65 Z34 65) u69 69)⟩,⟨(R u80 Z393 80),Z1958,(R (R Z4036 u8 8) u56 56),(R u80 Z393 80)⟩,⟨(R (R u80 Z827 80) u112 112),Z2621,(R (R (R (R Z7087 u18 18) u40 40) u82 82) u104 104),(R (R u80 Z827 80) u112 112)⟩,⟨Z1193,(R Z2908 u104 104),Z1193,Z1193⟩⟩,⟨⟨(R u65 Z116 65),Z1712,Z3575,(R u65 Z116 65)⟩,⟨Z565,(R (R Z2164 u108 108) u110 110),(R Z4608 u56 56),Z565⟩,⟨Z1009,Z2688,(R (R (R (R Z7504 u18 18) u40 40) u82 82) u104 104),Z1009⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3052,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩,⟨⟨Z189,Z1813,Z3645,Z189⟩,⟨(R Z669 u69 69),(R u101 Z2320 101),Z5021,(R Z669 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z2774 u38 38) u56 56),Z7727,(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u85 Z1475 85),Z3193,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u37 Z1885 37),Z3816,(R Z297 u69 69)⟩,⟨(R u80 Z752 80),Z2537,(R (R (R (R Z6798 u18 18) u40 40) u82 82) u104 104),(R u80 Z752 80)⟩,⟨Z1141,Z2853,Z1141,Z1141⟩,⟨Z1552,(R u128 Z3308 128),Z1552,Z1552⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11849 ok11849)
