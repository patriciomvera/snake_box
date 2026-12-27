import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s23627 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109964250284060) (lf 155655) (lf 155655)) (node (lf 128105521160329) (lf 1112519960179884058) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134419) (lf 130856648556636) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 783713206245908614) (lf 1008922877850550356) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104730989123072213014) (lf 11812274184) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 123709890928797) (lf 70927023726687)) (node (node (lf 10404224882845128286226) (lf 131955757809750) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592315) (lf 999902481704796186) (lf 4362592315) (lf 4362592315)) (lf 7181492323) (lf 3260685)) (node (node (lf 10625612834976808796184) (lf 8486511175887282241582) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630279) (lf 990900781484572742) (lf 1630279) (lf 1630279)) (lf 132506789159081) (lf 3195229))) (node (node (node (lf 13221568645) (lf 878307491728326696) (lf 13221568645) (lf 13221568645)) (node (lf 1360147564766552102) (lf 135805659480174) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 122609976631495) (lf 974951)) (node (node (lf 1269907) (lf 1117018065000661092) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 792718206342217742) (lf 1515577) (lf 1515577)) (lf 105785658228184424664186958) (lf 70927023841377)) (node (node (lf 1279072873855819802) (lf 9150548914451132366872) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 17114325179) (lf 8191345245313766752282) (lf 17114325179) (lf 17114325179)) (lf 134155788370116) (lf 3244321)) (node (node (lf 123708011454621) (lf 1035953272043389028) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044945627757707400) (lf 1044956072446328924) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 61030076833839) (lf 3285391))) (node (node (node (lf 13356032135) (lf 1026927929504596020) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 1466448) (lf 131404458745999) (lf 131404458745999)) (lf 8120868889) (lf 1153058410315186360)) (node (node (lf 954862087519273106) (lf 1008892088102420508) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526425) (lf 12617629710) (lf 12953526425) (lf 12953526425)) (lf 9371950412022486253726) (lf 141304358904033)) (node (node (lf 52228882915343) (lf 1080990364875931676) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171377) (lf 999902482107449376) (lf 106115557171377) (lf 106115557171377)) (lf 131407143297191) (lf 3359035)) (node (node (lf 827427) (lf 1117024664016584800) (lf 827427) (lf 827427)) (node (lf 1925315) (lf 122058944790596) (lf 1925315) (lf 1925315)) (lf 8855513644349823500462) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 1026927930309902400) (lf 110512261177481) (lf 110512261177481)) (node (lf 8855301943827497287824) (lf 5903597689503081414664) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14967070875) (lf 14020102025499227619420)) (node (node (lf 7895918115861830975622) (lf 1008908580776837178) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 140747018862606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332555735073) (lf 9482770504547611443392)) (node (node (lf 122606218043535) (lf 1117002670025932840) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 8191345248612301635616) (lf 565315) (lf 565315)) (lf 128108608659657) (lf 3211591)) (node (node (lf 11745419399) (lf 12013600776) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 130855172161606) (lf 14966972615) (lf 14966972615)) (lf 2056437) (lf 136352529252472)))) (node (node (node (node (lf 1106053) (lf 1026927927893983260) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034123400) (lf 10738393120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12544308438262509879364) (lf 140752387571806) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712114405)) (node (node (lf 927837191354310790) (lf 1008923977362178134) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 891787498379329544) (lf 1515671) (lf 1515671)) (lf 139103053717661) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 1117015862554853472) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 7305793443383040573466) (lf 4228341807) (lf 4228341807)) (lf 15772475619) (lf 3211535)) (node (node (lf 88521357631633) (lf 1026930679088971840) (lf 88521357631633) (lf 88521357631633)) (node (lf 127008023044231) (lf 122057602613328) (lf 127008023044231) (lf 127008023044231)) (lf 8855486620552901755048) (lf 3162463))) (node (node (node (lf 1543577607) (lf 131954482937896) (lf 1543577607) (lf 1543577607)) (node (lf 11879702671) (lf 13153894451) (lf 11879702671) (lf 11879702671)) (lf 1108007568553951382) (lf 2023655)) (node (node (lf 14295441555) (lf 1117019164512288870) (lf 14295441555) (lf 14295441555)) (node (lf 4362543145) (lf 792721504877150222) (lf 4362543145) (lf 4362543145)) (lf 105785658223678075989245982) (lf 70927023611969)) (node (node (lf 12684861595) (lf 1080959578549895196) (lf 12684861595) (lf 12684861595)) (node (lf 1581121) (lf 8560289133987883630618) (lf 1581121) (lf 1581121)) (lf 57731273252903) (lf 3440943)) (node (node (lf 123708011454609) (lf 136355549610104) (lf 123708011454609) (lf 123708011454609)) (node (lf 745551) (lf 15973449838) (lf 745551) (lf 745551)) (lf 13503584176538449985582) (lf 3252619))) (node (node (node (lf 145138219294726) (lf 1144021519816441908) (lf 145138219294726) (lf 145138219294726)) (node (lf 132503030849705) (lf 14764703795) (lf 132503030849705) (lf 132503030849705)) (lf 1549304248956256280) (lf 8523833403)) (node (node (lf 1237015) (lf 1134992877669023772) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9445615749340171108366) (lf 16711622809) (lf 16711622809)) (lf 70925010329693) (lf 141304224751841)) (node (node (lf 88521357615247) (lf 900812295054360606) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197728433) (lf 107762877497376) (lf 141300197728433) (lf 141300197728433)) (lf 9076870067985174806694) (lf 3350935)) (node (node (lf 827445) (lf 1117024664419237990) (lf 827445) (lf 827445)) (node (lf 14765629636) (lf 9445777908613570691140) (lf 14765629636) (lf 14765629636)) (lf 141303419363561) (lf 107213659177000))) (node (node (node (lf 7379454313395251101828) (lf 1135014321366990912) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 417827) (lf 9445372551661757775880) (lf 417827) (lf 417827)) (lf 68725987057749) (lf 141304224768189)) (node (node (lf 3825410057) (lf 131954281414720) (lf 3825410057) (lf 3825410057)) (node (lf 103916399665309) (lf 720660608143589402) (lf 103916399665309) (lf 103916399665309)) (lf 8657838113) (lf 3227907)) (node (node (lf 8191210140627843104918) (lf 1080980470076440616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728707) (lf 8560289137286418513952) (lf 1728707) (lf 1728707)) (lf 132506789404841) (lf 3162443)) (node (node (lf 1384489) (lf 882803942785318926) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 1153042459476590672) (lf 14966972559) (lf 14966972559)) (lf 2023651) (lf 878307490654584856)))) (node (node (node (node (lf 1204359) (lf 1144021518205829148) (lf 1204359) (lf 1204359)) (node (lf 15704899746) (lf 135805256728680) (lf 15704899746) (lf 15704899746)) (lf 134705007206597) (lf 16980549845)) (node (node (lf 97317584773257) (lf 1144031966183538774) (lf 97317584773257) (lf 97317584773257)) (node (lf 1466519) (lf 8560280116893024223240) (lf 1466519) (lf 1466519)) (lf 9298167940976811278492) (lf 140203773386943)) (node (node (lf 981886983952629915) (lf 1117018061578109028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 9445615755937240875034) (lf 8523341871) (lf 8523341871)) (lf 7047258181) (lf 3490067)) (node (node (lf 123705863954585) (lf 1135039060378615872) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486466154191170060422) (lf 14899609694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1925227) (lf 3318163))) (node (node (node (lf 9597689991) (lf 109964250431534) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 1071964475467087940) (lf 131404458762415) (lf 131404458762415)) (lf 6510272597) (lf 8121032761)) (node (node (lf 14295474329) (lf 139654084452478) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 891809492772634638) (lf 8120639529) (lf 8120639529)) (lf 140202833862815) (lf 70926620958785)) (node (node (lf 14832378013) (lf 1026930676673052700) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 140747824168986) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 108203214755541699262988326) (lf 3424565)) (node (node (lf 8265006124671624773776) (lf 9150593983432754987092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695949) (lf 8560181070686570725444) (lf 1695949) (lf 1695949)) (lf 140203907735783) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 131954483085370) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751733905) (lf 14899634270) (lf 106114751733905) (lf 106114751733905)) (lf 6376087579) (lf 16980598971)) (node (node (lf 5838725143) (lf 1116979578671136798) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957909018) (lf 8560280120191559106574) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6510338081) (lf 141303956250849)) (node (node (lf 122606352326807) (lf 8264952085320225423400) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695649) (lf 108862389141536) (lf 141300197695649) (lf 141300197695649)) (lf 66527500754985) (lf 3547567)) (node (node (lf 6912548903) (lf 1144052859924365436) (lf 6912548903) (lf 6912548903)) (node (lf 7449747535) (lf 13288210502) (lf 7449747535) (lf 7449747535)) (lf 140753663541480) (lf 107215269789760))) (node (node (node (lf 2195484) (lf 123158725681248) (lf 2195484) (lf 2195484)) (node (lf 1466531) (lf 84671522357256) (lf 1466531) (lf 1466531)) (lf 12839492374438441861204) (lf 141304224522429)) (node (node (lf 10805780617) (lf 126457260146790) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472885) (lf 8781370839695903424538) (lf 139101174472885) (lf 139101174472885)) (lf 141302345490593) (lf 3383707)) (node (node (lf 1318945) (lf 1080987067146305576) (lf 1318945) (lf 1318945)) (node (lf 178127595151426) (lf 130852622024736) (lf 178127595151426) (lf 178127595151426)) (lf 136905372803301) (lf 3211601)) (node (node (lf 7046766601) (lf 882803943590625306) (lf 7046766601) (lf 7046766601)) (node (lf 184724396580942) (lf 1153043558988234832) (lf 184724396580942) (lf 184724396580942)) (lf 1859763) (lf 1008913529116033048)))) (node (node (node (node (lf 1597587) (lf 131954482855966) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 135804585738334) (lf 1433647) (lf 1433647)) (lf 1098999269653364932) (lf 16443416757)) (node (node (lf 96767761850504) (lf 1117015865977405536) (lf 96767761850504) (lf 96767761850504)) (node (lf 1368215) (lf 122054918258696) (lf 1368215) (lf 1368215)) (lf 69825498701911) (lf 9445881518900173848766)) (node (node (lf 2214830107) (lf 7896161310237346398232) (lf 2214830107) (lf 2214830107)) (node (lf 12953575583) (lf 999883785980477466) (lf 12953575583) (lf 12953575583)) (lf 1099005867797004484) (lf 3490077)) (node (node (lf 106113677893785) (lf 1135023667752697940) (lf 106113677893785) (lf 106113677893785)) (node (lf 128106595147913) (lf 13154877508) (lf 128106595147913) (lf 128106595147913)) (lf 1925347) (lf 3408231))) (node (node (node (lf 10134610055) (lf 1135014320159031342) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 16577511494) (lf 12819226767) (lf 12819226767)) (lf 6510272537) (lf 1153058410315284712)) (node (node (lf 14295670941) (lf 131951597060120) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 1071953477867782158) (lf 12416622761) (lf 12416622761)) (lf 8265145767599913156766) (lf 141304359002305)) (node (node (lf 1302559) (lf 1135017067730141212) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 11812470816) (lf 141300197744829) (lf 141300197744829)) (lf 131407277777095) (lf 3473719)) (node (node (lf 1368227) (lf 1144046260975550548) (lf 1368227) (lf 1368227)) (node (lf 1695939) (lf 13153992772) (lf 1695939) (lf 1695939)) (lf 131407411994799) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 954870336271843392) (lf 110511187370117) (lf 110511187370117)) (node (lf 864788446912512144) (lf 15570722920) (lf 864788446912512144) (lf 864788446912512144)) (lf 16846135515) (lf 16846250171)) (node (node (lf 14429642899) (lf 1008898685172187176) (lf 14429642899) (lf 14429642899)) (node (lf 16845873339) (lf 122055320911886) (lf 16845873339) (lf 16845873339)) (lf 6510321745) (lf 9482770506747171700960)) (node (node (lf 87421577519247) (lf 1008916278968844328) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933595545760) (lf 1044923081460154400) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1621361843598311464) (lf 3260741)) (node (node (lf 11342766215) (lf 882803942382665736) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 122059079008326) (lf 5302181903) (lf 5302181903)) (lf 140753663492272) (lf 123158389719136))) (node (node (node (lf 1216014783430647814) (lf 136352865214584) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12685090997) (lf 8191075019440519381000) (lf 12685090997) (lf 12685090997)) (lf 139103322218715) (lf 1153060609606779068)) (node (node (lf 828750302635278472) (lf 1008922874427998292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9298023808194401697948) (lf 11812421658) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1153045214564941984) (lf 3326217)) (node (node (lf 35736342749209) (lf 1117024660258488360) (lf 35736342749209) (lf 35736342749209)) (node (lf 7822338331541218279556) (lf 891820490170613828) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835899561) (lf 3342673)) (node (node (lf 128104447402121) (lf 12013748250) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549364817) (lf 122060555403356) (lf 22549364817) (lf 22549364817)) (lf 8121131109) (lf 878288799225069596))))) (node (node (node (node (node (lf 286727) (lf 954870333855924252) (lf 286727) (lf 286727)) (node (lf 828759099802173576) (lf 1112497970349654048) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8043744303020015894674) (lf 140752253354076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7852564565)) (node (node (lf 927828394321764486) (lf 131955624009812) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515699) (lf 990895281242079240) (lf 1515699) (lf 1515699)) (lf 139103322218701) (lf 115457138711704186634747966)) (node (node (lf 10404368998033204142098) (lf 1144031962760986710) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592303) (lf 1044938477978583066) (lf 4362592303) (lf 4362592303)) (lf 15504023779) (lf 3293453)) (node (node (lf 10625756950164884652056) (lf 900825490670485556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736550504854511682) (lf 999907980739330118) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136904835670185) (lf 3244381))) (node (node (node (lf 1613957) (lf 109964250382376) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594819598) (lf 1112497972765573188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 118211661586583) (lf 974935)) (node (node (lf 1728659) (lf 1135032463510175844) (lf 1728659) (lf 1728659)) (node (lf 4362543157) (lf 8559982882616152113166) (lf 4362543157) (lf 4362543157)) (lf 105784551419033653416149022) (lf 70927023841345)) (node (node (lf 10805813403) (lf 9150593950447406153752) (lf 10805813403) (lf 10805813403)) (node (lf 12819226783) (lf 8560280126788628873242) (lf 12819226783) (lf 12819226783)) (lf 134155989721284) (lf 3277089)) (node (node (lf 106113677861009) (lf 131956697792612) (lf 106113677861009) (lf 106113677861009)) (node (lf 1044945627757707400) (lf 14765490268) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438324271) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 131954483036212) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959783715618958) (lf 974928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8120967193) (lf 2056315)) (node (node (lf 954862087250788484) (lf 1026906486611935260) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16711688377) (lf 1071960074937548814) (lf 16711688377) (lf 16711688377)) (lf 1843297) (lf 141304358904001)) (node (node (lf 86441664369572614550798358) (lf 1117024659453181980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115557171361) (lf 12617777184) (lf 106115557171361) (lf 106115557171361)) (lf 9076870068535266394278) (lf 3440955)) (node (node (lf 434217) (lf 1144046261780856928) (lf 434217) (lf 434217)) (node (lf 1925339) (lf 8781650085962545086532) (lf 1925339) (lf 1925339)) (lf 9372026984762365821102) (lf 107212585435160))) (node (node (node (lf 110512261243017) (lf 1035935129564659776) (lf 110512261243017) (lf 110512261243017)) (node (lf 1080969475564830864) (lf 8559928836122088685576) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 14698569883) (lf 1711438235534573684)) (node (node (lf 1253401) (lf 1116994971833925690) (lf 1253401) (lf 1253401)) (node (lf 106115557187765) (lf 9445804900524521013262) (lf 106115557187765) (lf 106115557187765)) (lf 70925010313249) (lf 9482761497348356702400)) (node (node (lf 122608365592719) (lf 1144024267790204968) (lf 122608365592719) (lf 122608365592719)) (node (lf 581699) (lf 8560280130087163756576) (lf 581699) (lf 581699)) (lf 128108608659625) (lf 3227975)) (node (node (lf 15503581351) (lf 16577003528) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 140750776959046) (lf 16040714439) (lf 16040714439)) (lf 2007267) (lf 138551552508028)))) (node (node (node (node (lf 1204357) (lf 131954482839580) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255112) (lf 16577200160) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121510330785989) (lf 140753058660456) (lf 121510330785989) (lf 121510330785989)) (lf 16712114389)) (node (node (lf 88520417992841) (lf 131955758227542) (lf 88520417992841) (lf 88520417992841)) (node (lf 2023609) (lf 108860778528776) (lf 2023609) (lf 2023609)) (lf 9298167940976811344076) (lf 141304358887615)) (node (node (lf 102815008776339) (lf 1135030261064368224) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 8560172040397571784730) (lf 4228341791) (lf 4228341791)) (lf 15504007331) (lf 3244303)) (node (node (lf 123705863954589) (lf 1080987068756918336) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489772093634) (lf 127555160834128) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150634525732254580904) (lf 3211615))) (node (node (node (lf 2617319431) (lf 1116999921246863400) (lf 2617319431) (lf 2617319431)) (node (lf 16040468655) (lf 13154803780) (lf 16040468655) (lf 16040468655)) (lf 1108003719927611542) (lf 2023639)) (node (node (lf 14295474323) (lf 1135033563021803622) (lf 14295474323) (lf 14295474323)) (node (lf 4362543129) (lf 720654011073822734) (lf 4362543129) (lf 4362543129)) (lf 123710025195679) (lf 70926889590881)) (node (node (lf 14832345243) (lf 1080966175619760156) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047669792) (lf 122056126218266) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 61029808365639) (lf 3506479)) (node (node (lf 7084274890716363292816) (lf 138554572865660) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 876623) (lf 17181409408) (lf 876623) (lf 876623)) (lf 13503584176538181550126) (lf 3375481))) (node (node (node (lf 1188972293469052934) (lf 878307492936286266) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751783057) (lf 14765416540) (lf 106114751783057) (lf 106114751783057)) (lf 1794139) (lf 17114833147)) (node (node (lf 2080579607) (lf 1144000076923781148) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 108861181181966) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332690051105) (lf 141304224751809)) (node (node (lf 105014166282395) (lf 1080980469405351966) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197728417) (lf 8781532972581023940640) (lf 141300197728417) (lf 141300197728417)) (lf 1908841) (lf 3375425)) (node (node (lf 1315106070263562274) (lf 1135039062928752742) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 1695823) (lf 130855037943876) (lf 1695823) (lf 1695823)) (lf 132507192074417) (lf 107214061830190))) (node (node (node (lf 7379454317793297612932) (lf 1144021520621748288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 5903651732698609958920) (lf 417811) (lf 417811)) (lf 53332555767837) (lf 139105067049149)) (node (node (lf 10805780631) (lf 117661167124566) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 8191075029336124031002) (lf 139100906021045) (lf 139100906021045)) (lf 70925010214945) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 9150539916047970631720) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1859779) (lf 122056528871456) (lf 1859779) (lf 1859779)) (lf 136904835915977) (lf 3195211)) (node (node (lf 2751782921) (lf 12013649934) (lf 2751782921) (lf 2751782921)) (node (lf 16040714383) (lf 1044957166320730192) (lf 16040714383) (lf 16040714383)) (lf 2023603) (lf 109964250251288)))) (node (node (node (node (lf 1335431) (lf 878307491057238046) (lf 1335431) (lf 1335431)) (node (lf 15704998062) (lf 1466544) (lf 15704998062) (lf 15704998062)) (lf 14832804037) (lf 16980549813)) (node (node (lf 87970662170760) (lf 1026943873429831776) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564839) (lf 120955406614536) (lf 1564839) (lf 1564839)) (lf 9298154428528259072156) (lf 9445881521099734106334)) (node (node (lf 981886983818403986) (lf 136355549151352) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 8117459189826991996954) (lf 8523341855) (lf 8523341855)) (lf 13134604255219359170628) (lf 3162395)) (node (node (lf 106113677910161) (lf 1144046259633373248) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486466157489704943750) (lf 15570698344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943843) (lf 3514795))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 1071964471440556100) (lf 131403519221903) (lf 131403519221903)) (lf 8120885333) (lf 113643749955258445950943288)) (node (node (lf 12147957893) (lf 1135043458626453624) (lf 12147957893) (lf 12147957893)) (node (lf 8120639513) (lf 96766553358350) (lf 8120639513) (lf 8120639513)) (lf 122610245099679) (lf 141304359002361)) (node (node (lf 121508719763613) (lf 1035937875927810076) (lf 121508719763613) (lf 121508719763613)) (node (lf 1441222253865271328) (lf 882802294725836832) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 131407277777123) (lf 3359031)) (node (node (lf 8265006124671624741008) (lf 1080990368634028116) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1679555) (lf 108864805060676) (lf 1679555) (lf 1679555)) (lf 132507192058063) (lf 3187075))) (node (node (node (lf 110511187370119) (lf 1116999922454822970) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607913) (lf 16577708126) (lf 132504104607913) (lf 132504104607913)) (lf 8255135771) (lf 17114816747)) (node (node (lf 10671562903) (lf 1134993977180651550) (lf 10671562903) (lf 10671562903)) (node (lf 12819341499) (lf 120955809267726) (lf 12819341499) (lf 12819341499)) (lf 70925010329681) (lf 141303956250817)) (node (node (lf 105014166282383) (lf 1080962877890134056) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197630113) (lf 8781541979780278698016) (lf 141300197630113) (lf 141300197630113)) (lf 66527500738601) (lf 3178821)) (node (node (lf 6912598055) (lf 806222407751811080) (lf 6912598055) (lf 6912598055)) (node (lf 5436465167) (lf 1071965570347958342) (lf 5436465167) (lf 5436465167)) (lf 132507124957360) (lf 13423370384))) (node (node (node (lf 1171471) (lf 125357748936804) (lf 1171471) (lf 1171471)) (node (lf 1466515) (lf 7305631303900850290696) (lf 1466515) (lf 1466515)) (lf 12839366271999406669852) (lf 139104664395965)) (node (node (lf 12416458905) (lf 136352864796792) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971869) (lf 882802294323183642) (lf 139100905971869) (lf 139100905971869)) (lf 141302345474209) (lf 3178761)) (node (node (lf 18144022470681) (lf 9150593959243499175976) (lf 18144022470681) (lf 18144022470681)) (node (lf 117111747322053) (lf 140748226822176) (lf 117111747322053) (lf 117111747322053)) (lf 132506789388489) (lf 3244369)) (node (node (lf 10920940896786378440712) (lf 891811142845382682) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 22549241934) (lf 15570108496) (lf 22549241934) (lf 22549241934)) (lf 1728691) (lf 131954482806808)))) (node (node (node (node (lf 1597603) (lf 1116999920575774750) (lf 1597603) (lf 1597603)) (node (lf 61026049777679) (lf 1540275) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 2023543)) (node (node (lf 1204243) (lf 1135030264486920288) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 127552476479496) (lf 2023591) (lf 2023591)) (lf 53332690001951) (lf 9408965512754617893054)) (node (node (lf 51129505521691) (lf 8265096191712208519192) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114341567) (lf 1044919782925271066) (lf 17114341567) (lf 17114341567)) (lf 134155989721314) (lf 3440927)) (node (node (lf 123705863938201) (lf 131956429357152) (lf 123705863938201) (lf 123705863938201)) (node (lf 128106595131529) (lf 1071964476071067716) (lf 128106595131529) (lf 128106595131529)) (lf 2056427) (lf 3457383))) (node (node (node (lf 11208351879) (lf 878307492533633076) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 1112519963132674118) (lf 16040583343) (lf 16040583343)) (lf 8120885273) (lf 9445854497302812360888)) (node (node (lf 14295670917) (lf 756690508969213980) (lf 14295670917) (lf 14295670917)) (node (lf 12416622745) (lf 882808890587643918) (lf 12416622745) (lf 12416622745)) (lf 9371954918371161194654) (lf 141304358969585)) (node (node (lf 18144022454287) (lf 8265096193911231774748) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115691323553) (lf 882808891795603488) (lf 106115691323553) (lf 106115691323553)) (lf 131407277777063) (lf 3506487)) (node (node (lf 15235080355) (lf 8412724221582542372950) (lf 15235080355) (lf 15235080355)) (node (lf 1794255) (lf 1071964470836330564) (lf 1794255) (lf 1794255)) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 110512261111941) (lf 963877535526600768) (lf 110512261111941) (lf 110512261111941)) (node (lf 1080969475564880040) (lf 16577790056) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14832853147) (lf 16846119099)) (node (node (lf 10671546503) (lf 109962840899630) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 8781650056275731136526) (lf 138001394393243) (lf 138001394393243)) (lf 8657838173) (lf 9482770506747171700928)) (node (node (lf 105014032031887) (lf 1026930677478359080) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445602264933595480224) (lf 10738073632) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1621361843598295080) (lf 3293509)) (node (node (lf 15503532199) (lf 891811141637423112) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 8781650087062056714310) (lf 7449862223) (lf 7449862223)) (lf 811091) (lf 125357412974692))) (node (node (node (lf 1216014783430770703) (lf 138551888470140) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16443220149) (lf 87970057289736) (lf 16443220149) (lf 16443220149)) (lf 139103053766813) (lf 1139548161054572732)) (node (node (lf 1269787) (lf 131955623592020) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730652) (lf 882808891392950298) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 140752589668512) (lf 3178765)) (node (node (lf 35736342732825) (lf 1135039058768003112) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 999906881227702340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108474212521) (lf 3424597)) (node (node (lf 101716705222793) (lf 10335739930) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839167571) (lf 8781650099156684619868) (lf 5839167571) (lf 5839167571)) (lf 8121131093) (lf 878294296783290396))))) (node (node (node (node (node (lf 548883) (lf 963877533110681628) (lf 548883) (lf 548883)) (node (lf 1044936280432255142) (lf 10737836064) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1744981) (lf 127558247841886) (lf 1744981) (lf 1744981)) (lf 7852564533)) (node (node (lf 927837190414786694) (lf 1117009268907638868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1564857) (lf 12617580552) (lf 1564857) (lf 1564857)) (lf 139103322218653) (lf 115457138711704186634616894)) (node (node (lf 10404369013426501156891) (lf 1035951069262037088) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592287) (lf 12617728026) (lf 4362592287) (lf 4362592287)) (lf 15772459235) (lf 3326221)) (node (node (lf 10625756967207516209176) (lf 1080980471284400186) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12027664488512300269574) (lf 13288996934) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9150666052579048063176) (lf 3277149))) (node (node (node (lf 1105927) (lf 1008913530189774888) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 990899682174271556) (lf 11879702695) (lf 11879702695)) (lf 122609976533143) (lf 2040055)) (node (node (lf 14161240211) (lf 1144039662764933220) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 84671925010446) (lf 3825639449) (lf 3825639449)) (lf 105785658228184424664121374) (lf 70927023808609)) (node (node (lf 103914654638235) (lf 900812294920142876) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 120956614574106) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3309861)) (node (node (lf 123705863905425) (lf 1117018065336205412) (lf 123705863905425) (lf 123705863905425)) (node (lf 127556839325832) (lf 14899707998) (lf 127556839325832) (lf 127556839325832)) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 1122313) (lf 1116999922052169780) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 2023504) (lf 106114751783081) (lf 106114751783081)) (lf 1549304248956272724) (lf 8523849851)) (node (node (lf 954862087519223940) (lf 131951865495580) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416524441) (lf 107761669537806) (lf 12416524441) (lf 12416524441)) (lf 6510338141) (lf 141304358772929)) (node (node (lf 86441664369572614550765582) (lf 1135039057962696732) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197728441) (lf 7305793446681575456800) (lf 141300197728441) (lf 141300197728441)) (lf 9076843046387410583718) (lf 3506491)) (node (node (lf 827433) (lf 1080990369707769956) (lf 827433) (lf 827433)) (node (lf 1053962173398220994) (lf 9445732872617296904260) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9372026984762097385646) (lf 107212853870620))) (node (node (node (lf 6198790635083801870468) (lf 131954483134528) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 434227) (lf 78074452492296) (lf 434227) (lf 434227)) (lf 16846119067) (lf 14020102025499227619420)) (node (node (lf 1677910025) (lf 1135009370343440442) (lf 1677910025) (lf 1677910025)) (node (lf 106115557187741) (lf 846764701210902554) (lf 106115557187741) (lf 106115557187741)) (lf 8657838161) (lf 3162371)) (node (node (lf 7010483411371519295630) (lf 7896161319033439420456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1614019) (lf 120957017227296) (lf 1614019) (lf 1614019)) (lf 136905372803303) (lf 3260743)) (node (node (lf 15503515783) (lf 1071955126732570632) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 999920069864292432) (lf 13893165199) (lf 13893165199)) (lf 2007251) (lf 139651064135806)))) (node (node (node (node (lf 1335429) (lf 1116999920441557020) (lf 1335429) (lf 1335429)) (node (lf 12550791331) (lf 1112519960582537248) (lf 12550791331) (lf 12550791331)) (lf 14832804051) (lf 16712114357)) (node (node (lf 97316511015049) (lf 1117010368419266646) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564851) (lf 9127460872) (lf 1564851) (lf 1564851)) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 837756402579759250) (lf 1144037460319125600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 107762474844186) (lf 8523341883) (lf 8523341883)) (lf 8634112179769926238370) (lf 3326223)) (node (node (lf 88521357598865) (lf 8486529200181396406336) (lf 88521357598865) (lf 88521357598865)) (node (lf 7896134315035445444742) (lf 1441872) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052579047833768) (lf 3244383))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 13154312260) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568553853078) (lf 2039929)) (node (node (lf 14295670931) (lf 136355549569144) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 87970459942926) (lf 8120705081) (lf 8120705081)) (lf 140202833862871) (lf 70926889590849)) (node (node (lf 121508719730843) (lf 954873082634993692) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441222253865320504) (lf 127553684439066) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 61029808136231) (lf 3375413)) (node (node (lf 8264866511433774596240) (lf 8265105231896812109908) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 876635) (lf 891820483728162884) (lf 876635) (lf 876635)) (lf 110621361574202983892762670) (lf 3408249))) (node (node (node (lf 145138219417609) (lf 109964250529850) (lf 145138219417609) (lf 145138219417609)) (node (lf 132504104607919) (lf 14764925020) (lf 132504104607919) (lf 132504104607919)) (lf 6376104027) (lf 16980599019)) (node (node (lf 5838675991) (lf 963857191340261406) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 9445624756539425865742) (lf 1531963) (lf 1531963)) (lf 6510338129) (lf 141304224686305)) (node (node (lf 122606352326811) (lf 1135039058096914462) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115288670369) (lf 9445615759235775758368) (lf 106115288670369) (lf 106115288670369)) (lf 66527500755045) (lf 3408193)) (node (node (lf 1368103) (lf 1135043461646352504) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 140750642741316) (lf 5436465223) (lf 5436465223)) (lf 141303419363505) (lf 107214464483380))) (node (node (node (lf 7379454317793767399558) (lf 116561655914580) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482931) (lf 693629114774667272) (lf 1482931) (lf 1482931)) (lf 68725987057693) (lf 141304224719069)) (node (node (lf 10268893321) (lf 123158725263456) (lf 10268893321) (lf 10268893321)) (node (lf 139100906021021) (lf 8560009910810986151962) (lf 139100906021021) (lf 139100906021021)) (lf 141302345490653) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 8265105207707556298792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1613893) (lf 9445732852826087604256) (lf 1613893) (lf 1613893)) (lf 136904835915945) (lf 3244363)) (node (node (lf 3825541129) (lf 16577052686) (lf 3825541129) (lf 3825541129)) (node (lf 1071978770998018190) (lf 14898937936) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056403) (lf 954870333587488792)))) (node (node (node (node (lf 1597575) (lf 109964250300446) (lf 1597575) (lf 1597575)) (node (lf 15704998050) (lf 2023600) (lf 15704998050) (lf 15704998050)) (lf 16443482325) (lf 16443547861)) (node (node (lf 96766755192968) (lf 1035951072684589152) (lf 96766755192968) (lf 96766755192968)) (node (lf 1564823) (lf 8781641045777941495816) (lf 1564823) (lf 1564823)) (lf 9298167940976408625308) (lf 9445881521099734106302)) (node (node (lf 981886983952621714) (lf 6198808653873847435288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 108861986488346) (lf 12953575611) (lf 12953575611)) (lf 128108474425541) (lf 3195163)) (node (node (lf 123705863954577) (lf 1008922878186094676) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147973) (lf 15973351534) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 3391845))) (node (node (node (lf 11208302727) (lf 131954482987054) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 999907980940656710) (lf 11745419407) (lf 11745419407)) (lf 5839167513) (lf 141303956283625)) (node (node (lf 14295441541) (lf 1144050657881211000) (lf 14295441541) (lf 14295441541)) (node (lf 94300641436780481642561560) (lf 999895883829723150) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 140202699579551) (lf 141304359002353)) (node (node (lf 14832607389) (lf 131954818383900) (lf 14832607389) (lf 14832607389)) (node (lf 106115691421873) (lf 96767761317920) (lf 106115691421873) (lf 106115691421873)) (lf 128108608643271) (lf 3408183)) (node (node (lf 8265006124671490523280) (lf 1117024663211278420) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1794253) (lf 8781541999571487998020) (lf 1794253) (lf 1794253)) (lf 132507192058031) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 109964048228416) (lf 84122371432581) (lf 84122371432581)) (node (lf 132503030800529) (lf 1112519964743286878) (lf 132503030800529) (lf 132503030800529)) (lf 14967087323) (lf 17114816731)) (node (node (lf 14429659287) (lf 1144001176435408926) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 8781641049076476379150) (lf 105016045559963) (lf 105016045559963)) (lf 53332689952801) (lf 141303956119745)) (node (node (lf 122606352326799) (lf 900825489865179176) (lf 122606352326799) (lf 122606352326799)) (node (lf 7121298999747529801888) (lf 990879885126402080) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1621361843598311524) (lf 3195205)) (node (node (lf 11342766243) (lf 1112467182413004808) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 1153030364848586822) (lf 6375989319) (lf 6375989319)) (lf 140753663541424) (lf 116561319952468))) (node (node (node (lf 1215997190170861574) (lf 126457260564582) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482805) (lf 720650712538939400) (lf 1482805) (lf 1482805)) (lf 12839492374438441861148) (lf 1153060609606975708)) (node (node (lf 12416393353) (lf 138551888052348) (lf 12416393353) (lf 12416393353)) (node (lf 864795044787683484) (lf 891809493577941018) (lf 864795044787683484) (lf 864795044787683484)) (lf 140752589668572) (lf 3211529)) (node (node (lf 35736342749213) (lf 1080989266169593896) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377215173) (lf 107764757430340) (lf 125908377215173) (lf 125908377215173)) (lf 132506789388457) (lf 3260753)) (node (node (lf 97318121824393) (lf 1112511164086730778) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 15972810832) (lf 184724396580942) (lf 184724396580942)) (lf 9224480056518695862450) (lf 1116999920173121560)))) (node (node (node (node (lf 873787397950718084) (lf 1144021518340046878) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 61027123585039) (lf 2023612) (lf 61027123585039) (lf 61027123585039)) (lf 5839151175) (lf 991351)) (node (node (lf 10109185075051814371347) (lf 1144037463741677664) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023575) (lf 130851011411976) (lf 2023575) (lf 2023575)) (lf 69825498701855) (lf 2105473)) (node (node (lf 6241361947) (lf 9150539907251877609496) (lf 6241361947) (lf 6241361947)) (node (lf 12819325103) (lf 10335420442) (lf 12819325103) (lf 12819325103)) (lf 127558718603460) (lf 3490079)) (node (node (lf 106113677893777) (lf 1117015866312949856) (lf 106113677893777) (lf 106113677893777)) (node (lf 127556839325892) (lf 13289095238) (lf 127556839325892) (lf 127556839325892)) (lf 1957999) (lf 3539303))) (node (node (node (lf 13355835527) (lf 109964250480692) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 135805256138832) (lf 16040452239) (lf 16040452239)) (lf 8120967253) (lf 1153058410315284664)) (node (node (lf 810733705035399300) (lf 109961632940060) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622837) (lf 990895281644732430) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161129118) (lf 141304358969569)) (node (node (lf 52229017165851) (lf 8265105201110486532124) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197744817) (lf 891816091050360864) (lf 141300197744817) (lf 141300197744817)) (lf 128108608413863) (lf 3522871)) (node (node (lf 1859747) (lf 8486511197877514797142) (lf 1859747) (lf 1859747)) (node (lf 1925327) (lf 1153029265336959044) (lf 1925327) (lf 1925327)) (lf 9372026984762366017742) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 1008913531800387648) (lf 92919001391241) (lf 92919001391241)) (node (lf 1080961229026295952) (lf 15972810803) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14967070931) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 109963243552820) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 127552879132686) (lf 12819325083) (lf 12819325083)) (lf 6510321697) (lf 9482770506747171569856)) (node (node (lf 122606218076303) (lf 1035937876733116456) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445602264933327044768) (lf 1071944679627030560) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132506789404901) (lf 3342661)) (node (node (lf 11745419427) (lf 135798813491208) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 127556637229126) (lf 6375989263) (lf 6375989263)) (lf 111830139851395718072385586) (lf 126456924602470))) (node (node (node (lf 9961593105864873598982) (lf 139651400097918) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1098981675520925874) (lf 8781370829800298774536) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 123709890928845) (lf 1153060609204125884)) (node (node (lf 17044376608787) (lf 1135023663994601556) (lf 17044376608787) (lf 17044376608787)) (node (lf 1135011022429913244) (lf 891816090647707674) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 140752589652128) (lf 3195149)) (node (node (lf 53330676293661) (lf 8265105211006091182126) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 13154779204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905372803273) (lf 3227993)) (node (node (lf 128105521225897) (lf 16577151002) (lf 128105521225897) (lf 128105521225897)) (node (lf 5704933395) (lf 9445732885811436437596) (lf 5704933395) (lf 5704933395)) (lf 8121131061) (lf 878300893853155356))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1008913529384468508) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1044931881915957384) (lf 12013797408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6241820741) (lf 130856782774366) (lf 6241820741) (lf 6241820741)) (lf 16980582645)) (node (node (lf 927837191354318991) (lf 1135023667417153620) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515687) (lf 107761266884616) (lf 1515687) (lf 1515687)) (lf 139103053717709) (lf 141304358985951)) (node (node (lf 10404369013426366930962) (lf 131956428898400) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523358271) (lf 1071960075742855194) (lf 8523358271) (lf 8523358271)) (lf 15369789603) (lf 3162383)) (node (node (lf 88521357631641) (lf 1135039059975962682) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027736546106338197510) (lf 1071965574777389126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9150666052579048063144) (lf 3342685))) (node (node (node (lf 1006706695) (lf 1026927928699289640) (lf 1006706695) (lf 1006706695)) (node (lf 12819243183) (lf 999906881429028932) (lf 12819243183) (lf 12819243183)) (lf 1108007568553951430) (lf 2089207)) (node (node (lf 12147957907) (lf 131956831969382) (lf 12147957907) (lf 12147957907)) (node (lf 8120639541) (lf 8781343811501069385742) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424395685918) (lf 70927023808577)) (node (node (lf 121506840682651) (lf 1080956280014962716) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 8781641055673546145818) (lf 17114325151) (lf 17114325151)) (lf 61029942616135) (lf 3408169)) (node (node (lf 123708011454617) (lf 1117019164847833190) (lf 123708011454617) (lf 123708011454617)) (node (lf 127556839309448) (lf 15570796648) (lf 127556839309448) (lf 127556839309448)) (lf 13503584176538450182222) (lf 3391859))) (node (node (node (lf 145137145552902) (lf 1135014320561684532) (lf 145137145552902) (lf 145137145552902)) (node (lf 97318524493969) (lf 135805658841168) (lf 97318524493969) (lf 97318524493969)) (lf 1549304248956272664) (lf 8389615675)) (node (node (lf 954862087519273092) (lf 1116978479159509020) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622825) (lf 8781532962685419290638) (lf 16711622825) (lf 16711622825)) (lf 53332690051153) (lf 141304224751857)) (node (node (lf 88521357615255) (lf 1144046257217454108) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557105825) (lf 882793493264105504) (lf 106115557105825) (lf 106115557105825)) (lf 9076870068535266164902) (lf 3522875)) (node (node (lf 6778429481) (lf 1117024664285020260) (lf 6778429481) (lf 6778429481)) (node (lf 14832738501) (lf 127556503011396) (lf 14832738501) (lf 14832738501)) (lf 9372022478413690945710) (lf 107212988088350))) (node (node (node (lf 7379382255801213173892) (lf 1116999922857476160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 483379) (lf 8781289765007005958152) (lf 483379) (lf 483379)) (lf 1810525) (lf 141304224768221)) (node (node (lf 2214797321) (lf 109964048859200) (lf 2214797321) (lf 2214797321)) (node (lf 139101174472891) (lf 7305631313796454940698) (lf 139101174472891) (lf 139101174472891)) (lf 6510223393) (lf 3195139)) (node (node (lf 8191075032088930599054) (lf 8265096200508301541416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630403) (lf 9445723845626832846880) (lf 1630403) (lf 1630403)) (lf 132506789404873) (lf 3342663)) (node (node (lf 8486285992611741450374) (lf 1112477078420455438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 14764703824) (lf 16040845519) (lf 16040845519)) (lf 2007219) (lf 878287699444989976)))) (node (node (node (node (lf 1597573) (lf 1135014318951071772) (lf 1597573) (lf 1597573)) (node (lf 12483674274) (lf 135804451422300) (lf 12483674274) (lf 12483674274)) (lf 14295916741) (lf 16980549861)) (node (node (lf 97317584773263) (lf 1135024766928781398) (lf 97317584773263) (lf 97317584773263)) (node (lf 1466535) (lf 1071931485487497224) (lf 1466535) (lf 1466535)) (lf 9298167940976811344028) (lf 140204578824415)) (node (node (lf 981871590655615122) (lf 131956697333860) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 8781532969282489057306) (lf 4228243487) (lf 4228243487)) (lf 1876069) (lf 3358995)) (node (node (lf 106113677910169) (lf 1117024661869101120) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 14765391964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052578913616040) (lf 3277151))) (node (node (node (lf 4764852231) (lf 878307492130979886) (lf 4764852231) (lf 4764852231)) (node (lf 105015240155279) (lf 16577495108) (lf 105015240155279) (lf 105015240155279)) (lf 9076798001593970114710) (lf 8658034793)) (node (node (lf 12147990681) (lf 138554572824700) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 882802293517877262) (lf 3825541145) (lf 3825541145)) (lf 123710025162911) (lf 70926889394241)) (node (node (lf 12684894365) (lf 1008916278163537948) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705568800) (lf 130852219371546) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 108203214782563847118798886) (lf 3391797)) (node (node (lf 8265006124671624773784) (lf 9150548947436481200212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1486246157188972610) (lf 8191246189211708604484) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192090855) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 1008913531397734458) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849681) (lf 16577691740) (lf 132503030849681) (lf 132503030849681)) (lf 6241869851) (lf 16980599003)) (node (node (lf 2080563219) (lf 1008893187614048286) (lf 2080563219) (lf 2080563219)) (node (lf 1414197357364863026) (lf 9530114062) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 8657838175) (lf 141304224686273)) (node (node (lf 88521357582479) (lf 900818892795314216) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197695665) (lf 8117459193125526880288) (lf 141300197695665) (lf 141300197695665)) (lf 57731273498665) (lf 3522881)) (node (node (lf 3154452519) (lf 1144050660901109880) (lf 3154452519) (lf 3154452519)) (node (lf 6376005711) (lf 999907975236288582) (lf 6376005711) (lf 6376005711)) (lf 141303419314353) (lf 107214867136570))) (node (node (node (lf 7379454317793767399556) (lf 117661167542358) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1532083) (lf 8117261021547782684680) (lf 1532083) (lf 1532083)) (lf 68725718556701) (lf 141304224719037)) (node (node (lf 88520954929289) (lf 125357748519012) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115557138589) (lf 87971265249306) (lf 106115557138589) (lf 106115557138589)) (lf 123710025212065) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 9150548923247225389096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 178126521409602) (lf 127554087092256) (lf 178126521409602) (lf 178126521409602)) (lf 128108608430249) (lf 3178833)) (node (node (lf 7046897705) (lf 1112519959374577678) (lf 7046897705) (lf 7046897705)) (node (lf 184724396580942) (lf 1071978764487606352) (lf 184724396580942) (lf 184724396580942)) (lf 1859795) (lf 963877532842246168)))) (node (node (node (node (lf 1335443) (lf 1008913529518686238) (lf 1335443) (lf 1335443)) (node (lf 128655344124066) (lf 120958896988252) (lf 128655344124066) (lf 128655344124066)) (lf 16443416773) (lf 16443547829)) (node (node (lf 96767761850510) (lf 131956429316192) (lf 96767761850510) (lf 96767761850510)) (node (lf 2023615) (lf 8560289124092278980616) (lf 2023615) (lf 2023615)) (lf 1826911) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 7084306412609045069848) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8781541976481743814682) (lf 12953575599) (lf 12953575599)) (lf 134705812644037) (lf 3375389)) (node (node (lf 123708011454623) (lf 131955624050772) (lf 123708011454623) (lf 123708011454623)) (node (lf 110514274869385) (lf 17181311104) (lf 110514274869385) (lf 110514274869385)) (lf 1958123) (lf 3359079))) (node (node (node (lf 13355786375) (lf 1116999921649516590) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 13289021510) (lf 16040452263) (lf 16040452263)) (lf 8120967255) (lf 141303956185273)) (node (node (lf 14295670937) (lf 1144052856904466556) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 11812323342) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161194702) (lf 141304359002337)) (node (node (lf 990895282853224602) (lf 1117002669220626460) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115691421857) (lf 990888685782925344) (lf 106115691421857) (lf 106115691421857)) (lf 128108608643239) (lf 3424567)) (node (node (lf 1335331) (lf 1135039061720793172) (lf 1335331) (lf 1335331)) (node (lf 1925325) (lf 9445624786226239815748) (lf 1925325) (lf 1925325)) (lf 140203907735727) (lf 3391869))) (node (node (node (lf 92919001325701) (lf 109964250579008) (lf 92919001325701) (lf 92919001325701)) (node (lf 132504104607889) (lf 1153057309192093790) (lf 132504104607889) (lf 132504104607889)) (lf 14832853203) (lf 17114816699)) (node (node (lf 10671546515) (lf 109962438246440) (lf 10671546515) (lf 10671546515)) (node (lf 12685107355) (lf 8560289127390813863950) (lf 12685107355) (lf 12685107355)) (lf 70925010329633) (lf 141303419248833)) (node (node (lf 122608365609119) (lf 963880282695057448) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602264933595545776) (lf 999887084515360800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1621353597059760168) (lf 3227973)) (node (node (lf 11745435815) (lf 806229004821676040) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 120959567364166) (lf 7449731143) (lf 7449731143)) (lf 1153054011731804336) (lf 117660831580246))) (node (node (node (lf 1216014782356905990) (lf 16107765955) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1387172460663054386) (lf 8117288043145546956808) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 123709890978005) (lf 1153060609606975676)) (node (node (lf 101715631349897) (lf 139651399680126) (lf 101715631349897) (lf 101715631349897)) (node (lf 1135012671898730676) (lf 96767358664730) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 123709958095008) (lf 3227913)) (node (node (lf 53328528793629) (lf 1080990365681238056) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412670172896167502018) (lf 1540272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835899593) (lf 3293521)) (node (node (lf 128104984289447) (lf 10335182874) (lf 128104984289447) (lf 128104984289447)) (node (lf 184724396580942) (lf 17180917840) (lf 184724396580942) (lf 184724396580942)) (lf 8389599349) (lf 1135014318682636312)))) (node (node (node (node (lf 1122437) (lf 878300894658461736) (lf 1122437) (lf 1122437)) (node (lf 1360121175480778766) (lf 130854501146734) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 6376054855) (lf 1040503)) (node (node (lf 1237139) (lf 131956697751652) (lf 1237139) (lf 1237139)) (node (lf 9076653869361316282518) (lf 140746616209416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 69825364418591) (lf 70927023841401)) (node (node (lf 6241394717) (lf 8265105198911463276568) (lf 6241394717) (lf 6241394717)) (node (lf 12819325087) (lf 1071941381092147226) (lf 12819325087) (lf 12819325087)) (lf 1099005867797004484) (lf 3211553)) (node (node (lf 123705863938193) (lf 1135030264822464608) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514207752328) (lf 1540176) (lf 110514207752328) (lf 110514207752328)) (lf 69826438324327) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1008913530995081268) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 655411) (lf 131403384938639) (lf 131403384938639)) (lf 6510256153) (lf 1121531563521933496)) (node (node (lf 954848893111255172) (lf 954848892573876252) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12953526441) (lf 1044938477173276686) (lf 12953526441) (lf 12953526441)) (lf 9371954918370892693662) (lf 141304358969537)) (node (node (lf 52229017165839) (lf 9150593952646429409308) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744801) (lf 990895282852692000) (lf 141300197744801) (lf 141300197744801)) (lf 131407143526599) (lf 3326265)) (node (node (lf 335907) (lf 9150593984532266614870) (lf 335907) (lf 335907)) (node (lf 1794243) (lf 120959433146436) (lf 1794243) (lf 1794243)) (lf 9372026984762366017710) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 1026926274868174912) (lf 110511187435657) (lf 110511187435657)) (node (lf 1080969475564880016) (lf 15973376110) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 16846151899) (lf 2072701)) (node (node (lf 14429642887) (lf 131953476108340) (lf 14429642887) (lf 14429642887)) (node (lf 16845856923) (lf 130851414065166) (lf 16845856923) (lf 16845856923)) (lf 70925010313297) (lf 9482770506746634698944)) (node (node (lf 122608365592731) (lf 131954818482216) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445602263833815416992) (lf 1153009474127659040) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136904835916005) (lf 3162439)) (node (node (lf 15503515811) (lf 1112516660436992008) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 8781695123058330501190) (lf 7449731087) (lf 7449731087)) (lf 2023669) (lf 16107724944))) (node (node (node (lf 96217938927759) (lf 963886881576763476) (lf 96217938927759) (lf 96217938927759)) (node (lf 516153) (lf 96766150705160) (lf 516153) (lf 516153)) (lf 139103322218709) (lf 2089087)) (node (node (lf 32437673631771) (lf 1008923973939626070) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135012671898681500) (lf 990895282450038810) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 6913040483) (lf 3244301)) (node (node (lf 53330676293657) (lf 8486466139891008454702) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 1071964475265761348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803241) (lf 3277145)) (node (node (lf 128104984289417) (lf 1071941381696372762) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430150867) (lf 127558113624156) (lf 14430150867) (lf 14430150867)) (lf 8389566549) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p23627 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e40d64d5f8066357a651c3a51945358619d823104c1357e01a829e9ab3356405f4d5d85021cdc3d787290441356e3b886fd8f6a1bf40384d59802201926abc36519451be63a486f88e0b01c438287490ef20fca6aac1270cf901be0ff806d80da00240374d538b2e30c61158210830b039c26e81848e6b00b469645dd850217746188734847f00ec11f80849aa30b0405e4d4f82b20a7a6a6c4570be92f3e5e783d507ae2fba6a5c201053d1cf614087510e791c563da871499ff166467f4d498b1e163428185489a8718d43714b3f881a17d257fc46102ba350a572cae50232047c57f4ae5967e04745724d478dea35163da86fc983f09bc60f478590ba21ac35288668eb31e143d087589a87043c6a0c011010534fe0a48cdc9a7b08e414f4d3b8062007c0324d398d1609042e142e184de0c7c1704d37805a34ba69ac23d183934ce13782e09a6308f42cb8210885718ac2154d2f8dfa1ed437a8d2d81ce011a3d3c7a70bb934ae05080c48e3b1e4c38e4d2986ca0e6c6514d279a2217d2692c4dd08e5348e073804c9a4304f42688d1f81ce060a68ec3a9080e0fe423987810ee133560ae8cd49a37038c0d94d19880e320268bc29506a9344e20983651a25345619386969a27008c1bf47138e261ecc3a94d1186d616641e24d0f8b36342a686c1bd0039342e2cc85f499cf08f46734d099a0e0f1263fc62b18fd341e2ca85930be9341665c829f0c6e1b8a5e7cd0317a60f6c5e74d0387a20f3c5ed4d0188c2044267fc1bd042d33f634884bc99f713bc62cc3c718b133e61b585f499ef11546724cf585820d52679c413017d33c6078806699df118408a4ced8e921c12675c27501c602f2391c7a10e4533a62cb82128f031ed43c04ce78b2e170a672c5970789338e22a84bc99c3137c1fc4cdf89d60fe266ec0a10cf9336e018808b010533662cb821699af13941fc4cd5814211840874cd38e0a1d243bc83f899a318ac31384c0999f18ac31384b6999b0edc11a81b90421332e0b18325011117c614785f10a85332628881f10aaf155c1b84cc780e21bec37e87b30f6a1c4c37a810300020122662c08f198708cc0424caf82aa32ba660c2d7022132fe2e685c2997b008403546698cd219bc2fa4cbb806e0e5c1c74cb9867e0d4414f4cb784e609c400e4cb599423072659c4d909ce2d82658c539072a0e3a657c23d011132b637185b70db932ae11e80849953055425c4ca7994e32a426684d917f932a66538be9098a2fc2653c4cf09ca136c5f24ca5840203d40354ca380460f1c20983789943053c0a9829e993f074460644bf89c20fe225dc4bf077612ea64ec0d908511cce31383210e651a5e31386968e0f011c38387b30de5326e144828502dd32661b083f106de325e3aa8770992b0fc4649c7050e921de2648c2bd0179323e18d835692df18944b746f78f521bda320c625058615f43204c8d8c4a190261ec6251879319e633827699170b2461e463b8afe18ea644c31b0d860d72168c26701fe0b42643c26705a11eee3de87ba8c771894163863a990b11440a081028eab1ed43aa4c83984e1bea640c36118fb31f4038496f8b0625ba63fc3ff085531f61b78c7b8e0a1d243ae4c798ec61ea43854c778f121ecc3b747318f5e1cc23a0c7bd0e8131d62b48c7294d704745354c7383b615120b5c16b04ed31c631285790c7531be2bf8c6a98db0c942e04c53857e0c6c129835696c7050c1408c530e3509de13282769647189c32586928e9f192c33b416b8e5e1eb20b3c167052a05aa377c6ef0e9d1e96591811916c51e6e3d2879a98d318943048c69050e18ea635c6250c1a0af431d4c698a061512633c74d0e5f1ee439747338cae1a5a378c6f10e660a023cbc7bd0f2d31963a5832a98c709bc31386570be909f6136827c98c30c2432382cf84ce0b3a62fc64b0d2919f622d810e8cf319f42f0867898bb18ac06a83ff0851259631286091239178e3128c5c8a4718944b2451d8c52077c285854286bf14742f1852286b70d7c142835a98bb0b1c305863e98b7263c4e686a3139d3166098841309191e7e0a6834f8142043a162c6c506361a5a104c2c504110cf61a7833d053d155e3ad85570dd71bac3cf47578f521d5a62bc2c30c81088e1118c5585021ca4629c7af0e6d0e3e1b3838e98a318944b7c2c70c81248649082950d3125ae2f085ed0831248e06a80f89243189c21485ed0d25082e0ed8546840f081c143820a923b0b1c31f491b9236247449084311245259e164864092cb0b2431f491f923e25bc4b9843112d5247e48f896d0866259a48fc437087a259248dc919123e10cc48d4919886e10f448c4c4f83c6140c2a14c4d8c1218e2625c083010a01a403380dd06460b146104c4984561702623c7a10f0931160f88048988703c405e47258f221c92620c2d50296043261fc02d009130f6303863c987708a40424c398026003461bc1ff00d130d6162820498670b041ae4c318f721e9a3afc7b30ebd30be017807898470c9c3258c22985b1bec615c7b30e0d30a6077829e984f1ecc3894c2588d217fc3324c238c4e12c435b8696984318a40ed829e983f0c8432b82e0983b0fac0444c1b8582068c07c4c198c4e16ec60bc1e30a9127264e4854f12f130560ed8542982703542144c1183fa07dc14f4c0f807e0e4a606c4ff0a5d) (q (ReplayFast.packedGroup 6 0x2f3c71f4e47803e104c68980bf018a185c07a827c9c8b107c2514e438102056e0ac815b179e390614f8e3f81ea34ea71ec0dd085930ee0188c3a9a9707e46a54e3b8c1e146a3c6c3db0e6d1e2e08c8451027a128c3c5878d0e2a1cfc081800107091e8e04187a3010934f611a8d3c9c7305840b1829e8f470c8c3d14401880210aa61dc08d187538de09580a1022536ae39a802d07aa36aa71ac0c502b23852719c0a31c6310842014e2f8136040a716c28502d138ae09e8451020538a601c803b053d36361eb8d8c9a9f056c6a74d2f804e34ba713c0f51abd34de69b80709c4b04fc0c14cb1825632c2711c041053d38861ee813f00ed387e01783d902760464616c077185a01c270ec0710dfe1d5c6e54e1b83e230fa70cc11700e1385e1cb8023082602fc06280d31c2b0aec07c4c7b98f601c2709cd2f00e10c76108821503ae0c741214c4b87c6312a708c1bd0a1937c63068df080df02440374e0f883e37fa706c40718f9382e1ee814100f5382605e8619017d381e32882e09c0b05541f48cda9c07022c0188cab87d632aa700c1b9003933161f58cc49bff0f5c293838298f731ec1b84d738c5e35ca6c7c0bd1b1e02fa6fec387043214942e04dfb81e20192664c361199137e639c878a9bef150c2f7842885bf119416f81129beb0f7468e4df3838a01226f2c3dd1bc937c615e863c9bdf028c2014ded812a081c46b4dd1870e31e461740c79ba2011a060c0c7001603026bbc1f11b9635dc0244deb829202226f4c4630be909860478d3f046608fc0a9814f194230441a682609bcf05246d24dbf805a0f5c2938dbe9a8f351c0384de5828201da6ddc0211b75061e0458031030e054c0a78de3979e01926f0c0911bbf00840788dba9bbb009c0244ddb8c961a6a0c4c085031202226ecc6570d35375e28185429bab020c01c829e9ba70ffc2144dd19aee0dba083c09b020d30a607b8c289b9f33b40384dcd870a0dbc3af87529b9714441b84dc9987e371e0e283709b8b0c746994dc389461e3c3b245558ab207142aa4dc18dfa1d826dfc049070e1d7c3794dbd8eae36826ddc397006e019a25bc689096d36e632d82e09b6f30ac03b4db58a720e2a6d9c3791b63185428d4daf806e00726d6cc5d071936ae20f86f30ebe0e126d4cd5f00c9369e3a8839500120df26d2c123069d368e2f6842a9b43101c1b74d9f881e17d26cec3530b9a09823a3c7470f81366e00f80f1080a02fa6ccc1231961365e304855f0a06146a6cac6890dbd364e0778bce9b23008401b839700d10016613844f000a040a6c7c61904f9001600287369b1b149c1c34d8b8a4a06e40f34d678676359a689c3c71a2536261168d809b0f0e546ab4d85845209826c1c02700ed360607580f3053d35fe1f1838c9a7f023c11983eb010d34e601380469a3b009c03c4d03877a084267ec3e5007a32aa673c3e5007a0222658c0a1017d32960178c9f883e0e12642c141190a32760008076989714e41c74c0d807a1d425e7c1f503f60a7a57fc02f070924861f2803d0105246637d8c2b00f1155e1b085568f7b00c462547b989b234723dbc3cd0e091ed61e683f28f670fac69c47af803e32923d4c3e719f91e9e3108c9e8f43189c490479588862462342c621181914c631085308a5f1884297436f86c20dba1b8c36106e118ce30e86328c3f187c34246838c3e1a0a1c1c36307050e1e1b18386870b0d8c1c24793824634fa3bdc77b179d1e261f58ce68eff0fa457f477b879a340a3a8c3e319611d1e3a887468e1f1ebc38747498f5e1dea15ac74905691bb63a486ec8e1b1d2438647398f6a1ce2003c7b5000d1b9e3c986e68e331e4c38c477d8f721e9a3b6c7b90f6d1dae3dc8794813b1ef404e47698f421dfa374c7a90dd11d8e3d4877c8e7f1ea43b147378f661cda372c7b30dc91cee3d98788875f1db41d747398ed60eba39bc769075d0ad639f82b485031cec14047118e720a02387c73705010276387809c8dcf1c4404e40078dce001a376c6ed000d1ba637480068dcb1b940034c2f87b230ba645c02106f531d63128c8a8c831b4c3204c738c5231ca638c62918e931a62008c9c98bf189c62f4c57858e31c2629c55f18d1313e3618c52858b189c16249678c4a259a626c6251899305e3128c56923b189448e4c158c52313a105c62904150e4e1b3839287170d9c1c54c0f86ce303a349c6270d251a6e313869a8d2b189c34a440386d2100a31fc6250c7d18e6312863886f30d941bc46998c4e1a6231ec6250c7915163148544982718a460b45498c5215224b2c6291829150e31485428a8f18a42a3439186ce0e421c6c367071914361b5850c86ef0d941bb437f86ca0dfa1bec36506f90dee1b2837a8be318ac60944278c56109a217c62b085d10a63158428885b18ac216423f87d608fa2f5c5eb0be115e62bc89649afb10142464d7b811e35e601e83e518751e3e3d0878e9aef1d5437a4d7587c60f126b9c681139d353622c8d4c829707ec0fa814b028e0a7a6b8c507003935ae04780f11a7607ec0fa8ca11ad606aa6b7c3b1077612323d1c22d053d1e463c887a29adb145428b85f48b531a042d44ca386ca328a654c3e908aa13bc6544cc387d6330a6b5cca1011e0cec122829f007202026b4c13101e206d26acc0f11ab1359e1a68d5e9acb194410a4d6381c6) (ReplayFast.packedGroup 6 0xfc24f4c3c700420dfa4e9c3d915fd26be1e98704935b0f4c1f8495f95c22fdc6048b3107a6256e0a08d82923707a40264795878e0dda336c6730cda2eaa35ac135018114ce25883270d3111ee562851115b90d4625686c109f50cfe2158e5f085108ee30e82b301961c3a11bc0630b020e92104c4290f2906b60138e7f0091036e137826d1de902d63368d42815304cc17d4043815219c433680b508f6116422d8455078606b411d8ee9053a0a2c14b835102de172402140b588b60f0c1dd822b0b9a3b9c60f85c2808702a4299835f0cda19c423d804301b6116422d83c3035a08240d8823b03723ba41028db914b602d402f8094841319b4338845908b60f0c3678e9706a23ba410a40a992be14cc0548043078608241a586e30dba172431385b1082a35341af8e108413036c021845b08b23bbc4ad833f015233a411b820906a23602104c5c90086116c22c8eef1dda33a448d80db12b6068c19f8533015203c4674823704120e9c7758ce9046e296c6c045338826257c054866d0a663be422c845b07860ed41dd89ad0d6a0dfa299c3c30b9214cc1a88d4c935b116422d83c3001a08ee11d82108d6b146c0de85030d6a16f460f82148d6b1ad42e3823b842a08ec699495f9df2010c06d845908b6123c777819912b732b467447b38262104c01180c48a77325c1f840eb87a601e205ac95b0b6a257a054c271078609bc10a404381b6038c22d845507860efc1dd862505923bcc774813101e203ac31f85c9135e123c2028413016a02a400e80250a761ecc02185390b82086477d8a41135a031c74a89d2935b3a544f447b3878608f43d989ad04de0a7a29dc3c3077614ec11b85c0935f172431283c307761b2c35987890b8616f411b822b04763bec29c816f135e3b8c0d84efb846e08ec14f4ef982663bde338848e9deb04cc1a5867105f114ce28a85331c213bce336860b1de304c424740db8262036a642cc2718560f746424eef983e3a5c36e4eed86a617343714eeb91e2235c2a888f29dd309c40de8d4c9dcf36e44d640db835a036a772c53f072536e61e183bb193718a431385c6835b08f422b845b07860eec1088213002609c40de8085183a064c6dc867105fe123c30c8d4d18c6189436e40db88b606b464d8db9069619c417f8ee501b5326e22a845b035a326c1e18215002e003406d8d8e9a1b035c00e40db88b611541df834b0ce20bfc17d848f04da186418f816f053a036c06b8d0d1a993b9605d848e80eb009c03a4ee3803e0252770c02f07b201f276fc4cd1dbb0f3c1fb4e4f8bfa393a76dc55112813b661e98ab086a30f0c1dd86290c4e16f20d6c1af08b611641a58e9706a206b41e18ed9003e3ad46c74ed986a6025276bc3d307e526c601f838e935f0efc1488043196d26b666c8cff04e2353248dc5bb0b6a1b623cac91b0f2a26b421c8435136126b64d7843f137d1e562208795087626b24d1cd5f00d5257e4af89a30aa626a26dbc0271b6e1bea65fc689197d129e09c841b094d3b563ba83f4897304e425c4dbd9b7a1bfa769cd451d593b4622683cf0e713b3e6ad83f89d9b1bfc6a287570ee20dbc1f884050986123a24ac02f070d123e24783b509293b2e26c83f0986b019c03481d718693b2639181829d8f1a042524ec580420e5c3de4ec387aa107c3c54ec181e60d340da4ebf880e1d661b7875908e53af6078801f06760d1c1a68d8f1abe027c6f14ebb81ea3ae613c80bc9bc702446f14eb7876e0ed416b81131d6b005c10a4eb3805a0e12758c4d9080e3262757cc9706dd3ab608e80709d57019c03480d3179d3aa60508ea785ae044a752c5e10c7924762c1891c8c9f078c2a141dd803a32dc0ee829e8c9b193432783c486230c443414ea38a9a1a12750c24102a6021a74fc399006e312a74ec365078e0f122f1c5790bc60df274dc6e10dbe181c48e46b78c961adc33a4e998c92321a74bc3151a6519962ff846f0cc9317e01e83e50109269e35a83250b6e317a197c6a3060e0cba4d2c5e10bca12b421482950d2d25762d8869892b726944b0895d0a9a256a4d2c9a50aa615444d049a5934e153c4d24c77879e0fbc63b84a09d2b0f4c1f98e7700f13a4e22a83e707893a461e883f29d1f1ed473b8c2e9d1b00b46c68e690f691a6e193869a9c9b137c1f7476b9c9a0d3a0d9c08f02aa06ca130c5cb04c11c9e3b587269d170f0c24644b789da12da6cfc4171b3d3a267438c931ce53a1e08f80709d0b1bdc39a4e839cd60fc2740c45b022512de1f384b69cff36dc379479f82461e7a73ec6250b0d39ee1f48155010539e66a28e790ee20fc273cc02d0df61bfc3af86f7070a10e40234e7587a639d41f84e778e1a1de273ac76f1856360a739c4e107e139c63b783ee9cdf386c736c7b51cd71be43bc4e698e7e1dca733c44f0e7134fe0aa8d3e9ccb38242fa4e6386ce141c281801d07220e3c1f08c689a130d9c6844e618a7a0a7a72fc3e1071d39766158d249cb711840b64e598c2e09f272bc7a31cab05840414e49802608422cdc45f0b35349601783d900ed0ebe39f83ae8f07349472487829ca71c347104e518946106c1c64d0987c634223dec3e5006e0e3c3de838c9c9f0a9c31943218cae0c8434a4e4d863e044a331c76d0cc5166e2cd83c49a4b101c6924e4b872e355a724c75706dd38fe018808d0f46))) (q (ReplayFast.packedGroup 6 0x47422883cf17962efc25284f30d022f320d9c921073d03de5dc8a2b145e03dc0d983f90ee21dcc6a286f700e207cc0718047005a2ecc62f822f1b1107ce08b88d7036906ce0d98bb881ef2ee45438e0517821334543838701ee082c69d40f7950e00c46628bcb1c0a2f041058a2b145e03bc07b87a307ca2ecc1ce842d083e152c2b9857d0ace26ec4df896d137a17e4158852d0a5607cc3938512870f0e1c4758b4917722624022809313060f2c1e883cd17962ecc2e68f19007a0e345e68bc70836139431780e719ae111c3b1877293132ee4543808d158a0f4c4c1cf2707e50e1e4758b49070e2ee427388ec91d70e1c5dc820b11d623b44c18ac5036733fc5438e6d131205540d983e9049a021a736c8eb1772038c78b8bc11cf63b9c0128bb31cda011a78bc4cd177133fe7028989899a2f024c1c3d307e61dc43b787731a8a30ac37b8983150e03c4036498387a6009c0388077008e045c6b148eb9772095c0478091158a2a1c1e987a1804e0fcc3b8876f0ee6351461586f700e201dc02381170eff04e407181ae870f2ee41058a2d1452130c1c38bc70b962f2c1e883f90ee21dbc3b98d4518561bdc3bf8ac50f42093c12b85b316920244543802700e234746dc8c6f00ee086c10e80cb055e37cc37881bf03862e643a5832b10aa26244c180070c2e03f42908b0d05ae33fa3d0c4c307f21dbc61587711a8a2f2c1e887a1150e009c03b813911d62d24710813b17822c3405084611c32043a475c02700f2086412c88d7868e2e623d0c4c307f21dc46a2806d0b6603c45a4477f89862ee41fc87711a8a235c1c38bc70b9e2f342e58bcb011e1e845df8b99025e22f408e8b0d1e2e1dfc0a480a1021a1a0439988f68f432f345e584ef17821a0447b85330f422484475841f17650e1e5dc84c307f21dc46a28f21150e0e1c04888d78b662d221c3c20b11ae152c1c385d10da223cc2a9835f11dd0e1e1058f21150e01b42a583869e433c8456280271772130c1fc87730dee3112795ce09083202fa794c1f100990e1e2e68967070e2f32790c4c317723c8404783f91e4f23745a44f21841607c446b4f1d802614741c748f1806e0e3a105c20b17710e1e31788f28417082c5a48253049209540f48a2b145e23c454381ff1e3a2b147908bbf07a60fcc3b887770ede3514375875f00e2045c1c34f25841e005c0894387978e03c40da84ef09e62f045e685d1194a165c5d98213070e0f8c39985c69e4328bc515820b1692095412488f1150e3c7456283d307e61dc46a28071022e04745cc8b0d1e3f3c1c16b80a10786044a478c20b1692094c124825503d228ac51788f1158a317c5d98363079a00b478f83f30ee21dbc3b9875f0e761bdc77d85251e42130c79181ab027205540a7814902a62f045868c1108a22f1c39c84a51b1a164433f8bcb07d6171a791c0e300993c860f481b501c6012a78fc255049223c45628c5f1766045c3db48f183d23a02105cbb903d20954124820b150e23c45628e8187a6009c637c3f31cd60122478c55918be2eca2acc7b51cd630fa105cbb90492095410580370ab2139c1fa88dd8ee235142d9c071022e047c08c8b99177e2c3416b80a11d0115661e583d311e10e1e292862f0ab1082e0ff8bc706be2ee4124825517660f3410585cd179a13ac1fc876f0ebe237429285b3070e009401788f1810a2b1246ec39d11e223bc0e4854d11ba31bc479420b978e2ecc5e5820b0a4e0e744784f1d806207ec0fa8ca101013c6e09781b49e3300f46254f17961a2f0478ac12919a93c4e097834b05fd3c4604f80ed018516ae1f287770ede1e4439d84a5094204e420d80890726086429285aa9dbb131c76e4f0f80420df2786c1d109fe14c2785c3eb007a14fc1c74f0987a20fd2783c2d7042512e61ec84b89e0b139c0738db89bfb00bc615875f1bfa01e2729cca5005e394c3b34f03805a107c6e183849e03113c08d81029ca30e6c6454aff889a1cec61584cb1c4204fc0128e5089731d7c615802f15fe01dc20d84b89be7009c6f94eff804e35da77ec2d704293bee01683869afb045c6be4ef5823e34da6e7c55d18291e1e23a8dcf0f0d3b9e0aa89209907320c0384e23924212bc476403f807e388a73fc60d057a09f21fbc4e507ed24ee33986130cda24ec30881310182038c0788ee7150a13946dc8ac11a57023c5bb493d89ca133c5f6493b8cda24f449d493f805a011a49ec4e909ca2d6a49dc93b0ce6045c0388d450ee20fe45cf493b9cfe19b430986110ce60304695848d08aa116c5a18ba5160a135c08c86110c0e179449f893b0be210cc49e4d2b8ce61844309866d1cfe03041db83b51dea024c5a18b9f1d9e04646958b05001a0d3c03f82109d9f13ac7674ef580be01545a18b9f09d634ac4974ef38496084273fc6130c22121473f80c0992b32540384d7586ce35d2777c02707a61c1e3838d829cff183c3398d131cfe2e622eec4ff0bb93bb608c80709dd700f41f2838c9b6b0f8c6da4e7f8ce6184c24286111cfe130c77380e3150a0fe4774c7710ee61d5437b8371038a0132773c673173d3b8e06a842a9d2f0a5414280f89cff06945a18b9f00aa39fc695c1191a562c1273fc4c316ee02345608e5f80e20f4c64a46fd8dfa1c7a6dcc02707a63a0c0234d43878e0dfa699c139183932b61e68c0989ce) (q (ReplayFast.packedGroup 6 0x946994a79898e29e23d3c40715251e667598435127d1df63be87990f4d3a163da8e850ee539563aa836e8a270fac3138629047a144a6fcc4511bf239527d6c41f11153eae21d888a9f531dbc76f4b83879a0f3c5c14fa787a20f345f04fa5803e03b404f80be9f4700c469a4e6181ea09e435a47838252044a070c0ed013e0382085c08507720ef41f4801d042e020406b810a8237101c227811b0f051ebe1cc87af1cc20e3a7d0c15d0e953e7e0b182418482339a69dc3e51a753e76227811b08e5395609e845109450456230811482170c7c08581689c6f116c71b4039807239527cdc6270c5605542604f9986ce0e843e94f9780761e8a7cac08f007a24840a787a29a7718a4315803d072534361e883f682a7023c117815301012fee1e883cf17f5246e131891b03692db60788d3a8f7b131c26f8b6c80b7016c0468c5f045e08b449083e506ce00c400f8f751a7632dc07a8e3f1ef617ae314839280b7023462f822f12420f943a3803103fe07ec3de805b071e0e342f580dd18411ef60fd81ff011a317c117822d12420f941b38747006232dc3de8f7b072618a428e8d0c9f270e740344f659eca3cc27c8c4510e6d246e071891a9633113c2268b189caf0fa4018808d1cad0416228813d020930de018808d003e30da7c7c27304de044a5fec4d509d62ff26f3ccf90039336e0a48cdb0776379a6a0c4c31add19f609381491a8219f27c6c45b0dcd3e2e2328de89f1300c47c3c08b19e1371610a8dc504213e160ae8cdc9f070f3c7584f819a8a3e02739c36f192e0fe2393c12f02921c9a3dcce87023e35143b887b91ce53e063b88edc9eff0f447584f7d87d205540434dd5994237527bdc62b01ba0a7a73ec6291cf93de60978d8103553dde37286f28b530f6c2d44d0d80622f3c02d8d0c9eeb03b469d4f739eca1ed2790cd5b1d21364e0488d929cc717a4731478b87aa1e2a70bce171aad2c8e5918f209e070f547814e5387b2394a788c3cd1ce539361e88e4c8d1b13c43464ca587b2329275dc01f1d75010e2798042813b09ac04e4f0d803e3c426f9c3071be512561ec849499830c34660454f8a9e3c32772c3e31dc93be62798ef89d330c3474c4ea187d63a823d3c54f0f4d332e1f48cca9c2316647084f7181aa31fa634c62b18d1315e3048c569edf325c76b4f6d87a63da27b5c51d04213da67b283f29ecf02441a382629ecb325c1b84e5f89ce397a7b1ce911ec31dc43aa8dca9ebf0f4c2728c989883139c4d64147814231041a381230dce0b5c1e18f27042a0bd410981470026003413c81dc9ebb04e43934f5b8456097a7acc46b07e13d5e1158f069eab0f4c7584c6d98da16f24b2c5030ac6259275ccd811d711c9e05087269ea71154246c4ef091935f61b78d7d00e133760958cdc98eb0e5c64546c98d9231d27a8c3cd1df53d3e22d812d092514ee1e8853b1b9531060928c409b273d3c0338d9300d13d3e01a803318522f3c0364f4d85a6089c1074f4b85a6084a678c01f19e13d26164863c8aaf149c2ab4f4780420e6c61b4f458ee23b5a7a1c3d31d953d061e88c089e7f006c1084f3d814e007223cc47907893cc61e78f3099f30da467c452d8a5a1bfa31cc60b0c7131262cb85cb18913cee2e085bf064e165479cc4b10d2d1e7e230879e9e6f1bdc3b98eca993f00b464f4ee7811e3b9a57fc3dd15fd3cd6010839706f13cce0f88e809e6313541f8411581420452797c3d31ce53cb61ee80768f1b11343c647478062023466145c5861a192416787470d0516fe2e283bd0b7d3c9e050810c993f0f5464f4f218d321ccc18d82fa9e3317e42a98f17856218ca48ec60b123909de30082769e2715fc62846cb8d960b0c61e4ea9826633da753c73104ed39b63238c869c8b0c9434c4df38d46378e322861e9b6f05440ab8de29b130f4c6db80709a8f03f403b4cff89de06ba67bc67109213306324861e945b009c6a380488c7f183415e863e94530f646fe49bf89860fd24ddc36706d23b8a4c6c7d9003926263598c3c9307182c291496d83c6090a346c68d02ae12f225cc4b90edd256e2268e4491d7019c2c0806491bb116c75348d78ce617d242fc14103591d2e22d812d19811c9e16b810c8dcf04a475445db8ce23c4a2d9c491091a0f14339866b081a33e22d5c3dd12b5169e1b38cf68a630f042e34107859a041a296c6f71a4514ae1f2803d12420e3409c841b094503de07b8b7c83672d2427381b28a27165c2e34387807a1ddc2d58791075a169a157c03700d10a060178d8c841715cc1af40f7870e2ee45168a2901ee2b141e983f30ee21dbc3b98d4518561bdc2d98b4904162a1c03880271a3a3a0403b8047061e073c15780cb0de21d2c5cc832b068e34740e7802700ee011c065830f055e1cf43ce8281074e0e7c2a585730ace0e046f9885f131a06fc29880070bb603f4373420b8b662d245dc83d3041628ac5178091003e03c4032802500f208646b3825883e70f0400e40f7977203dc0478b490b66260c6a283d10ee22f2c1fc85cd09d62f3207bcbb901ee2d2446e81f2888f135420f88fe83e70fcc3da83d117662f2c1198c5e836723741fc40f7841603dc0d98a87006207cc114808083e7064469d41b381ee130c1c38bb9041601141fc87710ede351439d8071036604e40cb814902aa09645868bc10466) (ReplayFast.packedGroup 6 0x28b45468a9d135a0d0c8188a8a8e2f0d8463e840501263be40388d450ee240cc0e28a2d151a343454f4423884637f4049850f1e9639741b080cf038207147bb871714e137f62878093025e0d1c7c383611e963b1c0e081c5019e1c5c4f18a9d0b960d0c2cb822b1aa62a2c67481b9037a37f416987531fd736041b7840512a11c5e013893b00922cbc37985cb0686165c6fe8b14819f0f641e98bf506862f4204ec02700921bd400381ad1276033c090809d0e2d3b1e56f8a65159e0d0c62481c5159614947f58c3e8847024c28784231d8e3d2c1ef8361038207147accf77164a29c458e802700921be43ae87791eb20dba7bbc11d12762a4a7a5c147202218a43128247049e161a763c0931cbb27b45698147023a2a92211c093068e04bc28783611f1a40d41ef81c90382071421187530eae30ac3b98d471cba173c2ed8ef909e619c405a840d016e1b7c17d81af18c604e470881ad1a4a2a2a72ec3df123e24ec54f4d4787be247c49d8d0d151925c609c8e5c88470d841ef8f8d06de101477c891f12762a3454f8d0d08461dc43b7802f1856351c003491f94e23a0458e442386de101477c83df068e04bc1b0893b153e2a3468684e50ee21dbc6a2873b127a2a2c54c8e1109de247c211493d87be11440a08ec69277009c0d6804901fa3dda211d03706de1014247866b12763e1c6a685f51afa028c1db84030846108449e8971048e3d2c608491f86de101477c812f068e3e1c127903712a2069448f8a9f1d022fda81bc9e31d0229124a8c0c104f63e1c6a6903705f6124c16c83b70bea25441085037818209ec33582eb0bea083c4a8c0a3001a02fa48fc24f04aa0dbc202848f1276254448f85650afa0e2a4a8c66b0c5635342fa8d7d08420edc49e821305d6254281ac09320660dbc3ab87731d222b3a819cf8d025e101477c8a65154a2b3c0e2897387a22b842028cd709ca1dbc3b9873b0dee01340718441086a03046f8897309de2b642288681094125ce4ce89c10b0225ca812cc2b2049389e00f80691c4e01b2818c43113a540be18d85c2a05b0f843d74e57826a3eda71fce5707d20a241428e3ea05704a41a750298c5218942c6502784324042812ccdd02723492811c227066a0962810cf2f203f324c743501d82723d6a80dc76f1dad237609688dc9507047c5414c0f8a3a303a80ccc3d0c7a182c2494fe784da3f9a80bc6f91a71405617280bca0271d7c37d500b8b9e402a808c6e707863c1a37ec6fd0305403e1148ce6a01b0464382500b8692096a804c3d30ee21dbc3b98d4518561bdc0388d8302e634e2803c3710eae1dcc66b5005824a06aa7c8cf910edd400e1378271042d40060f485589fff023c7fec2291ef926c629c8db5136216f463684290bda1a5a7fdc22b04b53fe6290858a9fef00dc1c84e118a6a384203ac0271a72012407181e9035601d412c4707804e1c1a59fce09167e02fa0a3c6e7077e051a7f0c00d0026005c078806503f6363a7dec017001a03127c3c26d04de0bd27adc3d31dae39dc03d465982623562037c0f100dd11f62e58f5a88ef04c405e826d017e10347048d8f05160a1415b81b5035613bc23b847d02de0fb471b83c50cb2342a1f7c3cd07dd3abe31286270dc135d601b839c9a03053409282d71a011a2e08b891a8463173c1f185390d1626c41188c108d17173c3454d3d880a345675783f28e171c2c39f8ca4855f0e64157469b8d3606ba625c11d14591a2e1f18539189616344d880410c6e0a7c118c2310d1616fa65ac58f0b1a140c29040758272086403a4c77827206ba1a1c3e30a72312211ac3671aea170c74984591a2908065098a151fc22ddc0978201047a165c1088213002e004c00681b905a63ae465a4201972a2e341e88b771fc2284c50a8f631d622e4c5c7879315f2080454082351722133422883f119321dc43b984050eaa1bdc77c8371172e0714340804d086a31da11aca1514263f845c68f631726080454083d11d622e3c5bb812f07d205542778ca908aa12f47de8b85007a339c2128ccb046a34f46c08342840300c47c38e05011608027f0cb8d16722ddc7fb83cb07a20f345ca8b85047a165c01e80851fc2026457c8e9f023238745c94ff789ce3ac41f88ff5971e1dc46a2807102323fa27decfbd17193c3608c8d5a84032db41cc820103f232840408d3d04fb038421385e507fe3e94786812f04f93ede1d883bb07d235bc7db84929fe704640c14fb78ce213ea77bc119168538ae09a8ef699fb026467e409f813e3eda641c119190638aa2a3c1e30a8d38ae08c8e2a9fe3183c2904fef82322c527f6c75d0df2071461f4feb8de61d7c7a84fe99f1a2be27f3c2b7053d3f962b485d29fc70f3c6034fe19e0e2dda7efc27901813e461ed8f909fbb028c20c4fdb87d205540444fd98c56189c25d42cb84f20b2a7ebcd4b185201b27eacd81017d3f4e272899a86870d0c0d74caf87d232ba6aac1491aa93f463b98ede9f9f19c43714fcd83ae08127e5c31706ad3f260008d2c9f8f1d7c64f4fc585b217d27e1c41f084e21ba34cc31b0d3133262928cc89f831dcc3da4fbf8a820e4a7dec7b51f770f343b8876f0ee61d543af86f70f320dba7dcc3a7071d3ede05081689f673ecc7dac4d907f13ece3b88fb18eaa36827d7c75d0df2348a491cc69018a02fc15d89229a67)))) (q (q (ReplayFast.packedGroup 6 0x31ec03881c50df622ec492875f0732017c5e88915086a274a165c399071901ee1e9807b0596108e03883519a8a1dc460442cb803e046408f8b251496293c05086e720220b5c16f8ebb0786118c1138225042a0a7c0de80ed1cc901ee72f8f8d07a607fc00f811913f227f403d82af20462c542738c9907e210143b78fa51cc21d7c14f8d5f092a08946c5407b9f1a04644fe81ff13f20f4c00f82cb06a201ec19a83410692092c6af89a316620e642758b1507e232643b784050ebe3e9405f8495053e005c29281e680f70f4c0ff825b043231043b8876f0eaa30ac1b8807b038a05d40b9891686a3139c1f887710eaa0dc428781c50392108a165cf8d023227f40ff85cf049e095c76b8b310ee213ac3aa8e7306e210140e281c9059625440de8350859705c402f8959129e255427d8df102ea25844a48433095e255a15ec0cf00ea0af45d382cb17e501b6078801f00da35d4032447788c21b9a165c01f14b629645b7812f012203c41a382cb036a130c4d687710eaa0dbc2028fa5017e2f3c00b8f4c857b0af45cf83d3173e07fc00f8a1d1686286c04880f1055e019400880151ace00cc75882631746172c23b42bd83fe0af400f8b5b14822914097809101e20d1c12c80650356004401a803306463aec14f468b992e26b215ec2bd135d0b2e048868a857b045c0ff801f057a0abc3458b5105963e34577802f06c23b5c7b9876f0ef2070461586ed0e2f03f4692468b81e20d1c0d5825908fb04e410c8f5a857b045c04882bd05973d545b242bd8122282c50383d303fe0b2c15e833506820d241258b7307ee3d7c3b884050eaa3e941b8829f039207140dc820f05c6254a15ecf8d15de282c50383d303fe007c7fd825b16e20864113847d135a34342618b730ce202d43718e2b05fe0bec15e80ad05b208346af8de688fb282c50387710ede1d54615836f185e382c03c840516a22dac0128fa52059108e0ff801f009e017c2c7894f1046029c6f8801d069219c4805820d05f50b2e0488a0b03fe007c2e7824f04ae3b5c3b8875506e20dbc0e481c5080a0b2c05f8951002e0d462cc8210859702445b9825700be253c4aa84e51be225644b084330d4e255c1a88962819f01d40678add15822b3c0ff801f13d627b404e8c7b00e2143c6a28771084607240e282cb124a163c4a782bd05de02bc12d822713450b2e1cc8cad1595033e03a8add15820b2c04880cf15550b2e0ff801f13d62ab44f6902300de03c41a38f671b5215f416540cf955a04bc0ff801f13d62ab44f68ebd012203c40da8d5909861014739407580ea033c5608b9f1e0a2a12067c0cf08fa14b448f8c7a8a5b046408f8b1d1f1a2f9a23ec3611e0a0ff40388c7d1a8a10143b88f2f135a2a4c26184eb1c562a7a1fec119023e29c47c68a92819f299404e8c7b00e20714296409d8232047c5528f8d15a501d603a8b4300ea2e7c5608a851eda0f4c1b081c1038a28b46ee893b013a1bdc58287730f3e3b745d2407587fa01d41b68b6f15ba0d7c06783a711dd0ff603a8093025e0d1c56e80cf06e21d4c3ae875718561be43b98a9b17e6009c69c83d3135a01dc07184c318ed033e1b08a9b14b62fcc1e981c1038a28b40a3893b165901d61fe80cf08fa0dc43ab877300ea3b5c5ad407586e21d7437c8753185604bc1a380751ede2a3223ec3710eba33b437c87570ee62ab45328acf068e01c4211847d0d162b7c2618f08819f0dc40498c7b0e2e1d5c3b9875d0df21d4c0678f6f148a2f9c0a3811d1639033e61583611dae2a340138ddd019e3e3403b81bf163a03f4372471798f6024c1b887570ee61d7437c875b0e4a29945678e5d0e2e07a40248c3f00062b2c0e5834304ea2b7c2ed8d0d15c11c5e21189ed025e0d1c7c38ffb04b62b7c11282271a1a360457084f30ce206bc36f82fb1a0a05446ec44238b963a4456f43fd87fa108c38b89af123d1c5e1fe871708451e9e5358a768e2f045c1b081c1038a1c5c53d8b5b07a624ec0d68f5d15dd1c5e0e281c106c2033c38b8f770f4e278c46cc14714e11e9e013809d00923ec437a4717819e0d1c23e81171f0e119c7c6809d13c629c45468a9d0e2e098c12f81f70432089c6c0901d03551c5e2e78e91153e1dbc272873b127a2a6427788ed0b022362067c3df019d108e2118aad14ca2b3c097834700e2071423e86ff1a8a22f445d8adf0dee1dc42c083d1137e246a211c117155a29944f68acf068e071423e8e5d028e2b7c55283d108460dbc64c875d09861be479181b48847101477c897287fb0d84049812f08460f2c38b83fd00e231f46a284050ee2247c1f884c31ade1e9a48fca8d038a28b21fec50f038a07041dd83b107960d847a58f59025e0d1c7c38467123e027454e89e30456354c6748017001a06e40de82d905a6360459f409d86c2009c04e80490dea1d5400383fd06dd247e0978361123e29c45468d4107e2351c2618cf7153d35063b8876f1a8a1d5439d8d7d098613cc2778a9f127a2a6248fc93b123d1c5e1e58093025e0d84567871700e231f437f8d45080a1d5c3b883f11a82368238bc093025e0d1c7c38a6513da397481a8adf068608ac6a98acb19d206e40de8fed05a63faa211c4230e2e1e9e03886ff0eae0d8463e8da1038a28b43d34da19b422b4a38bc0711a8a1dc437d875f06c231f438b8ec7038a) (q (ReplayFast.packedGroup 6 0x1dec0a98005083e1344578822908a21334018808d010204e422347138eea3b7a268c41f099a1d1c3c583f10ee23514038811f160e2c9c5fe8c3a8953054c71f80050e8e2d745f7815b137e2c7a13ec70109ce3b22117c00502a61d1c0828b4b1c7e2f0c5dd81050e8e3cc43b88d4500e204645cd805b161d00160028031003e32dc1dc8c3a830f0d940108cb680b708a4808400582a608bc71f805b17b2054c1178e3f003e016c018808d0e8e056c0c38f4704fa12a457384cd1dbe1dbc61d82290216020428e8139167a2ff427b8b4f023a0012254c05b137a3b7c3b88d4500e22bf408f8c3b17fa2c4a13ec153045e016c5e8400588a20f6c39d8005094a167c2d18980830f056c0a9805b020a2d1458489bd1759056e00f80310142056c1b28aaa82a738fc00f805b006202340a98b6d1ad62f3c0fd818704f908be71f83d7167e023401887131e8e08bc268852709522bac5ab87a319662d84784844f023a1dc43bb876f0f021bac3af84730aaa10cc6ff47a39c7e1c4c11784a918762ff45a044a99c7e2cfc389822f0f463a443b88d4500e2046408f8b2109522c023d1ce3f07ae2cfc04680310e263d1c11784d10a4e007c3a38229021614743d184f717ca137448247a398762ff45cf44d196d22fac8068b288953104c73087a2845f2cfc389808d00623d1c00f805b0e8e125c114810b0102147409c8e3d045e134453b852707ae0d8c5748e0f083e11443b0876512fe1e3c25485a30e7113461eb8b5915da1144266841f088f128c3c78ed4845f016c24b8031011a08a40408e3d1e8e1d1c00f810b0a3a005c61d84470a4e134427b822e89a32ff453b8b9e888f125c60584f7088e0f5c1b18b1b09a2107c1178df90b4225f2605cbfd1c8e045c5cf8d5b1e611e8e018808d082604d45fe8fa50f452ff62098e56967f1c4c0188365003e0284555c01d0a7700c404682290372390a117c4d10a75056e04680310142007c117808501020ee4700815a8e2700c404682290102007c08581b902b630ec1de8713063e084a0adc08d02b526f67868f308e270234018822f010a0fa4040801f00b63aac0b4839d03fe3dd229dc41f137908be00f805b00620234116822f0e2607fc5e7839d0a7529de707873f8e7e3f42537c5ed0ced29ae06a842c94b30d1c4fe403987d200e22abc5110aad26fe2688ec28797047c48d4105820a02345b6805b06da26fc1e549fd845209624dfc1ff073926860a49004922f0d4c27981b48e273dd472042cda03e3c42084c0d302d104161e58031011a1d1c61d82291af20ef41f48081200626841098017001a06e416689bf03d207ec0ff806314b204244fe81050a223d8c7b28c06820b253c58e891717da1c4c0824109842604247838d8e93fb2fcc52d8c051a9e3cc44fe8b2c94b32dbc2888b710aae2d424fec77102321c5408249bf84260c7c801825900ca0b040698169053e3c1c50e49a1987608a468143cb9f1208a41e5453b81da019a1e5cc37006202343a3808507d20ef41e58c5f137e268427388ed07e2326427b8771080a351403881171f6e2e9c29d8ba893430db41af8bf517a22fcc10885110a4e14744d049bf96de2d6c5b88b6b099a14ea48bcdcb17e5235e25784288cd719ac46b45df8c4a18a42ef85e91ff124462708bfc89c7138c5f247a7881a028c05f475b8f4e047c08c8a6e8e4b2c1408e8ba28d173bdc582452d9cb6044a23dc13b193a3c02036cb43023e2e8a001c00300ea01b423d8dcb0a221d5c63d8b430ee631044a7447b80ea000c036851118f6072c2968b5a80db000c03a806d08f602442888c7b173e045c7b18fe11aa62ea223dceff150901b6001807508f63874036811d1eaa29140a38b1c80db024407889570986152c1b6806d0e4a2f9c3458dca8e4b130c2a5836d06be13cc6288dcb0eae1dcc4d68bf70a2218bc488447b80ea000c77f8a8d03973dbc6e5409d8f3e2a92001c00315a60d8404e89171559027600180750a960db423d8c7b1cba2b02001c0750a96000c04e8aac800726fc03a854b06da000c048835f08f6243a001c13114ca2b3c03a854b06da11ec0f88dcb1ec635dc3ad875d15be000c39286f91aa6072c0268017001a33aa4dfc9bf159d02761b6847b013a31ea4dfc9fd14b202744df8aac94b301d42a5836d08f631ea4fec40506de39cc3ab84e50ee62b8474885cd15bd26fe56080750a960db477c8ae108f6401a4d7c1dd03c20a7a4d1c21903d22562339c2d71e49029622d813305ae02a4089866b0ce6005c0528d0b042925ce08e8c8492c735946e249619cfe030a4acc25b03520972246c455026212324abc12f068e06d24aac3cd1cf1254e1e1849292a30f4456d494f8a5a2e7a32cc01f012219624a4c1b9042d027604e8ac092770f74383491f8232384a48dc119164923be08f8d18857b071469140cf96ca0474577407b837a034c732407580ea033c15e807b11de2e9a48bc11f1c1923be5f983d320422ffc09a8f8d165a04640388d451d9a1dc433889ad09d6302a03dc07b173e40845d188ef022e397a477c8ef160a245608c8e5e91df286c50e83d302e2007c66e8e3702720c7c2738c9907e210143b78fa5196230ac0b680f51a4a357c8168b9c8ea70bac062407b86c201ec08b813518fa01c46a287711882101c5f3407b83fe01ec1b0852d18fa) (ReplayFast.packedGroup 6 0x12341d78ba497372e6c5428bbb16862f0c7428b9c97872eec5a18b9b150a2ddc0018bd3175208cc673813917860ea41e78ba502ba2c1434580710df61bfc6138bdb8dee3f240814bc397762d0c2118bbb17852f4e5dd8bd30ee235140388bc397861a2a5e9c3d1177630245a14bc397362a145dd8b4316ee000c08b8cd5174a0af67988f650ee61bdc15e4bbb97362a145bb8003143a286c5dd8ba904c233145d380251aed2eee5bb8003011e2eec7fe8ba497770f445cd8a8516ee000c04784cd07e23eec6bc8b9c976b1d7c8184bad81421a2a5cdc7b300062dda5b6c49b17492da62e185bd043214946e84b5987a6291a5a9c23f1d4237523d7c0370f5d2d3e1f38cbe85bb324c7a1415f82be0b7408a4b4580da1e7c3924b419a8a1dc47da4b3f9ec601d259ecc751e1e0ec46d64b298e36050a593c3f31cd634e2118c39504612c8637b87571b8e377258fc5ef0a352c6e2da8dce962f12bc6e94b1381e204bc0d54b0f9be202f24d4c62f13512c2622784c5160f05044f04b0185ca085257ec5b7064a1a52578c00500052bae009800d00d1264662d8ae713212ba6191824295cf1a9c57349918d3e2642573c6ad13a12aae1918f7a94bf091415f8fca8b7309247e645098b72078c28442db88ca0b6a52acc75072e00dc73189f894a3028470b4a4b8042028409584131c8e1d4e3a98f4e948f13341f88e69194928ee2738e831a5928de0108c8b06f218542cc4a359a8a1dc47654a3184020252515c3e70b81289e22a8cfa944b0f84510c037071e25940344a198df63ab22ccc5990a35285e2788d94941b0d9c1b28a07873a1f4a500c4e119a63a1a4fccc751b623cd24f9c3d11d9527c60ef850b0a8927ae09d8d248ea704d405087531c6d1966209865893cb001403a49e187ba107c6e189d293b7077c00e477d8586182436a863c8be715c462644ff8c4213fc3be45e78be6179c20c4909994e23fc484843311f127661b283c71d25275e0428323010526fe32482ce93030f947ca494f804e3cb248fc60b0c79246601e83e5071d24161e98d1c91df007c6214127824e253a3d9c00504010536509814d145623bc001427198561dbc765414d826e09c4525814d025e286a138c13704da09cc3d9414d829a27e4011826d04e6047422780710e02311c062840509b211ca0a6c14d024604da0a6c02306ca09c4139801d004a24141e9813704de04344a78139029a292c03b8a511856131c7384905942627ac477c27104de08a4107447580ae014400e4137826e281c4f5891508ea00bc1e9827104de27e41a88117041e086448c807088eb11d44778f0513ad23be23a8351022e386437d8c2b13c2009c6c48e21027209bc13989f919de294223ac905146d0ff61fe876f1e5d0ff66158c2708f50d46146829104de09cc0868e5b1f1d0bde09d8182826f04dc50341538eaa1be46e44137942609c41398351026e0d940a9803d030b008c00e415382a626fc1fe41539d0a0d940118cb7004a09bc51a8153123e27ca09bc351142609bc09b82711302297c1e8826f1c6e40344fc4137800a09bc4778a27144a054c270811f1d0e27c4380844f0e46311c23a84730cbe101451289d905060a44137826d01f203040c2813706520bda477c8ef14950d461a889bd13f126fe138826f130125fe64181190002384a1fec00513ca0ff44ed435192fe0d441e78e88930308cc66c497f84de38da1a8ca1304e20d4450b497d84e209cc1b38dae920b0d9c01b8904830f00c40c3494f88b63e3a482c01f196d1e8e05f82bb01891e0e2098d13078e04d422a8e331d3a124c282866a85b7028416d87828f17057480745439a8a1dc47a045098a12150a3aec7010e46060c09c900e89972fa42658bf08e0b08a4046415b800a0ff40ad8a7a8a77104c29d415b87fa056c38283fd02162d620adc15b07fa1d743c58b430452404406787b68f1708a45a18a0714161cfa3aec3fd16b514ee0508cdd025638d4658415b87fa056c29d87059d1a2dba29dc15b005a0ff429d8b4904521c143ae87570df21dcc0248d0d03d2402c5b9470586e207142ac453b96860ff629d815b07ae001454283fd0e091dd6114873e8e8f0014651473f804604d46ab84131a260f1c2b985150a2e15ec6a6825b09260bc433580a3018919ce1dd84928a773a140ad44d18c423bea223c3491f9d0ebe39f8c9e86a308a416b820e845f0f5c20f8c9f0d021d943c784a082b7056c5ad894f1a6d056e0028a8c82a7057408a412d81421e0a085c1f11b7d04161d78c9e811b116c0968672800b00c40468747000a34ec0828a3b148e0f340858a0d1c0a295420f84cd0452020409c814902a62802085c005020a1d1c5238d3b14760f341a880710232288402d8a00820b001469d8a39000a042c702810514a5054e2288446821700140858d3b1471042e0828005052e0a74018808d187608a41de83e9010205a47838a18820b042c53b8031011a04147a38a5b0009042e5228004820b00140828a2e800b04140188747000a042c0c38a308217054c117815b000a02343a384d11d8a042c71f8bda82171d1c0468ec516a600c40108edf0ee235140388119162e08a429d810a89a304140468747095108be0ad8005020a02343a3822f095335e45da422f9d8a2f4a0adce3f000a1d1c603815b09521d1c11783811c7e))) (q (ReplayFast.packedGroup 6 0x2dc177849307660154339893905c63344470858b174e239610988e3862e0772470c20905c62e7410946d584120bc446381a7016e0bbc02a88d10ce624e427d86c50dae0ce436a88d30c5239f4031858491a7082413d80a701660b8c17882bb04da06ec3d78a6b0805015610480b705e20bbc49c82e31d6a015224ec00506b9015615d820905e20bbc46381a7016e015431589bb01660b8c4688939093a234c53584fb006e0ce447e48d3834e13b4470449d8576082402a862b01660b8c468826d066a3f9c6af8bb480ab082446882f105de231c05b867305c6015431388e3076a127400288d31392130224ec2bb118e189414d82970c521272471c2bb04120bc446380b705de0154312829b052e18a4249845511a6127624e8205085a2842469c1a7069213ea02ac20905c6231c0d388d306360bbc46882bb0d8a0d741368bcf1abe2e7c17880b713d219cc02a82bb04da357c713839d06ce23e41c948d3841209ec46948e197760d7202ac0551769234e10482f105de02dc468893905c60aec13688c901662eec0ddc36b04da3f9c6af81bb0039234646388cf834e3852464cd4d0805231e10482ef05e202dc247449b9fb2126a460c097009e02223d2c8bb0f4a230408f8aec918304743d2449b8c4a18ac24d89f514ae230446148bf85363e5a116c22d117d230646388cf01fe230435588c8919f239435588e0918f233c35588d29187231c47180ff11a122ee45d81c5118523f60ee8212897712ec484449d834e1b5c1ae42d186160b42189c49d0626378a400c801003914c61dc853091972324465869f118d154e2a989308ce70ec433948d5899a32ca235c8d508d611bc4cf48d5932a11b44cc422d822e08b447e48cd87620ed425e449b91fe126c46a84991199126e24d849d12052f960c7831902d12f4e18b81e11fcd2f265da8fe69393063c4e44bbb862e084a5dac225037207cc10b4bad80820f8c7df4bab93ca2f225d4c075159129ce0ad8a7292a7084c49cc3b712a524be1d8838e921b2f3c71348ff921a23fc24f88ce925b18f436586d5091d11a6496893908d224ba4e4c31913912e9e02989c69747124c27e4403880619742fa4b9f8c4e0c6c7f34b9d862e18a40f18fe6939314b40b249c7834e03e249bc05f183524964e388ac8aa724942a989368a5b14b408648f983be23e24e3c553105110b621689c9138d23e60f28b9a845b11bc23688f8807700ec1168080921710c43eb48bf91fa230423488be91fb232447e846b12152e6e0598f3c83ab07640ea4b9983ae01fc5744b698f6a2d1673489d2944b3d8476f4965944a25920afc42502be1eba5a1c43908e52d063b986f71e51217e0f8885e949705045254b1b8402025a58bc09f1c2d24ee09f893a948300bc5208d8c960b00bc1ec8b6895cf08ac67441d583aa00724e2c6530d25087e62a821e92ef0edc745438987122dba4bac0d3096205a2216c42d12ea15344bb442d8aa615444e243898a222d2206fcc69003a0e2406f842c95830a4c142820287fb0f4c1fe45fd990235142fe877107dd169e1f085a69557370424a4a8596823ab252ac59713b1292e2668e74948f046452341099d2e0422523cc850df63bb2186c741061929067348ed68bfb2ed437d446588ca118c6b6433383ae2aaa198c3251bb509fe199827f066105ae2fe816b1c9d26464c88c5b15ce264a4b2c037072e00846dd806918ba25947fb4a358042295250ece211cee3cc250dc03d18be3f6c04c49bf80420e5c01b806a932319fc4c84981878e292a3dec4e10f791e2669d89808ed702843b5430d861a26fa392c45d1c65061e0c38ec481c300cc070467d8b2e3d5a2d9c3e91f35100606e8b1681b30364200453b829a2902295c1350b650e1e1ed8386841308245cf44bf9a5e3a1a138c40f1ad908265cd8b99041214ac54283971aae2e6c5cc852b150a09c43928071174635143b88271097e2d0a295c2711686139c1fc82711686039c273804517362e643b88d450a562e8c6dc807115821a2c011853a8a5709c480f8b42894b35147434271894a2e8c2958ba5079e09c458282df946a3ab2138c67d150a14ac5d283cf041209c45bb8789158234744a78219027236941e18e4917362e6401180a104122ddc3c48ac106ca0b7c00e47898292023c49042df894a2e8c2958ba5098e02840918b9b1732008c33e8a8504e2287450d894f1b7204e40718da51c120b7c0de8de884e314ac5d283cf094a09c45d1467d84122e6c5cc8397006e33c40488b768a5712945d18b45168201c2252cb9b173212945138ba4894b13347d48a47158234ac5cd8b9904123ea45238ac1007a0f9439d83cf18be248433e8139160a114429584a3094a0e5420d867f1a260e4c58d87891829291e6158b9b17320f1c1048b77148e2a142d58bc31609291e010803701223d1c52a420984121edc5ce420997362e645dd8a8504121c9608b8bad1c8e01b2104cb9b17322eec5428021022e2e741e68bd30e4a0f1c6ab80f108260e6c3d380c1091a02fc7d28ba70c7e08245d2801114ee13cc5238ba917562b04662862f011617644894bd3973a2eec54283cd0f3e2e945238cdb15812eee5ce83cd1d0a2d0c5dd8bd317463b2c3cf876f1f8e2e925e9cb9b17322f0e22d80230826337462c81911b312eee7428b4317362e6439283c70826) (q (ReplayFast.packedGroup 6 0xaec02881bb009e02cc05b861704120b8c2b980570a0e0b1202bc2bb04120b8c02881bb041d014e32e8cf880a30aec02780a7016602dc02880590c2e0824171826d00ae0cd402e80530b1a40a47f381d91abe276a029c20905c60aec17882ef009e185c02c80fb00a202dc05980a700ae00144e4805300be09740f9848f003607743158fd91211017610482e30576013c053861700b2014405b80b300ae017402980630a0e146a031c2e303e5017619a861704da017414d8035121a094428d85030a0e079a02ec61707963f9a02bc35d06320c6c18b81d900ae16645dd405785260a5c02b805307360074283852080af1634281852106f20ec41db88c10b860abc6a44051809e185c10482e30576015c02e806300a207d405b80a703aa0de41af856303fe0d74290831904120bbc17880fb016e123c5cf80590bde0cfc25d41d580a2015c1d983b7003a2eec283835d03fe146a07dc04f0c2e082417782e305e20aec0d380b701f60c3411680b3014e0754467805d00a22e8c1db8bbb076600741ae85071872146a0fac29303ea0d720eac04f061a029c05982bb045a02dc30b8209077e0ed40ea83790a4217a42838fe708ea0cd4560430d861a069c07d84fc825b1184096430d8576069c07d830d037602dc10482ef05c60bc44a9430d81f6069c05b804f0c2e082417782f105760c344e3805309fa13ec49c867308aa3a74290836b0a0e2e6a1e5c5e92052146a186c1a701f6013c30b805909fa355c65a835e858b084c29083b706f1094618b824b06b906ee18b824d06b903ee18681bb0d8a1b5c34e80b700b2082417182f1058a09443d587410f7603ec23789d10796261a07dc9b9130a192474c8cc105a203ec24b8be512950b164e6846f1369094618681bb0dae082405b82f105760944162846f12d208b44cb42c58dae25ec11689aa84a3082417881a7016e1b5c234830d03761b1419c869d057603e478b8551058a11bc4cb825113650b1636286d704120ce434e81a7016e0bc416289b688d317ec2fb89b6861b1b1436b820906721a7417782e31256251c405830d125217142d289410c5223e47f3430d84120bbc34e86d705760bc417180590d8a24ac4a18947128a0c343d585f7173a11a4493822d126911a676d8f1687970824178864905a23a6466080fb092e2f944a642c584120bc415d85fb1e2e15444d589cb01f2094602982c4845b018c4e341bb84120ce41a482e30166029c0dd81e1141e3f9a0ddc2090d8a0ce40d380b7009e185c15d84ed01f206ec2f4851b1a5214820ddc20905e20bbc3398939014e02cc0278617057609b40dd8d4d11a6146a02cc209014e02cc31282e300b237c20eec31717a607720ecc36506d61482067c31b0d7e0d72027c0b7009d01fe235846880b30ce424e40558796033a027c22d009e016410482e30576015405980a700fe017412881d880ff0df417782e30aa601fc0f08b930b16163c2ef8b9d1fce33a419c85d480ff0b8c136833504ae161452d849c80ab068c24d81a300aa082417782e3014e1e94793812d13920f0c03f8212845b0aec11681a701f2016410482ef0a6e08b40d3804f00aa0b8c15d826d0166029c36a89c91e4e22f43d2c11f019d1b56002803100d213f419c86d70b0a30d410280850772075224dc05504120bbc1718b650936046418c8f27164914de02c804f11e6082402a853709360ce4601453780b2082417888f50d3e126c18d88f6845b082417782f1045a013c02c805504120bbc17888ed117a23d429b83190937015410482e3149e126a29bc2ef05c63c9c17782e3164a04644618b650d560d1c1a58b96809f01640278c1b0a6d013e306805904120aec31f863d0a6e0ce436986bf00ba013c16285888a6f18343128209057609b431f863d06960ce407c8fe703f2389a02cc20905c60aec02c86250c1a18f419c849b8166126c7f3449d83c23f9a24dc0a703c108fe1e98b26840708045be4059847e126c101849d00b2014c02a820905c62e3c19a80a7149e2f2224ec05504120aec07c8347171d126e02a81a709f9080e49b820905de0bc411641e1893a06e40f0820e83b3080c0ec849c88072e7c24d8fe6847f24dc02a820905c60aec1a580f90166029c0318053080608fc24e8b9e847f0bbc19c834906960b8c178822d047d142e09682db1bd112760dc81f383e6085211fcb37093a3f9c36c85370ba608fc2854537873603dc100850b8a5a246c45d449d845a293a216c22d141d100e10482ef05760d2c05980a70672015417186c50dae100c162842d093a0eec1df850b14b60772285c0850a5a1e9224ec20908060b1421682ef00aa0b8c09687a4858b082413d80a701660b8c178826d0c523f9c0ef82c503e6197467c88f88807082413d80a701660b8c178826d0b0e39f47f3853703be0b140f98403137623e2162c3bf0039015610482ef05c60bc415d826d118e02dc49c88d100aa12741df845708b211542f882c50166029c13d892d0daa1b5c19c858500c62e9c2c38e7d003a142c46445858b1e30842c246d5918e069c24e845509f5127610482e3025a082417888c7034e02dc177849307662344339893905c60aec36a84ed0166029c24e8cd111c2014447248e18576231c0d388d10daa13b4470849d863212740b248e184120aec46386d5014e02cc2768df105e2) (ReplayFast.packedGroup 6 0x203c24986ad101a05ac58748ef886a222a230c8ad11621a7c45741a384120f0400d8b01128e11841a38943001e00541dc8019017a068c078818f010623ba4a3c3c1003624b24a2c1cb001e006405e80c5034e05ac45d44618782006c108894308c2092c3ef431787820ee418b902e8a6f006c6a944618782006c29b846106b914de1ad82b7058214da4a1c36501ed2506258873292730f0400d824d849a0842492c925113d0b9e1b2835e84a3072c1e0801b0422085412885b705ce0b0c498493780362c0229bc53705ca1922498c931126e227434f889a926f1a9435588b6926322cc45a86a1113124b617182148a1b205c403884f0a1a1fc2495c36506ce0e7a494c1c3108516d61b583670b6a304a493c1c3038a2102486c90d0ae615c4463491b923622dc354889a92371abc351889c921b23042bb887691c7238c45986b1113524262198888816718440594903916a1a8c45948ff8396238c35686a30a6622d247ec1cb10d2219c34f86ab10d614cc42e48f986ae23d6173821491df02543ef481f8392207a472c43310b1238e35686af11312386219885a810b02140c9808891af0f0479f48d39146071c41648d1895a109a467c6270c9633e2298ca5f189e14c22e3c3c10772170c15f81bb0b8d22a645488729193017c06148ab86ca0d9c03083a0905f21e443d869f10f9035606a882e90432084416451f86d60d94304851e9153153443c486390c622aa415c1c31079208641086ad1055218e45486ad10c5231e42b88790d5a21ea461c1c71085230645788ad0d5a219245dc897115e1aac45644b991621a8c45741cb897222ec0e58bf7153e3a145b948bd827e30b245dc36717c512e65cb8367097200141b28003176d12e65cb8af106ca072c1df83b9169a2ef41e684e707e21dbc6158b97000a2b247298d2513d62f1409c8b110972337427e483990f220de21b886e90131fac22188788ff70da41b387e1088610dc3e18ee30fad1e9600d800f002a00644c6477f98f227aa176c2ed04291b560e288228c930f0432445578876216a0e5cb97039601cc00185568bfb17f403841cb972e155c0e5836506ce02440478a6917522b340168d768aaf0d945e641cb86ca2f343d2877f172e0d94007801506ce1fec36a8f93000a2eac0f481cb15c6155c56647fb972e005466280028f4b2e5c00780150ea607fc6fd477f86ce0d943bf854b140d1dfe1b38bd5172e0d941b4801513ca01d41cf8e7b1f862fc23a9c36506ce0e7c3e9471386ce0d941ce46d586ca3e62359c86f13761faa34bc881110a1a161b48367088610dc3f68ee310fd19ee1b2800f06d200640788f2a8bdf09b42f78fc51cb10b2e01b82ca899f0edc51b441188aa0d94208840b099d19962f28a6e8c93006c10a45fb81823f7405e44b9897226b22f7c36b1ae10e0e11483828bdb327c80b87668bbf0e546da45c58c96181c35986768b870afc1298c888b3f1a7c32286648b33068c67a458f8ca219ea260cb3709b22cd206ac8390d5a20da069c0d501a6130213fcc6704fd163606583050de1162e06e88d68b0b39b409087190e89158e01f8392879703fc1e545539c520222152c2a504ed143607f850c8aa31fec3fe81c7101115060d18c328a6f006400780bc8a1b032c1e541e38c52078c14f450b8ae60e72283c5bd03c6170a267c59b1a4d12ee4f8854506d6007224ecf8d0411126e2798cf6891f0f1c79a840b082231d401b839700420eec22c838b12fa398c2fa44838b621b7223ccc4d0c72350a1c7d0231b250e2e315862907150dde1e3845708b235b41bb841107760f0c6a685350a1a004c1c744758efe01da235c289050a05b2234c023078e104c3a9420b86ca082a230c315062e085a174c2e9042910b630884188807074c2d2868487970c2c643814307571c743a24383811e35540a4801101010cfe22a8ea88067172c0ff80911ac200ca19cc037073201aa19ac02112c90c360118da5076a11941bd42f1847a286a0c3c76f1db9022e045818685df1afc34a42c58c8e0b4215dc9e71a76280a157c2d7042a06f4285429b93ae05a2139c0410a820e3a12ec3cd083e1334251422f9d023a541f9823f03d607b43b78c2b00ee0c3c0658d5c845b08a40fcd01100d907d620780be83e70b8c12c41dd890611e20eac229040105ae3058f4880cf0ffc19f4035883e0eb41d584cd0e261e3c250859f1dbe39a41c1403380ce00d40198fd680cf019c03481f9185103ee267822e81f30d4c50b40b388fe1062053c39b00dd01fe01e83e51f71018e1f484ef02aa338a02ec26d04e623ba02cc2a702d5015e25a832701ba1a5c2f6842e80a31d4400483951b6a0edc2ca837906f60ffc6b6404f861e032c37840318062306c01882bb01f208241a58337031e03ec17782e305e202cc0538f2703c2100a018c0f10412014419c834901f60164027861705c60bc415d826d03b2015c00980350062357c5cf85e90db2146c2e48243041d015e02b804f0576029c05980b701f608240288e2b0692185c17782e305e2018c21688e300b9018e02b804f014e02cc00e80fb0412014402c82e305e2018c36c81e1173d018e2ba857315d5015e05380b3016e082402880fb00be38ac19c82ef05e2015c7f3807f149d015e17181e080a3013c30b820905c60aec02881bb00ae01762cc821280af))))) (q (q (q (ReplayFast.packedGroup 6 0x72c066867f0d460ba425c880b10f5033606688b7039605ec47183291166070c45188c70b72223c460836506ce10ec219839d0fee221c2c080b71042071c42341c383960ca40bd88c702f6072c194820b118105ee066817b10f615dc389417b819a05ec457416b801e00640b5891f05da32420bdc0cd02f615f443d417b819a31ac43d896f11a6211a0bcc57d0c7103360e586af048605e4066891b0cee2bf42f0863b038503360bc817b04860cac1af8305101616d443e85b915fa178432186571e9218ec411886d10e61fac437884d10ea0aa40e885ff019a188c1fd826706021772182c35f060a227a1afc1cb0c123d2418184b911061fcc2dc88ee82f305ec12181cb02f20d7c19583ab080212e4405887c88030f041dc83670b72250429986b70c8610542008c530606170220ac3b90e26202c2b58f3a8803167443b882310da21cc437884d0b6217fc1fd826709fe21d21d5c96f10fa1adc2f0863b10ed0d7e0e586af0755070e1af81c282f3090c0e586af02f20eae33b8f130756070e0e1830311250eae0e5867706bf15f443841c3904a31ac33c4179848605e4789824302f20c0c40586d5104e070c6f8884086570d941b4860b05da251c20c43038ae2147a0bcc24303960dac1b484b9106a20642dc83031116188c182889f18ae18244148f4918c60aa40e787f310a205e4133858d18c90c1643b896f105237c446142ed86ca0da424087e6859f0dac1b3887518e2208a124c71d0e55090e0e586ad06520bb20e6c65715fa235a0a2c1450b6216dc43181d301a905160e681cb11820dac1b3854910c6074c0e880d510420c947228249092e090c039814507560b3a0bdc1cb0d5a0ca40078019022e105446088e305d2043c18280bd0fea382405f835f02f6214c180832b10360c9c258895d08010cae1b2836901fe16142338418860b045c0e5841511c60ba408786ad0e9e206c0ba8785060a02dc42282a304ee1cbc3a6832a8f0b05d408b800f00320314442835f08de214c18086f181fe161220ac117001e006420a816b1be2031220ac117001e0064587440190c61bc431081170396238c174810f06522304356836b06d2119c20a8c6310a6099c1808785016e1fd4155817b0b0a03fc40d88ff080216dc44680d5019a074c387874318c11e1608b800f0032211405e82a304ee1cb43a082c510361d3e193819112e91bc631081cb05d2238c19488c10d5a0d941b4841912d618644d28afd108a223406a8265054609dc18181d30e5a1bc4068881b0d6f0c9c79c4675886a21ba0d1c6b710c9022633a81a30112045c0078019018a05ac05e4677915e1abc44b46759be2068a2a8c8110f09093e32b8afd0421068e0d181cb049e0d942a8435f86d60da460f827b18c5043e1df80190226250408742e992061ab435388b6849f093c174835e885b06943e8435f8112045c0d181cb001e00641b380c5017a18447b8835f08fe10b440885c58c4e192c29d8cf8885b216c21b885c86bf022408b800f0032031413ac61106ca0da420c424f8112045c0d181cb001e00644338275049e11fc06282e98c92184c32882eb0ced093e1b28369085a0f0400d8d650112045c0078019049e19d213ac117001e006440886270c9614ec67c8611049f184c062408984ea02241af824f026a39fa127c35f100a09d404481a303960f0400d824f0d5a1a9c17488c10ff222da174c1cb090a0bcc2e2424f86be201413a808903960ba412784850b8b184c3a7881085d30f0400d82e8849f072c1b281a311820f0400d87e116ea093c108435f8346072c1b285c506be1542244c8970d6222b21afc1cb100a17140448275090a12241af883f0d620724422483f9102226422084330fe226ec444481190222274353889890231ac435488b48d6f22c435488968b8b0d7c2e28943118519e60e3883e8b8b19e4789880b10450d7e40282750112072c1af836b06ca12142e28ff111261ac445045c586d60da431286b711261aa42e288a486bf20140e5835f11461ab444f88a1101f21cc405c36506ce15f41ce435f83960d941af81a3121909d613a880583460d9407b88648aa303dc46042758112154413a4803913e210c0e38679905225bc43b45b986d20d9c46845518782006c33c8803058e15442bf85b90421154635b889f0aa2072442148038d6e250c41481c5113d19e60e586ad0cbe068c176c3c1003623043fc890284eb0f0413a80890cf2006c176427584ea072c45986a7116e068c46087fd8782006c3fcc7f90421148630b85208ff30f0400d8afd0cae08523f3c60b08311ade1b583650d6d09d6044836b06ca154413a86b78c1214822a8c3c100360ba473f427584ea228c0e4884684eb0f0400d86071aca19d2044c2750ffa02246f8880c84eb003c00c8275017a022440689671e921824405857f0aa1022604481a30ffe072c35686b10d4e203c40388110d6e184440184410fce13f440381a50f8902260d187ff03960efc1b5836506d200541dc8019128e201440686b10d4e201c408880b08fe189c4d38c230a76200c044810f0ff219ac57d8abb088204ec3f387c5034a2cea402c1a30ffe251c0e5836b06d2189440288070d5220442e2c53b0cd61712402c1a30ffe251c36487e708fe200c1df83b306d20d9c80c8289085610d4402494783960efc1d9800f0032) (q (ReplayFast.packedGroup 6 0x3561f0878281a70f8c4d840a5824e0292067ce231dd5032e3f1805780ae072c06580cf1176034c12b80d481a7072c06580cf117624c402b80d30782006c1ad80e104a20c8410a40e18396032c06780d58036003c00a80190fc21aac4c640cf81aa015c069810f058206ec0678367046e005400d8365073a159c0f3839f00be13ec1b48ee30a7600c43f28627063612c4070829e821f035402b80d30062003c00c810f02420d6c324824d2029048612b87e4821f1ff406ac0cf06ca0d9c1cf80d50fe6033c02f87de81ab035401888b10b723eaa07fc43b0fe5035606588ac819f21dc065805701a6072c06785c3105d033e02b80d3019e208c3e9825719120adc41540cf819620bc0e540cb80ae034c01882c30196202c43e8c8904ae1f4a065c0570586034c01883c1003618f42f088b10636033c61882ee8193249c40f882680af05ec0e580cd01a6219c355885d09f603340e588670d56217402b883b054e0994018886b095a12c442d88130196212c32380c908761fa2065c0d1019a219c30e81cb118200c4435836b06d2195c631832115fa16742d880d510c60c3c0e987110f363a8c21988610c2a2162064c0cd006221ac0e588670d562174256885b0962032405888e481930334409886700ae20ec153860105da1ffa02bc031019a21ac0e5836b06d237c443386ab10ba03fc3ff812118c6015c42d80c90962204c06581730fd202dc47240c9819a0da41b5803110d60484631884b04ce034c6f8886703961aac42e80ff021e18744608145102623f4193874f02ce16742db85b102d21fa403980d510c60324159830903a6088a0a2c36906d600c4066886b0242318c0698df110ce072c355885d01fe1ffc1df83b30272032c0b987e9016e124c27c405786d20dac01880cd10d604846318df110ce072c355885d01fe1ffc1b384ad00ae17c440980cb02e61fa2090c0cd01a637c443381cb0d56217407f83bf076618645d140ff819a00c443580b910b2219c2dc88e081a7033406980ff0242217443281450592215c2be8c8c828b21943f48145087e21620a2c17910ad048607f80cd01a605ac018886b0b72216c2168859086a1fa207fc0d301fe06840b58019001e069c05f40ff80620efc1b483b906ce03fc14a831b06320cdc44e881d097a10bc5b6889081ff048406980ff060600c41e0801b042a063c0e6884903922292090c0ff01a60b0c1ab83c10036085417283c1003624b44a240ff806224e4458833b01a60b0c29b8ea505dd034e0e5812101fe051406986ab0062065c3d2414584ae06a445d40ff8242072c06986ab0c3a00c4066836b06ca0054460886b10ba05143f482b30322212c13380ff11fa062c19384b10d6e06542ce85b70b62172c661810f02de178406a88630a32032418481d310c21c443cd8ea281ff033406981cb0d5621740a287e901fe064601880cd10d61ccc2568556828b072c06986ab019a2174018886b024205c41e0801b0322066c0658c31064104860e580d30d5600c4066819310d621740908733095a216c21d842d0fd104860e580d30d5603340c9885d024206543e84121819a064c0e580d30d56217407fc1710196067c3e840cb819a204c42586470ffe0b4407f87430e8a1cc438c812108de216406587e9016e20ec153827681970c2c1338031019a21ac0e588c10196051411d41938396034c35581710062006c00780150032066408b8197126222ec4c6831b0326150440b87f1039a213c133864706160b142868743092e08ec34c895d0b6e22540e98832832f072c355819902e2065c0d481a70fbe1f1c3f287c3038607343e741c381960c6c3ef82670c8e0c2c16883cb0e86125c11d869912ba16dc3ee81d30f9506660cc81a103521f120ccc01b001e005400c8807033a26320c7c315056e0b8c1ab40d3806203341e0801b10ce22d418d80d3056e063c4968356831f033443381cb05d20ca445d40d3819a219c422832901a6063c15287f4831f072c45d8899019a219c01888b502e2063c0cc881b101a11b40e6885306161bc2069c1cb019a219c01888b5065222ec1e0801b0e5a1d0406987f5031e066440d880d058a093c42940d381c60334433800f00321f840ce80bc806303340e5867f038624c423080310d3e219c0698305065306a43f0430583961a7c1748649062a003c00c835b06ba0b946a842ed85a23a9c3a140d3838603340e580310d3e219c33f846112620f0400d82b701a606ec126821685d3095c3f0424d856e0c54171835881a70adc0e5869f0782006c0b88197034e068440d87f5101a032c0698853062a0b8c126835681a719141b483670796125c24f8427111900c60e581c30cfe24c4066886911660ba41768887006211043fb4031877e0ee40d3803101a613ea176c1c3019a21a40e5867f08c20bb412b87e285db19fc0e581c30a76033443482e90c32014c49882b705da0d72029c3c1077e0a5c18a805285db06a43f142e98386072c33f846105d20bb42c0882e85db072c0e1867f05d90ba60e181cb0cfe0ba4176c713105d0ba6416884705d2071c45142e98386072c33f84610ae620ba121c1a906b9070e6f881cb0386090c0bd877d1005090e45786a1112d070e181880f02f619040e141d190e205ac43641c382f6305c2bf88231be2071c41e417b819a21944058856819b) (ReplayFast.packedGroup 6 0x5bc02f8437113505a622187f681730efc1d980b9092208d2065c05f01960c6c0bc817b02d21b140d385b900ae223c459843b0fed05a60bc816902f6032c18d80590782006c00780190b3205f449680c482fb01640bd83c101960c6c49b859882f3032c02f80590782006c77986bf00ae221c161831b00b205f42a087f7087e226a065c0cb02df01640d4816e8197005402c8195019605a2093c2891a2d032e02f800f0032030c31283c1077e09b43068cf90cba0b8c007801912c102ce1b58367037631cc492406586d20d9c122869702d222642188ee31119017e02c8365001e00641b3801501960194093805f039615440d1857d02f20e8463588c880bf0194065812700be05fc324826f0ca2074202fc01501660054032805900be1b1c0c74127824e01640ce816f82f62c6a093c015001e00640b781c70332189405e81270cce37c20ccc065002a071c0c7c0cb033105be00a805906ca0d9c0c78065019605ba059c05906ca0d9c1d085cf1461019600c8065002a071c00780b3017d01960e68613090a0bcc1e0801b00c907360e68485002a071c007801904ea030a0ebc05906ca0d9c1ce839f00c2161a0e8c6250c0e33e20e6c015001e00640c5c1c70179032e00a836506ce062c0658291050631fc0e389890bce11fc0c941c780b206561b28367031d062e00a805906ca0d9c0c5818f80be0e7a0c5c0190c4e192c093800f0185014e146805282ff093437081ca82fb016412180cc824f0dac1b481d682433064108406980b21b0c12b83c10036063c10a401590ee14ec0908069002a049c35d81c70199049e034812710e1005642b887110fa0054093c879101221c41b3843d10da3dc441b40158d52072c363887b024e1f0437787bf0eda191400d800f002a0064612886d03160cbc0be817f100202c43f5418b85520aac41187eb0afe260a093cdf3024e125c24c8815032a21ba090c06900b204840bd818b06361ae42a0853b0476233a0c5c12100d221c443e88770d9e072c35286cb10f105ee02c824b11ad048643d805702421b0c43b412190f6015c0348871032e20e4369887680d321dc0348823059e076c43c81cd0d3a1b5c36686c110ae21ec43e864503b205ec0c5812110610736034882303b621e429d81cb00ae21ec0e888570d4e21f446786110399076e3688f1282f7015c34e85f706ca0da43df876d02f621b430a841908ce1982090c3070c8a015c34e805906d20d9c6f981210d0507661838645055a015c34e862d00b20da41b388731152076c3d587970f76100c6f986831062048624b859d084e0484437849f10290746366836b06ce31c402c82550352171c2ea406980d221e415881d103b221ec02b86d70d82215c43e83070c8a015c34e85f7065a198c3a641d98c1e07620e8c06910f221cc0e8824f016621ea127c2b100ae1a7436b86c11e32215c43e87b1060e1bbc19641d180d221e40e6c86d02f710cc22086b280d3130c1b483670da2074402b887b0d9230f43f58289085619d202cc7df00d201640e687d280b305ec02c41cd8fbe0d941b3839d001e00541cf88eb137607320d0c36b06ce06820ebc26d0c2617d20b7c19704ea0642032c58f042901663ef806503960164363816e839b1f843ea84330fad019603281d70fa207343ec424d891221920ebc0590c0e075c3ec424582d21a5c4dd843d121108ee308860702d1076e2fc854d0c65075e03287d100b21aa42e287e4839b1ac43f041c78c0e233a0bdc05901670d941b480b28197184446740658fbe01641b5836500ca183c28c85730fa5019603281c50fb501a640587d280cb1f2403287df00b2094c36787d30b02175a032c7c900b20f041b5801b06ce019463886cf11ea14c2032c7c907820ee403481cd00ca16f2034c31700d20afc02c83c100361ae447c406987820dac1dc836704a609142e08c7300cb15bc3e94059819605ec00780150ea6019403487df1376016436881d70afa18fc0e3890b104a19e444941c782f6003c00a875300ca01a43ef80590afa260c3ea405980b21f82057c36506ce159c1ce405980b205ec3a9801b0032003c00a898d00ca26ec21b87d680b305ec00780150ea601944dd80690fbe0d941b3850b073a152c0ed80cb0fc60ac40bd800f002a1d4c03287df0fae1f6c02c81c70f8a02bc3e640598d3a17dc31987ad0eda1b043f2859f08761f543e18059016e1f3211ac36506d2186420c4223991e00c20edc17b0f91069e0d38c3283af1824007801500d201942bb8522839b0f040078015077200641b38507097616f20e4c36b06ca14820e1c6250c4e1b6a07fc0ff111506ee45688a70a9a227a0bdc17b0fbd06860ed856f0a8905a634b8169088210fc44c41698fe205a43fa419183421fbc0c887ec834306840c8843911010686444843f10fd066e36986c30333065c0c9c19903262224221888c83331fc43fa84370fdd065e1df836907720d9c213842b01ba12f20cac36906ce03742174193887610e444c4191886a10c43f8417b82f628320c5c5a5062105be00d800f002a00640b7417b8b021f4a0b7c7fb131905ae0eb8ae8819b033402b88688063015c01888b680bb017475e40538636014a0b4c43d0d09059e099849a81f3173407c414589da0cfa093c6a1062504861238b98821f0f8c13940578cbe015a070c3e30469))) (q (ReplayFast.packedGroup 6 0x3ac45c7409b86da07342fe8117005e0d8c7b98f4503821d54003836f0136366a0e1c1c3172a077c1c0820101920f340ee420183be076e1e68b8f03b613645c883f116ee1dc468081d883cb289c06441df83be0e040f280c91d0a2a020f2c1e516fa289c5c841e583be0ebc54041df83ca2df20edc035079a13641f8876f06c61e320e1c1c316fa076c0ef81e59a522e4a0efca81075e29545c841db879a0e040ed8e030192077627383f10ee212945c741db95020e0474283af12aa03245c88b77171e34047568af88387070c55b41d99da62be20e1c1c316fa165c5ac89d91721075e5ac859713b22a620e1cb8f16b20e045c88f430ee235147568e8703862be20c8c219032230ba0e9c3b508ba35b472841d18086059a0e6c203156d072e09c844b04b9072627080c8838f2b440028a9083871e7c0644165853a0a5c0b28cd083770fac0d1419f87d60f1c0cf41a988b6068a0d3c045194505f60be8a86833f11540d141958b2e067a0becac5000a2df20bdca6502b62a7207acfa5053e03d47ef40c996a22ce40d38005019206541e6817d155a05ec5ac859716d627641158b650b9a2dcc26f8209192a3c1c02a417d800a2ab45b78a4116e1032659c80c90b9606540d3800502f72ab45ac8b6b07ce2b9c104859705ae27645148aef14322d92064c195034e2ce40be80c9155a2d647a28b6b1a8a01c41048d2902f5069e0be8a7a801f003c0ee40df801e037a0d1c00f19c90686007864c833f003c749419d801e166a0cdc00f07890076007801c832b05f459c8195169106663de8b66832f324c756419595e229ea0c9c451160d0646615818f8ede3d0a0c5cc850edd061620384d90eb105fe0098d5282df00b41b1876f00d21dbc0b7875f0c423d420becb5102fa39bc5b7417d82fa2ce45a881370a9605fc5b8818500ea2d24505822b031506160bf8b71030a2d241198a0b026e062e39f8208830b05fc5b883eb02a63d442928c4882a71d840a9876682ff056c5568f451a8a01c4104802d06c61ed42ac876f0ef206fc61586ed1a4a026c07e88dd15dd05f659c8b5102fa1edc5b8806d0cfa01520becb65140a28240ad8aad1e8a05a46a28edd00e22dac036817b88ee01520bcc01712c505a61e683630ee21dbc615875f185e34947a88eb30ab2086c2d0821d01a207b439c878d02d105be01683cd06c61dc43b7877318561d7c37b8c2f1a4a3d44759804903a60c3c06881ed0e1e1cf438d879d0a5e140439c8ed1089e050a0b4c70f089e2ca2093ce390aa5048622a84b681ff39ac76e40cd804e0f4c11740cb82b62d42064c00514e629f205cc00f01420612057c5bb066102260918f2680d309a413586e480cb36cc645406182820f7408e8c2c80bf2dec1008ab480b30ae472c4057801e077c0f2801c80a7003c19289ae8037004400d403189061b8a00dcebb1abd00561cb8eea801f006c007808906ca0da41b380310da2005424b84271f5a2eca00ac00f0112006c01886d107821af41dc801506ca0d9c1ce856b0b7a130c5d98bc117962ee41eb84ed09e20fc45df901f169100c602b801b002a003c04480530afa18d402c80311116225c21c84310fe602dc441405980361894007808906d20d9c2138069032d015e00d801500b20d941b380610b060e8a018c01b002a15dc064401b802a006c05780308037015c00a801b0342229a00dc05f00ae0054032805f001e0f041b5836507720d9c2c38bb30036235c6098b05047a2b1200dc3c106d6006c1b3812080bf0b9c02f40b386961b8a032c561114d017e007836501662f1a02bc525006300c4007836501ee075c00a403180ae00c40e48928806300c402bc20b002900c600a8059105215ec4554019823e22f2007c0570062017c00780cd00ca1b7c02980190c6a070c1b483670a7633e434384270322017c01880cd00a6006431a8369001e01941d983c103860efc1b283b9083214ac104406580a6017c01880cd003218d41e0800f06ca0da41dc836709861af40328405083213b4279801512561ecc2b585bd0ef632641b380b880cb015c00787f3001e220c21a806480d31a1c215829119f1019602f8031019a130c1b48367080e019421384ed002a24ac3d98bd717ce2b4c5a283ee80cb003c4454057838e005200cc00f00be00c406680570db5003e029800f0afa0052007c36506ce00541ce805900be00c406685cf001e2c6c02f8031019a01640cf84f306ca00541b3867b073d003e0328015038e0d940078369003201a420c896b1c120f0400d80cb024604bc6e240cb80be00c406685cf16360162034c367080a017c01880cd0b9e08042e480690dba13cc276877b06ce345405ccb5b17da2f447298ace80d3016402f8031019a173c1df83b30d8212440988b1a80af017c01880cd002a1b8c45681c70b7203fa029c36506ce0e7400a403180a600c402b801502de071c0cd405380be05bc00a80cb001e006405c818b0782017c065816f0062015c02986d90636016400d8ef3003601640ce83c1160201641b38599024e31fc0c9405382de032c02f805907820efc1d9836500360da430582c300a610642488135033a3bcc1aa403180be05a445988af00be032c30580530586189402c853b04ae1b4c67c803106ba088c32b819d00d20bf20b4c05f02de226c1b4836702f2223c771816882f3) (q (ReplayFast.packedGroup 6 0x17ba11dc3c7082108de151827e846b0e541bb422386ea0cd2105c299117d06660cc820b0446138c5ab422f87c600dc0f7810f185201aa0ccc19909962d7a111c4d709922d52105c4eb0f7a134c5b04205863e09020ebc10f03ad07be31585ea822702847c5811283bf1a2427886e083b7270c4e086a71315075e7bd803f1afd0666488819883ab009c50e41cb89c229e20e3c12f1d71070e01e8cc4836f09ec15741a7896a0e4a0d2c11d089e331a0c8c41b094106160f883d31e6e37720bfce89019103fe07f8c4482e704740b9417d8536020a034c01f00d105ee33e814282ef26fc1028289085105d60cb8f4280b303c468984130262196402c80c082e7113c0c24145805e05120b4c1490111054e0ab87a8828b1c2c6f241439d5a3a1c577412d83e2312a07ac09f0039034653f81f11715031e27a81ae816b367c6f740ad9e622a6204dc11d14e101a6050801c806b1a3c5824007806a39bc1e68035000e3a2404d806907020f340038e89019213641f887711a8a3ab40e189ed013b08240a38aa480d30f3401a80071d1201a404dca411e862d643b8876f1a8a30ac3af8ead185e349424a89d301a20c3c29482210492050a034c381079a001c74480c908ce076c54080ad156d001e01a83cd06c602740348a93000a2b4c0178a4116b230045fc859704562d3c60183f709ca1dc43b78c951856354c57382091a4a06dc16b800701fa2c92034c09d01360db401a854b06c60e043da87710eee1dbc3b987791a8a1bac615875f0ec608240388117016a1674063802f1d1e2da4692849503ae01a410c830f0c4604e4068852904421ca43a4870f03de03d4064817702e605d420e863108920ad42ad8605081103d61a3809104be09640d585cd18a208dc47982ad11cd031e0a6854b0702328c08b800513da354c57381bd03720b641698d9f01e902d601a87b50ee23514038811704121dbc3af87770dd60e0405a82811d1e2da410c841f1e3e301c597811903c902d610483c7018e02d431785550a4e2a740028ade818f0e04064817b023200144c08aa4816b02d40028fff153a29dc54c40b595be2b8453b814515b1027604d8b8f013a2a02056ce031729027604e8b950f6a1dbc39d859713b22e445ac8ab707d63e8c0e58e9c813b00d41c08a411d2229dc55b877116ee2e446a28fa11c0a01c457c81190191026e01a87b50ee21dbc3aa875f1b9605f407b8281194a3a3c24a809b1782086429285971455026e54e8b9515e22f2a037c67d0411014e0bf8cc4806b014c1e68035005a054c7dd838507de10e421880c6806b014c1e68eb1013601d44f28381006a03240ad8cad0ee235140388eed00dd00d604d805313ca0f347588a9300a6026c03a89e5070629c454d808f0a76278c13081d5153a3df401a8a9880df29c424e8a950cfa2a0a029c05300de02741e68e8917fd027604d8381019202d45ff8b59025a05a416e8ead013a02b20b4c34701223d0c58989710edd04b65d28f430ee21e7c6a28ead160502d61c080c9013604b40c88169034a02d40d389551d5a0d1c6808aa3011e082a0d3cfff157d02d656b80b5174906965318fff152d06460b483af153505a60028adc825b071c5688ba1016b023c11740ad93be2362037c05300de02d405690211c3e2c941048b5905ae04b45fc40ad81360e0406480ad02d2027604e8f4282d305a41048b591e862a643b88d0102df35140d3416983fe0244104834703220962056c3810192026c0b48a9304122d644aa8bf900e23404592802f079a0d8c1f980ad0ab105a629d81ff00420e6c0488a4f071e082205ac06f00a60f345df80b51e0a027476540b580a601bc5df9021070203240ef8a86813b00bc1e683630ede05bc3af806909a205a2037c053013602d4037809d034a0e041668223019108be1a3820ba00227f20d2c3811d0a0ebc0648fff17f102765698381059a03241d7895515b23ab404e406f80de06940e1c005079a13641f88771041235141149011034f3ab453841a5800a2a4a037cad3079a0e0453284d907360fc43b8806f1a8a3a1c06440bb8a26098205ac09b016a0e04064817d04162b12029c38100a6032405d81a5034e387c7828a9b13022cb20d3ce1f16163104812876e834b026c02980bb0702032456e80051d0a2a6a05dc0530702032405d8f05034a387c1048c410ede30ac69281390e9634a453841a59c3e08247c68b0c8177026c02981370702032405a82091d0a34a453289e30ee902d6742817c80a7014c04d8381178e069c54d800515ba2d645138c0480a7070c04d80530a7608241e38133068e2d646ab80230826344c51385170a2a15cc2bd8a531a9a098c62c8493034a1e9c33540ad8ede1dcc0df8c2b0e2e1ba2029c09b03860e040ef80f7145e08241cf8b59178213bc0298fd31799014e2778133068e14ec05a8145088e3be433885db076e18dc20686df05f602dc05680bb18c606bc0de815100a608420efc09b03fe03dc7b382088067172c29d81ff004240a401941c38136070c0ef8223811e15640f48a590411082e04783af1ffa2f020efc20b03bd00d61e68363099a00d47c883f08417001429d89e304031dd410441df800a2a1a0e1cac51a52289c53283af15b1026e0e1836d070207345bb81df0192026c5408b211f81077e1b681cd1eaa387c7f48b8e8383) (ReplayFast.packedGroup 6 0x1bfc37b87010e4606be0738d2d1a66060a0c2c053017903e60098080817b35ec04ec00717c1012601280bd013a03e452e802707a613647a18db90ee21dbc3b980e501d2351461586f71d5a347403b8049061e07ac11087290e1e186c4ff8147143d03e605e853b034e034c0c28f430ee235141048ead01f1069e0038a391e861dc46a28209028e3ab458a40f98cfa2cb2069c0f907c60e541c580d2821b319442a40f98b960f9c1ca85df0a720e2c212842100a216f4636868f182235b42c4409d804a02f404e89ef01f22b6c76f87711a8a3ab45528147158503e63cf8a85154d02764f684d901f22b6476f87711a8a3ab404e40f98f3e2a94227811d1d5a1e1c6a2865f0ee203e46708ae081a7172c1ca823101a502f60498199004e0f4c23384d91e8636e43b8876f0ee6008c0718d4518561bdc03881431a3a01dc024811700da028410c813903d202f40f9810c83332804556415f96823a42077c0ef169502a62e58539034e16fa012c209150e00940af83d11d122d2451780a91d5a051c58641779e662f1a0afc007176600940af83431795057e5e58ac5178e07c433e8a2d023a2c32012c02507a23a240038b4902a735ec5d940258a7628045a4800704da023c0a98cc3038634fc1308025175e03fc5d84153800e023c25440a99a8a1dc405440ef9e0a2b1a054cf431589022e2ec84f90331015e1f0815f059500c601880ef049d00c604585d301522ddc04585d9049e00dc1f181ef07c632ec29f85b1072e00dc6bf834b004214ec02b89f909e210841da88cd0cd2054c0eb8031058e08ba077ce9f01520e5c010808b0a76174c2ea81dd137e03bc03386290aba06bc63a837d07620ed4165868d18b9019e1cb803719763fdc033817683bf0f840ce41dd8ad215d465d83b118e902a60548b7c82830f3476c40a983ba2e345bb81410116074474f80a90ba907765c681c19f662e3a0a0c14116f905ae1e88ab882832e3404585d902822ddc77c8151880a0dbc3ab87731dae07320a0cb8d039a0f4c0e04111879e0502054c4f3073204cc1258ef9069619c416588f107fe02a417f85650a6a186463186dc817f136c239408b817e093c7258151171a2e3c26f80bf049e022c55b83d303ba3a7c64a811d16ee03c457c9011137e1e7c0b5811083bb0e5c34e8b9313520e5c4b389bf0042077205fcb8d16fa07340038b8507a61ecc50a8a1302a213947af8f5507e210145c7877116ee04c43aa801f01e21ad405f8dcb0f4e09ec00b8b931a1e3a7c18e8338835f14f46a58c29137d05460418151144e2e3c5c6808302a22e5c2788a130f3e03c45bb834b1d5e001c57c8b85023a088c6ad89f3172905460418b97171a38145bb815116fa2adc12e8b8e82a3119c07884f1025e0d2c0d7815702a23abc509801f1c0a077c0038ab11eaa2de20dbc4f1036d097677c83d31a79077e01b83e104ba1ebc37186e103be19bc25a85fb07260bac28e896d041d09761f0801f01e206bc0a887af0c7e030430585fa84a30a4c6eb42239d3e1a2401b84f1072e26fc6bf810f1d36109465c41b7869606da0eec2510bc506de0788f1a82f322e4480843b086a244c48e88fa82830f4c4a8413f9566050457b40b38ece1c34770408397222e341e780b31672001c5c28179036e2a0404c897f15f204fc51d8f05004a2adc1f280830256294209fcb8d09aa04fc0e641b7971a2ce40038b8509aa0f3c29d8223039a2df40398a4715f2116c64c8405025609a20bccb8d01662ce45c883cf03b902ce5cb8b91036e093c5c684cd09e60f3c0bc83f10ee21dbc6a28c2b00e2045c12e80b316ed09765408b8d039a2df46dc894f1462358a0bcc1791c962df20bcc4cd09e60f3c64c84050262007c0788ef91de236644bb8179017d06de5c6853b172e2e445c784c7079e28541f887711a8a01c4756811715f208241a582d70dce0bd41e181b6849f2e340e8c0071709059e09a8b16827f04fc73a40db8cb60be2059c671069613cc36f80b31df204cc1e380db02ce260c22c81d10d3509366dd8037072e008474f824d076209741c6424b87620eec0b34223878e3cd41328c750446025c125824e84df18a41c8426d9a76288a135c66d0be909a61a7876b1f4a05b2082c3d50209099e0038bd684cb0f1c79a840b072e322c30a848f07c60e2c6844263898e13545b2411185ae0494088810d077631a4165425d944208d212cca5119b9034e02880d284af10d402640af8dc602bc370417787623cd202bc397006e008451a83b1071a32ec634805702ee0ffc12a8f0e82ef17c40bb40b389e619c405942558bca2c7a0ccc199120d094e1cd8251137e094c62e82cb1fee0ec42af8e5084a7008479a837d0762365c65d4251806e0e6c2bc856d125e3942089c2d70225093e1cb8021002a0f9406f8918846b317478740db878e036c0b3834b1d5e08d2126ce511d3e088c79a424b878e0e6c01083790816394428b848f1a760f946878e9c81bf3c7406f420b84163752124c9c50d2619540cd419187ca00f434083cf09a61dbc0c883870e7608642928ce7094e0e4a0c8c3e5007a134c1ed86810eee1dbc1c387910e7614942d48393075a06420edc1db04921ac435489ce8493076c4c986a5131d04460928110848b0fac5a941d388be074a019c39b0065082e147820a8487117471842418c2e)))) (q (q (ReplayFast.packedGroup 6 0x99c03b808d800e2b2a03bcf0503c9002e04280250a76002c56989ed00930354104400b804a021429d804900163c145138b7080170234782818f011a11541e383e11a2206742778ccf04763d4c24581171c7601c41bf8d4500161dc41218d0d04d5012660080491e0a2d92024c07707a63b5c740876f03d230ac0248905068e08643d0825b09e2174203bc39504120d1c5268a490f3e2c940b8802707a63b5c740823f0f421dbc0f581ed037e130c6158c95120a01dc07e821d009e0434372408d87c20e541c58395078e0f8411d819d06f21e5400582431ad902160128085000e2b2c046800717b10236266811107ea1dbc6158905043216ac00382670412023458a4085804a14ec04240938c5609ba042c209010a035c04980c11b0e036c072c4cd09ce2daa06dc111192a045c01184131a26248c06d85d109f6241a06dc67106920bec17f867305a609ec13c851b0bd2140c2b140d781ae361c1a380db098604cc08883f30ede30ac2098d131df2313459185d103b6257a06dc133068e04442098d131df2313459185d1019e2b7c56c8ae11ae62b72067c3f50ede30ac01380eb019e268c74040d795a62fe45258b24819f009c23a8db8810b0214060874b11ba023419180d702d903065698bf903aa2d92042c469149e051a03cc26317f1012655e8f33174100960128a81004a012403c8007010a28040644085810a2a1457a40858f3e2e0c74480c1019101e60128049000e2ac40a08007004e3d0c3b8876f1a8a30ac756807916ee409c57a40498092009406d8085019e0f3c1788b7a81bb064466f40db809200945bf83d1019f021402480251d123b2c59987711a8a3ab457980c18e4e2dda042c049004a2abc1e980271e861dbc615807904321dc46a280711d5a045c0798af280930094024808519fa033a042c0cf007a32bc06780851dd608f41f2803d18be339c0c4814f031a05f2042c0cf047a033c1f2803d1a7614ec62f8ce7031202140a7818d02fa2eb47728ca116ee09e40608373081e105c6cf8d090342036a067c0e501fe0e547758099124203740ac8175019d05660cb8fb5022e356a07fc0e502b203fc7da4159872a34ec29d8149061903960b4815902ea0f9401e84670a76026450d892113ae033c01c815f0ba603941fc89070d3a1dc42c584ab1a8a0e4c3278c1503c63444487837311f6180c5bb8279068a237c4748e87046d05660b4815916ed05d6233817482b302640ac408b8ba6020c34e808a82d305a45ca818515f105f60118c6903ea10a20b4c3e5007a37ac0b4820d01710126012804882eb1384260416f9e662e4a024c04902de2804554416f87a63a2459c416b9e0a2ce2024c04902d62a14550416b9dae03fe0ec87708093012407f879f172103fe22684c7079e0f8c29d80ff072a177c1c5841b030e1cec0ba84a281ff2adc01380ff172501260248d0116ed01260248b9081e73c7c5bb40498092131c1fa8c950ede045c6158b771e3e08646fa8ab680930f4c0b540258092009402dc00715150096012804900b603cc0e18a0114f5016e024805b02fa2a7207aca71153226f453d405b804a0124104805b01e703cc104816f039619f407a41cb94ce408453e416f81e6082454e8a6507a605bc54c8edd0ede25cc33e8a7082df13643cf816e81eb299453d83fd14e103ce29d820901e611dc0be40f38412119c07a81cb03c207bc3ad80f283df0e54011812905b61b9c75b83bb08c60dec1c58d6c83c305f407a82090b3a0b5c0118129014240443738f2703c2089c1dd83c308d605b47bd8c0f042903d607a8208818f051c06386e681eb03d40bec3d109b205be1fa816f0ee103d616b81472022022423e89d481e70f4464a40c787760e2a024c0250092031c07981f301e6031c07a8f151af60f4474482df15dd03d607980c71af60f442ce900f00460f9401e817d1dd60e4c1ca851d1e9a03d20bec46711aa03740cb8117192905661f2803d13ae2484011809f003a05640be80dd03dd0566094815883e70f442ce8467201e35ec76587711a8a01c408b8ae502b305641f2803d19aa02e40cb81ef9dd60e4c1ca851c832f008c491840f0851063e7998b6e82eb04e4186415f881e1c92063c0c70411039627e85d1120d031e06383d102be031c072415f9d122ab2072c3d1031e30ac68e821905ba07ca063c0c707a2057c7998a5b1e861dc40a38d451d5a2cb2063c0f3072a0f440af80c7032e05d407284d9192a047459885cf09e2266a072c02702e20f4426f8e4d192a1dbc08e8c2b13f627dc68e807704360874637823f03da03945b140c7804e0d1c2338497098e3b7464a876f022e30ac68e8077043204e4637823f03d2038c80580c682eb05d459541979a02294c0a3415f93da3b2c3b881471a8a3ab455240f38a7603cc0f7412581ce057a079c3d102fe08240cb8007024a0d1c04789a1029240ac79380f307760b5451c820a83df0f4474480c9000e06960d38aca832f001c58a8185832e3a42024c049034a06145008b70834b00940d28048839313840f7418381ce060c0d7c71f0e421c545ed41a5846606140e481f30dfe1c047c086f70e46339c09c8c0d03f213642338055044206940d7822383e22dba110c1af15dd07e6673815d16d6138408f81ae83e7119c03881f90285072606481c9046607be08f8e8703bb) (q (ReplayFast.packedGroup 6 0x2941b6816b03990296005804d06da054402680791df22dda041c6890b9216f202fc3d3079e017a03cc04d0382002a026c08300f2002c29d804d014a001c05d8bd912fe033458a40bb8a76002c03c8083009a029405d80bd12fe3d9410487050a222cb205ec00b180a14447b18c7b180e04645d2867d165502ee15e834301b602ec0b880e481770fc43b88ba51a8a1c147768b2a814b029405d800717b228945ee40bb814a032405d800717b21e4c58a845117c23e9c098808f06da0d841cf8edf099a1dc4476820904521ce427988db0b462c8c47b40a59af62dac0528451019a2bba052cb6b079e03941f88c990ee21dbc3b9900f0eaa1cec37b813906e2128c0e28256809b01340418079014a3e140038229162a046405e80c117c102f60038f85162a150c77640a9884219ac17f40a58106403c0b181391a7601e47c2804d001614ec05280a9017a2cbc08c80d6817b0f440738ee9181102a609a822907d211546a981a3002e00340dc812704f20d043d1848705fd0296041900f027201340b8868b01ad01360418079001614ec10480a501920db40268b71013201fc6648b6e809b0294064900f02c2058c1148135000e01cc15d845507a23d8c5b78c1120162dcc6868f691a2a1dcc0e2850f080a1bdc0268e110e4a038c33586b5092609e46668e38814b11540478ca902aa3b9c27785b30262028c01c8e7b01b206c463f800917a60312051c08f1ef9027e8048cde8107000c005402587a639d477780251b0501e60058083000608cc03c8053013e07247c18b6a813f020c005800300f2014c119809f0016020c03c800300a6028c119836d19ce057402a8c7b0f720e22051c0030466026404fc1c9019101e6003800317ae070c04f8079079e2fe204fc003000e2f5c0e18b650466339c0ae8055018102661f58233007a02a467340838106002c04c8f7f017a1ee45b84099800e30045eb83d1013201e45b2878b01d502660038d7b17ad020e005808301323d5404f87b91559027e75881110f3e05cc553409980ea3bfc56a4083967e002a012c43f1caa1c22005c00b1502002c0128b7c8087037404140258016028c012809f03a20f1c606803d0b2e08f465581bb1a6a026402185d901c1027e01280a30016074404f8d87040e008c052409f9b0e00f41f284551d3a286c28483930826344c51385050132027c49040a58ba62e4c041862f03e21a7423c89788147002c55b80250016001c5c28d8702dd02760998f52804b002c0128b8e8017002c543800b00b6002c012853b1526028c052853b0466339c0e180d314f6104c04e8a71023201c46a287711dbe335c54c8a9f13b204842c9809e814b2a4c0528a65013a29c448a8a7a814b2a4c0698d1304aa0f8c05240a38a76002c0128a930146033c04e80f4819f027454e89e314f60f4407984228147028c6bd8a648147028c04e80cf153a29ec5388a991d2204640c540cf813a01cc1f0845502ca035454e868b1e41028e5138bc30826082477c901b0e762a745388a99153e133449e409d82560962005c0a3000e2ecc04e80a3001608cc0e18b4901820464104867d1619028e005809d0466001c0128053014603245eb80c1023208242348b148183139c0ee8070814714ec012800b013a014c1198ce70272030405183cf17f22dac06b8119041211a459540a38466339c06080e507e21dc46a2807100de045c02a868b1a7600f4011841302ce385c49182050632028c772866b05f5030609c8d3b181a057406783a901de067c06040f381aa1a2a06bc0e701ad030602a80c1164903be5778b6501aa1a2c1118cc6819f033c0cf80eb80aa108a067c19f16c903062738182813b02740038bb3013a2b1404e81770686002a04ec0070016009404e80c101923c1456540c1804a002c04e80071596002c012809d04ce001c52a8bd91dbe1dbc61585ab17862c5204ec53b01a602740608aad15ba039c79482090dea19f46a28eed1549030629d809d01a63ccc7828b6e813b14ec069809d07c60f1c0d18457014b08ac2cb8c9b15ce084400980170046104c68981311f7a1e8c120409d95a63ccc5ff4077878e169a005c0250a76002c03b8bbf014a02740038bb2813b2f2c04e83d107e61dc46a2807116920464067409d9ffe0e9c04e40a5800e2ecc5e58bbf014a03045a48bc1137a033e58680cd8e0a0822060c00704da08a4807816302c2057460880c120162d245868bcd02323b3a060c3d116921a2c21140a5800e054a04ec78912323bac14482871bed01de005807701de2b141e8802714762d2203bc025001601dc52e8ac714660332042c347014901de5628bbf026202141e880f71782133403b80ce810b13bc1e887a100ef0d1c104400b804a14ec005807704ce02140648007013a03040928bdc8183001c51c8200810b328c6ab8d130a2a145c2bd8573000e28e46a68c590452256203bc00b004a14ec03b8d87018235ec06d80e507e21dc46a28071022e0f9401e900f0046104c4918e17010a0e4a06dc3d11fc503061f284551b0e0f1c69d803d0452403c11d819d1a22057404f83930a3a030206bc27d00e1030606a82e1041d027e22a83c7095e122c71d8d12810b344c128809e80ef01dc6bd8bfb00f32d945fc807912fe2c941168c9480ef3b9c807815d18022d9402a83d10845002e01280850016) (ReplayFast.packedGroup 6 0x6dc0584007800e02a2007c15f09e2011446686871ada003a022c39500460de41bd81df04e1005e011812f06f20df41db8d6d05b2084c10a8225044e005c7ea400f872a008c7088d9f06f9001e055800f0a96001c021c075013d003e003800f008a0e9c06e80d11bd9003e003800f00ce025c0018042801f001c06e8064800f003c0038d8700d2022a003c00f078e104c1ef80a5008a03440d6808b091a2f0c003808c814b003c045806580620192007c00f1b0e02b4034c3c7082612345e180b1010a051405d400f801e02b41e3841307be12345e18059818202c442f8084801f02b42ce80bd08260f1c24681311a26392c32c80f1012201641f6857912ae1ad448b83470492130c2e8827b1626146c09c8505001e066c4c8844b00d2278405240dd8006027a06dc77f050102ce0598280800f001c09f40d1800e034206cc0071631035e0038a4281ab001c5fa40cf800e2772066c007148903260038b5c818b001c51f40c1800e2fca05ec007151902ee0038bd08163001c5f640af800e2fda056c00716b502ae0038b8c8153001c5f340a5800e2fc204fc0071771025e0038b468127001c547408d800e2e22045c007166902160038b1c80ff001c5364071800e28f2036c007151101a60038bd480cf001c53a4065800e29fa010c007159d00560988014803b0854083801c802b01746b4400b83720082003c00b000e1ecc0328ab7002a31047aa8ff516ed01960038af10015005600580070f66000c021800a800f00540d9801516fa002c0488007176600dc07b814d04120d1c7b38b1301e233c412f81fb066605e2010c53d044a079a00dc53b003e006a00ac0151402002c010804380622ce200ac021002a002c0218e9f00be2e3a021c1d10043010c032800b000a06640058005002a01944f6853b0412019c010806c80cf002c00280650119006e0488347162604bc0788157003636da032c209002a01940218f430ee235140bd4065801602446ef81a70087002c002801500ca2b4c00380431595019603380150016008403483971d3e0f8c02f8cbb16ca14fc03283b518821dc46a280ad00e101a6003806701922f5c003800b18821dc46a289811fde01c2033c00b0122377c003800b002a14ec0108a3917ae01a40998d5300ce005c0dc8c2919e501e609d8ff280db0e5c6c9806785a62b9a021ce9f00bd005600a800700d90056021800700160054694806680db152c021800b002a017c5f0406980b2002a033c05f17bd010e003806700862e12033c00b002a010c03380c91d221dbc39d8a39000a2b2c048820902660d1c0428b1501e2289c6b4891717b2130c49e8be280cf010c00a83d10016139c64a89811fdd017e1e38a348087002c7258015800e00540058043000a2e04003805f002a002c0218005170d017e1e880150016010c002803102fd010e021801504cd010e00380151402032400581a50061005603680a500ce01a46008bf916ca017c00a804280bf0294034806700bd01b603680a500ce2ce2036c06901b63a22034c067171e02940338b3900160e5c01b83e1071a008405280671976138408f806900da174c78e801d133624d425780ab19ce3054787406d814a019c00583e1026e0e5c01b838d084a047c034805b00d901a60058021072e01a2036c0930f5d01a665d80971b763644510807e80cf02940368b6500da002c03c80a50116002c5fc8137072e00dc04981ff197a020c4de8b2508ca01a407680ad037213dc12980671d9e02a4601406d815e002c00280790222029401b8aad16d6098c03683f50ede25cc577809f00d101b65b5826300160e5c01b809303fe32f404185150a2e04dc64a811700da044c02a40af8016001403c81111d1102a62ae833d015e096a03cc079180201e40528b710016001403c902115bd01e605280a916ca02a4005839707c2029403c8f1d07a2002c26784e7192a01b477e805480f3002c1cb8037000a04dc04981d303fe2b4c65e84e701c602b4038870100f21c8c17b8b24815b01b4373805481530f440058397006e0f8405280a91e3a002c26c8c9500d20152054c13700160e5c01b809309b2325402b8054814b002c1cb803700620244678405f812e017c005409f872e06f478e83b113f1022e01b8397004228d41d88cbb01be0e32041c037072e2cf203fcfe51e1e02c44624079872e00dc049805680bf0934045401580160e5c48c8015006e174c7f2855d046a32f202dc1630472339a012c3e70105002e003802500162a2a026cdbd0285002e02d80250016013453d80ad0ee23514776849d14e10136012805b14f60134549400b80b6082402f8025001614ec03c800300fe0db469d803d1f3e08cc60e8099074e3bac78581d7068204d413c80a880ff000c53d809f0ee235147768f8514e101e6012805b0016017c1048a9309b20db41e4807900060f8402f800b06da00f41198c1d01320e9c03f8eeb096610842c5819b0b5e266a03cca93014a3c5403c40a594f6046c538407980f2047c7aa8a6080b70294012805a814b017c0058d7b0005027e54e8f4114f501e679081cb1529017e0128a80809b1ee4005402580160134012836d00be0fcc3b98b2103990096012804d014a2e5c005836d039a027c59c4025801601345188079014a2e5c277836d039a139401281311ac636e2052c00b009a))) (q (ReplayFast.packedGroup 6 0x2ec06a877b08a200b4020841f01f616446e680af080a3be41a984f30452006c00c8ef08003004400a853b0042001405e828b050e0a1404280a9000202b4009808f069a04c46c080b11d8206ac22884c302723c0c0074001802200840428005017a046477680e70dfe1c0437b8723127e348405d80b10002035404c8003803a0302000c011000a02f40738021010a3bb437f86f7127e02ec69680290056000408c87010e46348469186fb184e1c0c3c88c7b01ae0314150801f19ce04e408186fd030204041d483ad08a613a418087110e7a1e6c3e080030a9e187c2d640158042013400a802f8042021200ac013023a0054058402783d207f40fb804b1942346a012c2891c59008e68980231c2e04d472c80c280430824010867d000d00861048705002100360068010803f08a4008401d9b9607c47d74015889a0072009c011004a008400983e9002a007c22a84ef19523a741e386530d2a0a54665803d085631fc245809d0cc9005600a8ee7040500560098007004a32a4101802100260fa404780391b460052012c01300c6001a010cfff16ee05540098007026619c41a58ef919fe02dc17f401f800e004e65780131a6100762628ebe802b1a540b180148037252410b8ca101f1006670381b0802b0c9404340038006087a008c0030041002674387010e460022003c0030042001c054400d81aa056c05d40078156001c00a800d00223a1c37f86f70e6a02ea00ac0ab0032137408f8015000a02f200cc00701590056073875d1d0d0046002809302b601b2006c0cb0191002626e8d1e800f023c29d8209068e00241048005017a08a405180d9011e0d1c4fe81e90452028c6bd800d0272003c01680070de6012c071895709863c0c058400f9af602ea006c08701020ef472440098292022416a803b019a3de2003c75f001202c2001c00700060352004cc9f0175000e00a8035000601cc008801f015200340188095017a009c3cf8085089e047475686fb0dfe1c043af86f7188e002405d83d9070a1e645a1804680133ab43808c47023a113c29d80cd07ce0e543a8853900a2043c01280af09b61e1c23982090cbe101409780091b4e1a4463685f31195003600f80a9002214ec066801507ce00d400185cb01a602ec00c800d0f3e1bec00740118156030406680150006007c0548011017a006c104401180061e7c09680848013002400881c7007d0036011800d1452145c00e401f806a295400ac015006a000c05880c501ae0f7400f854b005e02ec20f8c9f0bda05143b087650ece038c07480850f021da43c786f90e1a008c5e18c3f1bea253c6cc80a9039e101422684c5009e11c422284a10f5617dc34f8f16805f007c29d803501a602aa00fc0150162030400f80bb193e1d9c37c8e1a803f02ac00a80b1004e00d400f80a900c201bc042401f87c602c41ee83c70352016200ac035000602c405e80cd006200cc00f80bb005e2604042819309860052017c003006a00c4019801f017602c465287670e1a00bc1ee80cd01522c2401b8084803f024400f4037800603c4048853b024601740da81ab09ea04e40a5807d0432367201ac0ab00e60372006c75f1452274c1e1800c8007000c056401f87c600dc1cb8dbb071a020c12a85f0803b0edc2ca85931b3e0dfa00cc595006900362c98d07083602d2001c00d00e6000c055400d803a0064055809f000e035400f800d008602a402f83c70176394c0ca80b08087021400380d508ce13747438043008a1bec38080e3072e019401b8aff188e36ec03584cf01623e7412385e3169e110427e899c801b01cc0064043894a1c7c03c4019803a14ec00380d5013e3a7c05d8d290152387c042811f005e0f640668019185a02c409c81d320560822006c00d0411007604f80bd01ce00742cb84bf0152276449d80b0803b0354003c0070155003616b86e702520f0c1a88215001a0284373901105b604a416b83c308c6089c2968f27042a0a7403d4007800e007407383df00861c1c09c813b19ba0212021c4bf0151007605e801d00aa01cc021405580aa019c0ff853b000e0f7c06680a9023e137474386fb0e0230ac613872308f6021403489bf00ae038c71280b080d33a1c37d8c2b184e11ec04280bb005e349400c81390162045416b820880cf00740604055803a01cc03a809f003a02f469480c0808b02ec70f8084803b01cc001809f008a019c011854b0b3a02f47258397006e01942678f1d017202a402a8085089e3ab437d8c270039019e05e80671302001c05d80a90502404c7434067800e02ec06d808480cb0ec451a404582e2001e039800680830d8c082401581220052005c0410015005e1f48126801f3ab40424007815a02ac06e8007008a0194104800f028e031c1ca8070801f14ec033802707be03040668085072a113c08e80611d5a30b405887010272057c0078c47002e02bc20280be80cf378405e40659bc2082405e81f1145a033408e8068808b011410480bb00ca02f403380cd00d3051c042406786c60f7c227811d1d5a2aac37d8c2b0e6e168468e4065814e0302022c045021602ea022c0bb0a960f7c2ce83630502149c3b08209025e01141d280cf028e01fc04d8e67126616442a38f6a808b0d1c14087650f1e0f7c07880911626255c09c84c30166256c10c859d01220d1c2a5825f0ba2) (q (ReplayFast.packedGroup 3 0x840428003038602b408c8005017a08cc01e8c1d0272002403b80a8800700440008005017a000c04f80bb0162004c056800d1dea067c05440038022001405e8003017636ac02980ac80070354008802f08a2000400280bd013e02ec0038c9f01f61d9c05786f90006173c65140038022001c00684f306a6001405e80bb005a023c066853b00063614008808f000a009c05e4003802200043a3809e8003004400780ad0042021400280bd02323bb438087231a4202c437f86f70e6a02ec69181e9019a000429d822900b6005c0058002801f004400280bd0042021400a80a9019a000429d8013011e1e2412281310162) (ReplayFast.packedGroup 2 0x2ac00880031af600440048007015a001405880030002027c29d8d3b009100160088021010a046400280bd08a2348409e81ae80130044000809f00420214001803d000a02f411981c3183a02b409c8119001202a400580b1004a04242288d210e3e104c38a8e2f0045002e0088001013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23627 : (runProg 6 (evenMask 217) (s23627,get4 s23627 0) p23627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h74 h82 h85 h104 h108 h118
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u18 (R u6 Z1107 6) 18) 22)
  have u30 := (R u22 (R u18 (R u6 Z1112 6) 18) 22)
  have u54 := (R u22 (R u18 (R u6 Z1114 6) 18) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23627 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4152 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1035,Z6288,Z1035,Z1035⟩,⟨(R u121 Z2106 121),(R (R Z7840 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z347 u69 69),Z4596,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1377 27),(R (R (R Z6826 u24 24) u54 54) u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2368,Z3219⟩,⟨⟨(R Z639 u5 5),(R (R Z4879 u8 8) u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1554 27),(R Z7348 u30 30),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u57 Z2499 57),Z3376⟩,⟨⟨(R Z798 u8 8),Z5567,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1765,(R Z7654 u24 24),Z1765,Z1765⟩,Z2692,Z3743⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4272,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1170 u21 21) u24 24),(R Z6528 u30 30),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,Z2207,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4684,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1394,(R Z7056 u24 24),Z1394,Z1394⟩,Z2403,Z3267⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z5033,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1592 91),Z7383,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2592 u82 82) u118 118),Z3471⟩,⟨⟨Z819,(R Z5774 u36 36),Z819,Z819⟩,⟨(R Z1867 u104 104),(R Z7719 u30 30),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2819,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4448,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,(R (R (R Z6618 u54 54) u104 104) u118 118),Z1194,Z1194⟩,(R u44 Z2239 44),(R Z3103 u108 108)⟩,⟨⟨(R u74 Z508 74),(R Z4761 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1426 91),(R (R (R Z7125 u30 30) u54 54) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2434,Z3298⟩,⟨⟨Z739,(R Z5183 u56 56),Z739,Z739⟩,⟨Z1643,(R Z7439 u30 30),Z1643,Z1643⟩,Z2639,Z3589⟩,⟨⟨(R u22 (R u18 Z890 18) 22),(R Z5847 u56 56),(R u22 (R u18 Z890 18) 22),(R u22 (R u18 Z890 18) 22)⟩,⟨(R u101 Z1899 101),(R (R Z7760 u54 54) u118 118),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2855,Z3886⟩⟩,⟨⟨⟨Z186,Z4532,Z186,Z186⟩,⟨Z1252,Z6733,Z1252,Z1252⟩,(R u101 Z2317 101),(R Z3179 u54 54)⟩,⟨⟨Z560,(R Z4842 u8 8),Z560,Z560⟩,⟨Z1496,(R (R Z7171 u54 54) u118 118),Z1496,Z1496⟩,Z2450,Z3315⟩,⟨⟨Z768,(R Z5379 u36 36),Z768,Z768⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7474,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2676,Z3644⟩,⟨⟨(R u91 Z979 91),(R (R Z6018 u54 54) u118 118),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R (R Z7794 u54 54) u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2931 121),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1040,(R (R Z6339 u54 54) u118 118),Z1040,Z1040⟩,⟨(R Z2142 u10 10),(R (R Z7847 u54 54) u118 118),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z352 u69 69),Z4624,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),(R Z6848 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2374,Z3245⟩,⟨⟨Z647,(R Z4886 u8 8),Z647,Z647⟩,⟨(R u27 Z1564 27),Z7353,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2525 121),Z3384⟩,⟨⟨Z805,(R Z5711 u36 36),Z805,Z805⟩,⟨Z1811,(R (R Z7662 u24 24) u104 104),Z1811,Z1811⟩,Z2696,Z3750⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4300 u56 56),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1177 85),(R (R Z6557 u54 54) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2219 u108 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u74 Z489 74),Z4700,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1399 27),(R Z7070 u24 24),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2408,Z3274⟩,⟨⟨(R u74 Z703 74),(R Z5111 u56 56),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1606,Z7388,Z1606,Z1606⟩,Z2604,Z3539⟩,⟨⟨Z823,(R (R Z5783 u36 36) u56 56),Z823,Z823⟩,⟨(R u37 Z1879 37),(R (R (R Z7730 u30 30) u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2830 u56 56),Z3854⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4468,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1234,(R (R Z6661 u54 54) u118 118),Z1234,Z1234⟩,(R u44 (R Z2249 u36 36) 44),(R u57 Z3118 57)⟩,⟨⟨Z512,(R Z4766 u8 8),Z512,Z512⟩,⟨(R u91 Z1430 91),Z7136,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2438,Z3302⟩,⟨⟨Z752,(R Z5198 u36 36),Z752,Z752⟩,⟨Z1647,(R (R Z7450 u54 54) u118 118),Z1647,Z1647⟩,Z2646,Z3613⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R Z5863 u56 56),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,⟨(R (R (R Z1957 u70 70) u104 104) u118 118),Z7765,(R (R (R Z1957 u70 70) u104 104) u118 118),(R (R (R Z1957 u70 70) u104 104) u118 118)⟩,Z2890,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z190,Z4548,Z190,Z190⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6747,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2341,Z3188⟩,⟨⟨(R u44 Z585 44),(R (R Z4855 u8 8) u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1532,(R Z7299 u104 104),Z1532,Z1532⟩,(R u44 Z2454 44),Z3321⟩,⟨⟨Z773,(R Z5386 u56 56),Z773,Z773⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7479,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2680,Z3661⟩,⟨⟨Z989,Z6130,Z989,Z989⟩,⟨(R u101 Z1999 101),(R Z7807 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2936 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z6480 u24 24),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,Z2160,(R u121 Z2978 121)⟩,⟨⟨Z396,Z4648,Z396,Z396⟩,⟨(R u91 Z1385 91),Z6870,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2379,Z3257⟩,⟨⟨(R Z668 u69 69),(R Z4891 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1571 27),Z7361,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u18 Z2557 18),Z3408⟩,⟨⟨Z810,(R Z5748 u56 56),Z810,Z810⟩,⟨Z1815,(R (R (R Z7679 u24 24) u54 54) u118 118),Z1815,Z1815⟩,Z2700,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4384 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,Z6562,Z1183,Z1183⟩,(R u44 Z2224 44),(R u44 Z3072 44)⟩,⟨⟨(R u74 Z498 74),(R Z4720 u56 56),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),(R Z7109 u24 24),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2418,Z3283⟩,⟨⟨(R u74 Z710 74),(R Z5151 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z7396 u54 54) u118 118),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z2618,Z3566⟩,⟨⟨Z827,Z5799,Z827,Z827⟩,⟨(R u101 Z1889 101),Z7737,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2837,Z3864⟩⟩,⟨⟨⟨Z175,(R Z4500 u56 56),Z175,Z175⟩,⟨Z1244,(R (R Z6678 u54 54) u118 118),Z1244,Z1244⟩,(R u37 Z2291 37),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z531 27),(R Z4781 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u30 30),Z7159,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u44 Z2442 44),Z3307⟩,⟨⟨Z757,Z5345,Z757,Z757⟩,⟨Z1651,(R (R Z7458 u54 54) u118 118),Z1651,Z1651⟩,Z2656,Z3620⟩,⟨⟨(R u27 Z945 27),(R Z5871 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1961 37),(R (R (R Z7773 u54 54) u104 104) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z2906 u104 104) u118 118),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R Z4564 u36 36),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6776 u54 54) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2350 u38 38),Z3200⟩,⟨⟨(R u74 Z602 74),(R (R Z4863 u8 8) u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1539,Z7305,Z1539,Z1539⟩,Z2471,Z3341⟩,⟨⟨Z777,(R Z5399 u56 56),Z777,Z777⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R Z7486 u54 54) u118 118),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,Z2684,Z3690⟩,⟨⟨(R u18 Z1005 18),Z6254,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7811 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4240 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R Z6516 u30 30),Z1148,Z1148⟩,(R Z2164 u108 108),(R u121 Z2982 121)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4664,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u91 Z1390 91),(R (R Z6875 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2388,Z3262⟩,⟨⟨(R u6 Z673 6),Z5021,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1585 91),(R Z7372 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2588 u118 118),Z3456⟩,⟨⟨Z815,(R Z5759 u36 36),Z815,Z815⟩,⟨Z1854,(R (R (R Z7694 u30 30) u54 54) u118 118),Z1854,Z1854⟩,(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4416,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1188 85),(R (R Z6592 u54 54) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u44 Z2230 44),(R Z3099 u108 108)⟩,⟨⟨(R u74 Z504 74),(R (R Z4747 u8 8) u56 56),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),(R Z7116 u24 24),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2430,Z3294⟩,⟨⟨Z724,(R Z5155 u36 36),Z724,Z724⟩,⟨Z1636,(R (R (R Z7431 u24 24) u54 54) u118 118),Z1636,Z1636⟩,Z2626,Z3577⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5813 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1894 101),(R (R (R Z7745 u54 54) u104 104) u118 118),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2845,Z3875⟩⟩,⟨⟨⟨Z182,Z4520,Z182,Z182⟩,⟨(R Z1248 u86 86),(R (R Z6690 u54 54) u118 118),(R Z1248 u86 86),(R Z1248 u86 86)⟩,(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨⟨(R u91 Z554 91),(R Z4792 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1482 85),(R (R Z7164 u54 54) u118 118),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u44 Z2446 44),Z3311⟩,⟨⟨Z761,(R Z5375 u36 36),Z761,Z761⟩,⟨Z1655,(R Z7464 u104 104),Z1655,Z1655⟩,(R (R Z2672 u36 36) u56 56),Z3637⟩,⟨⟨(R u91 Z970 91),Z5990,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),(R (R Z7788 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z2911 u104 104) u118 118),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4580 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u74 Z1345 74),Z6788,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2358,(R Z3208 u118 118)⟩,⟨⟨(R Z616 u108 108),(R Z4869 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1549,(R (R (R Z7340 u24 24) u54 54) u118 118),Z1549,Z1549⟩,(R Z2485 u104 104),Z3359⟩,⟨⟨Z783,(R Z5412 u56 56),Z783,Z783⟩,⟨Z1760,(R Z7643 u24 24),Z1760,Z1760⟩,Z2688,Z3696⟩,⟨⟨Z1025,(R (R Z6282 u54 54) u118 118),Z1025,Z1025⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7834 u54 54) u118 118),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 Z2948 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4156,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u82 82),Z6316,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2112,(R (R Z7841 u54 54) u118 118),Z2112,Z2112⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z348 u69 69),(R Z4608 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1378 91),(R Z6833 u30 30),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2369,Z3233⟩,⟨⟨(R Z640 u5 5),(R Z4882 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1558 27),(R Z7349 u30 30),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2516 121),Z3378⟩,⟨⟨(R Z799 u8 8),(R Z5598 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1786 u36 36),(R Z7655 u24 24),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2693,Z3745⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4276 u36 36),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1173 u24 24),Z6536,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2211,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4688,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1395 27),Z7064,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2404,Z3268⟩,⟨⟨(R u74 Z698 74),Z5039,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1596 91),Z7384,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2593 u82 82) u118 118),Z3472⟩,⟨⟨Z820,(R (R Z5775 u36 36) u56 56),Z820,Z820⟩,⟨(R Z1868 u108 108),(R (R (R Z7720 u30 30) u54 54) u118 118),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2821,Z3824⟩⟩,⟨⟨⟨Z139,(R Z4456 u56 56),Z139,Z139⟩,⟨Z1199,(R (R (R Z6619 u54 54) u104 104) u118 118),Z1199,Z1199⟩,(R u44 Z2242 44),Z3105⟩,⟨⟨(R u74 Z509 74),(R Z4762 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1427 91),(R Z7126 u30 30),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2435,Z3299⟩,⟨⟨Z747,(R Z5187 u56 56),Z747,Z747⟩,⟨Z1644,(R (R (R Z7441 u30 30) u54 54) u118 118),Z1644,Z1644⟩,Z2642,Z3593⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z5849 u56 56),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u101 Z1901 101),Z7761,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2856,(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z187,Z4536,Z187,Z187⟩,⟨(R Z1253 u86 86),Z6744,(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u101 Z2320 101),(R (R Z3180 u30 30) u54 54)⟩,⟨⟨Z565,(R Z4846 u8 8),Z565,Z565⟩,⟨Z1527,Z7172,Z1527,Z1527⟩,Z2451,Z3316⟩,⟨⟨Z770,(R Z5381 u36 36),Z770,Z770⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7475,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2677,Z3645⟩,⟨⟨(R u91 Z980 91),(R (R Z6020 u54 54) u118 118),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),(R (R Z7795 u54 54) u118 118),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2932 121),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4176 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u82 82),(R (R Z6340 u54 54) u118 118),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2148,(R (R Z7850 u54 54) u118 118),Z2148,Z2148⟩,(R u121 Z2975 121)⟩,⟨⟨Z384,(R Z4636 u56 56),Z384,Z384⟩,⟨(R u91 Z1382 91),(R (R Z6853 u54 54) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2376,Z3246⟩,⟨⟨Z656,(R Z4887 u8 8),Z656,Z656⟩,⟨(R u27 Z1565 27),Z7358,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2529 121),Z3385⟩,⟨⟨Z807,(R Z5734 u56 56),Z807,Z807⟩,⟨Z1812,(R (R Z7663 u24 24) u104 104),Z1812,Z1812⟩,Z2697,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4304,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1178 85),(R (R Z6558 u54 54) u118 118),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R Z2220 u108 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z492 74),Z4704,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1400 27),(R Z7074 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2412,Z3276⟩,⟨⟨(R u74 Z704 74),(R Z5134 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z7389 u54 54) u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2606,Z3542⟩,⟨⟨Z824,(R (R Z5784 u36 36) u56 56),Z824,Z824⟩,⟨(R u37 Z1880 37),(R (R (R Z7731 u30 30) u54 54) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2831 u56 56),Z3858⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z4472,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1235,(R (R Z6662 u54 54) u118 118),Z1235,Z1235⟩,Z2276,(R u121 Z3132 121)⟩,⟨⟨(R u27 Z518 27),(R Z4767 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,(R (R Z7142 u54 54) u118 118),Z1446,Z1446⟩,Z2439,Z3303⟩,⟨⟨Z753,(R Z5281 u56 56),Z753,Z753⟩,⟨Z1648,Z7451,Z1648,Z1648⟩,Z2647,Z3614⟩,⟨⟨(R u18 (R Z907 u2 2) 18),(R Z5864 u56 56),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨Z1958,(R (R Z7766 u54 54) u118 118),Z1958,Z1958⟩,Z2892,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z191,Z4552,Z191,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6764,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2342,Z3194⟩,⟨⟨(R u74 Z592 74),(R (R Z4860 u8 8) u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1533,Z7302,Z1533,Z1533⟩,Z2455,Z3326⟩,⟨⟨Z774,Z5387,Z774,Z774⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7480 u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2681,Z3663⟩,⟨⟨(R u18 Z992 18),(R (R Z6158 u54 54) u118 118),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z2000 101),(R Z7808 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2938 121),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R (R Z6482 u24 24) u54 54) u118 118),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R u74 Z2161 74),(R u121 Z2979 121)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4652,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u91 Z1387 91),(R (R Z6871 u54 54) u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2380,Z3258⟩,⟨⟨(R Z669 u69 69),(R (R Z4898 u8 8) u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1572 27),Z7364,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2562 u54 54),Z3441⟩,⟨⟨Z811,(R Z5749 u56 56),Z811,Z811⟩,⟨Z1817,(R (R (R Z7682 u24 24) u54 54) u118 118),Z1817,Z1817⟩,(R u101 Z2738 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4396,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,Z6563,Z1184,Z1184⟩,(R u44 Z2226 44),Z3074⟩,⟨⟨(R u74 Z499 74),Z4724,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1404 27),(R (R Z7110 u24 24) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2421,Z3291⟩,⟨⟨Z713,(R Z5152 u36 36),Z713,Z713⟩,⟨(R (R Z1632 u24 24) u30 30),(R Z7424 u24 24),(R (R Z1632 u24 24) u30 30),(R (R Z1632 u24 24) u30 30)⟩,Z2621,Z3572⟩,⟨⟨Z828,(R Z5807 u56 56),Z828,Z828⟩,⟨(R u101 Z1890 101),(R (R Z7738 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2838,Z3866⟩⟩,⟨⟨⟨Z176,Z4504,Z176,Z176⟩,⟨Z1245,(R (R Z6680 u54 54) u118 118),Z1245,Z1245⟩,(R u37 Z2296 37),(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),(R Z4782 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1475 85),(R (R Z7160 u54 54) u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2443,Z3308⟩,⟨⟨Z758,(R Z5348 u56 56),Z758,Z758⟩,⟨Z1652,Z7459,Z1652,Z1652⟩,Z2662,Z3632⟩,⟨⟨(R u27 Z954 27),Z5958,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1962 37),(R Z7774 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z2908 u104 104) u118 118),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z300,(R Z4568 u36 36),Z300,Z300⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6784,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2351 u38 38),Z3203⟩,⟨⟨(R u74 Z603 74),(R (R Z4865 u8 8) u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1545,(R Z7333 u24 24),Z1545,Z1545⟩,Z2477,Z3351⟩,⟨⟨Z778,Z5400,Z778,Z778⟩,⟨Z1749,(R (R Z7487 u54 54) u118 118),Z1749,Z1749⟩,Z2685,Z3691⟩,⟨⟨(R Z1014 u24 24),Z6258,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R Z7812 u54 54) u104 104) u118 118),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2944 121),(R Z4108 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R (R (R Z6522 u30 30) u54 54) u118 118),Z1167,Z1167⟩,Z2170,Z2999⟩,⟨⟨Z406,Z4668,Z406,Z406⟩,⟨(R u91 Z1391 91),(R (R Z6878 u54 54) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2389,Z3263⟩,⟨⟨Z675,Z5022,Z675,Z675⟩,⟨(R u91 Z1586 91),(R Z7373 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2589 u82 82) u118 118),Z3463⟩,⟨⟨Z816,(R (R Z5770 u36 36) u56 56),Z816,Z816⟩,⟨Z1860,(R Z7695 u30 30),Z1860,Z1860⟩,(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1189 85),Z6596,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u44 Z2233 44),Z3100⟩,⟨⟨(R u74 Z505 74),(R Z4752 u8 8),(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1423 91),(R Z7118 u30 30),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2431,Z3295⟩,⟨⟨Z726,Z5158,Z726,Z726⟩,⟨Z1640,(R Z7434 u30 30),Z1640,Z1640⟩,Z2627,Z3578⟩,⟨⟨(R u65 Z872 65),Z5817,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1895 101),(R Z7746 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2850,Z3880⟩⟩,⟨⟨⟨Z183,Z4524,Z183,Z183⟩,⟨(R Z1249 u86 86),(R (R Z6692 u54 54) u118 118),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4816 u8 8) u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,Z7165,Z1483,Z1483⟩,(R u44 Z2447 44),Z3312⟩,⟨⟨Z764,(R Z5376 u36 36),Z764,Z764⟩,⟨Z1656,(R (R (R Z7465 u54 54) u104 104) u118 118),Z1656,Z1656⟩,(R (R Z2673 u36 36) u56 56),Z3639⟩,⟨⟨(R u91 Z971 91),Z5994,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z7789,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2926 57),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4584 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u74 Z1352 74),(R (R Z6790 u54 54) u118 118),(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2365,(R Z3209 u118 118)⟩,⟨⟨Z618,(R (R Z4872 u8 8) u56 56),Z618,Z618⟩,⟨(R Z1550 u86 86),(R Z7343 u30 30),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R Z2486 u104 104) u108 108),Z3372⟩,⟨⟨Z789,(R Z5413 u56 56),Z789,Z789⟩,⟨Z1761,(R Z7647 u24 24),Z1761,Z1761⟩,Z2689,Z3710⟩,⟨⟨Z1032,(R (R Z6283 u54 54) u118 118),Z1032,Z1032⟩,⟨(R u57 Z2067 57),Z7835,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2949 57),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4160,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u82 82),(R (R Z6337 u54 54) u118 118),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2117,(R (R Z7843 u54 54) u118 118),Z2117,Z2117⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z349 u69 69),Z4612,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1379 91),(R (R (R Z6836 u30 30) u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2371,Z3234⟩,⟨⟨(R Z642 u5 5),(R Z4884 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1559 27),(R (R (R Z7350 u30 30) u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2519 121),Z3380⟩,⟨⟨(R Z803 u8 8),(R Z5676 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1787 u36 36),(R (R (R Z7657 u24 24) u54 54) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2694,Z3746⟩⟩,⟨⟨⟨Z88,Z4288,Z88,Z88⟩,⟨(R u85 Z1175 85),Z6546,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2214,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1397 27),(R (R Z7065 u54 54) u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2406,Z3270⟩,⟨⟨Z700,(R Z5078 u36 36),Z700,Z700⟩,⟨(R u91 Z1597 91),(R (R Z7385 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2594,Z3495⟩,⟨⟨Z821,(R Z5776 u36 36),Z821,Z821⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z7724 u30 30) u54 54) u118 118),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2824,Z3830⟩⟩,⟨⟨⟨Z141,Z4460,Z141,Z141⟩,⟨Z1232,(R (R (R Z6620 u54 54) u104 104) u118 118),Z1232,Z1232⟩,(R u44 (R Z2244 u36 36) 44),(R u57 Z3106 57)⟩,⟨⟨(R u74 Z510 74),(R (R Z4764 u8 8) u56 56),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1428 91),(R (R Z7134 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u44 Z2436 44),Z3300⟩,⟨⟨Z749,(R Z5188 u56 56),Z749,Z749⟩,⟨Z1645,Z7444,Z1645,Z1645⟩,Z2644,Z3595⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R Z5853 u56 56),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7762,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2857,(R Z3980 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4540 u56 56),Z188,Z188⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6745 u54 54) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2322 101),(R Z3181 u30 30)⟩,⟨⟨(R u44 Z574 44),(R Z4847 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1529,(R Z7296 u30 30),Z1529,Z1529⟩,(R u44 Z2452 44),Z3317⟩,⟨⟨Z771,Z5382,Z771,Z771⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7476 u54 54) u118 118),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2678,Z3647⟩,⟨⟨(R u91 Z982 91),Z6022,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),(R Z7803 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2933 121),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4180,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1079 85),Z6344,(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u74 Z2150 74),(R u121 Z2976 121)⟩,⟨⟨Z385,Z4640,Z385,Z385⟩,⟨(R u91 Z1383 91),(R (R (R Z6860 u54 54) u104 104) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2377,Z3247⟩,⟨⟨(R Z665 u69 69),(R Z4888 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),(R (R Z7359 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2537,Z3390⟩,⟨⟨Z808,Z5738,Z808,Z808⟩,⟨Z1813,(R (R (R (R Z7664 u24 24) u54 54) u104 104) u118 118),Z1813,Z1813⟩,Z2698,Z3753⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R (R Z6559 u54 54) u118 118),Z1180,Z1180⟩,(R Z2221 u108 108),Z3052⟩,⟨⟨(R u74 Z495 74),(R Z4712 u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),(R (R Z7079 u54 54) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2414,Z3277⟩,⟨⟨Z707,(R Z5148 u36 36),Z707,Z707⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z7392 u54 54) u118 118),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,Z2613,Z3563⟩,⟨⟨Z825,Z5789,Z825,Z825⟩,⟨(R u37 Z1885 37),(R Z7733 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2832,Z3859⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z4476 u36 36),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1236,(R (R Z6663 u54 54) u118 118),Z1236,Z1236⟩,(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨(R u27 Z522 27),(R Z4776 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,Z7144,Z1447,Z1447⟩,(R u44 Z2440 44),Z3304⟩,⟨⟨Z754,(R Z5308 u56 56),Z754,Z754⟩,⟨Z1649,Z7452,Z1649,Z1649⟩,Z2649,Z3615⟩,⟨⟨Z936,(R Z5869 u56 56),Z936,Z936⟩,⟨(R u37 Z1959 37),(R (R Z7767 u54 54) u118 118),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2894,(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z192,(R Z4556 u36 36),Z192,Z192⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6771 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2345,Z3196⟩,⟨⟨(R u74 Z593 74),(R (R Z4861 u8 8) u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1536,Z7303,Z1536,Z1536⟩,Z2464,Z3327⟩,⟨⟨Z775,Z5390,Z775,Z775⟩,⟨Z1712,Z7482,Z1712,Z1712⟩,Z2682,Z3665⟩,⟨⟨(R u18 Z1003 18),(R (R Z6160 u54 54) u118 118),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z2009 u104 104),(R (R (R Z7809 u54 54) u104 104) u118 118),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2940 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4216 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R (R Z6484 u24 24) u54 54) u118 118),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R u74 Z2162 74),(R u121 Z2980 121)⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4656,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u91 Z1388 91),Z6872,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2381,Z3259⟩,⟨⟨(R Z670 u69 69),Z4905,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z7367 u54 54) u118 118),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2570,Z3443⟩,⟨⟨Z812,(R Z5754 u36 36),Z812,Z812⟩,⟨Z1847,(R (R (R Z7685 u24 24) u54 54) u118 118),Z1847,Z1847⟩,(R u101 Z2740 101),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4408 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),Z6582,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u44 Z2227 44),Z3089⟩,⟨⟨(R u74 Z500 74),Z4728,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1420,(R Z7113 u24 24),Z1420,Z1420⟩,Z2427,Z3292⟩,⟨⟨(R u74 Z716 74),(R (R Z5153 u36 36) u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1634,(R (R Z7426 u24 24) u104 104),Z1634,Z1634⟩,Z2623,Z3574⟩,⟨⟨Z829,(R Z5811 u56 56),Z829,Z829⟩,⟨(R u101 Z1891 101),Z7739,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2839,Z3868⟩⟩,⟨⟨⟨Z178,(R Z4515 u36 36),Z178,Z178⟩,⟨Z1246,Z6684,Z1246,Z1246⟩,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨(R u91 Z548 91),(R Z4783 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,Z7161,Z1476,Z1476⟩,Z2444,Z3309⟩,⟨⟨Z759,(R Z5363 u36 36),Z759,Z759⟩,⟨Z1653,(R Z7462 u104 104),Z1653,Z1653⟩,(R (R Z2668 u36 36) u56 56),Z3633⟩,⟨⟨(R u91 Z964 91),Z5960,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),(R Z7775 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z2909 u104 104) u118 118),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z4572 u36 36),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1307,(R Z6785 u104 104),Z1307,Z1307⟩,(R Z2353 u38 38),(R Z3205 u118 118)⟩,⟨⟨(R u74 Z605 74),(R (R Z4866 u8 8) u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1547 u86 86),(R Z7334 u24 24),(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R (R Z2482 u104 104) u108 108),Z3352⟩,⟨⟨Z780,(R Z5404 u56 56),Z780,Z780⟩,⟨Z1752,(R (R Z7633 u24 24) u30 30),Z1752,Z1752⟩,Z2686,Z3692⟩,⟨⟨Z1021,Z6276,Z1021,Z1021⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7815 u54 54) u104 104) u118 118),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2945 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4252,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1168,(R (R (R Z6524 u30 30) u54 54) u118 118),Z1168,Z1168⟩,(R u44 Z2172 44),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z429 u10 10),Z4672,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1392 91),(R (R Z6881 u54 54) u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2392,Z3264⟩,⟨⟨(R u6 Z680 6),Z5026,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1590 91),(R (R (R Z7374 u54 54) u104 104) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2590 u82 82) u118 118),Z3465⟩,⟨⟨Z817,(R Z5771 u36 36),Z817,Z817⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R (R Z7702 u30 30) u54 54) u118 118),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2806,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4432 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1190 85),(R Z6616 u104 104),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u44 Z2235 44),(R Z3101 u108 108)⟩,⟨⟨(R u74 Z506 74),(R (R Z4758 u8 8) u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1424 91),(R Z7122 u30 30),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2432,Z3296⟩,⟨⟨Z728,Z5165,Z728,Z728⟩,⟨Z1641,(R Z7435 u30 30),Z1641,Z1641⟩,Z2630,Z3579⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5818,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1896 101),(R Z7747 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2853,Z3881⟩⟩,⟨⟨⟨Z184,Z4528,Z184,Z184⟩,⟨(R Z1250 u86 86),(R (R Z6701 u54 54) u118 118),(R Z1250 u86 86),(R Z1250 u86 86)⟩,(R u101 Z2313 101),Z3155⟩,⟨⟨(R u91 Z557 91),(R (R Z4828 u8 8) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),(R (R Z7167 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u44 Z2448 44),Z3313⟩,⟨⟨Z765,(R Z5377 u36 36),Z765,Z765⟩,⟨Z1657,(R Z7466 u104 104),Z1657,Z1657⟩,Z2674,Z3641⟩,⟨⟨(R u91 Z973 91),(R Z6000 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),(R (R Z7791 u54 54) u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2929 57),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4588 u36 36),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1355 u82 82),Z6791,(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2366,(R Z3210 u118 118)⟩,⟨⟨Z619,(R Z4874 u8 8),Z619,Z619⟩,⟨(R Z1551 u86 86),(R Z7344 u30 30),(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R (R Z2487 u104 104) u108 108),Z3373⟩,⟨⟨Z793,Z5559,Z793,Z793⟩,⟨Z1762,(R (R (R Z7649 u24 24) u54 54) u118 118),Z1762,Z1762⟩,Z2690,Z3727⟩,⟨⟨Z1033,(R (R Z6284 u54 54) u118 118),Z1033,Z1033⟩,⟨(R u57 Z2074 57),Z7836,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z2950 57),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4164,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1038 u82 82),(R (R Z6338 u54 54) u118 118),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u44 Z2128 44),(R (R Z7846 u54 54) u118 118),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z350 u69 69),Z4616,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1380 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2372,Z3240⟩,⟨⟨(R Z643 u5 5),(R (R Z4885 u8 8) u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1560 27),(R Z7351 u30 30),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2523 121),Z3382⟩,⟨⟨Z804,(R Z5703 u56 56),Z804,Z804⟩,⟨(R Z1788 u36 36),(R Z7658 u24 24),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2695,Z3749⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4292,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1176 85),Z6550,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2217 u108 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z488 74),(R Z4696 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1398 27),Z7066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2407,Z3271⟩,⟨⟨Z701,(R Z5084 u56 56),Z701,Z701⟩,⟨(R u91 Z1598 91),Z7386,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2600,Z3509⟩,⟨⟨Z822,(R Z5780 u36 36),Z822,Z822⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z7727 u30 30) u54 54) u118 118),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2827 u56 56),Z3835⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4464,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1233,(R Z6624 u104 104),Z1233,Z1233⟩,(R u44 (R Z2248 u36 36) 44),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z511 74),(R Z4765 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1429 91),Z7135,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2437,Z3301⟩,⟨⟨Z751,(R Z5189 u56 56),Z751,Z751⟩,⟨Z1646,(R Z7445 u104 104),Z1646,Z1646⟩,Z2645,Z3596⟩,⟨⟨(R u18 Z898 18),(R Z5857 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1936 101),(R (R Z7763 u54 54) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2858,(R Z3984 u8 8)⟩⟩,⟨⟨⟨Z189,Z4544,Z189,Z189⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6746,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2329,Z3187⟩,⟨⟨(R u44 Z583 44),(R (R Z4849 u8 8) u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1530,Z7298,Z1530,Z1530⟩,(R u44 Z2453 44),Z3319⟩,⟨⟨Z772,Z5383,Z772,Z772⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7478,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2679,Z3651⟩,⟨⟨Z985,Z6112,Z985,Z985⟩,⟨(R u101 Z1998 101),(R (R (R Z7805 u54 54) u104 104) u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2934 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z6472 u24 24),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R u74 Z2152 74),(R u121 Z2977 121)⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨(R u91 Z1384 91),(R Z6861 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2378,Z3251⟩,⟨⟨(R Z666 u69 69),(R (R Z4890 u8 8) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1570 27),Z7360,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2541,Z3401⟩,⟨⟨Z809,(R Z5747 u56 56),Z809,Z809⟩,⟨Z1814,(R (R (R Z7675 u24 24) u54 54) u118 118),Z1814,Z1814⟩,Z2699,Z3754⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4380,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1182,(R (R Z6560 u54 54) u118 118),Z1182,Z1182⟩,Z2222,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z497 74),(R Z4716 u56 56),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1402 27),(R Z7108 u24 24),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2415,Z3280⟩,⟨⟨(R u74 Z709 74),(R Z5150 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1629 u30 30),(R (R Z7395 u54 54) u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2616,Z3564⟩,⟨⟨Z826,Z5793,Z826,Z826⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7736,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2833,Z3861⟩⟩,⟨⟨⟨Z172,Z4488,Z172,Z172⟩,⟨Z1237,(R (R Z6664 u54 54) u118 118),Z1237,Z1237⟩,(R u37 Z2285 37),(R u121 Z3137 121)⟩,⟨⟨(R u27 Z524 27),(R Z4777 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R Z7149 u54 54) u104 104) u118 118),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u44 Z2441 44),Z3305⟩,⟨⟨Z755,(R Z5342 u36 36),Z755,Z755⟩,⟨Z1650,Z7455,Z1650,Z1650⟩,Z2651,Z3619⟩,⟨⟨(R u27 Z941 27),(R Z5870 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1960 37),(R Z7771 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2903,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z193,(R Z4560 u36 36),Z193,Z193⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6773,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2348,Z3197⟩,⟨⟨Z596,(R (R Z4862 u8 8) u36 36),Z596,Z596⟩,⟨Z1538,(R (R Z7304 u54 54) u118 118),Z1538,Z1538⟩,Z2465,Z3339⟩,⟨⟨Z776,Z5394,Z776,Z776⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R Z7483 u54 54) u118 118),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,Z2683,Z3689⟩,⟨⟨(R u18 Z1004 18),Z6164,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z7810 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2942 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6510 u30 30),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u74 Z2163 74),(R u121 Z2981 121)⟩,⟨⟨(R (R Z403 u70 70) u104 104),(R Z4660 u56 56),(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u91 Z1389 91),Z6874,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2382,Z3260⟩,⟨⟨Z671,Z4941,Z671,Z671⟩,⟨(R u91 Z1584 91),Z7368,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2581,Z3451⟩,⟨⟨Z813,(R (R Z5757 u36 36) u56 56),Z813,Z813⟩,⟨Z1848,(R (R (R Z7686 u24 24) u54 54) u118 118),Z1848,Z1848⟩,(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4412,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1187 85),(R (R Z6590 u54 54) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u44 Z2229 44),Z3096⟩,⟨⟨(R u74 Z501 74),Z4732,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),(R (R (R Z7115 u24 24) u54 54) u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2429,Z3293⟩,⟨⟨(R Z721 u70 70),(R Z5154 u36 36),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1635,(R Z7428 u24 24),Z1635,Z1635⟩,Z2624,Z3575⟩,⟨⟨Z830,(R Z5812 u56 56),Z830,Z830⟩,⟨(R u101 Z1892 101),Z7740,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2841,Z3874⟩⟩,⟨⟨⟨Z181,(R Z4516 u36 36),Z181,Z181⟩,⟨Z1247,Z6688,Z1247,Z1247⟩,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4789 u8 8) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1481 85),Z7163,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2445,Z3310⟩,⟨⟨Z760,(R Z5374 u36 36),Z760,Z760⟩,⟨Z1654,(R Z7463 u104 104),Z1654,Z1654⟩,(R (R Z2670 u36 36) u56 56),Z3635⟩,⟨⟨(R u91 Z967 91),Z5966,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),(R (R Z7784 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2910 u104 104),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4576 u36 36) u56 56),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1330 u10 10) u30 30),Z6787,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,Z2356,(R Z3206 u118 118)⟩,⟨⟨Z608,(R (R Z4867 u8 8) u36 36),Z608,Z608⟩,⟨(R Z1548 u86 86),(R (R Z7335 u24 24) u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R (R Z2483 u104 104) u108 108),Z3353⟩,⟨⟨Z781,(R Z5408 u56 56),Z781,Z781⟩,⟨Z1759,(R (R (R (R Z7640 u24 24) u30 30) u54 54) u118 118),Z1759,Z1759⟩,Z2687,Z3694⟩,⟨⟨Z1022,(R (R Z6281 u54 54) u118 118),Z1022,Z1022⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z7816 u54 54) u104 104) u118 118),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u57 Z2947 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4264,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z6527 u30 30),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R u44 Z2175 44),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4680 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1393 91),(R (R Z6882 u54 54) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2401,Z3265⟩,⟨⟨(R u6 Z686 6),Z5029,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1591 91),(R Z7375 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2591 u82 82),Z3470⟩,⟨⟨Z818,(R Z5772 u36 36),Z818,Z818⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R (R Z7709 u30 30) u54 54) u104 104) u118 118),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2817,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4444,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R (R Z6617 u54 54) u104 104) u118 118),Z1193,Z1193⟩,(R u44 Z2236 44),(R Z3102 u108 108)⟩,⟨⟨(R u74 Z507 74),(R Z4759 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1425 91),(R Z7124 u30 30),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2433,Z3297⟩,⟨⟨Z733,Z5175,Z733,Z733⟩,⟨Z1642,(R Z7438 u30 30),Z1642,Z1642⟩,Z2632,Z3587⟩,⟨⟨(R u22 (R u18 Z884 18) 22),Z5820,(R u22 (R u18 Z884 18) 22),(R u22 (R u18 Z884 18) 22)⟩,⟨(R u101 Z1898 101),(R (R Z7756 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2854,Z3882⟩⟩,⟨⟨⟨Z185,Z4531,Z185,Z185⟩,⟨(R Z1251 u86 86),(R (R Z6702 u54 54) u118 118),(R Z1251 u86 86),(R Z1251 u86 86)⟩,(R u101 Z2316 101),Z3158⟩,⟨⟨(R u91 Z558 91),(R (R Z4834 u8 8) u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1493 85),(R (R Z7170 u54 54) u118 118),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2449,Z3314⟩,⟨⟨Z766,(R (R Z5378 u36 36) u56 56),Z766,Z766⟩,⟨Z1658,(R Z7467 u104 104),Z1658,Z1658⟩,Z2675,Z3642⟩,⟨⟨(R u91 Z977 91),Z6016,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),Z7792,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2930 121),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z334,Z4592,Z334,Z334⟩,⟨(R u27 Z1363 27),(R (R Z6821 u24 24) u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2367,Z3211⟩,⟨⟨Z621,(R Z4876 u8 8),Z621,Z621⟩,⟨(R Z1552 u86 86),(R Z7347 u30 30),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u57 Z2490 57),Z3375⟩,⟨⟨Z796,Z5561,Z796,Z796⟩,⟨Z1763,(R Z7650 u24 24),Z1763,Z1763⟩,Z2691,Z3729⟩,⟨⟨Z1034,Z6287,Z1034,Z1034⟩,⟨(R u121 Z2093 121),(R (R Z7837 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2952 57),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23627 ok23627)
