import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37099 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 122059079008326) (lf 57349)) (node (lf 2751766537) (lf 131956697751652) (lf 2751766537) (lf 2751766537)) (node (lf 1459221259480481796) (lf 135799081369608) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720846502) (lf 130849266335752) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1171595) (lf 3211601) (lf 9445795923012080205892) (lf 1171595)) (node (lf 106114751783085) (lf 1117002669220626460) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 882803943590625306) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 8191246158425383026700) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 109964250251288) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 1080987067146305576) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 990895278289027123) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 13872528070710259515448) (lf 8781541969884674048014) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6509813789) (lf 878307492130979886) (lf 6509813789) (lf 6509813789)) (node (lf 139101174472885) (lf 9371954898024021098554) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 1062927584632881160) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887615) (lf 130852890460196) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597573) (lf 3227941) (lf 140753327095916) (lf 1597573)) (node (lf 33538393350157) (lf 8264843990133075312664) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 108863664209928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355992209000642732130) (lf 8117206980551277395980) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 11745222791) (lf 3195229) (lf 9445804931310846591046) (lf 11745222791)) (node (lf 16174686377) (lf 9298185919634883772444) (lf 16174686377) (lf 16174686377)) (node (lf 14295916741) (lf 12013830180) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 9445795892225754628108) (lf 1007699) (lf 1007699))) (node (node (lf 6862900449933387776138) (lf 954848892238331932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9150449853405299277976) (lf 1080966176693501996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 135802974240838) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 96767358402586) (lf 17114816699) (lf 17114816699))) (node (node (lf 1017911383462019235) (lf 1144021519816441908) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 1144031966519083094) (lf 4228341807) (lf 4228341807)) (node (lf 8657838161) (lf 792723697592205320) (lf 8657838161) (lf 8657838161)) (node (lf 70926889590849) (lf 8707745998485074772004) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 8781641067768174051376) (lf 2483134469)) (node (lf 130304812884109) (lf 7822176177757792567324) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 1112479277309526028) (lf 1925315) (lf 1925315)) (node (lf 1639378441399468076) (lf 738667310071709708) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1728659) (lf 3285391) (lf 9445804944504986124382) (lf 1728659)) (node (lf 103916265447589) (lf 9371954882630858309662) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038163) (lf 11811577904) (lf 14967038163) (lf 14967038163)) (node (lf 9224480056518695862450) (lf 8707601871202370748430) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10537361549) (lf 1116999920575774750) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 9298167914032467279916) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 140754065293392) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852565098911132447113276) (lf 8707709964190497603610) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436579) (lf 131954483134528) (lf 125906229436579) (lf 125906229436579)) (node (lf 9371810785588751483038) (lf 1144052857240010876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806341) (lf 14898937864) (lf 6778806341) (lf 6778806341)) (node (lf 141304224686273) (lf 8781641061171104284708) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 8191246189211708604484) (lf 4764852231)) (node (lf 131403384938639) (lf 1080962877084827676) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 1153019920293822476) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324271) (lf 7305703363693911605260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087250788484) (lf 3187075) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023609) (lf 1080966176425066536) (lf 2023609) (lf 2023609)) (node (lf 16711868617) (lf 14765416540) (lf 16711868617) (lf 16711868617)) (node (lf 16980549861) (lf 8707655914397899292686) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596047) (lf 1135014319756378152) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899919687708) (lf 9297996781644673400884) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690001951) (lf 891789696731021320) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 1071941381092147226) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6912548903) (lf 1008922877850550356) (lf 6912548903) (lf 6912548903)) (node (lf 141300197695665) (lf 9298276029010826690656) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 1071960072789655560) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 108864268189756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548869) (lf 3424537) (lf 14764703824) (lf 548869)) (node (lf 97318121824421) (lf 131956831969382) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 90167939727368) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121016421) (lf 1071977664975962120) (lf 8121016421) (lf 8121016421))) (node (node (lf 1206988890263601156) (lf 3342673) (lf 1062958370958999622) (lf 1206988890263601156)) (node (lf 132503030849705) (lf 1080980469271134236) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 84667764465690) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363565) (lf 990868890010124300) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253527) (lf 1116999920173121560) (lf 1253527) (lf 1253527)) (node (lf 8120639529) (lf 1080990365681238056) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 891820490371940420) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 8781641049076476379150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4362313753) (lf 131954482987054) (lf 4362313753) (lf 4362313753)) (node (lf 103915996946589) (lf 131954818678848) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918370892693662) (lf 10334978056) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106302) (lf 792723699739787300) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597575) (lf 3440943) (lf 882802289357127728) (lf 1597575)) (node (lf 59927477723173) (lf 1080987066072563736) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490503876) (lf 120952453488648) (lf 13490503876) (lf 13490503876)) (node (lf 16040943843) (lf 9445372553860781031436) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 3162463) (lf 1153042459476590672) (lf 7600842271574514024582)) (node (lf 434227) (lf 1135039057962696732) (lf 434227) (lf 434227)) (node (lf 16443416773) (lf 1112492473059868708) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 6936669404126758780942) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 1134992877333479452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 9150449846254446313516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1112511167039520838) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 10335420442) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 1026927929907249210) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 1144037464077221984) (lf 8523341871) (lf 8523341871)) (node (lf 17248821469) (lf 90165322481672) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 8117459195324550135844) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 8191237177614407335996) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1080956280014962716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053962173398139018) (lf 882803942651101196) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 130307900350637) (lf 8781388846397831544844) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10537345171) (lf 3391859) (lf 10537345171) (lf 10537345171)) (node (lf 16443187381) (lf 9372080983420424912926) (lf 16443187381) (lf 16443187381)) (node (lf 14967038103) (lf 16577429564) (lf 14967038103) (lf 14967038103)) (node (lf 8121131093) (lf 107761669537806) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 1117024660526923820) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 1071977669606621276) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180253) (lf 8117450182627737239578) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130181) (lf 116561655914580) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575929) (lf 9298185950421209350228) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 882802288551657480) (lf 7315693605) (lf 7315693605)) (node (lf 141303956119745) (lf 8781713118765142343716) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 990899676335702084) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1080966175619760156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 9529876494) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 7231970430594467725324) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9298023796645367906344) (lf 1564839) (lf 1564839)) (node (lf 16711950549) (lf 15839158380) (lf 16711950549) (lf 16711950549)) (node (lf 16443547829) (lf 8117414147233648443406) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014032031887) (lf 878307491996762156) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 1144024268595511348) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 1062926485121237000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9335178535360133824700) (lf 9445723842328297963546) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231151792) (lf 1117024664285020260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1062975421309026468) (lf 999906875724562440) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211529) (lf 129754989428796) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 17180917840) (lf 548871)) (node (lf 96768366002340) (lf 136355549569144) (lf 96768366002340) (lf 96768366002340)) (node (lf 1630279) (lf 2023432) (lf 1630279) (lf 1630279)) (node (lf 197920146899044) (lf 1153043558988234760) (lf 197920146899044) (lf 197920146899044))) (node (node (lf 11611119757) (lf 3539285) (lf 8707854103567829532742) (lf 11611119757)) (node (lf 106114751766697) (lf 9150548916650155622428) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287651155091538) (lf 1112510064575086618) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140753663541484) (lf 1152998479011381260) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85231410240267290920763402) (lf 774704907143184412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 8255168603) (lf 990899682174271556) (lf 8255168603) (lf 8255168603)) (node (lf 8389615675) (lf 9445795893325266255886) (lf 8389615675) (lf 8389615675))) (node (node (lf 1297071879068287000) (lf 878307492533633076) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 9298023808194401697964) (lf 9150593972437638709312) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 891797393312530440) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 7231970443788607258660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3244337) (lf 8781532981377116962864) (lf 1335443)) (node (lf 97318390243469) (lf 8264852999531353325596) (lf 97318390243469) (lf 97318390243469)) (node (lf 647179) (lf 130849266098184) (lf 647179) (lf 647179)) (node (lf 68726792478821) (lf 693631313797922828) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11812323468) (lf 3539301) (lf 1153051255569743952) (lf 11812323468)) (node (lf 1482931) (lf 1080956280149180446) (lf 1482931) (lf 1482931)) (node (lf 14832804037) (lf 90165322604580) (lf 14832804037) (lf 14832804037)) (node (lf 2023651) (lf 9445426598155821203470) (lf 2023651) (lf 2023651))) (node (node (lf 6241361947) (lf 878296495940796446) (lf 6241361947) (lf 6241361947)) (node (lf 1126004373065261234) (lf 1026930677746794540) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057693) (lf 1153057307581481030) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 130852219371546) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274378863047984037892) (lf 1144021520219095098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 1144039663100477540) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 1071946878649925640) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969585) (lf 9445624768634053771300) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 8191246184813662093372) (lf 13221798021)) (node (lf 11142328850567662002214) (lf 7822194192156302082076) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449747535) (lf 990890333708189708) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091565) (lf 108861046964236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990681) (lf 3252619) (lf 12147990681) (lf 12147990681)) (node (lf 16443154597) (lf 900814494748737576) (lf 16443154597) (lf 16443154597)) (node (lf 9076798001593970114710) (lf 13288128563) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 122055320911886) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832607389) (lf 963877533915988008) (lf 14832607389) (lf 14832607389)) (node (lf 35738221977629) (lf 9372062976718496792620) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 1071978764487606323) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 9445615755937240875034) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6641602578041397330052) (lf 126457260564582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 9150621006130030886998) (lf 4362543153) (lf 4362543153)) (node (lf 64328745918501) (lf 999895880608120840) (lf 64328745918501) (lf 64328745918501)) (node (lf 9482770506747171569856) (lf 108863462883376) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 1153029265336959044) (lf 1188963496369373188)) (node (lf 35737416622125) (lf 1080969474154692636) (lf 35737416622125) (lf 35737416622125)) (node (lf 22549241934) (lf 738675004706947098) (lf 22549241934) (lf 22549241934)) (node (lf 132507192058031) (lf 882782498147827724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 3408255) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 131954818482216) (lf 2023591) (lf 2023591)) (node (lf 16711852185) (lf 17180917811) (lf 16711852185) (lf 16711852185)) (node (lf 1040503) (lf 8191237152325639897102) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 1026927928967725100) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 8265006138411358617658) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195735) (lf 738668406630367240) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726655) (lf 96768029491236) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11745419399) (lf 1035951072684589152) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1144052859924365436) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 108857020432392) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 13153992772) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 140752253354076) (lf 1106053)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 135802302988296) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 3473751) (lf 8781650087062056714310) (lf 9961593097067773902854)) (node (lf 132504104607917) (lf 9150593952646429409308) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 1112518860668239898) (lf 14295916741) (lf 14295916741)) (node (lf 140753663525040) (lf 9445723834631716569100) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 102815008792731) (lf 864776899690758172) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 9297969755648862617644) (lf 16711688377) (lf 16711688377)) (node (lf 16846135515) (lf 1112519962998456388) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 7231862351899992031258) (lf 16980599003) (lf 16980599003))) (node (node (lf 2617548835) (lf 1035935128759353396) (lf 2617548835) (lf 2617548835)) (node (lf 4362592315) (lf 1135039060378615872) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 1062934181702746120) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 7305793448880598712356) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3391797) (lf 999895880608383024) (lf 1089541)) (node (lf 130304007577741) (lf 9371657643955939688476) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794255) (lf 140754065293320) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517284) (lf 9445426597056309575692) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812127763) (lf 3195245) (lf 9445732885811436437596) (lf 1812127763)) (node (lf 1482805) (lf 1080969474288910366) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 999897534573559844) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 7231862345302922264590) (lf 2056371) (lf 2056371))) (node (node (lf 4093878285) (lf 109964250300446) (lf 4093878285) (lf 4093878285)) (node (lf 1548349) (lf 8265105209906579554348) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 130849266335795) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 792718202181648410) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 99517145063587) (lf 1008913531800387648) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 136355549610104) (lf 17114325179) (lf 17114325179)) (node (lf 15504007331) (lf 13153894408) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751857) (lf 1071946878650286116) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 8191345264005464424508) (lf 2617319431)) (node (lf 131403519221927) (lf 9297942725255005323292) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 1112511163147206668) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399415980) (lf 129751768203276) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14295670941) (lf 3449251) (lf 14295670941) (lf 14295670941)) (node (lf 1515699) (lf 7084360464600666636328) (lf 1515699) (lf 1515699)) (node (lf 14430150809) (lf 1466448) (lf 14430150809) (lf 14430150809)) (node (lf 16980582645) (lf 7231916388498450808846) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080595983) (lf 131952669949963) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311901) (lf 1144024268192858158) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135028616763703452) (lf 738667307118723080) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 8781541976481743814682) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113556504708) (lf 138551888470140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 9298194964217533874272) (lf 106115691421873) (lf 106115691421873)) (node (lf 130307497681061) (lf 891816085010481160) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162371) (lf 129754184122416) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106507) (lf 3162443) (lf 9445723865418042146884) (lf 106507)) (node (lf 1369129474381430828) (lf 1008916278163537948) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 792718200235491354) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 8781532961585907662860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10671546503) (lf 878287699444989976) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 135801497845808) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 891790796914212878) (lf 2089207) (lf 2089207))) (node (node (lf 999903581552459918) (lf 1116999921515298860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 1117002671233892410) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 882783596853706760) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 11006509092) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 16576544819) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 1071965570347876360) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 130855037943876) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3260687) (lf 129755660517446) (lf 90117)) (node (lf 3825606697) (lf 1117018065000661092) (lf 3825606697) (lf 3825606697)) (node (lf 11953940565910645915652) (lf 98416625664008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108012517094375590) (lf 140746078945288) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1269899) (lf 3244369) (lf 9445804930211334963268) (lf 1269899)) (node (lf 11879702701) (lf 1135017067730141212) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 891797393312735258) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762365821102) (lf 8707754992490189996044) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 1008913529116033048) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 9298167911833444024360) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 1112510066856788028) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018101) (lf 9445624756539425865742) (lf 17249018101) (lf 17249018101))) (node (node (lf 4362330137) (lf 109964250431534) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 1144046259230720058) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 1071934784021839880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824415) (lf 140748495257636) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1138823) (lf 3309861) (lf 140753461313646) (lf 1138823)) (node (lf 59927477755949) (lf 1080956279746527256) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466154191170060422) (lf 135802974158856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 8190993956846249820172) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3277149) (lf 999920069864292432) (lf 11745353871)) (node (lf 16174817457) (lf 1080990364875931676) (lf 16174817457) (lf 16174817457)) (node (lf 14832804037) (lf 16577232932) (lf 14832804037) (lf 14832804037)) (node (lf 111830139851395718072385586) (lf 9445804899425009385484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043492070650799079562) (lf 1008913529384468508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 9297996777246626889772) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 990900781685899334) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 103364428267546) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 878307492936286266) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 131956429357152) (lf 4228341791) (lf 4228341791)) (node (lf 15101321437) (lf 846766893925957640) (lf 15101321437) (lf 15101321437)) (node (lf 70926889394241) (lf 8781532974780047196196) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 8781650074967428808752) (lf 4630618117)) (node (lf 846773498580074636) (lf 7895963154052764991516) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925339) (lf 12013633548) (lf 1925339) (lf 1925339)) (node (lf 132507057873125) (lf 8117306059743079727116) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 12685090997) (lf 1080990365010149406) (lf 12685090997) (lf 12685090997)) (node (lf 14430134471) (lf 12013928496) (lf 14430134471) (lf 14430134471)) (node (lf 2007157) (lf 9445471634152094990350) (lf 2007157) (lf 2007157))) (node (node (lf 12684861595) (lf 1144021518340046878) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504365) (lf 9371954890327439704108) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977949) (lf 999920075568562268) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792886373586534460) (lf 8781496940485470027802) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 1116999922857476160) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 6778806309) (lf 15838576648) (lf 6778806309) (lf 6778806309)) (node (lf 141304224555201) (lf 9445723847825856102436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 8707755023276515573828) (lf 4764917767)) (node (lf 131404458745999) (lf 9297969746852769595420) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 1153057303689166860) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 792710505600253964) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519223940) (lf 3219847) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564851) (lf 900825489865179176) (lf 1564851) (lf 1564851)) (node (lf 14430052505) (lf 14898937907) (lf 14430052505) (lf 14430052505)) (node (lf 16980549845) (lf 8781442890692871716878) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 1144021519011135528) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899919622172) (lf 1080969475765305396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701855) (lf 76971182751752) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 8191345245313766752282) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912598055) (lf 1026937276360065108) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305118384) (lf 9372063005305799114848) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 134705543946405) (lf 891820483057057800) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 12617121852) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3490073) (lf 14898937936) (lf 90119)) (node (lf 101716705222821) (lf 1117019164512288870) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 135800692178952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6913040425) (lf 1153042459476590600) (lf 6913040425) (lf 6913040425))) (node (node (lf 1206988891270258698) (lf 3375445) (lf 1071965570347958342) (lf 1206988891270258698)) (node (lf 12953460911) (lf 9150539909450900865052) (lf 12953460911) (lf 12953460911)) (node (lf 64327672045637) (lf 135800021450778) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 999876089399083020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1515673) (lf 1135014318682636312) (lf 1515673) (lf 1515673)) (node (lf 8120639513) (lf 1117024660258488360) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 1112497972765573188) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 9445723835731228196878) (lf 2056315) (lf 2056315))) (node (node (lf 6509797401) (lf 1116999921649516590) (lf 6509797401) (lf 6509797401)) (node (lf 139100905971885) (lf 1117002671636545600) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371950412022486253726) (lf 792718200033984520) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099733975230) (lf 8117360116132747804708) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204363) (lf 3457327) (lf 8117450194722365145136) (lf 1204363)) (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 647235) (lf 120958292295688) (lf 647235) (lf 647235)) (node (lf 16846282987) (lf 84671790792716) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879440525) (lf 3211615) (lf 1062971565098647632) (lf 11879440525)) (node (lf 483379) (lf 1144046257217454108) (lf 483379) (lf 483379)) (node (lf 1745093) (lf 882803944261713956) (lf 1745093) (lf 1745093)) (node (lf 2007251) (lf 7231817309306648477710) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 105016045559963) (lf 9298023798844391161900) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605909) (lf 1112518863621029958) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889607277) (lf 120956614574106) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 55528894341157) (lf 131954483085370) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 1035953272043389028) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 990882084149297160) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002353) (lf 8191246171619522560036) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8781532987974186729532) (lf 13221601413)) (node (lf 1433647) (lf 9150341751067296202780) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 891811141905858572) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 96766418878476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147957907) (lf 3424627) (lf 12147957907) (lf 12147957907)) (node (lf 12685058213) (lf 6641602578033813061672) (lf 12685058213) (lf 12685058213)) (node (lf 14430036119) (lf 13153894451) (lf 14430036119) (lf 14430036119)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 109962438205480) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 1135039059036438572) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218709) (lf 1112519964609069148) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 8191237158922709663770) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499013) (lf 117661167542358) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575921) (lf 1144046260975550548) (lf 4362575921) (lf 4362575921)) (node (lf 7852564549) (lf 891809487940616200) (lf 7852564549) (lf 7852564549)) (node (lf 141303419248833) (lf 9445795905419894161444) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 999906875724660804) (lf 13355901063)) (node (lf 1071961176664227982) (lf 9297996768450533867548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 12013649934) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538181550126) (lf 7305757406889440149516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 1008916278968844328) (lf 1564823) (lf 1564823)) (node (lf 15101239449) (lf 15838666860) (lf 15101239449) (lf 15101239449)) (node (lf 16443416757) (lf 8781496933888400261134) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218076303) (lf 109964250415148) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187757) (lf 1080987067951611956) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664186910) (lf 1071933684510195720) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 9445872510601273245884) (lf 8707863086577828479002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 131955758227542) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 1117024664419237990) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 1062957271447273480) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227913) (lf 130854501072956) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 122060555403356) (lf 286739)) (node (lf 101166412513444) (lf 138554572824700) (lf 101166412513444) (lf 101166412513444)) (node (lf 12027736550504854511682) (lf 135801497583624) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 197918938923048) (lf 1071986461069115400) (lf 197918938923048) (lf 197918938923048))) (node (node (lf 774704907278172292) (lf 3359063) (lf 8781641079862801956934) (lf 774704907278172292)) (node (lf 11879686313) (lf 9371909845535072895004) (lf 11879686313) (lf 11879686313)) (node (lf 1531287650685304900) (lf 999883785980239898) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 132507124990128) (lf 8191345237617185357836) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590831888008332066826) (lf 878300893853155356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 999906881429028932) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 90170288537626) (lf 8523833403) (lf 8523833403))) (node (node (lf 1297089471254331416) (lf 109964250480692) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 9298023808194401632412) (lf 9298167925027583557696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338141) (lf 84667764260872) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841401) (lf 7305757420083579682852) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3260721) (lf 891809488611885104) (lf 1597587)) (node (lf 130304007577765) (lf 8412426952121298173980) (lf 130304007577765) (lf 130304007577765)) (node (lf 876635) (lf 130849870561288) (lf 876635) (lf 876635)) (node (lf 59930565189677) (lf 8117261023746805940236) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1441934) (lf 3309929) (lf 1153052355081388112) (lf 1441934)) (node (lf 1532083) (lf 1080958479172468766) (lf 1532083) (lf 1532083)) (node (lf 16443482325) (lf 90167940087844) (lf 16443482325) (lf 16443482325)) (node (lf 2023603) (lf 90169483231246) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 878297595452440606) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 8265096202707324796972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 122052099571763) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889492573) (lf 140747824168986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274414891845003001860) (lf 109964250579008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 131956832010342) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 1153011673150554120) (lf 15772459235) (lf 15772459235)) (node (lf 141304358969537) (lf 990882084149657636) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1105927) (lf 3473723) (lf 8707755018878469062716) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 8264916049926136627228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465167) (lf 1112510063635562508) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590573) (lf 9395896332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295474329) (lf 3375481) (lf 14295474329) (lf 14295474329)) (node (lf 9002857885867424759972) (lf 8412490009113151242280) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 13289021510) (lf 15101255893) (lf 15101255893)) (node (lf 7852564565) (lf 129751902421006) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730829) (lf 1008913530189774888) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 9372080991117006307372) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520916) (lf 1071978769118249054) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 891797393983979546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113757855906) (lf 16107765899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575993) (lf 9298185957018279116896) (lf 8657575993) (lf 8657575993)) (node (lf 59930162274341) (lf 1062946276330831880) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482770506746634698944) (lf 11811815472) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1188972292462395396) (lf 3227975) (lf 8191345268403510935620) (lf 1188972292462395396)) (node (lf 35737416622121) (lf 9298023790048298139676) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 10335182874) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 8117450174931155845132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 3441023) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 1117002670025932840) (lf 2023575) (lf 2023575)) (node (lf 16711950537) (lf 846773490995847216) (lf 16711950537) (lf 16711950537)) (node (lf 974951) (lf 8707745986390446866446) (lf 974951) (lf 974951))) (node (node (lf 855771350710796430) (lf 1035935128222482476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399665309) (lf 1080969476167958586) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862871) (lf 9529573384) (lf 140202833862871) (lf 140202833862871)) (node (lf 69827243663455) (lf 103365099356196) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15503581351) (lf 131956428505099) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 16576307208) (lf 1614019) (lf 1614019)) (node (lf 6913024071) (lf 990900775847247880) (lf 6913024071) (lf 6913024071)) (node (lf 3195149) (lf 120959433146436) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3293473) (lf 129757271130206) (lf 1138821)) (node (lf 33538393350181) (lf 1144050657881211000) (lf 33538393350181) (lf 33538393350181)) (node (lf 127007083520135) (lf 107756703342600) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255283307) (lf 7231763265011608305676) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3490135) (lf 9445732873716808532038) (lf 9961593105863866925062)) (node (lf 16174686381) (lf 9371954881531346681884) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 1071941381091909658) (lf 1745107) (lf 1745107)) (node (lf 974965) (lf 8707863078881247084556) (lf 974965) (lf 974965))) (node (node (lf 102815008776339) (lf 878307490923020316) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416524441) (lf 7084387488397454164012) (lf 12416524441) (lf 12416524441)) (node (lf 14832853147) (lf 1153029268759904324) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 7305649328194964455450) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 131954483036212) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 1144046259633373248) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313297) (lf 1071941381091704840) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808577) (lf 882795692287361060) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1062946276331094064) (lf 872488965)) (node (lf 103915460010125) (lf 6641584557038233780252) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 1112467182681440268) (lf 1925327) (lf 1925327)) (node (lf 1639370194860933164) (lf 90169349013516) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 5570256915) (lf 3244397) (lf 8781713149551467921500) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 131954818400286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 1062947929356861476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859795) (lf 7305649321597894688782) (lf 1859795) (lf 1859795))) (node (node (lf 6241361933) (lf 1008913529518686238) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026805) (lf 8412679162496524402732) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 130853897093200) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 7231970438291049119770) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905424130211) (lf 1026927930309902400) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 138554572865660) (lf 12819226783) (lf 12819226783)) (node (lf 15772442787) (lf 13288128520) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751841) (lf 1153011673150914596) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 8781641074365243818044) (lf 4764803079)) (node (lf 105015240155279) (lf 6862999529118679597084) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 1062947927746248716) (lf 7449862223) (lf 7449862223)) (node (lf 1135037413930598572) (lf 130851279847436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 810733705035399300) (lf 3473785) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564857) (lf 1080962877890134056) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 974928) (lf 15101255881) (lf 15101255881)) (node (lf 16712114405) (lf 7305703364793423233038) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375596059) (lf 131952670171176) (lf 6375596059) (lf 6375596059)) (node (lf 33538661785629) (lf 1080987067548958766) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232471708) (lf 9395339272) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 9445624763136495632410) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113757855876) (lf 139651399532555) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744817) (lf 1117024664016584800) (lf 141300197744817) (lf 141300197744817)) (node (lf 125909316706469) (lf 990895278289027080) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227907) (lf 130853695766576) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122891) (lf 3195211) (lf 8707863109667572662340) (lf 122891)) (node (lf 1369129474381430824) (lf 1026930676673052700) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107603027) (lf 846761396367941658) (lf 6107603027) (lf 6107603027)) (node (lf 140203773255855) (lf 9445615748240659480588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708439) (lf 878296495538143256) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1080980470076440616) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253227720) (lf 999895880608145456) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 8117459183229922230286) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552427150) (lf 1135001673426501676) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100906021021) (lf 1144024268998164538) (lf 139100906021021) (lf 139100906021021)) (node (lf 122610245099679) (lf 891790796242665480) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457101795695841518534718) (lf 120957285662756) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786647049) (lf 1135030264486920288) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 135804450734131) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1153030364848504840) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326221) (lf 140750642741316) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 130855172161606) (lf 155653)) (node (lf 3288670217) (lf 1135032463510175844) (lf 3288670217) (lf 3288670217)) (node (lf 125908377215173) (lf 90163376324616) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720617126) (lf 999920069864292360) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3260753) (lf 990900775847329862) (lf 1155085)) (node (lf 106114751783081) (lf 1144024266984898588) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 891811142845382682) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 8781541968785162420236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410057) (lf 1026927927625547800) (lf 3825410057) (lf 3825410057)) (node (lf 8120705081) (lf 9371954888128416448552) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 1062952878165819452) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114361) (lf 999877188910710798) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509813785) (lf 1008913530592428078) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 1008916280579457088) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 1152999578522468360) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140203773386943) (lf 7231916400593078714404) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204359) (lf 3457321) (lf 7231970450385677025328) (lf 1204359)) (node (lf 59926672416781) (lf 8265006119719660945432) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466157489704943750) (lf 5369126920) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726115) (lf 8707502790911056789516) (lf 15906726115) (lf 15906726115))) (node (node (lf 13892837519) (lf 3293533) (lf 1062970465587003472) (lf 13892837519)) (node (lf 8855301943827497320616) (lf 9298194926834138529820) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443482325) (lf 1112485875990003748) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 6051225688587089690638) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539944263818) (lf 131954482839580) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638710399003) (lf 900825490133614636) (lf 34638710399003) (lf 34638710399003)) (node (lf 16846119067) (lf 1112510067527876678) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 107762474844186) (lf 16846119099) (lf 16846119099))) (node (node (lf 29140078370853) (lf 109964250529850) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 1117015866312949856) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490653) (lf 882795691481792520) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926620958785) (lf 9445615761434799013924) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7305793462074738245692) (lf 4630814725)) (node (lf 1062952877965025444) (lf 8264898035527627112476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794187) (lf 16577036300) (lf 1794187) (lf 1794187)) (node (lf 139104396091627) (lf 8191093036038052151308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 12416622757) (lf 1117024659587399710) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 12616958003) (lf 14430134423) (lf 14430134423)) (node (lf 8389599349) (lf 96766553096206) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 878296496611885096) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504349) (lf 9150611975841031946284) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766869) (lf 1062970470351863900) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768237) (lf 7305793443383040573466) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592305) (lf 1080987070099095636) (lf 4362592305) (lf 4362592305)) (node (lf 59930162520101) (lf 15972810760) (lf 59930162520101) (lf 59930162520101)) (node (lf 141303956250849) (lf 8707863092075386617892) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 8781541999571487998020) (lf 10134610055)) (node (lf 855780697969049742) (lf 7084387479601361141788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 693632411363393550) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538450182222) (lf 8117360102938608271372) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 954862087519273092) (lf 3391869) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466535) (lf 8265006128515753967656) (lf 1466535) (lf 1466535)) (node (lf 16711868569) (lf 14899634270) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 7231970431693979353102) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421577519247) (lf 878300894926897196) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 9298023803242437673012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364418591) (lf 990868890009567240) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8707854079378573721626) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766243) (lf 131955624009812) (lf 11342766243) (lf 11342766243)) (node (lf 9445602264933595545776) (lf 9372081019704308629600) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099008066820260036) (lf 107757508788232) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3383707) (lf 120958896275516) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3162395) (lf 15838576720) (lf 155655)) (node (lf 828759099802173604) (lf 1135033563021803622) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8412670170696942895236) (lf 417800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121016361) (lf 1062971565098647560) (lf 8121016361) (lf 8121016361))) (node (node (lf 9887652997285959254020) (lf 3391829) (lf 1153030364848586822) (lf 9887652997285959254020)) (node (lf 132504104607919) (lf 8265105201110486532124) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879364) (lf 990876586591281178) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363505) (lf 1062926485121794060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 1144021517937393688) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1135039058768003112) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 107764152664132) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092317) (lf 1135014320159031342) (lf 6510092317) (lf 6510092317)) (node (lf 139100905971869) (lf 1144024269400817728) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843297) (lf 846761396367736840) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 8191147092427720228900) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335435) (lf 3178801) (lf 8191237171017337569328) (lf 1335435)) (node (lf 59927477723149) (lf 6641539521041959993372) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 122052099334152) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 6936669403027247153164) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1163404) (lf 3318163) (lf 1071978764487606352) (lf 1163404)) (node (lf 417827) (lf 9298275991627431346204) (lf 417827) (lf 417827)) (node (lf 2007253) (lf 1112496871106445348) (lf 2007253) (lf 2007253)) (node (lf 2007219) (lf 7305604285601620901902) (lf 2007219) (lf 2007219))) (node (node (lf 1946378253) (lf 1144021518205829148) (lf 1946378253) (lf 1946378253)) (node (lf 138001394393243) (lf 9371810775139363586092) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057749) (lf 1112519963132674118) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607261) (lf 122056126218266) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 88253503491431971867082756) (lf 1116999922454822970) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 131956697792612) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 999889283538255880) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002337) (lf 8707755005684329529380) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1351813) (lf 3359035) (lf 9445615774628938547260) (lf 1351813)) (node (lf 61026184060943) (lf 9297915703657241051164) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 1112497969007476748) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 103363488743436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147990675) (lf 3506547) (lf 12147990675) (lf 12147990675)) (node (lf 134702859460773) (lf 6862963506918730334248) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 13154803780) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 9530114062) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861581) (lf 109964250382376) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860061) (lf 1144046258291195948) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 1153042459476590643) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 8707745992987516633114) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229502117) (lf 123158725681248) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 9298276022413756923988) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852564517) (lf 96762392346632) (lf 7852564517) (lf 7852564517)) (node (lf 9482770506747171700960) (lf 103365904662576) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1062957271447371844) (lf 13356032135)) (node (lf 1450033) (lf 900825489059872796) (lf 1450033) (lf 1450033)) (node (lf 184724396580942) (lf 1112497969141694478) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735787) (lf 8117414146134136815628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 1026930677478359080) (lf 2023615) (lf 2023615)) (node (lf 16711852233) (lf 16577822828) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040562678857908) (lf 882783597659455502) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365592731) (lf 1008900883859898412) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557187741) (lf 9371954894725486215220) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664121374) (lf 1152998479010824200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8781650062872800903194) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 1117010368419266646) (lf 11745419427) (lf 11745419427)) (node (lf 1153027620096901296) (lf 1135043461646352504) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074083391570215076) (lf 1071964470836232200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293449) (lf 140750105870396) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 129757136912476) (lf 548883)) (node (lf 101166882300070) (lf 139654083887115) (lf 101166882300070) (lf 101166882300070)) (node (lf 12027664488512300269574) (lf 103358119960584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 197920146882600) (lf 1153051255569743880) (lf 197920146882600) (lf 197920146882600))) (node (node (lf 1171471) (lf 3408215) (lf 9445723866517553774662) (lf 1171471)) (node (lf 132503030833321) (lf 8412724189696705167388) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287651155091524) (lf 999897533902471194) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1153054011731837104) (lf 8707854071681992327180) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590957989897477251082) (lf 837755301926486044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 900818893063749676) (lf 12953526441) (lf 12953526441)) (node (lf 14967087323) (lf 1112511166905303108) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 6493992588950267789338) (lf 17114833147) (lf 17114833147))) (node (node (lf 1297089473536049180) (lf 1008913530995081268) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 9298010295745849426076) (lf 9371954901322555981888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329681) (lf 990876586591076360) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841377) (lf 8117414159328276348964) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597603) (lf 3309873) (lf 8707755012281399296048) (lf 1597603)) (node (lf 103915728511117) (lf 1080950782456741916) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175328519692063621130) (lf 135805658841096) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792478765) (lf 8191048000041778364428) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1441932) (lf 3441003) (lf 8707863122861712195676) (lf 1441932)) (node (lf 1466531) (lf 9371720695450234617886) (lf 1466531) (lf 1466531)) (node (lf 16443416773) (lf 135800692539428) (lf 16443416773) (lf 16443416773)) (node (lf 2056419) (lf 6493992582353198022670) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 878300893987373086) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126003273486450842) (lf 8412670155297269645356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441861204) (lf 135804584968272) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492541) (lf 7231916395095520575514) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819325103) (lf 1117019164847833190) (lf 12819325103) (lf 12819325103)) (node (lf 15369789603) (lf 11811553288) (lf 15369789603) (lf 15369789603)) (node (lf 141304358904033) (lf 999889283538616356) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 8781541995173441486908) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1080958479038251036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989319) (lf 999876089398845452) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399416036) (lf 120955675049996) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12147957893) (lf 3408249) (lf 12147957893) (lf 12147957893)) (node (lf 466967) (lf 1080958479843557416) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 16577511494) (lf 14430150857) (lf 14430150857)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282651873420) (lf 1026927928699289640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221912093) (lf 9150422825756193669166) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008927827197329564) (lf 639588113840177160) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653501) (lf 8117459189826991996954) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412490009117514285188) (lf 16107765955) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575985) (lf 9371972933313251541088) (lf 8657575985) (lf 8657575985)) (node (lf 107598678076771388835266596) (lf 1071953475719790600) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9482770504547611443392) (lf 120958090969136) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1188972293469052934) (lf 3293511) (lf 8707854102468317904964) (lf 1188972293469052934)) (node (lf 35737416605737) (lf 9371810766343270563868) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 12013748250) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 8191237151226128269324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1135017068535447592) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 1112496871911751728) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 8781532962685419290638) (lf 974935) (lf 974935))) (node (node (lf 999886538786652302) (lf 131954482970668) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021045) (lf 9298023806540972556346) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025162911) (lf 792711602964119560) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634747998) (lf 107763145932836) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15503515783) (lf 131956428505155) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 2023475) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 999907975236206600) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 122058944790596) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3326241) (lf 130856782774366) (lf 1204357)) (node (lf 26941055082509) (lf 1144052856904466556) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489772093634) (lf 107764152565768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960547) (lf 7305550241306580729868) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 3539287) (lf 8781713137456840015942) (lf 9961593105864873598986)) (node (lf 12953460905) (lf 1080989265364287516) (lf 12953460905) (lf 12953460905)) (node (lf 121510330785989) (lf 1153006175592538138) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007733) (lf 8781650055176219508748) (lf 1007733) (lf 1007733))) (node (node (lf 120407194820755) (lf 109961632899100) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 900822191598682156) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 108857020432435) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 738675006653104154) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235063971) (lf 1116999922052169780) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 1153006175592333320) (lf 6510321745) (lf 6510321745)) (node (lf 70927023611969) (lf 8117450188125295378468) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 1071953475720052784) (lf 2483101701)) (node (lf 130304812884133) (lf 7084306414808068325404) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695883) (lf 1112473779751305228) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517228) (lf 7231862344203410636812) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1237139) (lf 3260781) (lf 9445795936206219739228) (lf 1237139)) (node (lf 11363716799950966136882) (lf 1144024267119116318) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104419007622332438) (lf 1062939679999754276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 738668409583337486) (lf 1859763) (lf 1859763))) (node (node (lf 6241624093) (lf 1026927928028200990) (lf 6241624093) (lf 6241624093)) (node (lf 35738222026797) (lf 8412724198492798189612) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441811996) (lf 135805658841168) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 7305757414586021543962) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413499043) (lf 1035935129564659776) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 139654084493438) (lf 17114325167) (lf 17114325167)) (node (lf 8634112179769926238370) (lf 655368) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 8191345250811324891172) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 8781713131959281877052) (lf 1543626759)) (node (lf 131404458762415) (lf 7084360458003596869660) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1112518859728715788) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399366828) (lf 140746884644876) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 954848893111255172) (lf 3506553) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515687) (lf 7084387486198430908456) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 2023504) (lf 16711950551) (lf 16711950551)) (node (lf 16712114389) (lf 8117360104038119899150) (lf 16712114389) (lf 16712114389))) (node (node (lf 2080563215) (lf 131954482937896) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 7084387492795500675124) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 846753699786227720) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 990876586591518746) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 139651399532611) (lf 1368103) (lf 1368103)) (node (lf 106115557171377) (lf 1135039062526099552) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 999902477677985800) (lf 134706081079493) (lf 134706081079493)) (node (lf 3252619) (lf 140749300564016) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221195) (lf 3342667) (lf 8781650085962545086532) (lf 221195)) (node (lf 1369129474381414440) (lf 1035937875927810076) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 846775146571595802) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 891789697402585100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 878300893584719896) (lf 14429642887) (lf 14429642887)) (node (lf 3825639449) (lf 9298113868637915480104) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 1112519961656279088) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 8191246159524894654478) (lf 2023639) (lf 2023639))) (node (node (lf 2080612377) (lf 1135014320024813612) (lf 2080612377) (lf 2080612377)) (node (lf 106115557138605) (lf 8486511182484352008250) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612319) (lf 78070694395912) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 122056797306916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3288670245) (lf 1144037463741677664) (lf 3288670245) (lf 3288670245)) (node (lf 1459221260487139394) (lf 135805658841139) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143297191) (lf 120952453726216) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 13288210502) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 140750776959046) (lf 286725)) (node (lf 89462576903014139050622984) (lf 1144039662764933220) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1026937276696404162) (lf 98417296834568) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 1062970465587003400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1206980094170578948) (lf 3293521) (lf 999907975236288582) (lf 1206980094170578948)) (node (lf 11879702697) (lf 8412670146501176623132) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 1112497969947000858) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 9445624755439914237964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218440) (lf 131954482806808) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 1080989266169593896) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1071960072789655603) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 8191345238716696985614) (lf 17249018041) (lf 17249018041))) (node (node (lf 6510092319) (lf 1026927929101942830) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472861) (lf 1035937878343729216) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 738675003700232200) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106334) (lf 7305703376888051138596) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335431) (lf 3408175) (lf 7305793455477668479024) (lf 1335431)) (node (lf 33538124849165) (lf 1144024266716463128) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 7986610184) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 8781289767206029213708) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892968591) (lf 3342685) (lf 1071977664975962192) (lf 13892968591)) (node (lf 1466419) (lf 1117024659453181980) (lf 1466419) (lf 1466419)) (node (lf 1810645) (lf 846775147242684452) (lf 1810645) (lf 1810645)) (node (lf 2056437) (lf 84671925010446) (lf 2056437) (lf 2056437))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751533025091634) (lf 1080969475228434476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 999907980940656710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 108861986488346) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528357437477) (lf 1008913531397734458) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 1135030264822464608) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 891802890870751240) (lf 17248821471) (lf 17248821471)) (node (lf 14167680482238421270592) (lf 891802891542118436) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1155205) (lf 3473719) (lf 8117450201319434911804) (lf 1155205)) (node (lf 1062946280693858444) (lf 8412471988117571960860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1925259) (lf 1112492471449255948) (lf 1925259) (lf 1925259)) (node (lf 139104127639781) (lf 8707601870102859120652) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 1144046257351671838) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038151) (lf 12617932860) (lf 14967038151) (lf 14967038151)) (node (lf 8121131109) (lf 103363622961166) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914386186381) (lf 878300894658461736) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 9298185928430976794668) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733455517) (lf 1071977664975962163) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768221) (lf 882790194729222170) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575999) (lf 9150593983432754987092) (lf 8657575999) (lf 8657575999)) (node (lf 7315693637) (lf 17180917768) (lf 7315693637) (lf 7315693637)) (node (lf 141303956250817) (lf 9445732855025110859812) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9445624786226239815748) (lf 11208351879)) (node (lf 1071961176731410598) (lf 900822190524940316) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 806229005224329230) (lf 16040845519) (lf 16040845519)) (node (lf 13503516619794991923246) (lf 8781442889593360089100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 1080969474959999016) (lf 1466519) (lf 1466519)) (node (lf 15101239497) (lf 15838576691) (lf 15101239497) (lf 15101239497)) (node (lf 16443547861) (lf 7305757407988951777294) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076311) (lf 878304193461829676) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 1008916279774150708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664186958) (lf 999876089398525960) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513899808129212) (lf 8781641055673546145818) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 1135023663659057236) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151800) (lf 1080990369707769956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260004) (lf 990899676335603720) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 122058407919676) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286727) (lf 3195163) (lf 15972810832) (lf 286727)) (node (lf 828759099802173604) (lf 1144040762276560998) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026937276495052932) (lf 1466376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8120999977) (lf 1071978764487606280) (lf 8120999977) (lf 8120999977))) (node (node (lf 11610988677) (lf 3490133) (lf 8191345269503022563398) (lf 11610988677)) (node (lf 16174686383) (lf 8412679153700431380508) (lf 16174686383) (lf 16174686383)) (node (lf 1531274456545771588) (lf 990890334647713818) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 141303419347121) (lf 1071933684510752780) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 1144046258022760488) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 107760126132292) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 8781713106670514438158) (lf 8389615723) (lf 8389615723))) (node (node (lf 6510092313) (lf 878304193998700596) (lf 6510092313) (lf 6510092313)) (node (lf 139100905906333) (lf 1080987068756918336) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 882790193923571720) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 8781442902787499622436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3211569) (lf 8707746005082144538672) (lf 1597579)) (node (lf 103915728511141) (lf 7895918118056491204636) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 122057803939848) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 7231817308207136849932) (lf 1941613) (lf 1941613))) (node (node (lf 11812323468) (lf 3514795) (lf 1071986461069115472) (lf 11812323468)) (node (lf 417811) (lf 9372080982320913285148) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 1112497970618089508) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056439) (lf 8707556835206096961550) (lf 2056439) (lf 2056439))) (node (node (lf 4093878299) (lf 878294296917508126) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 1008916279237279788) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332555767837) (lf 1153030368271532102) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727731888189) (lf 129752707727386) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 88255274414894044227608610) (lf 1135014320964337722) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 1117018065336205412) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 1062939679260966920) (lf 7181475939) (lf 7181475939)) (node (lf 141304359002305) (lf 8781541981979301953572) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1613957) (lf 3391803) (lf 8117459208518689669180) (lf 1613957)) (node (lf 11142112670088899641358) (lf 900814493943431196) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6376005711) (lf 135799081926668) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823917) (lf 107761535320076) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295670931) (lf 3539315) (lf 14295670931) (lf 14295670931)) (node (lf 16443220149) (lf 7084324435803647606824) (lf 16443220149) (lf 16443220149)) (node (lf 118211661586583) (lf 13154312260) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 120955809267726) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345229) (lf 954870334661230632) (lf 14832345229) (lf 14832345229)) (node (lf 35738221977645) (lf 9298276000423524368428) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 1153042462899437660) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 8781532969282489057306) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436549) (lf 125357748936804) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575997) (lf 1080987070233313366) (lf 8657575997) (lf 8657575997)) (node (lf 6778560549) (lf 990888681219162120) (lf 6778560549) (lf 6778560549)) (node (lf 9482770506747171700928) (lf 107763951239216) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 891803995751956615) (lf 3162439) (lf 1071964470836330564) (lf 891803995751956615)) (node (lf 26941189365801) (lf 8265006121918684200988) (lf 26941189365801) (lf 26941189365801)) (node (lf 184724396580942) (lf 1062927585371848718) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 8781496932788888633356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 1035937876733116456) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 15972810803) (lf 14295834777) (lf 14295834777)) (node (lf 991351) (lf 8117450176030667472910) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 1008913530458210348) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472891) (lf 1144046258828066868) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424395685918) (lf 693632409685573640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023726687) (lf 8781713113267584204826) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 565315) (lf 1144050660901109880) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 1153029265336860680) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 130856648556636) (lf 77978150488493595035746308)) (node (lf 101166882300068) (lf 139654084452478) (lf 101166882300068) (lf 101166882300068)) (node (lf 12027736546106338197510) (lf 103362079457288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 1153052355081388040) (lf 1925227) (lf 1925227))) (node (node (lf 9961448981879698046982) (lf 3424599) (lf 8707863110767084290118) (lf 9961448981879698046982)) (node (lf 12953460909) (lf 1080987066340999196) (lf 12953460909) (lf 12953460909)) (node (lf 14832804051) (lf 1062947928685772826) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541424) (lf 8781641047976964751372) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 1080962878158569516) (lf 12953526425) (lf 12953526425)) (node (lf 14832853203) (lf 1071964475467087940) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 6936714446720102334490) (lf 16980599019) (lf 16980599019))) (node (node (lf 1297089473536032792) (lf 1026927929504596020) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 9298023808193998979228) (lf 1117024661869101120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338129) (lf 999883785980035080) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841345) (lf 8781496945983028166692) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 990888681219424304) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 9150296715071022415900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695939) (lf 140749501890568) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 8707556834106585333772) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1204243) (lf 3178861) (lf 8781650099156684619868) (lf 1204243)) (node (lf 1466515) (lf 9371783745845017919518) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 990882084149420068) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 6936714440123032567822) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 878307491057238046) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004372998078618) (lf 9298113870836938735660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839366271999406669852) (lf 135805524607056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 7305703371390492999706) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88255274414894044227608580) (lf 963877535526600768) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819325087) (lf 1144040762612105318) (lf 12819325087) (lf 12819325087)) (node (lf 15772475619) (lf 12616957960) (lf 15772475619) (lf 15772475619)) (node (lf 141304358904001) (lf 1062939679261327396) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543577607) (lf 3195197) (lf 9445624781828193304636) (lf 1543577607)) (node (lf 97318524477583) (lf 9297933718055750565916) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 999897532962947084) (lf 7449731143) (lf 7449731143)) (node (lf 1080994218402152620) (lf 122055186694156) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295670937) (lf 3424633) (lf 14295670937) (lf 14295670937)) (node (lf 93696104730989123072213014) (lf 9297933724652820332584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711868629) (lf 655411) (lf 16711868629) (lf 16711868629)) (node (lf 7852433461) (lf 140747018862606) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 1035935127954047016) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 1035937877135769646) (lf 68723839311917) (lf 68723839311917)) (node (lf 1135030266232520860) (lf 693631310173929480) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 8707755000186771390490) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526037914533249156) (lf 136352865214584) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1080990369439334496) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497681093) (lf 882808885621522440) (lf 130307497681093) (lf 130307497681093)) (node (lf 9482761497348356702400) (lf 122057602613296) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1188972293469052932) (lf 3342663) (lf 8781641078763290329156) (lf 1188972293469052932)) (node (lf 1369121227842879528) (lf 954873082634993692) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 22549364817) (lf 16577151002) (lf 22549364817) (lf 22549364817)) (node (lf 140203773485287) (lf 8707745985290935238668) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642899) (lf 3309953) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1144024267790204968) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 1112497971423395888) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 9445615749340171108366) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 1116987274916986924) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 103916399599773) (lf 131954818629690) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025097375) (lf 846754799297871880) (lf 123710025097375) (lf 123710025097375)) (node (lf 115457138711704186634747966) (lf 108862657576996) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8486285992611741450374) (lf 131956429316192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 135802974158899) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1062958370958917640) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 129755526299716) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 130857722298476) (lf 1335429)) (node (lf 59926672416805) (lf 7084252369413516525592) (lf 59926672416805) (lf 59926672416805)) (node (lf 7896134315035445444742) (lf 107760126033928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 639588118269378572) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480967) (lf 3178845) (lf 9445795924111591833670) (lf 10671480967)) (node (lf 132504104607913) (lf 9150611967044938924060) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804051) (lf 11006271524) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 9445732841830971326476) (lf 958547) (lf 958547))) (node (node (lf 120409073901723) (lf 109964250284060) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 8412553061706957799468) (lf 16711622809) (lf 16711622809)) (node (lf 16846151899) (lf 108863664291910) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 8707601877799440515098) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235080355) (lf 1135014320561684532) (lf 15235080355) (lf 15235080355)) (node (lf 8523358271) (lf 1144030867007455316) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 11006148616) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 8191237164420267802660) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 8191345257408394657840) (lf 4630585349)) (node (lf 130303739076749) (lf 900812294920142876) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794243) (lf 806234502648332300) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 7305649320498383061004) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1269907) (lf 3309933) (lf 8781713150650979549278) (lf 1269907)) (node (lf 11363716797751741530148) (lf 1080987066475216926) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104422856248573974) (lf 1153057305299779620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1728691) (lf 8191093037137563779086) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569869) (lf 131954482855966) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026781) (lf 1080987067414741036) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 140749501890640) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672121417788) (lf 8117414153830718210074) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125905692565667) (lf 131954280783936) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 1144050658216755320) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 14764703752) (lf 1876069) (lf 1876069)) (node (lf 141304224686305) (lf 8707854084876131860516) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 8117459212916736180292) (lf 2617368583)) (node (lf 131403519221903) (lf 8264952078723155656732) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1071955127001006092) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 7231916387398939181068) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519273106) (lf 3539321) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515671) (lf 900822191330246696) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 14764703795) (lf 15101255833) (lf 15101255833)) (node (lf 16712114357) (lf 8191147080333092323342) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112399) (lf 1116999921246863400) (lf 4228112399) (lf 4228112399)) (node (lf 95507501207548606221221916) (lf 1080966177230372916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 882782497342062600) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 999883785980477466) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154452519) (lf 139651400097918) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 1144046261780856928) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079461) (lf 1062952873400696840) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 107764756545596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155211) (lf 3178833) (lf 9445732872617296904260) (lf 1155211)) (node (lf 97318524526761) (lf 131954818383900) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 1112492472388780058) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 8117459182130410602508) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 1080981569588084776) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 882808893070671932) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 8707754993589701623822) (lf 2039929) (lf 2039929))) (node (node (lf 4362330141) (lf 1144021519279570988) (lf 4362330141) (lf 4362330141)) (node (lf 106115557138589) (lf 1080987068354265146) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699579551) (lf 999877188910170120) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358887647) (lf 129753378816036) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31338833158153) (lf 1035953271707844708) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459212463387459588) (lf 98415686025224) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1108016365720846534) (lf 122052099571720) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211535) (lf 120959567364166) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p37099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f290bd0910b3a485a91cc3cb246548de2ce9226a42f485c84852358b3a04f445e910f0a7148b62289229243a401c22583cb085e48b43bf909d0c7a48ce45c88e3105e488a918c5a70b0d48be6fa8df91bf648ae28a877f245548b628a922b8b4a161a914cfe10446400a913c13d0a714876217921d0c7a22e44718881244b168423b5223840a09f2910c083017e44f28f7c03b23dd487e13680b4a43b114c77f9053079a112c90e8081089e425c3c8826d07d2168490b89b921221454909521d889e425c2c692170b46424290dc1390115485e2298eff0102414c2279097242e04ac09b8f57243302fc2908122a42f10b429c88a31182221423b5215885e425c82882230c79484e2c38b8f242319b434a520f80760222906c1fb241711dc904c27d240f477444351ef885e47ba902c6fd0df2162a901c6fd0df21602900c2e50d7a18028ffc03f0b9e0804459c8b3080147f604387f10fe62384471880d0fd2044c0068072a3f7168485c51f9894a1c1427f51f7807601ca408c8c1102147d63468682a3e7131c2c051f184ca1a1a88cc1fd223147be8f38088a3db12ac06e51eb8e7608b409f863d21ba022a452c78b114947a615b82b5006d479e86e863ca3cb081457851e38e5218f28f0c7030d81477e2278ff4a3bb22b441a51db8efe1f328ecc889114e11bc2168536a347010c8d151d78056007404951d5809e12c420451598b3a11da3c5c8ad117d1626028840c8b0b162421c85848ce710ec22185828cdb19cc336844886e31be41dc9158865f1be43c542d385660dc4169832f009a06f405f8036a38b0acc8e247fd8ffa23843f351d3888a4746253855890fb21f421a51cf90ca22028e6c043239702248e4c46f238f1fec42e8888a38b0edc19751c387660f928e0c073237f23443f551bd91c622e28ddc08301020ec407d8172a3730ecc3db83eaa36f137c2c551b5834a3dc2194c2ab021e0ca28d9c2ab065123be16f82db02e523b647788eca363144c0b18112a35f0bac1f551ada34202228d5c7ff10cb238c43251a9a24e10028d3d0e10fe1468e8d18086a34b129c2aa51a387fe46863fd885d10d9467e43988d11001467645488e110fd466e46c883a909b23bc4265199861e08528cbc2a1016146560f58602a3230ebc8c8519381d611e425e519183ce0a1413251578dee455a8c7c20f05d20faa8c6c4c70b05462e14a8698a313125c36051878d6e1d928c2c6f7063a455a8c1c3bd0d01460617482db042945fe18a83b3053e0f92384c6f7063a1c2241fc6f70e111f8e3f1883e857b0aa415e517d8df21c543c3488d91ce22323f0c7e1020d45ee1bf917985460fa28adc6fb22b5231614d8246904b2314412517785661c8419b51759caa04c471548d791b2235a8b9c2a307d5237637087648fc31f8446e515f81060acc8af51718e2a1d8a4bdc83911a925b64b6879f12f545be1df817282f3129c071417582ea0bac0bc516d85361a628b5c7f311c6205a8b4c6e10c9a17948b3c6b50ec145963728764a2c71b9438a876490bf1f8c42f51618b621792404c8d91011457e1d6832ea2bb1bdc36d915b05ba1c22463c6f70dbe0c4c38447e58fca231c35148079072201a8adc5b10c0520e64738838a2b31c843c548418fca210416b51578db21c228aac6b905e9454e040807f0159202e38a8761046e1d923f0c7e11015433615990cca2a30acc37c87210d81453e15882d2a29b3dc47ec822b1c95452e1168fcca2930e848a3c711064f0aac19350cd8e4243328a2c081228701fc058489391de224a8a0c7150f1144fe0cd81f6a27b146c091476b85660cc435782f48ecf1dac3538766a27728f456c834515b944e6159871b066944de37087690d6a179a89ac2b3065d17be37187688bd31bec0f785b90c010fb62f486a90bdd0fa61f682db07d144ce5cb8bed0f2e2fba898c6e70bc90c6e18d8214a25f0f841ed82f4a25b131c20f512ba22e171c459c86b0c261f7e3ef88b2a253445488b9127917644964688866a2470ba41f244bf8dea12fa890c04b0815094e12982d7223f20a446c884488430fd4210482b918a20aa88ec2b701ea433a10bc1eb0c09084610882dd042d446e0f985b10c014466020821d011209dc3f988e3105d445e1f785c7007e10023eec0890fea1f744338400a22b171c31d5113861a0f9a888c7f7221f2304451510d87de174c0228400a217172410081b0a213188c8848035003e068430185e10cfa103c32a871f0dc611fc360510983de07b43405107807a080403951058c461122881c86b104722b441151018a3a1b0287fc24d013543f62908448a1b7010486d808980f2022287dc04521f307ec87bc05b00e5026e03d809aa1eb01140fe85cf036143ce18b83eaa1e312ec877c6a3112a43b647388c890df238443750eb903e238c3f450e985ae20dc4778840a1cf018404d50d3877e1c5486950e58fe2438e47087fca1c3238440650df901e238c3ff50dd917e22b43fc50db83621fd4410c8d11041436629686cf0e79435e1cc82ab067a0c9a86ac4790975434e37c85790f5a1e2a868c4670d09433e37d81eb05e943361dc8336a1970ee43908332a19311ac05441c98376072401b50c783e6181a5f5cbeb0c162c2a862c1eb0c01430e26880f30a090926149809104912f4637986f517a12d561cc839b16a9) (ReplayFast.packedGroup 6 0x10e42aa527984ae44fa461c8ad118549de1f984a3081d19a63b78668a4eb11ac939c25f0d0149c602681d48fbb010c11585d30fb949be03c926ea24f449c31d526d808649b2937c03b24d91fbe42e87eea4db11c444087f3010d49ae21692698e7614e2876c05b23ed076e16b86a321da210a0e9c1db003e074a933c16505e9499628b86c0a4c700cc0639252a3f347e4360523ba476115422b90ac903304e440c484b85ae2184425480f91c6203a930c03101c139b618a83e29c5b3cfc71681311cd93cfe096813b1e7d497e1028074a4bb1fa43f9c8e30fe5496e0e28210a49b0fdc2245249844a3fa290cc3f300a2102a826d0470e66413290ac0832431432e15990ca918326e44e387991385228e45188c110d148469088e93026e38d2908c133027e3d8a8fec71f065d469601d91fca23f1e04131868286670acc1db8332a0a30ec41f182df02ed38ce09c812f027a38ca613c6b50c56180c34348c98b3e14e245ec2b3066522e639a873b1e15219e360924f07f2112242cc3cb04f120a600c911e88fb11f4360480d8b464692192c20521ed0646192844d03223f8a215c8c90d4506461928455089a10bc2158191214642ac39d82230c7a22e4471882f0796488c6ff4191864a219c90f842b064a0644828469b808e050405f80e283234844226816b032210c6097813d1eb90646908816b02ae088c226842f242a18f445b88b9117a238447188c1101a205c417885907960d9c1b1845708b2113413c827d03221a6c61384311b251a6e17d83a103be0aa408181fb0d3623644148254a42b1cec8045211844611342179215089a115c80787350e7642a42d3844d0e7637f439a90a9044610bc89490690096484290ac63d1172238c41783cb244636f2909c02703a948463bf83cb04461134225842f0b0e10fc102827d225220bc83488e30956496a88fc02703a110ae1928455089a402c2d1842a903304bc718442b864a20642159051889a1164766442b88aa1134805842b10cf1134806442b8a2a487c13683e9089a112c217842b04460f2c88f863d117222ec47188d1105e219c908816b20a204ac0978555090e12c47a392151b2541461e5807f04da112c8288695029e29cc48d855508921b8c3158762a42309b4926858700fe02a4014921324224922828d051164d447e2268735202110c60ef845708b210c4216836306ce0aac17d83a1022602e445f4819864a113440c900c917f0b5c88f825490330c9445f881924b9492655c8b27030241460488a70917f0c94111842f249218f445f88ad0ff211348288e52a493487c39483252492497622684552015496e20788b90b7e18ea924c5152491496602185c70fb90c961928fe0a4af1e0c360525591422202928c8b911c62202926c24b04f101de243855880eb01dc00080748fd709f43f588d1106146a688a85c7235149061f992410aa5492e1df832ea4871fdc4048196a48312bc24e9252912f1f4c3e6831907c5169646c889686630acc19843259ffa0c942d29241200520d645688352445490639d8ffea4631dfc91845a58b4a4912915c5a90aad34be444881d90ba20722d2d21f08a2114c1928729089614546978eff1e021cd478185a524561dfc2ab85530b02052407d81730762490a697c451243e0c94394924102e205ac926851500fe09b4225924b24a20fa46978d311eb60f2c097814f0ab2246c259849f24a7493c22452518a2a16943bf85530b021bf423e84d7094a1f441f182d9249e11241fc86c1226a1c9a927c62b0c521b02920c3250e52487c920924d8e6a400a920c44b24821144925c51521421694924c14f0aad491e1e58194a48b113c800524389ae1f42920d22b200d48fe0eb923d858a0bd291dd2392116116c843523988a2113c84c52378202037291ac6a90d6a1da2919c77f0d0548be38d8330a453112490ec3f90d81215e4718856a4370c5c1f152178b2214e28f7c2c501c10c961928ffc8ff721743fd4325864a47ba90ac03f07fd47be2298ecaa0af128c2aa50518862486a192d21702ae48a4227832520a2414c0b58f3d1bb210bc31e88bd1182228c45c88e31102205c227905123de39ac90a8131209e20649129056a42b113c8289215209e206482b85a107aa065290ac42d0b3a14e240cc515029e16948d24325889e0c946fa8325089e48541e5922924650c9690e83249013230440c4325a452485c0ab816b1b2204bc21783250c7a400a192c3cb08a2114c218842d116e22e445e88e111c623044068817105e216408a8113032209e413e8367064a02e40ef82fb04aa041c4048828a43b48741e59229085e48d431e9091244648bc41788a191c6228291ac8bd1182228c9178ffea43b485c0b5921f2452055c218842f085a48e431e8f57079604bc911882f1066238c460880f10ae20640898367032202dc15c8101029e011c06d483b8796488a34dc84510760b5c34d82bea42f114c2289229089e112c217921d242e3c0477f8efd1e063b9c915863d1df622f446088a3245f10b491b521788a248a490e844f089610bc040921720a2415c82990550c7a48ac45e904f1182228c2279051085a167429c812b0262486479e522d840a01ca90bc45124524874227844b085e10b490b8df7245e18f491a8df2a42f48a422783cb242e48cc90a5217a45a10bc91492172472)) (q (ReplayFast.packedGroup 6 0x109c204537d83de16e40d0537b8b46154a9bcc5150b4615542ab84a5092e48a63a4931124514dde37085e6a6eb116c4235313a62602329b9c94d0c1e275a9b8c49f26214dbe0b7817105e94b262c992c8a6db05149b5c0bf024d4da622481270e460cc29b3c7e926cb1fcc9405363846602d29b0c1c1006d4d7e08582f4a6bb056c2898112a3df042c8f7535b8bd210929acc06500ce0bd29abc0510a4a148c949840ea6ab05a49335333817e4ccc9454879911e21e29a9c23303a54cce093816926654d46253804f20ae13d406e44bb88f212ec248934f911a22529a6d26f0bb6480493283f3094e020423485a30892154c38b929301824cea9a5d12d0b15227625584089097212c44e84bb116a142c29b534989424a4a408c50f02b2204408950fda49e43f29a3c10b02120bd29a2c10510962272990c3f52641468e0a291a2a68701b417a534188ba058404c533f876e0cc299ec3f925d54cee2608484a673018422c8159025a439604c90e5010d4cde3ac84b30ab14cd631190fd810643f2999c8610ab14cc62ac8127265f0edc430532d8bc24b3a995c20121ed4ca602a8070a64f010c2e39325a626021a954c5bf2551467e20b919f01314c8e11f804901254c86311927ea63f0874044531d810602fc06d81b9006d4c6e06d86eb01b94c6622b85f508254c5e021821d0b9e4c560449313a3421002988c627261f1894360530d81b60374375914ea617105c12585f10d01039607281aca6134994360862708914c1e2df8400a60b10d4455530387e61122980c6570cb61d4c34b52bb88ae4aea97fc4c309094bf60fc8072a3db013c8f6527788ba49da97dc0c109094be601881d4a433178490c52f7882e467c87340e58572037e072801d01bd4bd6907925d23ed4bce00790daa5e300ec10092bf250647da977c5d70bba101493285590c8f191c22452ed8a461b02975c65525d31d643a4924da4ca493436052e7a5ce021a967c62304664b3a973c7f5237e01c293bc1630131212602885e124ed18864248620a5cb1d4c32a52e38e521952970c7f101194b7e02885e1081d4b7625484068f1f1f5c3ea87150f1d4b6e1dc87210f1d4b662d88600a5af1ea43b2528d88ae4a3296ac43b0cad4b4e255840ea5a3188c967c68b0cad43fe22f90fea59b189c31284a9893212a436052cb8a1e045a964c5090a6d4b1e3fd8086a58b1fc404352bb8b9e4aea961c86f10c54b0626580fea57f173c20052bd834e100295dc4010bea218c4378416a573177432d86e3081d4ade3718764a56b196c2a8840ea567011c07152b1884e4482957c77f0b014ab607a80f9006d4aae8718098902320444018098a5531ca431f52a7809649da952c7330c8143f623390fca5471b9c2f352a181ba1ba40e68311229d43fe02a90fea53f096c198529d88ca01a412580a8a537066c01b48f58a1e045242ac85511e94a66027840ea52f18f494ac4330a714a4e2ed85e30d814a3e870850f251e044a948c84311e54a3e00a8846a51b17d420b528b817e048a940c03b010d49be0279276a4b3015404c523b844a483a91cc463083d48be02a809aa363119403480a8a34702fc06e51938b0e44b639083b90661447e12690e6a213058c46690d5801a0262861c03101b5309e21c910891670fbc45948f78d5e309a473c0792345239637e90c291c7113493748e1889a11c246cc3ef24b11f761f787dc91a311ac88f48cf8dea464a466c07d2361232e230912c87ff0fbc1ff440387de100a1fec3ef07f910061f7840089771bd425d48b58dea4352380c6ef0e0112f637a84bc8ef31bc43bc47758de21dd23bdc6f10ef51dde3788776822301f4088411780fa045a08ac07d0229104e1f88412882f0fc420b48af8c122ee2089c07d0225027603d809c85770aa415d42bf85520afa04bc07b012d026603d8098882b0fc420a408780f2021a045c0790115023603c808c90c30acc917485da476113491c485590c22152424c8d91091210e46c884290272174409480590ba201221ac8e30869207e471881e913722bc44d488f915e223a215c8e7085522b647388e4909f239c42748a9915a23da42dc8ad10b5005e468801690e72344439484791c2211a3ecc8e10fb121ee47088a88d47233c3514879919a1a8a424c8cb0d45188645a8620886b21ec21a484790f210d216bc84905ad211642382d69087211416b47db90860b5a00bc7db002d1f663ec8016a1cf116403d90e6a32b1bec8ca51418df245022c4c3f30b1145fe3db917ea27b020c89e511b8df6446a10bc6fb042d049604181248243020c09041278106049a094c083025110961fa8424883b0fd420e50c981024322054c08101511e1e37c8786866f0acc19b433585660cd23c7c6f90f1d1e2637c87888247020c091448587ee1212049c07f012510261f984088f1b1be43c646038df6180a863c6fb218d181e37d86068bff1bec2ff50c58df64312300c6fb0c01181637d860488470fd4211441f87ea107a2dec3f90b79101e1f98406881f0fcc207440d87e61032205c3f30815068615a81a089a31bf4268520187e64a02359c6b3240147561f991d4a5131ee48c24bd18dde2f42890c3f322414a1e2438554a50b17f40fb528390ca1fa2940c051095e178c207527f88c61122932c51924c949f61fa842723a94636230918ca4f7) (q (ReplayFast.packedGroup 6 0x3ac25d54e1862e0f9aa6fc427080d53764bd82bea9b7055c86454d9852e0fa299fc127267e048aa6bc7f5224a535602292bea9a7013407094d18062075aa67c45928d55336229846ea997058c92c54c9844e0232a63c75f0eba1792a62c15101bd530e3648700a983152c3718760a97f15e41df878ca97b52f475c85c71d8152f62e785c91de552ee0a98092a9734a4c591c051081d2c4e1168b12963708cca244b1980aa4aac039417985620adc0bc4b13844e3dfa588cb1116562c6419d8b2296232c4458d834716252c461a08353162152de2b084ba81e303c40768036a96b00fc03854b380860222a58c45301354ace15882b7256552be01f803d195552b63ab855aa95707f458354a990fe11c2884d0e121c6117488454a78fe6220423854a58b8e1002a51c68928914a0e94190f6a64b010c99240f781ee00daa50c5f9084947fe1f791fea93f110c21c949d8df61be4343409780aa025aa4dc7e30d4552662af88b4a92f114c04e4aed8b922bb2a4ac45308e1524e8e78470a92308140fe8daea91f110c344865495471834551548d808646b41ff548b888610e4a44c6fb0df219f2a43c05500e552160358420a7c7013406d50dfa3ba4f8a466d0df11994f0e02680df01ba0ac49e1548395e22eb43078bb8a903134420c8504a8ff18642288846a3eb1dfc8fa456f82ae12dc2b7547d82ae160aa3dd0d5022551e609a850f022551de2878538a8eb1424227843489af135c20f54738fea1fcc892888107fe11bc243858d0ab551c6030841686671c6c199546f80865032a36c76f0ad9479e8f3808ca8d7018420a453b914614eaa34c3ff114614daa33c2c301b5519602d8414a8c7473c1ff5461826a201e021808686f30064012851b0292049c89e80930aae0edc1bc8860820f0afc4038106a8bf231c0e8545d8ce207cc300545b83ce083aa2cc521024907b601b91e903da0bd2a2bc7170e3211229bfc04f26fd51561d48776a8a7006401381d8a1bb01042e490dca8a30dfc1f34bb58d9e0c0c1a982bc975f1eac1de867522812eae337878c866704641994af397562bcc577860915d92eae5d7860f0c1a2eaa5d7cbb50c162ebaa27c44f08da46742b35129a22e44a4892842f289b220c238544b88a611c4402809aa893188c32c54478e2a0cba90bc509242d4f2e03d81630a264f2c04c54458a2a119c2245443808208ac0445441a51a0004043543f8d1611ac340543d88a211c2a1dc80521cd50e62fa9432a1a31dfc868543780b650d6a18928ca867184c3ef8874a8634f9c470542f8462024aa16c13b27ca4fc2a15c5a927d550a630b87290cb1509e2429310916f15542ad85070e52211c45b863ca84b10ec339c6730b020efc3c4533d8c464cf42245423a37e1432285c05b0a12142a9c7d38f2515508602d803f07de1fa4438888100e2105423781030b2e062c04388e70fea12ec89286d30801507e2218656a83b146c2aa541b88861552a0cc047029e024aa0bc497094a4c42a0ac521282705049455411a81e471c9f8540f8076503609d8086a8174fb423754098a36049aa03c467255d4aae95587e6a80b143c29b530f8cba195c38b930ea80708ac7f45401802e1fd29fbc6270c4a12bc24e86c0a6a310a49a893f71b6d4ffe955887ea7ef4fdc7f153fd8b3a4fee0ac93f988a64fd42374805900a22229fbcfcd1fc2113402d93f71ee600f499587e7237e438c44193f11fca20340558fe726823b1a9fbc44d009608c405580931d8e050479188e102b24fd643f90e324b14fce0ac8098a7e3167423753ef807a4cac47093ed8fde22229ebd3d7082d4d46214804f08524d4472684ab1fc636dc7f0840f00b600ec47188e1025604b444191bf265601c408080dd017e3d042f08f16a7d71d4c2a953538bc24d4a9f4c86102514f9e4398882a7cb471c04353db88d2160a9a8c4291fc64d449ed8e4ca6a34d4472653d5a5f6493a9a8c4ab04563dcc6648cc727aa04ac096813b1e463f9405f935726a14f8e4438470a7b74f6c7f050dd8c76437404453e180764f7e47093dda38e02229edc8e111021fcc9078db6a7b3143c21a53d78c1643da9eace4d1b6e238c7f0482da1c620b2881d10308014f4e290817aa7a3073406f53cf90ca0ffa9e6c6230d054f2e402887ca35700fc22c9259235610029e4c16b24294f1e21c80a525154a8602592a0a7431ba49d053c589ea415a875c20121d54f0e05e82f4a7831004435886d10461fbc9dfc1b1277b003c03953bb86621c8c22453b98e52196a45ec71b11794ede08080e0a1d700f42e4932b21d606c29dad10303614ece01b80cd03b1094e1d08252a7631fbc03953af8b621b029d6c51f0a3a4e2a9d5c06108b202629d4c7ff274b219488b53a38996107a286c03f07fe4e94038450b8a1a142c01f841500e203a49d153a78c6a14e29d2c487246d4e8e1ff8401082a105c24585ad21e1476e34691da901b14540a7880ca54302fc34d92a101254e860e6914ea6ff12ac9bf539f824e4cbc091539d87fe228c964539b8a2a131c9cb8449273316dc2125397898e1804212539590f6227a9c9c5570aaa1b8c38b86c08cef145426385a3084a19dc2c053918e420ee43c4538f876e049a9c6c5250a464e2e2eb85dd0d814e263f3886f25194e1e9649341270b2014453538382b249629c0c4a326ff) (ReplayFast.packedGroup 6 0x6d4021951900ee086411e80890ff2208c1568cc121ea327a03bc0770b7e010caf88cd680ef06d4aec875f0cb6188c6778443036a01dcaec5519abb257e43118cef088606d403bc75f19ae50f444087f310ca201ca8c812b00ed57e60da875f046e010c32d86590b7e1a2cafbccef2bca335aafac58d0aad57c62298cd0abd716fcaf2531f8b9e010c98f558f9a3a3346af68470836b06d41afccc500860d7a0dac1b519810d7e11080890ff2216c1af41b58086334410c82332b1e331441181b5193d488628d927ea34f089c64f4cd1abb233148d382a7244257ac66895f119de188c345846316364b44a4487590bb24994990808318e557c6af895f3a87a335aaf8c8810fe604e440355efabca3222af6d1cf080157ae66295eb193d48868d3804307de01ec15782ad00c2116400b9401100204ac04c8157244231caaf5c5cf2bcf010c11395e70111469e15782ab025a056440391a702215766aec8cdeabd31d7cadf531fa63e0874af3c7f910465732af2c4012bc7473ca1e55e18a1215a2aefc7230c59577643d856ca8db14242c786612a6646768ce856c8b231644a3654678216519a1afc22106bd06d602182ad0552173c11381b4abb71ba42f255d999ae575e09d88070fe6575aa30c13528c2469caea55d79102566aaeac2af05564b2aa00c2af055a010ca008806a307460c33e55d3817e552c01b55d18b624312a9dc04d2a75573e2cd8472ab9b0ab4154804103694a1ea8c9287100d572e1f788e6ab93012c04955c7828a4882ae2c2ad055201040d6435f85560aa409c835eab8714649c5435f87960d7aa5ac05b296957062269514a6f714549bd55bf8a36052c2ac446d88a24afc8e7846cab7b118422446858d0a15b2addc0cb006d56e62a08448ab43113cad0523d8cf648f2adbc055268156d62848538ab67089446c521d87ee4872ad8c20526ea445a998c14f017e146c99894128a1b050405f850ca77314e430b93b8ab5f08fc32d55ad82824f22929c00f036114fe1f9849d0a7e494aad5c069119556a61f8850908aa211aad3c6810cfe0efc31595a58af20cba969c04f25a5221629b844f221e2212ad1c201007a55129fac45327ea4fc29dad3b5080156862cb846eab3f012c2518408ab3b02fc094559b88a64fc29d8c04701254dd69d8886ca35314249ba485587de46a2389c6190c751a161d28713064e21543bb467f8d0a10ec33f529b817e048233dc3f500da4a6a33cc6790cf61122accc7110e79565e36a82bc9c67020c03f8e2d9c6638b2acac52f29e1564e18594c2ab231c4c193558f8ff20222ac6c4f101b5451e4269146ab171b4415e55898d960aeaac3c30d2b0b1b948a754039ee6500c726558384563de2a81c6cb2a0556062a7876693cf020c4f3557f877a1e32abec7972af71c343bc51bb876a1a0a4b6c37d070225b22c0c083010205d4222843d23761f0c3d78580aaf316fc2438402a6cf00ec02a936700e52c6e3458b1aaaef16fc992557587620f9aab9c3130dbe453a985c459261525de1c5855892db25b44bb4447888e08cc32c5571865e19f2ab7c68f0eaa19624f3c3b5226924a63af865892432484297853113cd2486490852d1251470e18c87b3238555b636d8708aad70e0c1f4543ba8762382ab4c1532aa1559e020931eaa83114c02a82052a8155963ae86c0aac702e40738112aac301a401b555f8bfa0bd2aaec21b2a4920b687f824d105952a687194a8a9971174a65482d905a09daaa8c0492aa1556e23b9559906a221aaabc4410d0d55560b480bf26d1554e2d48698aaa308ec049554380b6550c470554f800a4d72335c069110e19ac46184330cc9495626394fe908b495429c48258ab2139c2ab4207908a2094103405d80ba057404c52aba55601c2aa6c2a314d92e2e3ce8b8aa4270064909554b804e17a4210532b807a4caaaa4c4572a29551e2d885feaa8b114c02a84712a874fb4039554188e24fb48fb553f91c24fb4876538980b64e2487b553d827a491aa9dc2cb03a154e60a193c8aa6f177c2ec86c08cd71194443887f118621ec2b6856702ae12dc0548425049617c433555358eda19aaa99c58f089e11caa10c44d284154c60b08b18aa5f11ac03485f9084154b601f888110fe220c432886f237e4f5c200552b88a211caa35c45928d554a62ef85d924c9549e311944523fa1122a49d49329494c2e03090e310de4c2c04d5525879609f2a91c50f0262044aa90c13d0b261424934551f8c86192456a551da4a218eaa8dc03f07fd546602183fea8d721bc871806128d6026425b947caa2f110c3228558aa2b016c20b5513844a0222943c12b250d54468748bb4aa1f04ec963c539258e229aa86c0c70909232e1fa8427119546660ea81d903d64662a85d1a7010d54261fa88ca8d3f1d5432e44958a2a50aa247c4950d3e123aa83c0eb1169541629686cf09291dd63868774aa070bfc380534380d64d0aa0ec14928395406177821488eb168423a54ff8a2a11842c054fd82664422a7dc04b081d53e602a84532817502c03854f780b601c2a7ac5cf264953ce018801f01c14986026926103b153c623c8490a9df0ec4a704885910a11baa76c3b102ee0b7c1f3527f87ea49faa75c2a10d311ff602a845324b21ff4a5a54e98546520a0edc5ad03b5539e0968806a9cb01a4232841ea9c7)))) (q (q (ReplayFast.packedGroup 6 0x193408f801687270fbc03c8d33025a33c208fc2cb264a04ac1cb4017810233bc4c7801707ea11948d88d33089231cc08f83928dd728b417686ea945b28b417086eb99de005c69986eb14bd005e15782ad00860fbc03c802500a6027c00b9401110604ac096813b2be244f466f4a2d945a2fd40338d3314bf31cc1c980a90872050c092439399de31ccaaf816b0726052c6144a2d97ea0bc403386eb9a660aa46778c730dd63094054843908d22ff43af837b0b5630b452f8a5d030e28b2612cc732abe5862375c2a706ea0dcc5fe80a902d6047c61485590cb62fe4375931097fb10ec32d4bf5854e33bc5fa82f517fa04acb078cd697fb01946998c7302ca030c054843902452fee374914e97e71a9c35a85ea931f3094677436181ea1212109c98f042616fc02195f68427084c5f9898f07de01e4a0f865d181a1d4c32b843b06c202a40128053280204ac09c812d18f5084e4c780432bfe2fec5f982130556507c32e81d30ebe0e341ba8c2d14d12fee5f9898f04260fbc03c8287053a2ff42ef85d9038e320c029940102560e5c3af9609185a14945fd4c8397fa16fc8d881f901020a9c02180a91a6610dc21d8c8903921964063874b2c2254da5fec3ef00f2507c32e875f185a500402992d501512fce4c7821300862ff469c8bf3190616fc649d3250272341caf28fe2990719740e987532c192fce4c780a3013e34cc05282130086082c1048c830b7e32240b4816517e5320e0fc80430cae18948628c73054e05a40b28c9297fb028c4c7809f1a6602941098043190616fc644816902ca327415283dd17e6066ca9d4bf9892e15625f9c2a725b2323417a842517e62ff45fc943717ed327615381f904160824ae88c93991a0bd42129610991357bc64d4c838146084c32e8d4d0cba1d543af80a3131e027c69980a50426082c1048c83077e3222641c1f90cba1d7c1538c83191a195c21286250c0132260b481711936322464e8c930b5616843b78bde991b1bf407d82f49907055c153804319065844933498f8426097c311943f131e43248d8806722b64b3a4c7c62308d6097c34194890426020413682a705560efc646898f054a34742df85df0bb24c94680813924ca5124990844926a221844d24d1d8cba074c3d7960c931f188c235825f0d060efc04f943f01020a9c15582a90416433c88e8165226a4b3c0e3898f03913236311846b04be1a0c1df9489287e084c4948c8d054a0f74881961716353236311892908d6097c34183bf013e055ca44943f04260204153820b219e447488181652c2e320c32e83f50391084eb0a82131aa233bc68e96130b7e46c4612d5fd191a30941008cb09a3b084c6778d512c2a010c04f8d332abe19742df95ef02d6347415283df1852052c28d8d469a3b5854109809f1a66010c6778d512abe19742df95ef02d602941fd81f9053a5744b0c86e9028617ac1c992db191a16cc2128421125230a426d87d2991b010cafe8c2527123472614c043191a021c3f988811852335aaafccef00861d7c64695f2842758541f780790c4650fc109955f21920094029806700d250048ad812b025a04e4a0f8c7b824631eaaafc2130c4611acb0a8683287e0aac15483fb077e195c2d885eb0d4e1ba41988b5e91b720ac46d42138c4650fcb0a83ef00f224a410990c900a6019c034940122b6507c61642138c4624a423596150d065224a1f83bf04260a941ee91032c2e5122881c157054e05ac0b7955f1905084e311846b2c2a1a0c1df943f053a07ac10982df061e440c0bb96172c330e4408c8396ac2f1d54a2351038c4605ac88156158086097c0518d5119de57fcb09c043283e19743af8c2d2be7021c3f988812be558465f98bf92a862fda678c05328010d8639482ab0552010c12d88612c22021c3fc885b198a33c41e78360ac2304ac0968139024a31eab06c0a3054a579e1869574981b335c6068cee9aa3331409c95e7193d34e60ab82af0556010c66b8d01010e1fc43f990e11102044469c8c0d88a23034a088cde9a9b074c1c082a49a8f010c2ab85590b1a121c2019125110633bca958cd69a7334e46a38c9b02d654cc6a84c8d8276337a641c2af0556010cb0480870fe21fcc87088810222323464495d919052fee153813b2c1230b45fd92ec985b5834b044c2988a230a423794110b423532614cc2d2a6630a2b07c45100f249b2b06c12b2515582e2e795e49a670abc1558043025a021c3f887f321c22204088935d02ae02a42348d51287a34ca881c1f90cae16fc8814d01827204ec6805103a20631c40969324a207010c8815609827604b46465103855a0aa488181b28cd3116c33456078dc217aaac7c0432b1e581602195ed11c1580e2009601a39e54caaffc5bf2bed57f602195e4abf701dc63455e78086021c3fc885b05560aa411395e706ca16fc394865cabf30b2c0e955f1a87a3222a36c42f28d94ed602293b4820f0bf408353cb88ba4f2a408c13110214c76026931ca51f01f494755958dae5652a98c45d2a61576622693f0a1bb08ac86e52a1a54253ea95dc04525754e5e23093968cef118433b51eb80f247aaa28c30d28a150fe12f943eab130bfcac4557d873e55f2a38c45928e1528623194a0a677147499d5127a24e1002ac3c46902e20ef405455198702561a87ac04b081106d621d865880ef) (ReplayFast.packedGroup 6 0x1a41fa80810ced03b644091bd1142524c001800510b236fc2ce80ed1b6e14d6111873b04c304f494b40ed8b3a303c407804907de053416596410a6a121c06f80e329b603b4131826126bd14d6219886511420ff43188534a9b70b2c63d80e31b120094a6d9522ac8310d4a3a850f2c7f37049e48d8890b3524c002888723ba0fbcab494191b6e08641e588592a4a092c0fc84a728320864ab48db71102203c8de963f12ee19046c48729025e590c9ae85151b810d9e3c18726820f1ceca9e813d032e0d9c0738106ac7f16fcb1e8db71102215c0248977029e362403e812f2c7e18c41b382b92c82075ab1fc889103a22048de863d086a1ca4283963eac87053c2ac563d809208ecb1e56418062038ab1fc5590aa616340ca81572192024490946778cee5112b1ec14d059658ee071803103b158e60b59412a6d705049b55635807e1134a4952afa55e39646ad803f1cb61144a49552d80b654b264ec07d19394abe32f8e591ab658d4b1b95a108ee45642c685a11cae131c9575637a74a2202b1ac03f29261134728552daa5a2382b19c193276f02dc9db56318eda1a1ab17c38903ad58b6287947eac570ac415a81d6a07f167481f5629889a3f42b13c471240e09dab12c8e1239f473ca6a56238286049a3e7c76d0f9d588607782f490b3088c42c561f82b6584a957ce551cba395c72d84690a2a4aba893c5c7008a087ca49842f224d25ee4bd9502876b0ed4133561d8afe1f42b0dc279253b055c94e561580620742a62c2cb2989584e097924682e305c4b04c263236148f604081452b8e02fc071816502d248f26a8c4651aa155562879608a6630f54aaa92a492ef1a6c0a0851b283225dc99856118e520c8c11d82cb029a0e52b06c2cb072158260988536a5f34be42d487470ea24624a0e55ff894e4cc2afec26302e24322afdc3d50b320652afbc07d0a1e4fc4af9d47f10fd57c62d1851502a61552af7c23b2a754a3e9f8928f10fd030e0618128ab9b0524ac7c51b0ab1557e0ad85130ad1555613e91bd105d547642787daaa2f02fc0a080dca91b02fc0a193e2a8c3052428d8124a5f305242d492f8993701f464d543f8a425672a00d39308914f761d883e2a6db050494d536187aa09f298fd51d2b411d7697c85550eba499297ed2f90ea2499297cc5570ab6129493252678272065203bc51b00ed493628d936ca3f7167c8e4c3cf0329073e0e79360a34f007497c51a184160b140e9511d80a64bf49095103844e3de2862d59d02a9416628781350a713cfe22186589aa31bec37e80690849353632e95170cb5351e09581391e7e4f2482c4d39811a46841ff4d019a023e02699c451089e42da68ec58f0b363842680c2271fd533ee11b875f0cb933ce0218cf1a7ba11c20b7c5790afe13fa084c06502de132405e810901fd33be11b892899c704ec9644cd78caa110c2a94cc5889a330602d952c996f1a3c234825f0c4648ca658d5ed2b4132762278c9b8a26211a649c05b251931ce28785091ebd0456289815b022930a629c842d08dd30962ce85a120312fde2ce85972025112e15882b307290d9615b82b3024d0d7e07a80ef27c504462cb91fa802f57ec088835f002d0a9e2ca846e802f005c10c804301121fe442d811105560aa46628cd7054e1ca409c8364854f30a400b8cc5054e146c28384430432010c04487f9104631cc64f95cd055e1fc4a4684870b7e1fcc44090e1055611dc32a858d0ab63094238812b0d16114408b8f30854f005c10c804301121fe4154948d090e1fcc440885b18520204155844b0e521d243ac864b06ca0a9c095846f0b1a1552225c0170432010c04487f31102324ca4642a7854e112c226844907ea2fdc90e4c93890e154c2c6847698e708cc660411198521d7c00b8219008602243f890e1055e0aac1548cd7192631cc0968111022e10b43f9888128e611bc1c483770706061c5ae4c93ab7e31a6243948c985330a41af8017185208f46348017047a191498f8cb098d34c7c65b4c2998d2330400b82190086022466f83ef00f20ab415787f10fb2014c3f98881192630a466b4c9388d205ac14180a8991304ec9924c7b817e050c63d4c83817e31ee02682cb01c531e629292ec98d331cca308cde985354cc6714c25855e0aac0218cf30272021c3f887f321c222046128c79022e10b42384c258086021c3f988812b4233ec606c16b2b8d005e00b8bf5810a02d25bcc3ff14bf473c23b46eb8886196a322d46f07271fcc163c88122b1084e440953280ef0204ae381452aa9005e03b8c6904261a2c00b8a5f0dd61a3c15083930c8a16fc0e982c7118e0ba45bc91b102d231ca5bcc605185119160218c92858f084c34782a10d16005c52f81d3118e1bac15583fb07262fd463d8645181a1d246128cd708a20b1c8d884292b1e2de43078ade858f074c37288c72426020415380a519060b1c178924c990706749384c259936146c6124c7b84261a2c00b86eb0542297c909868f03a6231c5fe80a90cb6189c31282c7033649c2616d1c9010d0b1e15386011852109437e8c8d058e130c3604c2987f610a45794c25a6da326a5fac86106621c8c32d4a5f8086331467791a719ae28b6044898f88a2529a375c28f0425047e010803503a1044615782ab008604b4a858110802f084c347868b051e0a8c37585bf0c86)) (q (ReplayFast.packedGroup 6 0x595e15880e08a23187c2888846acab04b49ae56538dc217b2b28c2c10641199e228866681db2fd4076564f861a0bd2b26c4e30849592e25b84faac9308747bf4c9b88b6326a941c03f222e08149415647895a0b4407046678c32199ab22c4872a35590601f9114ac7b0b1406f563988a2383ab1bc88110ca44346cf562984461cec320561b8bea184a09bc73b026e14e29ebc05b007e4f5ab08d2510c8143c61d783e4a0831bdc28140ed81da41048788fd2abdf1ca42ad54db82ae571a878cdbd201a536c8788f78a9b736f4806911710d647749f18fe31077088c41d53e3829a55429dec14d059657bc01893e2a76b186422b8434a1e300fc88685d3043e07ec43693b50fde4ef2244c48b091243c2a69c2cb029a012406f80e3020200c403a81f92bdd53163e583e8a74b0ecc3c652af80e201cc08081f929a5332624d8cc8a447129ca625129809a48f2820ce5301db4abc076912929b6488c2288db5274a0b1c82053a588a2113c4069042858f4e9416354db81da536c911844f1fad488e9118fc9225157c6125867ea9b7488c89480ed29b601a40408677274a22048ac8fd4a9b7488c89480ed29b554b64408476a9b758a47e4522381da36d28f1c723066944ae0ad85130ad944a60768fd8a24f17f42125115889e524a682c0bf02ed3326060933a90f3053c2aa40ed81da21e46a88d05224e332482e8cae999303b443c8d511a0a445466488e122b23492664cd512252167444088a1237a14d401f8865080216fca8d84872c7a3322894d05d1a49445607688791aa234146a8956903223f26b1b84709a0b4174695487981da34147e49115224e44a403484652c6e56848ac88791f7944a60768d051f924454893912911c245647d4512981da34147e49637222b4454ad0912922b242d2894d115225201a4232912b098e10942f891fea25745647df5129a2b2238484851159102219487dd4d51efd3f260768fc9283208648944879840a44ac2f88878a1775064b21821923c53f2668280ed2a5a42ec03495a1287a00fc0409223040a3f2487d886b10da040441187ef00e6003c25394daa1f701a404082051f92041c03a50bbab423dfc85d84872a3621b43f790fb2229041e08387e8aa5b00fc4408883103e21948df951b090e3dfc0fd807500e6040400794dba832053c10c80e4835b4ef40d6522380d25684a1e808129aa3f267e486771f8944564069096a177568482e8471212e57c40c84d0581da341488a90bb2c6e50f48ac9016a333088ca9250bba22a34140769199287a55a485d8feaa3c306742de51999a0a58dc07651159a0a03b488a846b007e58dc23b915917ee466426380690b8e081421285f11165466682e8ffea22b55a404096372b4211c40c880690cee3f9c85dc22322514176226952c9a0b03b4682905d222a50f48ac90baa22b445444088652a36121c444881d009246647f483cb20362fdc80a961f027a47847975199a22a2204444881d110e4774024901f08d200fc43284010b7e3fa41e59015286e1674a9e900302ae01a48d894db098e10942f49198a0bb55a40769223287a568482e90bf079611a404088e1213a0fd4034939b098e1a4c16e82e9084a08141f181eb15cd488e076888110ca546c2438883237e221c8ee82050d2601d408082052832053c06f82190386488c91bc1891491341607696111a0a456480a5053ac3654f2682cd05222a414a8f0c141017e48dc0cb5053807e222440e8883237e221c8ee820500e6014c7f483cb04f640545fb824b20a5341644088652a3600fc2008487110646fc44391dd1a0a1e441ea85a123c20fa43b38791040a1a6403a807304f62e3c5c48b990202014c12584f3219205bc5cb8793173547862df963c9a0b445444088652a36121c444881d110646fc44391dd007e0814662807500e6040402990211a0a0f2c13d901504961674829d0c902ae54f2682c5a71a0a4784829511591022194a8d803f080216fc88a51e1898e501ca5084ff0a3a147c8f0561181da5844b1c52fd894e16a497e8554ac735684ab4808108e20644034901b0cef0fd433b562d825e065ab08c88723ba55a47f483cb2832086491154db8496086413c40ed982203b242bc07d2c5903b60768857224e367a9afc3d50ede1e9a94bc5a9167d215e42b8e131b5e49ae8e7943c90af11ac42b95a11c1a36bc02294912c4a173c4598df70be237760348879898e109242bd1cf1b5d045e23c887929e1041e43294d481db370c07681072b4250f48ac8e0f101a3822083c10708a23712083c1171102041c001885724d646f41f784350a0e36fca3a850f252e088c6ee96391b194a5e31e873b1b6d215e440811724d605341f796411b7d041e0d18881022e222440e886510ae0ffc20086d3252e36fc2ce8db704460f2c0835297880216fc1ff9115890e58f208bc881237a55a408b842f08a237841119114822f22048de83ef252e000c08b822324d618f421a87290a0e129cb215297910221948de887f07de0ffc2438117044649ac6e2863d029e25dc39485591b12141c03e947ea4d718646e24117aad236da076c08101da56842389159089a36ec6e08dbf07ea01a433b40ed9b862204450880f10ca03b4216844d089e36ec6e088591b7e1674a528005022e36dc09e926a822f05349e48d890262045cb08853890b3) (q (ReplayFast.packedGroup 6 0x2ac26053c5a78a468aaa4c22b145948a60409228a57702fc0aa44c1a86e130269bc12d1e91130695d84c11fe24b4c2f08d36a5875bb443a4d37a7123de2260ce532e865c8c69b84c1201134de027815102f2552469b875d258555260a8804f02f233743ae95491ef15c8e7298fe3027200ecb918086ae874aec7f857418182038ab9fc4b725f55cee0a8875f08965ce61f981510ebe4754258926f25de5cde21c8558ae6b178496952c3a7123eda861c03b0596013402d90ed00e207e408090c32a751d76165815123aa12c493780df0bb613d43ae52bb815650dcb9a83fb25865cec95d84c12e714aee1fd87dd2e6e4aea961c05b045e4b0c7295735a86e5cd295dd2bb1f6d5cd67f18e5302725cd2b9ec5a929595cde11b875f1a9a5cdab9dd2bb1c814b0e96182cb007e10041ff963b0b7e121c09592af24ba201ab9cd2bb1f655cde4388c92a45311a428a85a3240648a2b9ad723100d48a628a84a719924dec3ac9228ae6700fc04487f328415cc6389878b110e50f2b6ac3e10fad5a5606396d48ce705ac05444c199265a54a07443b8876168c2608672adfb5bf43fa53db8a4205ac9ed57258d1e5c92b97c68f19ad5cb63af8d4cae57031c99d57298e5214f266bc5a90ea6335ca0b8654ae4f128c2d4868f0ea650ac66b95c38a2e570ab92c7530cb95c8e3f8886f19255c8614380a8ae3f2204a1e571d9cf61dbc73a52bbae3a4aec6de571da7123792b8dc16b287d5c6605f9622ae2f143c09888c8a86750cca8a5389807a08049c443638e6a0d8a961d2c319254aee02d92baaa9317d410085c928665522b8ac0890fea46fc99552918e7614f21e4c3c92521532609994c8ae2704b404397118fe62204ad054c980825322b87c5b30c5a1a9c2f3570d88a233c40009434ae173dd4b84c22b1c9d5c1e54e8a4903522982b82c965035225c2b81cfdf044e3dd2b80d2510e2514ae29583fcabc7578c8864c43988a310c17a560787f2110432c96070cad5bfe35881a0adfb449420156fb88a2113c74e530d81de4c328c3c6ab230d5be637e84fe8a93152432d56f7825a04ec79556f38ebe5bca6a6c0430fe62194043840107fe04ac6a656f5825a04ec7ae56f3ab7e139cab251c7a38e5762b78c87b2bc1351e09d8d46addf221cb76c8c30cc95bae253942aacdb03bc0bb55658ebe59b23a6c74d2ac95ba6801822b1eed04462ce8110adcf167c85151558d5e4552b72d6bb1fc558ee165963aadc704ec6df56e1827604b46ca56df97722ecc3068af0adbb129c99356db8086089cb058de0ac770134b1d4f41825a04e47a04363879e0d8ab6cd3d3024d5b5e1c480e0adab125c24256d3810a02b2b68c51523195b3e105820905e943560ac90d52a45377e09c8ddeac7710041ff85bf090e58eab66c4a729595b2e1b68128ad9310041ff8d4d8b7e121c6a65103a2063f8ab63c44d08dd5b160f681f105e95b0e6db82271b3d09ae16e826aad53197479f96a90aad5b062628484ad7f16ac59756bd846e5a82135c2db04d5347668e8e050b2a382ab5dc5a11fd95ae639b9216ad674934ae383b72d655ade2d091ccad6b059c17a56b399f60cc443086270ca95ac611b869ead5f110c2ac56ad88a23c32b55c7370a795aa60959576ad4f0564a9155f586ea038a52fca5f08012de63af96a52d42110c24395f516f15a963af865aad4700c400f80dcad431d7c6a6569f82c24eaaaf8c5f12be15a761d98682ad3704e47f1567584b259d2b2bc2b72cad5a660ab8120ad2f050c945567584ba0bd28e3d1c728dd593e1168db6ac7f10041ff85bf090e58ae026822f05960544b1d532f827204ec6ed523f809a58ac0138065247d4c9eae3924d265e563a46cc2b12c9d1f763ee8dbd222e21b43f787dd0c5e0fec99388d9025608641168fe3025a560cafc81f900ea0404a468f288fbb1f7402185c7294a4494441949519624c9c095812d2c7e35ca3eec7dd11b149e603482090bfa49e276bc5a7280d1f76317804307f6086411687dd2cea3b5c2e39117264e32c44369125025604b43f7888308ee062c03a81f92bf23f9c9e48f22abf3013416595f92a7600c40ce913101c53b5e0218ec70b8e445ca49932710d64494217812b0f16220c31c922505961ca476b83df072d1f76b4b87dd0086171c9938cb1025604b47be93c91e255a5e3ee80432ce63acab4ac86f0fe15a4e8b58086ad2308bca9d568f89ea156ab46c8ed0ef15a2e05f91eead130f7c1525687ab8e3c4ab42c453110221fc44187f321c646fc940925902fa4ca2b41c52708915a0646381d6acff08bc152567d8c3218e2955c055255559ee37c867eabe757cca1e56798062007c07155f9845e57e298ac5bf26291f5637b86f90fa959de2298cf0aceb010cb39c4532925518ea318470ace304d49b353cf890e4f3ab37c25d0f0219fa1b0c0fb06c1492e1fa927f0d06511428c924aa31312948c4441f80d2107ab2ac12d02b657ea464c733119158ceb2a815b2c6534e602185530aae121c0958d38acdb146c0a58556a91b0b2ca46558f828a563ab35cd511a4959a68e3928081cb003c07255b58b2656d2b33c1450ab559960a8855aa95b0544a564d05817a3412b31c4a70ab559861d6836f10c147be02691eeacbf08149c4565da6aa46c2a85c12d2a165952b2dc3d5032d59661fc819d006d) (ReplayFast.packedGroup 6 0x2996539834714c91e9e0a585828ccf1b44acc463b8482024a2c1c51b06c913060a9875f0482112a20fc0dd0622038a001c2070b06000c20f8e5108a2186431d84c10f4e37cc09d91eb27e23764440887f2a721fcc6c88667010d1e9e228826d0a2a11c492887a6898318ec2289411098211c45778881045a1fcc82792812a7226fe0968f548c7718ec22894110fba417c6068b791e89107e0018583040e107c7284569895631ea20fc61904da01e420f8c21184637d4ad088810fe646f4a218da7137e32146f9813b0ad251d2642d26f2402176c93287a6937f107c31dc7dd1bc5107e2289411083e3ffc260c03b08a21864258926f0b7e11c45779549110208b43f991bd250218e409687292b1e3cf478d8c87190a1d7220fc7dd1fdd000e2c18069000635644df88cb0c5e197c6af83ef083e359431d859d1aae1304a9549bf9ab2000c0348583119618bc32f841f0c7601a42328451098e109423885f11102219488689bf222e39ca886d1171c5d356600180690b06232c317865f1ab2107c31d806908ca131c21287dd0be2363c6f389bf8b3a26fa6acc4510c5e197ca0887dd083e18ec7a48b7988e204b4b34441f80d2119430c8451098e168c21294ff08e217c43b696ee8007160c32f8b792352354430c841f1abe2ffc6b383ef0b8e5684440887f10ca326c88694a507fa355c6ac8003090e44a4a3a8d64883f114430c943d10fe48f494f841f183e39cc71781312a95107e2cb8883237e2204450887f08a23f2473985092a42107cb058e69220e38f463d84ef29194a7e228923d0b2e50f443f887b110246f430c84a7253e307c717815b0a26552c2b6812f2e3a5cf4734529f9aa2114492682b322524a7c7e4960ca53f1c4c2e485c71c7948f67e48e7496f3197c8d48b78a09304b4aa54b7980f2197c824943d110221fc3f99443253e2de41fa808100d201348f484651aa218bc253923d2ba60544b15822f244657e4ae895ebac9a108294fc7dd1b49412622894110fba3fcc25387dd0c324a7c824952b295b22043f99281025a3c92824c58d0b42165c83f94ad209208b4577529f8fba35440a2851b06ca44a494f95a111021fcca218f74a53f43747cf49bf8262114430c928f2bee57ac0ab81832362581414589bea51f04c4947463baa7205aca1f863b23621ad494f560dae1238f2b05c00b002251faae9d5d3027204b46c655df827204b479d4b7996f20024021947f1bd214246f355d3900e022c1168dd68b07081c7fe80690b06358cae9865f2bbe46a6027806908ca0fd404091a8abbf1f746f255d38fba232c6f2547980d211946a88209041651e2aa5d0e1193600549ae432d817e0cb4b1145838b06394a948c13d252151e69b79720a53b0a0c8d8463b88ca0fd4040852102d650fcaef84488b0700ec034846507ea186432f80810c76232c26384250fba43742f885e91f36013401b80b7017e3d1c09680870ff21fc446190e10b0641a48f594791fc6055c11782cb2e4207422c1c4c70b4614542c194ff02ae1db4089842d0cc918ee034846507ea197c040863b009e46a62558427081a1084aa592d9223600dc1748d0523611a46232842700d2013c1fa80812ba518ee01d80790c3218ec8d496f5010e1fc4348960aa35318ec8d4940f201146a631d86190fea1fdc892910f2c16445c86e90691f3647ac6718fe31907121c63d4a9d845e5832348d0e12c961a448d48f5c8d234384b258c9a8c7700ec30c8691025604e40968fe30c761f747a3463b894e320cac180890ff21e2c31d85c721ba3e6a348c03b0c32021c3f887f521c24494348960b2c96326c88b8f468d23129c6a886190c5e197c0a2924d253a0acc96d85a92252582c34883ed15562a743b785c720e1592e1f7801526ba3d1ab05c7dd20d54a766a88145249a156c15987292252560c8f346678012215a2b4c009010d107e0348465084217c420f84b708a2221c43f88c310f6199c94e8568ac0b0a3c8d855ebaa56221c444881d1186064c94e8666a9e71f944458492a88316dc3004ddf877e46c260fc4511f91306e2619694970f4d1ca794b57a37e430a577c03b1459130642b887e840f02ac10384c104da0204b768d5b16ae50f4440887f0fe621bc5774b79adc6021a5abcb57009e0fcc20891d5287a220443f87f310de4a34029800123d2021c09c93511b863044b9c4b5780f20fc4208943d110221fc3f991bd276a21bc28387a715df36fc09d94408f4f18648ea84b124de16fc3898639045a1ca49a881510ab1081e10384c12dda356c3d38de7287a04ec440887f0fe621bca2047a780f2115c8e387dd0086381cb05943d1b5649b4440823302565c8c997446d8e6e0f3c3d3420789825bb41038db9082210a422b865f08da01e4b8687dd00860864577960524da16fc095813916f25b6c6d14aef9b5e173cb02446d9ab2535402285f50b9e11b443588630b1a1f7c43786112632129c37f964a840f01340d1841108525bb4260865f04da356cb868219042e377c60f8c1b0bea23845d9887f05420a8c147886f15de2e1c5ab928d03be0c041cd8063040d377e10c84c10fba010c6ef97432e8a0544af58b78ae8b01e422b926d025a5b746c6574380f2115c09c926c9bbf010c03c845708e249b4440812b1bbe5c8e432963aaddb13046de4217842e551c2f481d48983))))) (q (q (q (ReplayFast.packedGroup 6 0x53fe3c98799172552be142831521e1516e02196fd011950c67fb85c91c7950be2e385cf1c8d0a26144945aa84312c44bb53d78a3605142aa53d38ff65032196c5250659353e6a795bea4571d4c91553af8b7e53ea9b2d4fb2b92194c2ac52e78946335c2ee85d724ca50aa94fc5b30bcd4a568629458a50f148404183f52b7948f612094baa1ab203c87190d4a4630b74a20522f89421212903c16b0b0d47ae28e851f0886119c3bf86892946195c33e874f275d47a62d383e8a35316749f88881114246f429a513b8eaa528a886c03f27ae100286ed3ad2605416609a92809b2300ec0464d5f828e55422dcc1ef0b72180a6a9c159275518fe94a863e9a9f054405f95f5249935263e3883e857f0bf415f4d459a8a088410e8f909a8b40941138f849a872aac5538799152d349e1138fcc9a47013416581d89a3718942de44d789da135a68bc107220d344e1f994449a231d4ca514abb97462aec2b18bbc9a1304d40434ce9826608840464ce5889a5042670c4672461334e2cf965a999b0124a174cc785c63432662d4312b81330e020822b21ba10bc6784cbb80d211942104cb9901e044a63ac2e505b2085463a4ca78402521a650c453245d325e25380de991f08cc2f54c7d88ce48ca63ac2b50562012411f81d098d750f440290fe98bf020415a82b707ea558262dc6232889314617282d9056a3142621c0550136307640091bf220d303e02a910685cf092c88c42e385ce0b8c90f4c03a40e11da512c043264a0224095947285c7300c51282e704da02cc1718c0f183a310c0764c0f85ce300c1718c0f188709046214c0f85ce2894601826d01660b8c048808f194207eca5782b1056e03b495980db2a86136468484ef29c90d9615982b702420d9404f843f23d10b8e173826d0166300c0238ca1144a300c173807f056a0adc04982e3006e01a460794af03f6550c66942e385b20b94173826d1806083460782e3029a328410d8cc685c725140fd814d04da0b8c16c83e3194e315e1e5896898072894173826d05ca0b6415a82b1009202cc601826d047e03b46664c518562300e10a81d0944b28940a68c0298970534ae44c49840a550a512ccc705ce312413682e305b20f8c6748223189602446014a1f943e06140be8a6e943f28940c08a1e98971ae435682b305622c4435e8768989330ac1738c4384da0b8c16c83e305ca3284663821b079608340fe82b305622b3c048913a9857012c11f8c56980712ac95946bd89622de2173ccc30d7a312c1734bff91022382173c2e718d52bbe25590f494e700ec67842e7ada6317c8718c5117fe114c1738c2b00aa2bbc92c42e797fe02b46288a7302822ffc056807f05ca0b9c6018c4919020fcc0258c4294e7316c6478c0314e631246404a73991e325c35c86ad05660ac4ae48235052e1da463e873b027a29ac531833b14e5317e62880ad17fe21fc62f8c5b2b36323a62fd59b0282323a628c0ad17fe160c63a4bff88a62ffc65c8c511843317c2298c20997305642298047197230ac2ce81310a1e317c40a889f032614dc08084872cad32e60ac8453192b52a492c4c2190fe4fc25ffcc21008e2ffa633c87f2a55112e0a8844a98bf438c87090d49897312c35e80ac98b70b8c17382b3056e04849e9836498af0ad415885e103b1312e66186bd05660adc11c8c0f18d6312c63a858319c24fd40a0969898974ff4a0c8ce095df4d040ab8aee9893167401f8c672b3653e4023888102022194b22965695df0acc15b8c8f15de350a621d1e926fe01ba61fc04b27012ffe0a781788d7b357c5ff86bc985f013c01b4bff981e0b8c16c82e707e6020402791e900a62ffc1728c4297ff013c15882b7007612ac07080e3020204ac97348e78cba1ca429c444b8ebe112a35ecd5f18be330c66682b311ce493435e8c2f17fe312c226963518b621cca264c2f8a5231246178d27187e3252624c515181e334c294844d28421fcc4328cc5250e16342374c3f825a4d94a1046bd8566239c926808105c60b9c61087dd0d7a097c8d881770a2a4c8467446bd99ca01a435e82e5272d308617282e305b20b9c62148e781020ad415b8d1311ce314462b8bff189211a461083f500d2131c01b8425009a17c48ff8c3e98432ffc6258c5b27ce5762473c8e7183a3444603c393281d239e6898081056a0adc4738c2b238e51bc61087f507ea01a48928037009a535460348e787de345c2ce813b238e51bca0888e70fea1fdc2168451090e4494404910f0a72334c3948081056a0ac415b83f500d200dc0268d1b04be46c40ab8193032a04041e180df1976535465c4cbb85660ac4b8d8155072208dca6a8cba9a371af417293971aa5345e35e82e50566350c6a2971b191e04b494087f31102345c6a48d229a2f32dc9128d4e9a27000c6898d110fba3142689c2b30b3a364460e8d131892345ca07971b02761fdc640910f0a1e416446487290e76346c67f868d07be1f4e3bf85a70fa5364617282e305b20b9c3ee8c429abf02ac6614d4980d24e5a62fccc318be02ac6af4d239a92081c6914d5f98ea303c17282e305b20b9c6218c85825a5c449404c5f981e330c6428ce1089e0b9417182d905ce50440558c4298b7312c62d82072b82317c2f88d5984be11ac311868b0d013216159924c8b0705242c14b79829e4aca577c5210251) (ReplayFast.packedGroup 6 0x35c15880cb01a20b4438c8ac3188e2a8c549829908512a4eae48a931c590a6606a8719053a0a8c06880d703ee0a5c14596d905a22b0c6238aa31c66032c3b585e5246a1ac40e084e309ea046c158867b05322f64a01912f07624db42c28ac516fa1834baf4b7daec22df40888430aec33f9c7f6859917ad311e16880cb01aa0ac437d8c4722c207540cd85b90bd2500c5d94c47819603541f984270b72454c0ea8c47006d2b0e06a80d729065b7c2d884090bc91c660fb82d101a2032c06a96d905460a5c14e811b01ae0ac4926941915861c64a4191d522c11c6615880d7023607dc14e96d901aa032c06882d1249a0a5ca0c8ac30df613d42ad8555088a10fc38c81f1225e1d8a561c2a32dbe2a8c27a855b1586415c5ec4ac38e3214543b183db02ee2b0c562cac503022f6a561d75f0c1a2b0c0c08bd6aebf2c040c08ab0adb30a8c14e81f701ae0ac406a80cb01a25b64a4189d32dbe5d760fb85d901a20a5c06a809301960a8c145811b2ebe456cbae81f1087e049abafd75f0cf61802bafc5fd0c46118ca018682aebb0a2c14b821722b6188c17481f529c247d40bb90c901595b6614b809325be2f62551caa715462922a13c6591e7e509a9abc3b11a052f661459153085202b433d8d51236244bca774b7d97b20d345be4a9395264d5c0934a7d947e183453e5547890a1c9c36054038df20ecc46c515f819659640f483f50c05340e4d48172988f16c40f8841b0c052ece231868308864bfc92748af915e2eca529ca5314212fae0978e3697d31f747f44a8d947e183c54041f7a2a60c448a786a92ae62fec0fb829d151a180c1fa82a32906106c9be81e883ef0c448a786a901a2032c06a95192ae62fec08d81f703ca07c4546c2a30ed526a6b6c812083e307bc0f841f7853a00d401489a903ee0a343b549a987ea0ba42ff89a90d1a53824d4c4410caa0a5c0498a1114a626a44b88a050696500a529c60f12b9046e18883ad0236294c8a7476b96122fac5f4429986220ac41fa934303d107c60fa81e882370eb418883e301a20cc48aa811b00ce3334056411b83e2457c18883ad066245541f180d1151a44d408d80d50cf60ac435796cf0e461ad489694e10ed607a40fb843705321a0c2ff429985321a34aa392708503169c3e641f186220eb419891550d4e0ac41f186af2d9e1c8c35a88610ed6457c14081f1051a49c40f483f30cb2179252bc22d0e76295a549ca9318a604f46234a93827604e46814a8d875a2a349459134951b10e421f974c94630eb41984a2f945e28c45468565153528c62b18561152528be5188a2f0abe28e2badc06703d1294e353833094a3294c52b852d14a15d66271842109a11dae0cd876aab77073c5fd41e981aa56ea0f2c1e903c909a60f380a304d1209e4278826aeaf23849f394cead0b00ecb4257558cea099ab99c62b08915c4e9e988a6a8fb5c4cb88484780f6438c42380990a0e51f2946c0612e664a3243cc4b110f1490ea07813b24855d4e7ef87dd1c990c3e0e1830e83cb079401b57518e3a1e1aba7c45127e14416040846b220945be3a9855a836f01ac8b740f586e20efc0ba817b23fa03d409341af8a9e0e1c3b341ad807a20bc418881f237e06b2003c1b7000e06bab41c6bb1f1608146d546bb83fa08046e7463f8d761ad429345bb914246f431f41a1806a068435d86b50b765a0a5f3c57902ed2c265f38b070c122c225f3c60f0c1a2f9aaa4c14d2a915d3689a8331017e14949b4420d85d20b6c106574b82c62c62ad8c055007e56c29ddc52128264dac0b68d5f277530862298c20ae932114acd57478b1a5d169d588052d8d464e290943f2d2e464aba1c62308ce4c0aa11c86528455c4e0009492a8ff010cb894c67a8fe319ab9ec4a712ed4bbe21c92eeab232134ac85733a7ce5252b80d7012a55502e02d940aae47493c689571d894a4deaab0c2632191552612093b0820f041ca43430f861e56123a1c1e72a911cfe39f869d0e85552e158830f05e92d761ae834b16b92d8619e8357069e2d82899d5612266552c5cd5711a6822014ad050f9807a43e2b86c20503fa368aab0c76d2ac153fe3cd94fe86cb020c1b24667868e199a693c21d1a4d581e1f99606ac8f0134b23522181064882950c1412541595e2ec96569a930c646a4538f817e4e3a15fc6d7057d56461d29590ad2b145cb4a4c1b8a46306ab58c68f2d614da60419368a5df0fcc977539b88c24e6a8d2c07d234919ae22d866aa76701349d9539388864e4ab84c71d08915bf68b58806adeb438c6a956ef8a4205ac67056ed817e0504290815702454bde030877f08ce1a0c33e824b0be24bdab71c45d00f6438c4238011268147d623391f4adb7010c9ef50d59102435443f5699a39e11c2b3ec0450b9e297ab2dc03d03f601ca451c401114614e2b2bc19d1a3717e468d564d99ca5ccab25c0ab01d9592623893ed265159163f98881292958be2298fc8a57b00fc8df9125257a521aa05c44d281558ae11f8656ac47460c132560d8cfa460c8fe55f989a65392afac3d51fd914ae2e3861907de46f443284350a5659f2ae9c45329260004a2555bd844a5922accd62f03a9563e33a83bd877a1e228b3c6e122ce17b27dfc21d044a3efaab0d1332a965582134c3bb04d1552e3cd954aaac31e4c5cc554b8f422fc2aa4c3bb1919)) (q (ReplayFast.packedGroup 6 0x1daa14cc0d5003e0b2c0f8840d053222bca1888af0532007c165942e87b7007c06a829907b622bc1be837f14fa2a34540801f05960a641ed88af06fa2484b2588e91c8635940228a8f1cca2a2c0fd8ad2951f0f7c74c8e890b42297a490ca81003e0b2c0f883db06fa04040598f7b12422cc2546c1f101aa103400f829907b60df41bf80931ce52a060f880d5081a007c165829907b622bc1be837f01262a024b6c96d20e92a0674a8e730ba6390a520d14d043e38ea519c7cb0d3125b62e48f9c8a5f2f842978bcc8533007c165829911d30a74108429983e20a64a748bf48ed7520c3e58a328533007c5fa83df118d07c627c801f150203541ec83df09c613d41ed88af06fa0da41c08339053a0a8c16582991482236454688e90ed607c47e1476b86720e041b4837d09ea138c47485c909ea42f40f8c96d0ed6294c0f84a8d803e0f6c16581011ef6248400f82cb07b622bc1be837f149a29f60498e949243248401e8dbe94831bec3b54921845639546df80ab201229f47674299803e0a8c14e83d907be0df41bf8093003e0e041bf81f706fa14c452081a7059622bc1e18101053223645468921151e167c7e54a8f8c6e284c5f681f116112a3654692431b3d2a3672e8e470e662f7214cccbf18160a6462048e9968e2cd458f8b45167a2cec38886c929e21e7c39e888f11d12a0606a801f06fa0dfc04980b494fb114cb244a5181da40ba526cf7b045640520fbcbc303ed14c6528853114fa2d02298c5330a622cca520ca4d150214c42968a40949b2bf4581852f14992a2e7df8e95043e390a543d719065a4bb2540caf9148929f62978b369487111421f803683db0ebc0f64a37ae163fda519c3eb0d320ba41079482923b56f48a643db803e28ac4578311056213d416584f70b5228cc48e801f07020dfc51584eb2e6e0c4427a836909ee168c15880cb0596137c2d491d314660f6416796af146e0bc4579948303e22eac21f83da946f236437d8af29467463c1ec829f219e106a515c01f06fe0e0406b855a923b1a64a4148af803e0e041be865d05461c623e4d1b70b551c66aa480b48d8f3a4c0968f628c0b110432d41f795422a1c2968a94803f0c440fb801f05d20f8a194c3a30651158e2b183ab2af5161648e891f006d007e00f81f701690c3e21b9556823713d4204401f81a2046c0fb80d707d2007c3e094c50ab5007e08d801f03ee0fa418785a9152d0c3e08d8529003e07dc06b83110b1a156ca0c9585061e536499187910f7a1f045248a890b0a2a9c18494c28b0b2354446913f091d046e08d86e501a20c44ac293230ece1f043de923503ee1f24065801f188e0bb45f5940301ae0ac455186031766180208dc0d7188e034400f83b1280607dc18d811b09f213dc2728585145e1c64809411b81ae18142df88af09ea138c08d8a2f0d8e2a2c51b8aad15221b4c54646c78d8e183c5208a2b149a2a34521460581aa0c4406b904d0c0a0b449918a3314fa45844574a7d94fa2a02519c31101ae13d42718a2f14664e840494a33953e28cc5438aa102362a3c3628a8d8a5a538a302c0d706222fec5438aa1148e22bcb4184f50c0929ee2c98597201122be5468a7a8f930c4410a46058a5a046e54c8a950c1e291200fcc470762046c095929b003d106e4578bac803f04ac5e4807f0c0a110420d80930032007c0f4441b883607dc1888c4727422f4c1f487c90f9613d410694828c0b0c440fb841b07d21f2c3e18bc922be449c9d086550b521812893c5a90cb2449a8afc1f708360fa45e4862f0b52449e18880d70256413489f8f4097a70c449d081f708360fa43e587c9038613d4a41441b8256311c1d8811b2536106c5e4cbc9025e04e47154bc99c9a04b47914abb95763fa220dcc47076207dc5f5841b236202ca302c605027a3fa25e1cbc30a5e14c45e44bc3978614cc5e946059fd204bc7b2441b988e0ec4095841b01aa07dc1f48605224e024a89fd64b0165449e09580d70ab60c448268f41274202ccab080ed0052523c882504da9f64e84ae4460581ae106c62380d5280607dc1888604952703b405946058256156c1f4809301664e84a7d8f4101da4c8c10686052ae61f32302c7c708521814579441b8236311c1d8812b253607dc1768beb01ae0c4415886e52b0a4c8c20d941928364e840de8555253249942de85f1016646c4b258fdf152604bc7a34a939b7233147f7441b82560c44ac2932303ee046c06580d70562106c0e18a928837046c09581f706225614991923500fe032c06b82b108362a4e54980b301da3d067ef813d1fe5106e0fb83e90f821ef4188958506224e84a4181bd01aa1dac301841b22bd2be657c8533160538ce9088fe6988f0c440fb83e297d707dc18883af07c52f661d8817696fb01b42319126958b1e7c5544ac38336075255dcf4117d52a0e40c8fe294ef1594a834a678dee1be43e647b38f6641347f447b38e6e1cd483a471994ee2a0c2968a7887b711241fc95468533167c92141f7a2a607dc14c86df01aa1bdc15888c7225e066c1ed96cf052e075408d84f909ca13dc06887c70f7a1ecc06b855b01961c642d8975d03e2293e1f985e48e330a2c14b96cf227e019c9ab89a90b0a2aec38c8a8314ce0d2c5274abb95763f9a38cc431174604f409785971ec50a66b6c82a305160a5c14e81f70236) (q (ReplayFast.packedGroup 6 0x2f041d883b7171a2dec55686668e7f1c0c36d8bb10dbe2da436c8bc10e822e341a98aad0b8e1cfa3a0d4ef06720db49e0469d977e2d6436f8b6905521b6c5d88bc10d9e289c17e82bd106e20f43f18893111e23ac95286a309ba2ea429695050d3a171c3a046a3944e1b3c24389db13ba2e8427e86f508f203a445a84bd29e2163435184550a124c16982856ca54b224c36f8b6905fa0aa435492a5030a2edc5d484dd17421bd446780d50822077430153f781ce03ac51384e517412efe1d7831916061aa436d8bbf15ee0a141f54bbf9762182c5de945d176d2ab618f84f722ae2ea43d18bc086672efc1998b69171a2ea40688aac977f2ea45c6818f144d0cce5df8ba9171a1e94a818b8d06662ea2556c18d15090cce5df83050d960ccc46a883990720af2199c33906a20d4c19d8a8517822dec1998187157922f608c83b711790dde1bb8aaca78345245bd53af8f8e2ef29b8c29d15ed4d66ab6865c9a931b6c6a453378946156a98ad4a701154bb63e594d8a28f4a7c8a38836a5874d0c21244bf8dea0b5c44d84bea57b4d64054529f85fa562a54ac2a30f6e4a7c54a82410d314a9637992a4a55f0a8c18c91b8a54b078c06a529f8f6e536294cc04528c507ce37d81f305e9494633e81f30d052eee2f0865696ef2e245dd834116ed490e02082270111219e2dc860307f200da259c49f0966219a24bc7530d1e08ccb9786591e7e177c9888497285529067e7824d1ff12476520891d1cb12d462f58bfc948324745204b2996522d42820c6fd208107c62cd81f125494906311846b29124874932910495b3079c56c52378086544a547c75f151d2d1e5a396aea46b49bc5d99292a4671464a2b8558951f24a45a38a8ea4230b2cb3c8f68a3e716fcb5851d388a6472a8e2cbdb17ba1e845c751b78cde1f42201c487080546b62fa92c31925463e24e9175a4ca50028b0c6fd0df610728afd5c30dd5453610e8cf097cb2f8c5f287a117292d3e345944896570b7c16d817a96532d3c595879316512d3e3cd8797169d2d465a98b2d0f422d4289fc75f151d449eb6b80dc9a9f013c2588d4ea21b4eb4ba1504d9cca1962817c03f19a13f2e214896a9f7f399411e86049ed308f46914e658e961d6c90e4e43886618e26a5c03f278108361068e6c9a87054cb504d3788a621bc8864cbf808e050465ccc47016532460a382352b91228e32c86570e5216fc4514c8f80861d7c494865504324c52629c0f32eb11a8e366870f0b5e1a8a04cc45301322014acd4435914210d4a148538988f08e40494c418a42048a442c58f0a1222125f6c46b249e49ca5f5c21f1f992f4e9d5880511c12f361029544978f32e43ff4bc390c64494a3588830b1a5b1a5d9c0c1009a0544165849f01c52d1e221933726e12d1602a92bd100252c2210c06d0bfa108259ed1050a32145c9c592a68a8f11ac2a34b3b847e506259bc5bf25c9151e2a685470aa2490259ac6230d1633ba29fc0412e2912be257853e9667166c23b4b318e764b1a58fc4670d1248ca584c2a9073a43a43504b03863220fa57ec3b323f92be691b8a2295b30eecb1046a18da20d4c15d469d8d3a1a842484ad3871a4592562c37f2bcd2ab608c91c481ef03f407b48bd86f622f239ec6cf057a20f43f1888f11d61244350873c95475d448be865895331144ae74a87a646178496f93f70aa256ba526c487275d28ae22984511c4d23a639492c691b3323c32a44038b7e100a457c2012a6121f630c845f10f91dae02a93ca8b6b438c9c1457f8b4e47ca299d1bf0b7e121c957453180760224297d25d21d90ace15982b115b20d1c56e43df889e33c20fbc2e319b107c69288472823715fc1df80fb065e1adc26840d5874e039c420401f803e0dfc1be81f10596035414c80b481ab046c00f83df1456406400f811b01aa0f7c1e1810103ee167480841f7a486371a08dc0d505160a8c00f83d9019628ac08d88af06fe0da41c0915303ee16d4b7b88e883ef1bec37c867f1a8604ec0968c911352354454c40d58546007c1ef82cb01ae28ac08d88af03e21ba41be837f0702035435886f9149a314c631859f0a5e07da06ac01f01aa0df41bf80930a6114be553852f0a662f1a298c01f07b20ac41c0837f06fa07c4374811b01ae0b2c55191530b6a0a2c15181f70a622364515876b036a02b403380a917b2332498886588b6b236406581f10dd2007c1bf836905625c6454389a9087e16d4bad4aa3803e28ac06a837f06fa2a8a554c6810f112a9e5ee879317bd2a8e0498e54954304b47b44a2b823628aa54fc12d1e55100e02191ad080523a654b8ac5154d190e321929e823707c408d81c711d12a666a582071a492a4629097188ed71dac09d9174823713ac0f886e9003e2a442d880d50596046c2f54a9189ea2a440f8801f06fa0dfc1658299152b0a8c05a4a91915e5b7a547d6af12512a3604a80b295170ebc14583ea95130ebc14683ea87430a8c8dc432787420c9a540c4090bd529f672a8fd5043a3dea526d5492b9217b24dfc9bf1cfd248669b8e72915f007c0f884f901aa0b2c06b84e501960e043748d490dee0df4158942708120fb23b5ca4d1ca90f6e1d9832e85335524ae483ec83ef2a2454b852d155107c606b801f06fa0dfc06a809307b607c400f82cb115e0dfc1c0831111d20a640fb84f729d2) (ReplayFast.packedGroup 6 0x4a9410c8c6897870084019880b224e4a9410c94b326e2010c3fa91bf020253dc6e3487787e60fd483387f3110223848384873a32a2522405c80b2da621c63f08e5c9017202c43880951fda08641fa813910e63f741f483cb123621dc99d8fed079604e404587f311021fe48ee82e30fc200a421b83f52db6568413c909b049602a40b5922902a921de1f9880b10e208647f6813901161fcc44083f511c2419a439c21901161fc4437844107e610dc1fa829b10e6419c6f782072b82420c2f8927290e7022c3fa9125008610043ee85bf01161fcc44087f7221e11041fa88730b3a471c61492e3213d21ce17188772c9a30e4439487788820fe4017843707ea34c484f92eb212921ce22083f9005e10dc70a92eb1c1521c63f0880b08820fcc014843707ea39ec743844d1786081c6b68ea3007e097ca6c829b015249cc34185f102365704438887710e621943f788832a361004a5a96c727e256843698103031e12ec4db4bc38fc202d2405c7e11d225b4c7f682190fc23a441f99071008604e404687f5237e449405a83f320e21f8474880431a7e35041fa908d088210fc010802f086e00cc1038e032166016c1ff84010fba01c412f84870b7e42c4080829b01c2195499e93cd0dca202a3f0c7e1202122e63ff942310011f861f980210fc23f7445c8c47047202ac5e18def1dee50640a08c2497871f847ee88b9015608e41fa8bc31e06361401f8d37224a220caec94191e152f0e1fa8453178637ec01f8d3710c621b489290e30fde220c92c9329030a11ba5e1c4530fc23f7445c82390042311c5e18d37007e50640a08e0b1b3a4354aec4bc380c25c4421f843710c621b48928bc321c61fbc4418e1127565b1c0c294b49a6f1f847ee88b904720fd422083f907e610042df92d10cae0a842ff8429129a23ee30589d091731f847ee83f3015623ec66688b9029e05047e148b9a0323fb43f08fdd11f6333405583f523e2408c45c81412b36220c8df888110ca21fc22990d51eb634dc6ce48b98b3a04ac7888f03117257640a088811d622284a3b51f18fc23f7447d814f199942f60ac8bd2a0470fd485e90952c6a382a80cd3e311f71f847ee802111f63f2e11a814d01253f0e6f78ef7184b41e49fe8f5091f73fb48f883f511f60fcc7e5496789b6162a47dc7e11fba0a6c04889250fc23f7414d8283052e23ec89689c1086e110434180ab07e60fd40c4818d02fe259c8338def1f4a3bdc226803d2555259e6128967213e5d147884c259f625d147614967abc6408a47dcfed0fc23f74055843f0066406447d8091024e259c612891b025e3cca612c33f06820cec49589132b0a23bc188890f030623e24b3c033087e049c1fa89a3122e04bc0c6817f1eb65d1475848fb8042024c47d896713460d5c61289ae91f7008404993c101a223ec99f93af1f864fdc19e834112f94fde4b4834b13894cfe99f818312d20d2cac089c4a7834f044b4834313214f0619e833b12c94ebe498833d126d23ee47f833d11f54cfe0c2818313714066a6c82a30042024c61289ab1fda40644be91f1a04208a47c15019869625d27e1c7672b0a05244774c25829e1d9a3f0c3f31ff64cfc13687e10d31209637d82ed05e21be48f847e184da55247f683e907964dc441287e12646246c09e96251f851f864129371089a11c443f886f11022194450826d2a920fa47f683cb088202444b48c25138a196c1ae85bf132233441fe88c701a2000401f86cf138623fc3f08414984b04ac394814120323094a3b8f32904b4cfc136954907d23fb40a783cb136610fc01080930ca220929b8c3f5200d4cfe9b89549267d4dc61368a9325494cfe1368fed07d20f2c4e0533b81da5b6c781504d888208dc82652a587e63fea926cc391c2a3efc6d952078dc217928d7c4690102147cb9941078402041a0e5c2231fa506f60de81cb006d1f86074830b0fc21c02535c2df235d2996532833b06a629aa878c4a329bd2f06041851b26412efe2cd96aa818f031c99f4bb7827a5ae25d8d56d28bd0ade01f9602818f0adc0639536854f113c1534ba1a4a2456c33e4b698df62da25cfc51d2a6d2e36a9b8b7ba3124cea5b4c6f72dbd2d667f682211fb92bde2cf92c695b31ea48ab82db22812af6174860323052ab6886840a950b3a640988e38944f0384893957293bb17ac11985e493b71c5436c87a90ec523ae2a892b68f7b0c5414f91b8851b0e043e0830d051a43c23a0c3af0516486a39fc23b2b911cf638d87688e071b6c2f246df931a1e844c546a38a4211a4903469d81de0efc2bc817706e249342d546678d8a1e7c380452d83e64ebc58142fd8f7a2c0a0f9c6df16d21b745cf86d917821c0c38281f305fa2e3434e8339068e2dec1d683e685fb1b7c5b481f3144e0bf436e8b9f05521b6c5d886d91782060c1a98bb5106e20f43f18893111e1a8c26e8ba90a5a1e8c39e41f38dba2e7c0f98abd0db22f0427b8ba90a5a13945d086c327ee52da0f9c7030e0a1b7c5b486dd173e1b0c0f98667171a0ec4a7783eb06720af417d93708ccf1b745cf81f30db22f0436f8b690db62ec417c83532b2d07ce07784e5174211e436c8bc109ee2ea429687050db62ec436f8b690d861ab437b8837107a1f8c426888f11d656542468a850cce1cfc5ac81f315b22edc3058af68ccf1c0c36f8b690db2)))) (q (q (ReplayFast.packedGroup 6 0x3e140d4899e83e714c43d1879713fa13cc0f948d992c21e5c4b148b1918e1bdc0e281f7023e0fcc01a8021133222c4328864d230a1b6473281d512e6255c17e81a51e2226f2458c11f0a6228344588a0f0f2a27c427989d09163047c50681c5088222c44de8d49152a196a458c8c70a62008401987a313e213dc27480e08b5b11041fc843707ea2af20e2c11f04fe0fe41fa8a09232a180c16e82e919fe294c45883eb1381047e2d6811f1a7e35142d68c37023e34fc46c85f104fe0fcc5008a1113820c540e28cc713b90716298844107e610dc32c8a13038a1e4c5f9820f142e0ba40f38aa8986f110421b94891c2d277622083f3086e0fd47328c37295e2e8450b89dd1311236646c8a109a7f33fc18c89c0823f16b42988fc30dee231c6318cff1a7e1c1408f90191402194c50989d50f4613cc4fb50198c1625727e1c5ad116235163048a10916322c45084d3f863a33fa458c3c30a620fcc1fb86ff0f362f0c5008a170ca61be438a9607198e54da302c6f90e2a48722d6cd3f1a8a16b4302918511613d6e4e18609137516b67ad8d451a7e17c413f85310ca208f42d68609140a1e8434b9019137516b669f85ad116321dc74345ad9f86194469f85310b5a1b0e50287a313de175627989ce8b5b351438486c31f863d6c0e18651034618bc2d685d511621f8c43b89d913261a8617c86a09f8717c46a28f5b047a09fc34b90190386068c69f89c3137616b47e15019a95e45fc1874fc384fe18bc22084370e121b0c36e85d511621f8c7e191c3295e1a1a7e1c991136626d415f84f911fd3d6e13f82111a893c2e22084370f7a0c5454486869d0f3a1c4e74d459a7e0fcc1fa8d451e16182c21489ce9e1700d401089550c1225344af84ed118e075c010803309f2289a6a2cd3f03ee09fc1f98035004218140ea8d451e162554304895f0dee231c8ab8e65128e0c640d589491e230d3c7c84f0b87e6182c3068a03118e455c4cb8319034a26ec13a8f849a8b25c430589449a7f193c6a28eb10be20fcc1fa8d3e9def18344eb4e3d84de3f3a6a2c64d0a6255b46a288770f7a30e26a2c53110ee0dba4c0cd451cd2397c10d8e3c86df275c4ec879313bd0a4636f898084ff0a4413f836e9c07380c4b0436f87e60fd47f785f51ff10a46148836f0c9a193c1fa83f904fe17fc77b85312ada0a7c6e34ef78a623ac41518dc69d630fe41f980350042517c36d85ea86df0fd41fc827f0bfe0dbc751c3f307ea10a44e8436f86de0a42743c60913ad0dbe1f983f508520a844e7860b12990a460fb8441052219541b78a010c12182c5088e11a30a25721b7c27f07f20fd42ff8a0885231104298827f0522196470b836f186e384270bc3f507f217fc1f98d0b1a3217d45044e118a6209fc14896071c222ec601a802117613856ab681d09c2314c413f83f507f217fc1f98a111412285c3cd89c113ba262414288d893bb198c7fc429187ea0fe42ff83f313ba194c36d8bc3052235065088a0911b318344ae427f84fe10dc220868b29120fe41f983f5118e318c67f82dd063a1c14301921d023e19f438a88d8823f0fe41f983f7023e17ac9874cff8882455c41f86db0ca9318e16c86ad107d09fe21b868b18c617c41b784410cfa44b4939868129120fcc50889ab0c121834500895d04fe46445a78975138230dc19e8cfe98c70dbc0fb843708821a2ca44853107f20fd450491950c06294c16e82e924a2280461b83e7178530de22083f9005e10dc974871511b90dbe298844107e610dc61b836f1a321a2ca44436f87e60fd468586f90dee0bcc37d843f086e00cc2fa8a0b141e1e4c3cd876f141a26f468a836f070e48141039356986f30dc63182a11a81371e6e38a0c9a8308dc2208c3703ee399432d83f307f217ac36d83f50d1617fc69fc4291a7d318e11b8441186e07dc732865b0d1600d40108c6328be3502701c9490f42257a6e3ca0b0f4226f26a0c3f507f217fc6a08a0d1b0b286430689609a830fd41fc85ff0a6235044eb82a313861e8c3cb89f9143652fc27a8941030624226a0c5310f420a8c4de860d129134fe4a68d3793ae31a630689d098c714c41f983f52ada0a7c630c429187326cc4eb87a113b130de0fb904c9853167c2d090689787284c50887a113812a164fb8a130f3e2842438c715142e1e6c508480b932a1e744d047e1942e1e5c509453187e63fec3f085311ada4dc482e8e908a6330a47ee8531150a1a6498b81f7008621c49b8880b178618149268e65189235025e1c0430b7e100443687ef064a371a298cc291fba010c9b8880b088214c432b86590b7e100443687fb0fde52cc1928b59187230dc732453198523f7443893711c2a08145e18530985330a462bc87713a930a643b83f510e24dc41fc8c290d1617fc4e885f52166417470b4c29a162417470a487787e60fd4214487190ee21c43ee92a4984b05848724877a6e21f841f98fdd10ee39ec9418d6c90ef3f741f98c251bde21dc91d4c25ab663f725e1c22520412a165ac8fdd10163fb41f48c5690172f0c3f08c251d320fd474392a5101600840198a851d2257648938883020246fca5a8d6c950b121c5e187e1184a3a641fa8e8718c631844058e910b3a57642568881243a22841968e39150a5012612c80b02a2202c1fc83f70fc22f0c6318c610e9a10fc8e84bc39786) (q (ReplayFast.packedGroup 6 0x26444e1858d0f26562441e888f0b4612347f38fe308f611e4a2742cd823e0b34117869911f90b3647c87b302960df408f83f907e621c448b82cd0bc9245e4e28531006a00841c881d12ada270c3c990cd138d21c61fc83f3298d1ece47c837d023e0fcc01a802110e21ecc4e28767071a0e3c48b81d922d2270248bc37d0f66271408f8767071e25a41c6899107e6459c48b89ba8f670df408f853107e61ecc1f689bb12da1ccc7fb47b38f6614c43948a268f670fcc08f83f90e0614c408f83f311fa1ecc4638035004256648c581d891fb0df44e0487190e214c408f83f31fee1ccc7f9487191f2047c29883f3006a008447e8bb10ece0e341c7895512de0764370916910e21d824b7c11f0ece0e3c29883f3005210dc6148a3712f21e943cd896f12fe25d48698baf0152465a614c11f0ece0e3c0a38c2929d625d2614c3f315163fdc10f8fcf1fe63c940558db91fe24ff47644a8b87e63dd24aacbb111f2047c3b3838f006a0e3447e83f3004207448b38a8b146e051c6148035004207444a3891712a930a61f9827513323e147ce8f19015636947cd93fd1d712ec647e8a4e965328143048dc6949f14c4513c37d12e30fcc1fa8c60834f0fe41f981a5034e267c50289658dd217b234ac11f0cea0a3c34a49458a620df45e1811f12570244462490f97860e241ea83cf05363f3247ec8f911fa243c491892b071255ca495c923128a1c2436e892b09f227624a2c99f023e246c50283f312c206a47ce89450a6213dc2cf89fa928b24ac27689d8925700840198a2692370fe41f9891a9247047c1fc83f30e0600d401088c703ae284c489c2951651243e01a8021121e2ec446381d8921f23f44be88f9023e0fe41f98913121e246e36d85ec92270fcc48d9572921f23f4502897d122e267a47ec8f9023e0fcc01a80210ece1b641c6838f121e244c0ec88fd12e2246e0a68a3691fb0e341c7803500421b6448981d907e60fd448d89951336259427b8ff7251228dc31988fd128e051c4cc8f191f323e747cd8183089a4a3a48dc38d071e00d401086d9122607641f9891712ea4a2467f8944922f0fcc0d58f7492270fe4527490f8a620fcc61448f986fa047c298891b122e23e4493890f0f461e74495892d0db21c543b0490f91f2249c48788c71225243e491802100660ae406d88f909ee249a47cc37d123614c43d087a50f3624ac491892d21a6243c0c188f909ea247a48bc37d123614c421f83f907e60fdc0148437006635046a289270f4a1e6c491892d124a1be45d790d30e2a07dc0548123121e1d3490e90cb0dca245c489833b1e7605647724d4586fa246c6a0811f0a620fe41fb86f71a8a248c3ce892d1a9307dc3a689da9a8b0df448d8d41004200cc2a584f701b93506298843f0aae24ac2ac87a109d2249a69fca11142e1e4c5094cc78702444a62bc3af2d392af60a08143028a0f9caba83ad21892a2e4bc89450c1e25c2529c57906e12366010803301b613ac071430f87f20fd418745ad8db62c0a1bec37d22f2315a1bec11f07e600a421b837d07060e1c52988d9062a0fac54586990b59236608f8abd198e1a6446c4cff93323dd2663c3f31fed294e1f982a3053a2af47fb88d992ea280431b8a1286fb047c010803306fa2364151829d157a294c4638b030dba038a529ca5314012af61fc83f3006a00841f685e5059a074246cc37d07e600a421b8abd165230dc1f58a8b0b5b0ec42d688d9131130de1fc83f505ba0c543018d409653047c34c4abd918e0c648ab8395075a0faa1bec11f052e00cc1c2837d00422af48b68a1301b614c427b90f314220ecc3c98a16957b00cc1c2829706fa14c401080db01c613c487983b315532aa455e89fd0f2627ea55ec7990f3e2872554ca1914361e544fc4a4187f20fd433890c693bb043c79d4999ae0a06940d38996931b25cc50e879d13f525ce3d1879713f907ce0f98a190f4a27ea4abca1b0f2e286246cc0a9051922c61df91408e4f14c40f987a10f2e52fc50d428d94823b22144c3cf07aa409213fc79f137107ce3d087a313f1071639395371f7d047e13f811f038a07cc45886510c9a0a2414643e593a246544a6428d87f20fcc01a802107ea282c50189790bfe4654338895f03aa262c0d3826f1f090a260e288b10c9a19440fb811f04fe11041fc8035004200bc21b83f507ca183c14486f90e2a4ba4732916503b20a34187c66f0bfd0a3610889568513193432881f70a6223643cd887312e6255c144830f0d2d0a2618a803500420a340ec828892e70fe41fa86fb0c06399416e912291b30fe41fa8a0f232a258a439c3f907ea21cc4de43e58c9a07dc29883f907ea27fc37d85ff0c0619bc73282dd05d2281c1f2879b137522c60f981c5023e09fc29883f907ea22c475185ff0c0619bc46c89730c1e28143c98a0692e70ba416e85311432286c3cb83eb138523661fa83f904fe047c0e281f311623a8c2ff86710c9e180c337853107e623641488e3d1651236617482dd07d522c60f981c5023e09fc29888b11416371c50689570f260c548dc8a0e91630fe41fa85ff07f20fd48ca866f12be25843c9896283e7071413f853107f20fd445885ff232a180ca2e866f22ba0b741749157107e07cc1f589c5138e1e544d984f3137107ce4638021006a075c29883f311b207cc502898d04e6) (ReplayFast.packedGroup 6 0x1bec5038609141d0b3614a8248838714c42e2837d0d72069c095811f059a070c361c12b11b10b360d3812b023e00840198767059a0e262a580e284ff069c095837d023e14c4010803304fe1ae436183890b891b0e298837d04fe1ae40d3812b023e008401989c3138e1e4c4e283898e360e24a6080e28d731b0c460427f86fa14c41fc83f722a21ae436a81f3138609fc4e246d5834e04ac08f802100660e2437180e28d73069c095869521991a864d1812b087e0fcc0878f490ab205f427588fe8d2b10fc019812714a6048a2e2c9570f421e6c50e4295823e0e240d3812b06fa14c41f98021052a1d9c1c582cb0b8a024c51b879b12d10a56019812b087e049c1f98021052a1a541c582cb12d2024c51b469587e63c941f9812f1fbd0a5615886e50c0a00cc095843f024e0fcc010879b0d8626c42a5833f01ba0c4414a85c585621b9430283f300420e2c1658093146e25fa23dc0e3094e09260d3812b004200cc07186e306fa047c298876111b21c54361824913710e3e19f89dc859b14c40d3837d138606a42a5811f071204ac0108033059a03721c4c6e50e360dd43b142cd86221b94095843f07e600cc09389ad067e070c14ad14f1e760a24666812d1cd1070e1f9802107160b2c049847a835304ac01080330d861be438a81f7243a1b8c37280e2834f047c1f981a9034e0fe42f286e1149d069e1c481a9034e070c3d988f906fa14c41fc803500420fd40eb9195052a1e8459487a507f20fd48ca854f0e560b3214ac389034e00d401081d903ae06a40e187b311f214c41f985c50a9e0e3c4fc82950e6117160d38021071200d40eb81a903b20df408f853123162f0a246c3f907e6576a1c4c11f035223e43d981c30712293a0d4c1a7023e00d401081a92d02091e1fc83f30e0506a64638531091a070c0fc8e112ada069c0d187b30a5223e40d489230f46091a246c48d034e070c29883f3118e0a540d4448d891a23e40d3811f07f20fcc01a80210e065662246c1a7118e06a4117811f0d3255b40e1853111f21ae40d388c70352248c3d181a30f6614a4123c99b13ee280436a86a10a9a137441e89e513d6223c23c848c835300d40108e1503b1069e3d988f90352069c0a89572834f06a40e187b311f20df408f853107e6091c3d0879b07122f0c4878a1d12fa1a5436f82711f9e0a844b081a71ee90e26298854f071a1712123c1a903861ecc47c811f0a620e24123854f0b8b1b948b886c287130fcc0a9838908f728dc4bc42478a62047c1f98ff714321cd47ef41a991f20df408f853107e6091c23d85c517863fdc0d48a190c6e24ac4bc41a988f6091c2df85c511f21ecc29881c303e61534376837d17860fe41fb87a10f36267c50e9151135e0cec0d48945072106a61f98f91035206ac4b0829512f9171623d81c30f6623e4298854f0b8a27dc398c7a51421171629881c308f623e43d9854f0d861be412383f907e60fdc0fb874d0e621e944ce87e5035206ac2e28979052b0a5414447e587e60f3c7c8473193f21cc430789528e630fe41fa91950e5718244f846c38d8627f43cd89f88d871e943ce8a1a8b8b254c3d2895e88f7070c3d988f9023e14c423d854f0db2171435c89db0e12254c3ce89628d731bdc3d983f907ee318c3a645c588f61b6447c87b30a9e091c2df81c3023e14c41f985c50d7232ac3b1838f1331171636c86f707f20fcc1fb874d243a276c38d880b03523e4419d89a70f3a26c223dc47b13b21ecc21f84ed09e6154a23dc24703861ecc47c8531087e11ec2e286c312e6154c305830f09da2742361c11f07e63fdc123863711f213cc495896a8b8b1b343d18529133627dc26e81a90a9a27ac35089e508f221c441e447b848e1b340e185310f461ecc29488f908f6266c4fb84dd0a9a27ac4f28479091a22443f18bb509ee241a23dc2470d9a070c29887a30f6614a447c811f07e63fdc395847b128e254c154854d09ba253c4a886f508f2123444588910fca1f8c2e286a088f7047ca75424783861ecc47c811f0a62091c23d891b0d8511ee1f983ed140a1e84501424787f20fcc2a782472ca60b364f787a51405091e1fc83f70dee246c4f7879d1a92281a0e1c11f07e6070c1f6837d07f20fd44dd88fd048e27141668949232a4a247ad89bc859b0df44dd8247138a047c1f98ff703ee070c3d988f907f20fdc23d838f059a1d344cc8cac88f7070c1be8247138a23e43d9854f137211ec4c881a9151511ee1be811f0a621b94ab9876313861c54124c799138d091e08f83f311fa3fdc1be863712d211ec4e1895503861ecc47c811f052a09240a982468493070c47c811f049111ee1be811f07e623f47fb863712d214c439a81c30f6623e423d8913129111ee23d83f31f2255cc0d4899088f70fcc7fb863712d2054c46242cd871a0e244e2863712d1070e1be82cd1376047c1f98731138a3fdc31b8969122e270c23d81c312ab183c4a4447b93760fe401a802107ea075c8ca847a922f1cc43d9843f122e129c2a949178f6623e401080330a9a231c27b80e090e3223c2464731859a1ecc47c837d0a9e26e44e0837d137600d4010873113864614b40473186fa14c43cc89c7061e11ee30489bc859b1ecc08f83f907e60b34903837d0346047c29889c507e63fdc39887350a5210fc1fc85e522621ba436d89b50aa6))) (q (ReplayFast.packedGroup 6 0x1e4c4ce870d0de210fc1fc803307ea26b41d282a307d2076c1c18927024e03544af8315232a3c2c54483eb1416262c1d886631282043c79840d594d60d1c36882fb03c2262c0ef80d507d60ec44a0832910a2466c15e40d585520b6c18b89092b1620dc06a82471081078617d834705520ebc5208a8914160c5c0f089092b1620dc42688410652091e074894113da15d40bb41db8a621e4c4d682a314d626741a383a50da20aa438686f107ee0fd44bc824713160ebc5208a8914160b7417b8315062e076c133895f121220dc32f81e111da1dec420855d01d213444f642478a621e4c4bc89ad054626741a383a50da21c3421f83f900660fd48a48851109e466c47881db07d60ec44a08129041e46547858a0b0cc61dec0ad8f30841f25e44ce80350042257c0e881f384de46d20edc2f7062a0aec0d2895e838b069c06e853103521e4c4e1876d1a7e45ec18685310f26249c15183eb14d60ec400f894102fa24220e1c30d075a0da41f341a981ba271429881a70eda34fc0e181a90389070e0e18a0d034e36120e2c0dd138a14c40d3876d1a7e07dc220843f07ee0c5414f820f0d320fac1f482ed075a07120e1c1a701ba2714298876d1a7e0fe41fa860303530ba416e9172834f14c40d3824f14261e544fb41a7804200cc0d384f909da231c07041a793b207cc2988795034e27bc0f985d4834f1c3429887950de2047c36681a909f213cc276890309c2231c4f089e9034e26520d4c5310f2a06a44e684e9139106a638685310f2a1bc44e6811f0d9a13dc46384dd1202264c4e581a788f2046e15485cf0b82526c15f40dd8a620f0c06e876d0f2e069c0d485c481bb037429883c312e1037606e811b13f606a627989d8823703744ec84f9031e242a06ec5310f4603740e1811b03b626340d4958f0d4e1c2413841db823603740e184e9048e093c2798a4113be1374ac786a70e161c8427b8709129a27244e78901139626944e8830103c21b3c07486f508f20aac1cc81da848f14c41fc83f707ea55b436d915d09ee07cc3f089e512ba241c50484dd22a21b3c18086f303c227ac4d580e905560e641a08841106e0af40d5c8c71335046e06e81c30356046c123824909e6277a124c441086e0fd4a5f84f3049245740f98680849327544a689cf0cde23ea123c4f313be09243538708823714c43d183f907ea26344c2811b073627a437a8247118e1c248ca89950dba27c415482f913c2078c4e684f9120603a4a8842478a6206a4138898c835703740e185310f4606ac4c681a9130a24ec123827184e227bc0f9c1f304fd09c64a9830f0c1627c2123c39b0a621e8c1fc83f5118e1c248ca89950dba27c415482f913c21bcc0f189cd09f20b3448141ab81ba070c1fc83f504e213cc123821904fe13a414a88c7232a13dc1818983127227444c989010de6078c17c81ab01ce2c22181c9e3130e24f44ff8997120a0e6c37981e305520be4166cbb501ce43a214ac0dd04e2091c10c81c304fe13cc27b829513be253418788fa852b24f40c1890484ff55b47584271838624fc27b8183120d093e27989d4848f03740e184f3123e03740e184f3005210dc054827112d507ce327824683bb0fe41fa83e4838714c43d083c3005210dc4938bc303e617140e1894104fe07744d6872106e20ee4ac785730f120a4405489ed0cde03ac6e381e3049e25e4138c29b012202c2127c3c30b8a0ee43908bc30f4244b419b8373028e267417c8b09034a465c70141dd838614c43d0871106820f4c29882cd03e60f0c2e2827f03ba14c41e18bc3051e1a5a0eec2cd055625041ce83c317860fe41fa8291052a25e4138832710a2214c415824f03ba078c3038dc6849f210c0ae824e859b25041ce85c507862f0c32f866f0cea371c14881e3052a25e41388327104e094214ac29b012202d213fc53117860fe41fa86f30dea371c4f6866f0c0e15cc174878c838714c42e281f307862f0c1df87270af22eac33a8dc705220efc2bc85310f42294c4d687270cea2d541fa811b17562f444f6869d0a621e840f183410556242418180e90fb6213c8a440dd8256008401980dd0386231cac641c383860372124c3bf2b49037609585310786008401980e301ba231c12481f2838714c43d081c303e5092627a8c38838713ac0c48908834f26344e389c50f2a26e208fc11f118e047c0d3812b004200ccac680e28353284c3d189f6823f069c1be811f0a620fcc14a824903522f0c50c8ff703861234501863722da25e20e1c6c303e506a614a81a704fe09244d681c3006604ac21f81270a620fcc0d490d31282043c64086050dca1b0a124c249052a14c43d081c3034e04ac1be811f178607cc1878dc70c12281424688d8852b070c01981a7025610fc13f812706fa047c29883f907e6270c14a8bc3138a3fdc18787330f3e371c4dc86a1126e0efc2bc832f0d4e17947ad429586fa270c0e181f70c0a1b844dd860f0c1221ca124c1a702560084019829508f5070e1be85310386270c4e38793138a0b34124837d03860b344e18531138e1e4c4e286b9034e04ac010803307110b36298837d0386270c4e38793052a27120e1c53106fa1ae401981a7025610fc13f8127023e0fcc2e281c30f3626c450b833f03ee3fdc16686d5071e250c2d186992ea602ac0ba46d587f20fcc1fb874d298e) (q (ReplayFast.packedGroup 6 0x35615189d4805f276406a802f0f6e2752017c9d901aa06bc079894d005e07744e8402f84a6276406a802f13be27344e5855f13b21c3406a879113ae1f341848a410cce260c46983a92d19094e4ec89df0e1a03543c889cd04a6274401789d70f9a0c2452086671306234c1d488ed0ef209bc2ae82cd127100be3e3802e84a7276406a81dd9dee1f1c4ea40f393b2277c38680d50f2206bc4e681f9062a27540fb87c703ba275c362825301e6234c47682bb04de260c3a1893881e7540c15f8993120203cc00f425393ae1b1406a87911396157c12988f311ae16943339503057e0b544c989012932035c4e442538e1a03543c882bb04e61dd44c189390cbe094a0d7c1af13a909ce1d585652af506be193894d0556275c18481af0f221f2c3df87b5136627644ef839f0d8a1c0446f885f26e6273c13982fc835f0c9c4a682ab13ae03544ec81af0c1e273a155c94d03ee0fe41fb86f70f8a13dc26e80d51202272c4ec830701d21bd436c86050d82277c385871b134a0aac1d2836f13660dcc147829b130625ac0ef951d21ad0dce06a89d90dee07dc1fc83f70db21b0438d89a50d321944732896b04ea0cf47e6436f80420a8c1f480b5070e0e140494327864e275c3e2928901aa2762193c1f903ba1bfc19380d513b206bc743432783f207743c887cb0f7e1ed44d989d913be0c14362870d073e1c0446988ed2afa1ddc15d865f1306094c49c85651396137c0c1890084e706bc4ec80d50f9626cc1398983148231a217ec3d706ae0d4c4b589930c9e0bf20d7c1f70f7e1b8432683270a6218144ef879b13660a8c0d780b52aa20fa21b6c6f72df10ca638a86d925ad0c9e1fc83f30c9a17b2187c2e105da0f8a185c6d90c0900be1fc83f5005e17fa181cd011cb50bf60e682fc8603010c98942d78d960b5a017c441004200bc014843700660fd492888670cf90bf61fc83f312c90bee076906c85f30b7ca8042d785fe5374a8142cd87ee0fd407d84d0857f0c2c38042bb8cc6515215cc0dd07ee0fd407d84d10b4e587206ec0dd01aa27120d4c51703510ac62219424824f01e409342a98482350a14fc6d705790a5611b956e852330ac543427f86ae2d72138c043080109be3ca856284d3168cb684267808e545a129c28704d106be3e181ae849f1b6417e424988c6108206ac72901a9091e216850a841f04b4b1941f3a916309a0f0c4632495076e22c92f6838b145c5fc41c38cee4e6a0d5c0952da506a635b843a834f019c91f4127889a49b208fc45b0a21046e2c192f8821f0fc49da40f5827a47ea06ac1270a62069c06a8a85054600d407a8021024e14c40d380d5150a2aa43de91b9061a074416e83b32eaa046c337810f12be25e44c5899d13f209bc0d285a11f11046e29881a701aa2aa45428127076646e416e9755061a03d43de83f907ea181c08f810f8f3e254c30689f081eb049c29881a701aa2aa454a8a8481ab06ac27a80f5024e0354087811b121a0a8c1f481c306da06a20e1c0d5024e043c08d890d01ea0a8c1f4833913620e8c0be892d06fe26848a3890c835305f4496411f841e262a08dc127035603d415191b9061a139c0d4410f81ea049c087811f05460ecc34a94510f7a0fa40e2956b0296076c08d411f821e06ac07a812701aa047c4a182a307620fa40f08a33024e0fa401081c30c7602c20f0c0ed02d65bcc2d5410f81ea049c06a811f004200cc087894307620a8c53583eb02e603b40e1830d01b5070e06a812707d60c544b182dd034e286c22083f52ad6196c8ad860d141d043e07a8127021e0a8c1d994510f7a29ac0e2956b17ce046e01a802103a224bc498893303e624d2087c12701ea043c15191b907d20c3454a839481eb06ac09380d5142e0ecc26d81e10dde27ac123826d0236266c0e194511356249415584f5120e0c2c074817d127e52fc2bc865f01ea025412f829d131225740ef8252823706ac08d84f5120d046e0f081ab0a62035450b84db13d6091c37c811f03ee049c1d9824907ce413419c86c50dde0fe41f980e9253e20dc41e8893111e139c4f28479116a12442ae872d07b6046c35385e5140109260d38c37024d091e09380d5034e285c1d98c3707d507860d38a10835727540d381270a6206ac3de836e8357069c0d5894d061e34da0edc5790b5507168dc82dd07665d520d5c1a706de14c20d3c1a713aa13e427681a703560ae40d4c021006603820d3c12701aa008401981a705724abc29684f90389069e0938319034e035446389a0834f0e84093c0dd0352049c0d38021006626cc0e2c4ed01c106a606e89c30a6203544e381a713221b4417f879f137206a41b889a3068e30e426d85ab136e14a427389b5057a53c4447883c8353037429889c30f3e26e40d3899105fe1b4415480d5138e15742b98579136e24dc07581a913460d1c61c81db116a07120edc0dd13860bfc41c8894838b139c4da41a981d603744e186ef0a622f0c06a89c707f20fdc39091512722563c33782911b8e0e9c0f182d71136182445a89bb0dce26d20d3c8c701ba14c45e180d5138e069c374830f1eb6371a0d3c6f9056248745e189c3061e371c7ad83f317e6071c3068e02824f13e44d9410f876645da06ac0dd0a621db40d38aa91a7e06a43c989c3038a0a8c06a83ad004200cc1f483eb06da0c5c06d40d58a62) (ReplayFast.packedGroup 6 0x1e8e2d085971d3d0e7603f839c8f3f185c0a79419096249bcb578219255112ce2338515240601fc2b1862b029e12cca0d4795896642ea3c4c62325c91dee2cb84731a5e587a3bccf7f0b063df2087c4b1283208640a78619089a0fc445b858d08e622048de810f0a0e42ea3bbc14f09624d923bac75314ce335a3b0c1fb2ab91d5e3508fdd079e3f323a6c07f0a2a11a422447438c962d1a39ed4170aa51cae44088650e551cc62d0859721811cb63ac971c8e571d7c120923d02a600e4b6447278b42165c7e345bb84521cec09e85ba84c31cec2ce93f1110222848de82608d0b0fc4226859d08e622042848889103a21fc43d880f235204c442b815b022a57ec342472182ae1bc2388cc9101651c36b4f93852a411c0e04a82ad84da02ca0ffcf19282a3e7a0bed5d910fe438c873886f2b82078c379844d28ca220c8df888111424fd40ae815f00c25c4403d859d07e200f4a439329055a07fc0be884a8de33c7ca0a8fc48ddf097c21046ed8e76489a209c6f30dea104a36fc1410dbb02fc9c785468dab43d4368c4872aa91b361e5962c8d8b0fc401f940b2a360ab49a295068d73040435c46c3997e35ba35cc48704cd1adead68cbe8d430f2cafa469d88ce522488084488d2b57649f690f88cf304f40988d8c8623099c34d83112b0919be45081310a1e19b429c870f0c4119b603e93d88c8f1a2c3234667818248ba1d5c3ab23e9191e11b874b289106f62b28526804300840de4637804246ba306c0210c8d182e01092328c1300848ba4605804256e22ffc021255917b601096c481ef008407b41ed804207b22eac0212775079601081e481e3008407841e9804207a22e2c0212b75170601091048b0f0084ba6458580424cd22c1c02118b5073e01081ce80ef008403b457580424c222b9c0212a4d159601094568ac70084a22454780424da229dc0212765070e01081c28a63008487e452d80424c72288c0210cd9072601081c8889300842244037804200da285c7f317fd141629096cb188113de3af84eb89d60864b6d44eb9a9a2ffa26fd41f273d127ebab849f2e7d13461218656895f14ec1fe4491919a49da220c4530881123647085c92c210e3e11f85e1071d076e31181da88fb1cdc2cd974883b71a240ed447b95321cdc2cd8844888352a488f43538b9207f41a9443f80422cf219ac725066910ee010920108d6020420584090bb6151c257918e886f17c493a44218df659ea1fcc23529750fde01e810687af008402d887f11064c2c1eb91bf0872119c33c871500e607e415287af07b50fd63ab933687e7448427394fa87cb1ebca2343d780b6438c43794b12be257021e9c77f17410ee69b792bc8757110c67043a5a83212c40a793d124dd0c9e2d4832687471a2497343a18402352a1cfc3cd04f90e768ea84b1029e49bc9779364873316fc969438fa9f6121cae4865b02565ca21c5c02125a22d3c040825f08d63564882910d28ae456c9c582ef05ba0ba429182ba87134fb4a994385827e49a21a9c641000e0d4c13e43838d56149a1bfcb33079a48221becf6903d654ea1bbc5050616140a1b9c021264608fc96f85e1052201fc02886232e8646bcad791eb09522b4c0ce81d8855f008405f8c2e855b0ab415787d886df0e2cac241eb83d6456a193c7532d52086469c8a2508862cda0c3c16308ba04d4872417f943e061c0c1817f14410c2e373847c85a7053ca0c807f0a36008405f804726d6048c9c7817b165603bc07c931b05a6036a184c30917a63de2184c15702b25a1a183c06108b220440029338860b00840a2851b017e4e7c9c795c7008e4da42ab93c70aee2cac986817a85fb57a499341f5a7ca48920f7c02103de07d401b420d853a083216ac02123fa5c2419740d5889a035447042cda906456cb6f42bb82ee4af215cc1fd1b610aae8db87d684e708141008f8c84df0a4c92d425381c613bc06d41e784463e420eec22917d506be09c822d0115063601d80f38276309206ec23f26c5035e22696c701ab4f9c20b40d383ce1a0201acd991c0e30846c040339d1e081c73e402190ee0082017c4311fc500a617082ed07d500864ea81f7005e06bc06a80210f620c2c06e4021835e00bc4ea80d5136627344eb87a50a621eac06b80f3006a0084014803301a503ce4d989cd030e24e415c84fa81af27340c689b281ab26cc4e689df0f3a14c407989d70fa2035406b818d831e240206bc9cd13be00d401080290066035c4e480d381a606342c240d7860a1e7401a8021005200cca61818d11a616140c38939117a56444d240d5939a277c07989d7060a1e740fb843f07ee10dc1fa80d501ae2724a6188d31126077406889930676269445e85871272239453b89ca83bb0ce421f8035004200a401985850aaa0d441aa833f132625ac4d286e50ca21cf206bc035004200a401980d301ae16141a8899281ab0fe401a802107ee00a401985050dc64104360871b134a0cec19f80d481e71e742988035004200a401987b913b203cc1ab835906a60d044b58585132626940688901030a0ddc49c40f38f3a14c43dc89d901e623c4456870d21b227240c784f1120103ceabe826f0aba157c49c82cd139503564c980d90b0900be0d7802f01aa03cc1d987af21e607dc30286e30db21412079c02f035e27344ef89d50f8214c43cc824f13ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c3ef844d1b6e0814a3280750c2a12dc08086ff095613fc9508f230262143c34288c91fce169c7f64105a7c63fa44708889103a167409e83cb032e54f4073888723ba370c6758ce7040a50dc0828cc483e33f3c0f888e1110646fc44088a1089a167405986c5235209467ef8db9040a534c03a848702025554a468f2483e355249918fdf0b3a04ac4708889103a0f2c0cb88e1111220742ce953d01ce21fc437888723ba36e46678ccb040a50dcae08105820a09ea075c0d7006a0e9c075844d25a616fc0f893f104a23dc20f8c44d07e2238444088a1101e16740f882192b9204ac0a0814d057e19241cd91a91e2e143c9d3866c87372384444881d110646fc44387df23ba524465e8fe91b5e01d4b0d8613020a040c13dc5f704f50afe10f821b1fd107c64708883237e221c3ef91dd1102207c8de844d03b612240f887130c82367c39c8205198a01d430a827d04ee17dc15f839b11b60952244c8e1110646fc44391dd1102203ca488daf2a8601d413e80050202060ca9184ab04ce3c7a0edc1fd2a4a001c30a827d0d960bfc15e83d512f503ae07581db1f0903ae208842904220fb42ce80eb1b4a08146628af115d617c434c87c515e503ae20881fd0d2a03aa1d3c03501ae1224aa4807f25a615c40958141074e3dc4226825127e10e9e22693f11112207444191bf10fe21bc44391dd1102203c2ce82e307e212e430f8205286e3124a3295c100ea001437a85f7020a040c324827b1f2e32a478b910d26ba3f9a13dc59d079654f413d83a7117d1926aea8c708c3f35c46d18c0b1b0e587c3368dad0c2e11a486e44b9889a4fc443f887b110e1f7c8ee8881114216742df862f05c60fc40fe86952aba586c3098c171bc2306460a8d8d0be6443428795551fce14e4367955f097219ba2b8c44d08224fc444191bf10fe21bc96985d705c6011c049847d0c92193c2b88db500b6441ca1b95c1194a3e3c2f8846b0b821a045d0871f03e602849c58483148515c696980470126193c10c844d27e2220c8df888723ba0844aa485711b3e081403a8a49031209f22b8c1fd0d2a29245788679080a4a82244d549089a4fc47e78f75110e47740fe955d1fbd00d601a87c088db4774aae42999ef64fbc6df40d5807a05641008b18806b0184a1a80d5012a035c03f844d082200d4546826d04620b8c2ce93f12e223084440887f114246f443794cf096e0a6496995c927c6050423681e326a23f9c63f8f4321ea1bcc9a4446d80fe1efc7b58c990de64a4c28e86668533308466681411e4900d606a806101ae113454680350b3a4fc4b888099184222040ab86f1114246f40ff92d303c63dcc11a817d829a0a6201aca8d01aa018404a80d7089a16749f89711013230840be888102ae11b496985bf091205040a68d8d0b7600d2244c59d2b9208d424485bb1b6d122601a92151c1911b66f494151b1d094644191bf265636d20edd3ef1b9103ae2148deb07da2bb206ac061286a0254470943b01aa221c43f824b0be222a4871847d2a9201840a0859d2e22354c075415fabaa3192075c7bd1e5a3c8c311846703b61a1c799876d08d9035e22680d701d63f246df40eb81ae03ac82e8e0681af122413680eb089a16749f8888110fe3304432886f0ae2171ca4983fd000250d406b84150bee057cb258d7282bf4fc443f90e30132512cb88805d02be22d4128882b113115c622693f11982370a244c0eb15250f4e0768d72822758f49e140eb81d6044a0aec46707a5044e82e8dbe81d70574023844d07e216749f8888119822194a6a8113188e08e409580ab0d8635c403e850f01d61a2c21a4113882211349f8888110ca5354444881d10fe21bc4508cc10b3a0b8caa483fb085220dc09581410ae212246c480eb889a4fc443f886f1102219440788a1198216741f8850f2baa555433687b30a721c3c2df840100020014a1a80d7082a4d740898c330be603aa244c86529aa203c45083f11812368c6028da11b0e36c428786cd2aaa19b4ab1961f2632187c30e84888ae304acaa4807f0c46367c11f80b30b82141c29b8539090e1ca4a51865b07d21d5c2ec85df170a065c2d5857102021bcc66485010dee1b0241bc59d2a92011c99180931b46368409e83cb14f229fc9768a6c82bb552403f844d012a018465f9711286a05740598239106e3d9ca548d52906f1a2ca2492d10b7e1b844138e051ec605648d5482783b61bcc3b2447d808e32e20aec061286a5c441fd807f089a4fc46108cc102ba36346cb86790c46119c0ed84491b3a141c23e480b9aea03b46e446f388ce1bca28fc51f089119ce23486728fcb1a3486847e1aa725c6c290816b26951f6e1df93cc8fab1f54a1f47d98c2e19b23ead697225903ae07584888f873f7c0768ec68f830184b88844d08e221fc87190131aa64eacb768f2a8de7147c31584488d8b03b47fb41e38dda2934948415d80c205746f68f4f27ea5c440ab941520f905762ce806100f6576406b97452e22220443f86f302ae05740af886521c621bc87394cf03c61b146cd94151c1d1efe7098f0f1ede016c04c971102ae505485f47bd82823cc23dcc03f19611ede18787d48ddb1cec72186ec8f6b11e429c86cf29e51ece4509323025619b428786170a721ca4ad742f385e60bb40b992048f6315b430b96308f5735a46aa80810b05) (ReplayFast.packedGroup 6 0x18c2a888e30076016c0f8844d08e2220c8df807105320404251812d009e468c78940638b9615dc2a8841108524f8410c803b03e2018c226847120ba33147d185f10c461a2c6ac865913a60f5c75c45cb8aa200ec62481f120ba3e122bbc55127c200d482e8a368aa307c46cf44eb8d121a7a25dc5a922dd07c60f882012a7d07c6226804103e250b46df43a7808245320f8c0411986018c25d84eb094615446e181f104325b0c3af83a72b7e4ce46cd455189d6128c25d804100c615440f88219044e15dc2e5850b010d172e095812d1b12146c2ac85c10ebe37822bbcd83074e35da2a8ccc31b8513ae0f88227043212ec0208cc300c6113427585498b9e3342275cdeb1bae0e9c6f644bb99860b8c020844d0976128c4708cf11102086410e82270fe6304c6e98fcd010e1d7c095915f0ab112ee01a81f1043a3f3c2a8891c83e301049ef4063a51a50dc0f88063040e35c2031c1f1287a22043f994350002021c09c940d089a33c4a1b928d00c636ac10c8d710aee02046058da32e7636ba031d43d11021fcca1a8001281a1134678803514fa07c4a1e88810fe650d4000808702725034095844d19e2086443f886f2632221c454886500c650dc946865f0aee36941ff84010a9217542e584eb09ee16342d484bb0e523f349af8fec83e350f444087f3286a00040438139281a11346788219110646fca1b928d24d6330cab385f7040e07c22fbd1451f9a37246e78c132e76374a2eac3ff0802152424385bf28364c022bbc2251b41156e5e393aa8aaf089c7634551889a13ac3af87531f9a3f7411396b68a9b1db49e6454981da3b02268c62309a112e6a3a82128967113401d84408923188c58f448d843a01042cd91d28883089467843a78ebe2d3a1c7c63d064b088c7ef42b9840a0ae2187d2df259a0e3a0f3c7850d0507760ee81e6861314242c788452a650a460558d7283b703b47e7415fa4d63f6a087c5cf196104165288ee081d755a4025932325be178411f82910a9a154495a86f70df20c3c32e86230fa21a5a071c6230a92170206bc061092100d601a973d006a053c06b80e3015633349f780ea81c7043c0718104821f00d407180d720ba043c2cb95a11112207479093e31f9a04bc0ad81931f9e04041d2410fa7de3dc2082c035101a3f5a06bc30905c6038c01a9419029e011c03f810502be12c493781db0156304c6c5807d021e3754235860b01ae0734ba0929281af104407180d7006a506410c814f089a3684470848d10fe1ca4406887b2d5e156cb218dd10b1a16a4283815b0ada1a643b68ba083b700d493785bf0962506410c814f01660a6c470888110fe46f43cf86410e261ca46e29737261635ca0afcd8f1b9202ac85e8d78820b035c01a9419029e10441fd8a93199a0a6c2e3842907da2eb2071c0352e7a035c01a94190432053c0ed80e311c222044438883237a47748df8325020a4754258926f074a16fc32087292d1d041601a814f2832086406b81db11c2221c8ee8883237e0c949f1826d089a057c0828f250f861dec4068ff4864b09b4102821100ea09f40808189031e2be4aa98a4481c7041406b80352832053c023807f05c60c947fb91d5096249bc90083a50bb6073407184f5018249ec6768608864b076c08280d7006a506410c82051fee49bc2df880d074e3c7c7e2859708ee22044438883101e47748df827d064a01d40c4954e874f43e43f483a70fd9076e082844d061211c40ed93e3110246f41368035089a11040594489894e42ea220cdb71b7236243bd879f0e9a37020edc44d08e2221c3ef91dd1102207c0828035283208646dc926f0b7e076c6cf43a7903e47743ef81da8613035c6e1410581ae00d4b25814f00fe04149f183090a360b4c05f95c70baa4e7c2bb8556861300d408293e301ae592c1fd826d089a057c3e18ea70ef62034768415f806a0b8c06b807f00c21104b88815f11c2220443f91bd21c6354c63b8f311e5a158c23386f30a2a185c3ca415f806a3cbc80f901b02b25d1c2594105806a589406b964b01d5035e01a814f008e311c99182e301ae04140af8ca5073a3e120afc03505c6035c082815f029e011c623941927123f3c9538777073a193ca458cfc82bf053c0238c4718260e746e4410581ae00d40a78047247a0b8ca0c821902be0814082932b04f7053c9918f7519460e72082c7ed237e47744419525244a11dc0828fec82bf00d406b82e31b7230441ce40d7a0ba035a082c58d0ea6598a06bc035029e4c8c06b40eb86123aca06bd6251b3d00d607580ab01d6035c01a8ecf020a02ac2b88489089a10449f88883237e22048de88a10b3a09b41d38ccd025605040af93510daa3aa20afc44d27e22204407815f10fe21bc8de88a10b3a0fc413d8d8118de3abca1b94652b82143c33695550be614e438786cf08f218821d3c4b904f60e9a2b8c235189512e66c0932b1d81122622693f1110646fcb9a80ab03e10e9e7b9932b1aed07c6759932b1ae504160558ec881d703ac7ea80eb03e24f8c7f2810501d607c4b9a90151b7e2384111839b840a0afe44391dd2a4907c60758298820b035c7f980eb806a035c22680eb03e24f8cb9a81051f9a4fc444088a1237a3f6413dc59d03c5041607580d7006a07c4b9a93e325a616fc08288e1110246f4450859d03c6220c8df887f10de)) (q (ReplayFast.packedGroup 6 0x7440f780cd14fd0326064837300425cd422695491fc612ce7e982fb84363de2064c22500420bec10c80210822188c22680472a92024c0a08dbd1fc610a402d8ff1019208440f2817b0b7e196c32b91390d1245e456f833d15c5079610282011f11032610c80472a92024c311846b010212ccad786570aca1a24475916524c2074c06481e5063512ce2df817b040a3f4a226c0211ca510ee2e08637173d104e664953687e307dc0558e8d0717356437d838a875b02ac746437380424032112c0211d9905ee01f93750801049eae4846b0102014461585e125be188c95c8bbb260656bc23f86890aca1d945698d5f03a60764293819b06e60b8410a4071aa960762031c2e922b6460a010c02100e24f84093817b082247540108071044a12cc116935102a2018a183c22d1fc905ee010807127c208940bd8071004208b47f288e30256018a112c685004201c4471812b00c60eb20bdc02119ca01c2031c02100e200ec031844d08e233c4441821916ad01c60bd8071251a3712038c8e1024e018c112920102f60b8c030887f21c621bc9d594cf02ae12dc258926f2b8e176c6c48c1124ca49dc97d80711b810896470822500c605ec01082e3024e220443f87f321c6439c9d5824b02ae36fc32483f1060e3622112c063044a049c9968dc287e35a5c1968c7b08fe527c2f9417b9ae623841f882250d2a05ec44087f3024e07dc0318207082630d43ae417b9ae62ffc112825f00c60fc434a826d024e008420887f303ee01440d7817b18324d4421d417b88d602040bd43f187e22382285c0830a151926b27932f011517ce94992d28827008410381af1bc10fc66b988810d2a0fc43f98021035e36da1f8cdbf01022204010844d10fe21bc2098695044a049c1fd806307e21674a1680011822105420b850b0be619246c44569ab4238321fac5a907e9142e05f81f700a208bc16583952cb2176ca2942258a16018c0938021089a1a542b4822502560144096932f1b12475428d84b127890896112914b011515a634f81270042018c09685691b111a7e34a8021089a08946da46098c1236d234acdc30d0b049cb9a8062824f1134a5381268c0f188c688855588d658342e044f78c4e4622093c12700424a0430384f70aaa008409c812d2dba3cea303c44d0c0e46fca264607824e00849078219250204ac861806289ef4174093cdb9004206ac010844d024e13dc01085cb8fba370a27bc0430c0e172a093c555004213dc09381391b6d18261108db68aab1554304905d1fe518260108ce50aab36fc2aa8db88c0f110440545cb81da36022bbc5ed257915568e38020893f12c499343d783de181a112c22526290eb609c8fe881f308bc07c4395865a12a463d429981da3b4a01acb7b0d81008614c928d006a00841ca86091c4d0e5601a80210aee081c72d429980420a62038c46700c21134238944b10fe092c871886f2756533ca388157096e17c4902925700e100860108095006a02b2010c0350042386207cd53b02a20b2cb3c402180c615dc1eb82e3006a11341f8808108d6097c01080f92402238443f886f072a49bc25893270bb6356c66294650be212dc1cb8c590b9630f21cbc4b124ca4f54981439587ae11ac04082e300c605ee93784b123aa05445d992230c1613d4949949f0aa903e601a844d11c2356c6608e4e8043018c1eb82e3006a0084622920101023324b914021806a11340108e4f1f92356a010c02107ae00d473b905d0f5503be258860b24690086077806107ae0b8c03180352e22008434592cf1636177c2ec874901f23164932849f2a6d03e62ec862308ce160ca44802b171903be1eb82e300c600d422680210d164cb411992cf163634442df85df0bb21d249208c3b1c3638a4a9b9265244a1684440887f14be2194437800107fa1054243973e8043018c1eb80350d0a008472b80b1006a392c03183d70b8214640778597089a11c4444881d006a38acb0f8e4c81df1d7c0a8823d05960e541cb83ad066d008631180830a360514ae380bf089217049c7817b01f203bc1af948d0042073c9cf8bfc8d0b14542e080b087af1a141eb8061006a50d472d4685806a39541eb8061006a5c442268c2127e2026443f815721c621bc87394cf28e2092c25b85f11cae38ac03885210fa919be31186890cf90f5e01a83d71c31192640788a10cda186c33343d787ae00d472a463d8f0623da1ebc3d7006a50dc72d83d7089a576443f886f2a2a17c444088a11982018c01a83f108d6192431e866f04be393c72b8e59095654842e58e4d18f638aa337c0351c960f5c324803500c6167422695d9198221fc43795150c7a220472784ab237a228472c85350cde38ac3428e568cdf31ec726463d8be218f2324c46b089a576443f886f2a2a17c4a3288810c9215dc12f87e5096e228401a87e11c563964b8b8e5c8ccf04c4aaa850f2baa1ed21b6c5a706da13fc383936e8c931134aec887f10de54542f880350c7b356405a420384060f4413e44eb847a13aa310d21909ce4b7a30fc6890f1104de28781368c1300d4a1a943700c235522fbc01d29a1147e313851e8bab18948f045cb8b2e21ec289815b0f6232722a8c1ef10cd018e2a88063006a38ea2bbc035016915469f7806307af00d46ad4299806a396a0f8d38b080d01c6233858b08861a1a031c55119ca) (q (ReplayFast.packedGroup 6 0x15948b240c98b7e5aca063c65d283e4fa2045c51b0b8100160bc800504725064045400582f21a2c01084110c4600141198551018e387c040825f08d64f340458d110ae6018c96740c7804205e40028551189e08cc0fb868b0c46022c6778d11259e2c6c7f18e910bb2177c3a4915324ca158c74583cf019205842cc8815032a04ac0638a828aa305e434586230aa200840bc8005265a4b3c2df969b264a3fc2002c1790d16188c002855199de022a2a6c54d1f3651bc7d9454d808250348044545ac2e1972002c0050115035e345825f02d6119c29093cd225a5672002c021000a394a06ac5992391001600280830c46146c2e085630042440cb4d80d51d7a010404687f5237e4cac6be40d5804203543f8808d1b2201046d440d580c20084871863e800b00847f180051c623c741138041103202343fa91bf2656364a002c08b0042001472986230ac602040bc868b00423f8c0fb84110266440c34f802101aa1fc4b7a85f281ab52cc04680411f3500160108fe31032394c208817903ee008488180051d9a113406b40058042001406a8fb4889b1a2c12f846b279a170404086230c92187c32a82d50a8a0efc20780192191035e7f894f51ef1001606b9109000a4b820bcc179089a2cec04545338b8254a4071444d97ea11320bcc179011510d621a881682f305e428d85c1016505e60108fd300423de45fa844d2a9200845468bf5089a3b347f18dbd03f6053c023817904223ca42088cdd087e04bc2148a3e89f70904494424384863442201c75f2bd2100c32a447d90f603ca1c5c6f30d3906361ea859f032903ce2358157014615342b640d580824ce2045c58709f60084208808b00c20e2c0fb80d52e6a03cc0c6868b0d3e11f40208061004214cc0c38f288a6737fc2998f5e88fb36a478e8fb50076061a0c6d7351b9a0794b388f3881e71614b9a806108b200840c680410b0a018422c802101e637fc100813b26cd06366d4818d1f6903561c581f701161044b9a85510d1611f434f802101aa3de40308021268220048df868481ab11640108dff1ebe03547da469fa5a6188c233948917421e0c664938a88fb5cd42c28021012a32fc6b18e4108fa3a2a2a8c38b2e6a4b4c27d81f70116008467c844d1b9a07947c4807f007a521c88687e72072438cadb4533840259c223ec03d115d0e2e0108ff10a66022c04a824700fe552411c847d197e4b445a7812b0b7e1ca4370882700420e2c3ff88a110ca56d4200803f1bfd0e2e03080212682354c7af4247812a02b2064c0610042438c985934108ce3a2a045c08b03ee18bc06480210822091c7f18551265a0e2c34ac64925a50e2e0108ebd071635f2342d32b1b791926345846b04be188ca448d5901024434089806322b60bbc16e82ba8aa300841238fe3011618bc06484fb2e6a37347c4838b844e14fa123c08b03ee00842088533046e0e2c766408b8c5e032401082471fc604fc29985512206022c7cd853f1bc9022e04587f5224a0084a6a8f788be7008477694f51d79154601081f7082210a4766804d04661a2c311808108d6097c6ac9489279a16e42f981d90cba075416887150eca23442a880652d9d14ce01084fb1fa5091e31780c909f61924299868b00423fc43428043002e08dc0108cb31b5204eca3793250fe21fd42df886f237e4494b58865d048e3eec3948af68a6708dc010841105960df46ac8eed0a6635f21bec5b906f9192601090290c923e24342c5cf1911192601082cb1b9a14ce02d8043027651bcae593250a661fd231fd3412015161e010900889f71c0c27d455191a211ac040868118fa02a46828550835b06b41cf407185f2460403844fb8c5e0324042921e89072fcc1f841a18a4e0684241803689f3552495b43f18c7e149c35585ea875b030405f85268707020c05f803686e71eb4a234359ac461a0216bc06323f90ace32a82258aca0e0c3b240c9819208920f9c6890c9e5afa089c083271a112206fc1a325a6011c049925b039a28fc51d840501be0b5c27c8a4a81930dcc064811303e608e422641f3804210441f8864883d35c347e64113889a55242e080470226188c2358021082208440f2835925a607a4344948917421dfc0f981410d8507ce208846b0c462e842e0871f0bae011c29386bf018207cc52180670d2907a67f1862308d60fa43ab8acf0c9e194c0318ae9056607a21acc021022611340f282112a923f8c2e080470c4611ac040841108520eb40488a3f005e02fc29283590d1223442c3936d013e028c2a8868086b30fa41ac92b706210d665718af506b228fa0f4c5c10c4611ac04094890d3e2e8488691fc8227188c2358081082201342269549047e1704b9a8c510852044ca4486572892177c2ec8ba10aca1d9436083290f5a069e23f848109f5044e34491790d09033e0ce804d0102069cb2c81d703d2033406781128d9700fc9ce46c5809a038495d81128d870d949c6469fa9f6195437185650ec91a568ad80a10d011a163ab8b24875b084456881e583ca36f2064c0c9044a0864010841107e2192401083ac8c9300840558e711ac6016c3248d171c81192601080ab1ce2358c01f805b1d121044214825f08d61a2c9e68d590b720204026837d1fc604f42f981d503b219740fc87290e2a45940398cb70fd23a2c45095b48be701342dc81eb22b6) (ReplayFast.packedGroup 6 0x9c499285b110c61a04871824b19423a940998eb686030b8c0f08b350d162f0490781810fea1fcc7528eb7224a22040998271060216fc761847d054e3afa087c1610272035204dc09b000a043c6dd448d879a1654905436788c6188c99092eb0bba499201acb350d16188c2c1851508fa159c01585dd0bae279c01a410f8136356c08780af021e01040838bc101360b8c3458b35091a0d9cb618557166a2f0404487f126fe35e46c794fd1bad0d9e23186232912160c28a847d0ace00ac4f38db90bba175c01ac0350e920d9a2abcb351afe5b0cb3b448d966a010434292bf1ade35dc43687fb2991043e083809b05c602046a885c103c2160c28c8517091a043c22782e3074e0aac6e4410f820e0b8c0f0809b0102160c2e085190a2e043c246cd5105c6374498b8de905574e2c937409b855615cc2c280af0b0a155c04d81070556118c311868b2912113c5e0803d05c608042f983a30c920a9c44191bf09191926714974b1c7117ce70d974b1c5d161608382e303c202d22abc7130137155c1558107015e0b8c34582011c32114c02a803d290e1f9c871809b0496159c72b45578556041c04085831cad0aae1558107000a155c227810f0be616142e083a72b463b6a2c2c2e30b0a0e9c10c864919ee409c3af915e8be7113c01e8b350b0e165c8e545578556041c2ab85f3015e0b8c00280810b82160c28c85171a52418431fd38b25a517ce2ab82ab007a041c1718005166a161c90787f5237e17cc10094871d9517ce0408583089a41822abc2ab020e00142f98557015d17ce59a85870aeb535c90742ab820e0aac0578107055615d422785c105c6354408783a70b0a0864693875f22be3f3a2c2c03d19e115d608385c10a2e1464040858305c6354415586230aae15d410c821d1a4e40b49c596a48aeb041c15580810b0609cc2ab85750b7e43c47fa4579a71643c22abc0810b064c5c7eb42ab85c607841558b352b46113c01e855719e10aae17181e10d160aac23e85bf166a08042ba95a30aad15d697992f48acf160c01584630c4652249e686810f0617e4396803488fb160c016802b08c6188ca4486550eb21d2468d803485572cd47f392430fea46fc01e8201290e3b420f0c4630c461a2ca4480811ab2097c2e085f92362145c2ba92e925d6078436d8659052e16a41554107820e11f47bd449191021fcca73447d820e38ec23e8107000a3dda23ec0b50c8a041c056868b08c6097c8d893cd02ae1db423e858f0a120a5223ec13526fe3e7a0c0c03b2ced041e24881071b7d04d634584630acd041e12380b5020e06040878491026a3b3c34584630c46020412f91b1279a055c3b68ff32606141c2cb8295889e4674237410f8082043a0c0c10700820a5422980550402441c9b38b19237e220c0c094cc852b041c2488135016a15e410084630c461a2ca4482e3052a161423e8eee8b0b1a2c23186230102097c65b91b1279a05ac2be930320f2248418ed66924490a5623186230d1652241718f0720e6020412f8d59260646c49e685f90a0e055c1df82d5052a351c8d28f63084e0c722bcd4d50b9e44949928883244a404c767825f196e46c40b58aa08acf097c2e091b10afa4f32248c10700820e4ca064107820e395218ec1130a4a4b72079c68b04be03cc8d84283896e159a083c107026a356c05a82011aa2118c17186230d16097c6ac828323621a0c2f885fd26fe47fc73a85790efe4dbc0b5859d1cf638bc599850f02622c04440829d063a22845c78bdb0f4214e2083c0af1ab612442c2803d020e38622c2d5a31c3512466ad813508c6188c345948905c61244ad1847d1c4512466ad9533110646fc01e8201091b521c70c447d9196109c00c8023155904d609a80051ffd04d62b98135016a11f4173825f000a12347f792f10c7e014c800816b21911236171869488fb0a0c173c0051b750a0e284858f089e097c345838900a654cc864847d10fd04d600281350f120a0c6f995411df50a0e002828305ce550477e95670fe6220488c8b330496124478142e7aace084e3f98212850735ec2468dfb2ace1fcc44095331bea0b9c2484135800a1eac0028789008204d495f93d310d904d62c28795000a1a7c10081351db659c479b41358402001417185f318da3bf47569059026a143c3f991a51102055c59982831e0517ce10085f326cd1a7e00282e31bea378c6e5868b0d3d0a0e6708491050647aa3cac0050f56001402095331102220c3f991bf1a1236246538eac8b0b1e5400285851bea568c77e4795800a1e543d5cdf32b463bea3cfc05507111e560029533110646fc6dd8c0f1d951e2670e95a31ac10e261c491068f0b113c6794777808a173c459446d8eee11b475f8ea51d6e1dee227877a88db01142e792bf03fa32c4435846d1fcd1dde75a87131dbd1d7640b8815101e438ca3d47159842566c8e78f148343120c32d856503411c4e022810e8e1f0114378d601257d1b562d0859721351b3e60195248d9b3ddc7f0821b1fa1161e7bb85871ca11b0e344862324fe118c24186550e8a06860d0852709022df235fc0450d3b173caf682a68d0b114c02185488c93349c7c382211f2518fe2e793251ffe17ce09a8f268b3f456c33f4587844e3f822b9c0051ca1158e22784531df90c0630f8d110b7e086418045518c46119c8f5844882f3)))) (q (q (ReplayFast.packedGroup 6 0x23e047941e844f18dc13982a704320a041138f40854f195c46e8f3e850308441008091149109ce011807f08c6188c3bf866f0bf20e2c3a786550db60a02138c06900fe4c84231862309061b0c159419f808e0504049408b81d2022c1088689004601fc9908521048503ee6a8806908c6067c07d42438b560fa4100811103c31d5c572419f8a4a14841d680472636290c9be95ea8117022c083c0e90165022e011808b04e6008c034807f2642118c311948905c603ee63c952f2942135427182668117008c17180e90116118c311948900fe4c8432a80fb033e31e4371831081f7188c0118655025601fc990852101d20b8c0f0874f0dca16ac1f4821104022b9c5808adb06a25b92045c4630c465224011807f26421484074850705c603ec32b8f3f0b7e1b843948c790b621a041258243020e022c1d08b451dd2086c76e424380d254bca5084d5062103ee23186232912008c03f93210a4203a417180fb0486194c13885f918f209ce37486e70d3509c6231807f230619f41ac82d505ba2df412484db09c20f8c3eb424381f6008c2318623291201fc99080e905c619540cf8c790dca08440489706844f173c1d0419f88c617e42de819f06b103ee011807f264203a41718623012203ec32981e10dca0844b8341e188c65224292876518f223442fc85bd10c21a0401880a3024103ee011807f2642024410c862301d2195492d80fb0d76292207dc5210b7e00f407d95331102207c1009253071103ee1398a4881d3008c07482e301f601fc23186230d16522411c93211e7e159432b86e10eca15440f083f100fe4c8417184630c461a2ca4482391e7e159432b86e10eca1544293847f0301078609586570a0e0b8c0898db90cae16fc02281e1196238120f0c59d114503a601182e301f604ac07440fb80fe118c311868b291208e49908f3f0aca195c37087650aa202ac62395c923ae00641f886e108c6522463c85b12942460c43089a901f60482074c02300fe4c8417184630c461a2ca4482391e7e159432b86e10eca1544055872901d2041c0c3c52708fe120c0c0c42721e9041e311948905c6044c63c85b10d02092c08384531885041e77783091de103a6171807f08c6188c345948904724c8479f85650cae1b843b2855107f60fc4311868b0472195c2df803d0802218c87182e300fe118ca4493211e7e1b84055850718f216c4340824b01163284767408b8e5212bc24383108047008c0458f788047022c00280231ff9026e0298424806b31e499040238136008c01a8b35015e022c011810719b2170428b85191aa215e201ac0e9015e022c0118bc101d2118c0838f290c461a2ca4481f7006a3f8c1138041026602343f881811d9903a601180e90b82145c28c8d5103ee15e2074c08b1fc6089c0208023178203a46f28d0d1e8e08040f0902919d21fe48ee839f048641c20c0d1092015008e01180b4820f022c0748ff08047022c0118e528137022c7294023811636f404580e90082118c311868b291207dc04d8219044e3f8c08381811fe24b44323910d275a4e2c0158023099a48e420284848303188c345948903ee3fc496881131e524024766900b00aa061a083c68b08c6097c8d893cd026a0efcb0b8b4e813703a4056808b0d16118c12f93cd23620efc0ab8d590bf2020409a8201008202243fc87f10fea1fdc411887b237e202488795c5220e003c86d85bf0b9a170c345809b046e151204dc76d0c461a2ca4481f7000a3f8c09c809b26060b5496886550e9e0a4c63c81551491026e8348d0f20d6164c671809b0a1211e42b540e98116394c0c0808b01d2041c59a8fe3044e15d2074c08b01d2394a0c0c08b1b79041ea6a886d0ff6559c7e940e981160feca6a886d0ff6153204dc5090b2656d42b581930e5203a425e865d112a08dc215872f1fc5022e002809b04e238fc6d38caf020e0b8c0458f9903023e1caa08ebb0b82146428b863e830338fc01d82e3166a161c0c096771d75060604085830899022e002809b04e2369c71f803b020e188c1fd842901163e1c10882052a822bc44a58ebb0d12160c2358fb11f561654153844f185a2bac4408cf30256181443282192d91022e71f8b350b0e060475d80810116160c78d8c851f5509c604d8e3b0136367c04d8107060209c405782e3010235442e085830a32145c1b3821905561d7c8af8f7485570b8c155898086cf00ec171857907be3e7a138c10701360c04057803b05c6188c04080691aa217042c1851704e21a241b383a304325a942df872714bd0e8e01d8cf1089e3df21b3c5830076118c171862306ce08645ac83a3089e0a9c2ca8cd128c6220461685bf090e353409592e90bf216f4a508c532d450e8e7c682211fcd0d9e01d920f19e21fe422791dd1f1a09cc7f3839f1f8d09c604085831aa2118c3118c8f09a216fc138886d0ff652cc10c86590c0e17e4974430188c60b8c311868b166a522418083a3043234445a792d10eb21d24b8180350bae4e2c1b39265093a00ac00d8a81090a10648c195708747118c311868b29120b8c0f0920f0fe21fcc871888108fa00d41d18ca104961a042fc836700364e021d1c2e31d7e0a9c1d18ec288fb0c0417181e10d162f0475c8f191942532c12585671f3d0c0617181e1166a1a2c5e084630c460fec1808219169e4b443ac85bf0bd6) (q (ReplayFast.packedGroup 6 0x4d5405640f38d16118c12e80ad0fb646c2074c2a501b7097c05640bd88c6188c345948903ee02f417482db04ba02b48d8935501d102f6011808b1fc6118c311868b291207dc1199657017a0c4406d80f3058a206489a9343039e111c48a8911067a246466387af0b02494407f40db8046013411981f708c6188c3459489017a036c129832184924d1a188d2cf00450afe24d953684ff2f7c5ed879b171d09ce345825d279a1e048b140bd809a009401880bd2d9e074416282f52cea4a1207fc2f52686132c9a380fe84e3131c2c541ad835a2c4413f8b6506862dd2121c0bf04664684b5a80c683d3082c9a181c883832d9c597835d174d06e626f865c830f1a2c12e8186835b0f0c5b08b108117022c0564187a79a0ecc15240f3817e020c16882c518f24e3c9cf9343039e1972045c08b02aa03a612f91b10d16118c9e683bf004649e411980810c4652240fb80e90f060ee420991a081d301341df823302ee17fc1af81c1037219741f282a48117008c345846304be4f348d883bf24f208cc311948903ee4cb40b5935502ca082c15283e129c2500c0e985bf009a02fc06d86c5011604ac2438d1d1b82113c0748d65264a379a074c50901e64e5429b408b804649e423186230d1652240fb825f23624d54119820b054a0f849e683bf29c20594a01816b0786055c02680bf01b61b14095848701162214227802324f2118c311868b291207dc12f91b126aa082c11993cd02ca0a94a0181d3265a03a4ae58ff281d316fc8178e728117404c2ce91d9103a0652011c08b000a3ff40119549011603a46de40fb8d7a0e72074c08b1ef2008c07d808b1fc603a40f28211030e3444259875707d22b3a0c3c219004603ec04580e91fa603ec011814f00fe4c843119221066a022c7f180e903ca08440c384a709761d5c1f48add068a06b48084187894e12ec12140e983ee03a207dc08b1b7a008caa4808b1ef203ec0c380b28343058476640fba6fe008c045818719b235440f2821100fe4c8423180fb0de605c4139851d1bba1d5c1f485fd0bf22b8c3608419062103ee04580fb004600bc023818719b201fc03481a10d8609c207dc18701f60afc0458cd90c46118c011882500fe07a499042bf811603ec7f883f71d9903ee011807f2642011c07d814106c9061e0119549004607dc03f846304722d3c2b292d12642041c0c3802303fb08e40cf408b800a07f47bb802301160afc180c28901650afe0028023011607f417182bf089e5a647f78cd5087d0afe011808b03fa01fc2c1800520010a2611c941883fb008caa481fd1b3e07f4011808b0c5e0a2415f8c3f1ee90afe227862324420b8c0748f71007e11c466888890b7e207430f8f731e263e0c2ca961e851301fc3bc41fd80465524190802300fe4c84311808b24420b8c0748289066a08442c18db7043607f415f82ab0d1207f410d83011bd212346f743218046022c17180e9051236d2180d699089e3702144c0232a920a22173c4d508490afe0118c3f01150a26011808b187e008c03f808b05c603a42c182bf04020b9c7e7828904363f7a144c289044a3fd2144cfed2d760a2490542e7840200f42e78d4b19a2113c7f3821b1fad0afe011807f2642188c0459221066a0b8c07482110b061a24688821904020aac7f385a90b2e2c02074c07f2642118c2c186230d1608e45a794891a224ba42fc960c8117008caa48005011603a47bb42a78e4a0cc2074c2a700460c0407442a78116367c04580e900460b8c139862300fe1bcc990810704220afc15381711aa214742318ddd0bfa17e433886c1236215ec18842bf9ef608647b882050b3a1d5c90540e981d2022c6cf41e9a71a4ac20c0c487030103a69bf802301d202cc0f482e3034301a4011807f2642118c311804701f606820f4c023011603a410c81e91f2a3e2cb418fbd044b113c15f847083d307a40118219011603a42ce8cbf044a11b401f8bcd0e2908967c28f91040a1b3a0f4c069004603a403f932108c60b8c02380fb0d86089419a809129b216ac2ce875704222b945b88a6f17260d340f440e980fe4c8411c92d1033e120a047c16127e9022e011954901160b9c011808f01d20c0617180b3020f188c03f846708921bcc34582392912041a074c08f011600140748ffe85670154b8840e99d961e7c800408f811600146dd8023011600147ff8fe101563f440fd86cd07961674905408b81d202cc04795ab01d2022c04782b31b7e0b8c13984631bba17c4180821b03fa0dfc3bb8dee84e71a241394311895a042417a87050592042c27f91e906410c066e480450b9e167452f42b39bb61674b3e95ab1bad0aae56a8ae1012229241a2833f069a2b6c5738b0d061a0dba047c0e9011e02ca140c06905650786311868911a2225a047d37f01d2022c14082ab004603a4108808b011e0782159ccbb09b610920f0cd1d07d216ac0f0408f80fe4c8424180690d12023c36142ab80460b8c03f80fb26410a06b4181fd1b921c3c6e840fb828203ea083c551054d022e0458106844f109ca72408ba6fe022c34480e9004601fc99082111aa2118c17183e9044e05c431b851d1bba17f42fc867107721b04164810b0e0a0c82138c21101220804121c3e90eae28f2113c08b0d1203a41088242811703a4011807f2642022c1718623044e01fc990848304e2) (ReplayFast.packedGroup 6 0x44401591850836465435486b506fa1d92079c02300de001400d81110056070432881d303c201fc991838d01e611ac071817881e703cc05941e181e602d20e0c0f300de188c011962b016903ce188806f800a006c088802b0046188c2ec85e10bbe1934037838b0852274a074c54f0b55022e079835f038101be00d8005022200ac326808b00de02ca045c62308d6170416b8ba080df001400d81110056193401185e10852022c0f582150e923564104862303c20bac176806300de54dc21e80c10391022e01185e1003610a4002811100561934329862301d20a94055825d04b2511c5d084390486218416688c722ae0c540358b2b02523f9c6ec8fe31dce022c79e4243800a006c088802b0c9a2cd410ac5ab01b62e8a0f0c01b03d61934a2382870cfd01ae035835e82230b8c68f402b8036008c311802b08ce085408886890efe315c5d084eb04ca090c2d381e084cb1a2c119865c842b00ac08886890fa5044600d80230c460444214932d0bc20852088c0230c460994ad781110046188c13295af26c61972132c023243200ac13280810b06006c00285bf0876308c6858d212cd634c401f859b14bd0ad616e82cc84eb006c6ac81eb01d10996132868b016509960119449047e08cc05740f781ee140a06ec2e907660ebc2cf402b80460374a51802a83e7231c1a640f381e63f820f4c3cd005903ce0798fd083a31be438f86c1090211fc28040f384423942015c02301e600ac00d8849085202d400d8023000a55a4991823f07d202cc2e085330a861bdc37c81f31a6107067f18e6b1fce1e1482241a789da4b7a079c0230c4603ccad781c081e700ac00d8023000a16fc2f0842901e607442d581a70166036c2e08afd03d1069e01181c10b5608fca24807f000a006c2df85e103a203cc21481f30df2144438f81a72a6d07ce19981e929fe2e2a0f4cba9174e1e4c5d241d1a11a42546fd9067056e426a0e0c02b016903ce00d80230bc210a42ef85d900561bdc4638b032ada074432780b30b8231e42d580db03e603cc57581c1170a09d47e641d18046188c0e8823f0cb1074600d915d0c461554057402b9636008a00dc0230056006c63a80b4803700ac00d80232cae118c31181d103d2451497441e98046006c015862303d20856ad780b483d3008c0e896570bbe49940f4402b8036008c23186230d164b3ca44802a83a30bb4231862305e23544a44949d0d160992015c0230bbe595c2318623163607dc3a492e924ca54dc8c4802b25fd036e06d81358b421664b7340ff81fe3bc40ac8f4a81ff05840ad8eaa81a705ac2824035954e2f6a00dc023006a08f4b2b862301a604d407f865b03ee1d6c3a581d105b2133428e8b7d24fe085400d41d18c46008c11e865b0e961d6c0fb965705c21b0428e81e881ff04d40698023006a0ad407f81d085b30cfc36041d183a202ba15ac02318ea02cc0e8cd51087504d6069802303ee04d423186230d16522403f93210de62e7c967413581a604d405640d3806a552405a80d3004600d411e913b08c6188c345864703a107a6311927f0b82450a07fc23d056a0b6417282152a75034e0698719006903ce463883f07220b6c392833681a700d4aa4802308c6188c345948903ee4b3c01a86472a6e030423186230d1652240fb802301e6034c0f496cf088a133c07f41e988c6188c345948903ee008c07981e901a50d66463870903a50afe2cb903e84e72f7c5ee8797171d07461ed828b0d05061e9a193a305e9044634580b481ff126c24240db82224042069c0db2cfd022e22794a9299501ae07f8b88806b008c1b285df011601fc990823f2646595c231806b18ea02cc0348d51087600d419a80d30d1219348bc81d106b216ac0d681871fc63fb4b5d834c83a319d46ef91fc830f135cab6883f062a47ba069c0231aa210ec034807f2642012411f84630c4619640698565075a0afc33d8a43039e2e1a035c02306ca177c045807f2cae118c311868b163607dca4485650d822374060806b058a073c139934280d7008c03f80490bbe118c58d856503ee595c311868b29121b04060867b264211fc11f80e100d607240c3934680d7118c311868b2912012411f802700d60744b6782870f024f321b2c08b00fe008c024823f08c6188cad792cf0cae15943448179256e45940ec819b063649821afcb25162a0cec58e435d819a0c521acc0cd039d0c5600e9614817b460418a80bc806b020c01a41798ca205e40e9402d96e62d8c1a38b988037006c01681d481a7118c069960886af44b48dd91348683299452d8a63068229721a8c34b06ae2dc21a7c1692ac10d365f294ff17c21e5c5c8433f88c63544412433d80d64b02173c06905ce32ea121d25104ca1a0a07fc34f067a2d7a05ec2f9017a0852069c3bf07761a0a05ed0cf01a5022e05a84630c461a2ca4481f7004608ccb2b80f3017a055404180bf009a19ec04580d901a20b441628c792686171432e80c70486323497d86c10e8a231c2d584fe81af1fdc4049266811702f40aa80ff011604ac0568083004607dc23186230d1652240268233017e03cc0f485bf0cf64cb412f80d723620a949aa83170d8a121c19f8e711bca41a4835940f22224b2219fd3251d123a2c3658d6281ff008c05e81550106013405f867b01e6118c311868b291207dc11991a1018e))) (q (ReplayFast.packedGroup 6 0xa1e2ca879105690a0e13180c905c61e4400282830ede0adc72f8cf501660a1c17583e90eae2e6c96d94bf157251840ad8f3485d713ec0a98241282e44fa15bc0c904c60a2472742839cf20a248184263819216543c880050b56098c14382b705ca0ce4175876f17be090c3c692db274a1e1c8be828285d7552473342e587d21d5c5c742b78b2a1e4417280ab089e165474b8d6b007e1ee415b84730b7e08dc440869d0cba219472487292c7604ac18442878b2a1e441438e5f20621dbc5ef8243154609043ab42878b2a1e4414382e58ede0ad65ef82430f1a4b6c9d2878722fa0f3c141c3c7077e2dfc38591c505062afa143c0ab1cf1098e2ca8791056a098a141c15b030646cc0108a2910a2139427885a5179e233c5e2426384c63b8cb8880551ba9098e2ca89f5050e0a0c13142b78b2a113c2378881114202ac74b8bb71cdd0a1e143844f0b2a11bc440887f1142438cadb8f09176e3baa143c44f0b2a37846b58e091b060f3c09e82390a1201ec0b0843503290a0e227846f10fe438cadb95491c4d098eaa48d6a8193113c2ca8005050e5b4c131804301920adc0fa802108e604e444082d71f9a1fcc67b8282856f010c67e8473185a220409c87f31f9a0a0e15b94b28193010c2278595000a0a0c103947f03ea11cc166813905ae37640648f3c85b311cc16bc46500d21dbc227859505d50a0e021844f059a30b409c812d1bc23d0c064c0c90f71098eb698287089e1654002826320621dbc0108473204e21fc034846505c9098e22785950f22001416b876f040e11cc440887f0fe621ec131830b00d2119414182d90cd50c2e8228de302724a02131c207000a08dc5518bdf04c6342c04542eb90fe0b96141866b10f60b6612585f1236215bc21242d79a3237b401d8c2d0272412c11b808a859b08dc0218473185a2204095886519f655e489f42b78432022a087c10f02725bf2143c5950f2200142d58287056b1dbc157cbdf274a45f4153c1c123890a1e2278595000a0a1c021844f0b2a30b409d9016850f41dc09d8ded007630b20f4d17d05b607a49d08654850b10a45de92db274a45f45bb428388ca01a42ca845b0ede221c43f866b118621ec2f88669084a10cc1414281804236ea13ac0211fdd0996010902684c719ac2f880e284bb2a8c5a64259800a403a121cbdf274a2e3a06ec73701b908569358e4483df1e4c5a541eba5be2eec38b92b683cf079c52a8b17068a2c820f3c1e706b60d245af41e794d20d0c53041e196921e6c59341dd84fe07743d2879d17dd077613f8b9b0f322e5a0e9c3ef0ed5073e5c48bb90f362ef2092c123024a0dd418a41c9854e44d4041844883831e343c382db0d4e20fa0d3c1a7243106ee235826303cd05e66a8965c82bb478c1ab413f84da077209ac4670c79045e2d487748223115c8d6408b8896022a083c4610afd03f623487e081ef1bf418540e388ca0a0206cc68d2cdd030604182ae817b17642ea40af894e5992050c6f5022d022e0a88a8e80df1144afb406b9aa244a2015c07b10f9008e09f8a568037158c843845d1df10016011973501b2006c0378005022200ac04587af0c461a242358ba1049e01ac05e408b80de188c0118689011658ac03580b4811701ac002801b022200ac03787450ea61a2439480230c46057404593230256038c0f580af016601fc344862308d61a0406080a103910306060953681c7022c03f8623003601bc3448005022200ac011804d0bc21d143aa875301b211ac5d08429065204d206cc06b016502be6908d2906123492045c623003601bc344815d000a04440158653004617840358755015e071c06c88d110c210a404540d980d602c2057c623003601bc3448023000a0444015804d0bc201ac3a28429015e020423581350f522e82035c00500360444015806f0e8a1a240118623265a038c03f80492c5610a406c8135049e01aa06cc023265a006c0718429000a0444015806f0ea61d5408386230d1258ac024807f037607ac143966f084219fcb67832906e603da035c0050036038c011932d022200ac03787530eaa041c31186892c5610a4024932300fe08cc3a282a5026a2da412e87bb0f5254dc4308ba1174610e4093806b01b20c4c06084852cea03f40e741279fce165c7f140e3804608cc002801b022200ac03786890c46049c3d780e325aa19f49e685b9050a49c2071c06f024e001400d811100561ebc1278023265a1d143448623009a2e84071843d02f1049e0118127259d03de07880f6824f008c119806f0d1209d405640dd827e4b1a037c00500360444015802300de093c0939323070e0fa48bc932d259e0a7421480dd056a0f9a05ec429017905e60888429026b2da416696df2a6e03040f741278046001400d8111005601bc0568127016902f605e9482824f11ac04086230d1608cc12f8c57198e1a0c14e944703a6188c2ec85df0c9a0e2a071c1eb050a19fa037c02303c20124037823f01c601fc2c180050036044401584670a3e4c8c56981d9033600c40e992cf09f20c6c07040f38d521ad43b240e380de008c31181e1264608fc02492cf01c64ad409380b281c7008c0f0806f259e08fc99180f301c602ca079c005003604440158179200e03cc8c29181288e16ac2148135174a2e143cd833282f3006c0798023085201bc3458233000a) (q (ReplayFast.packedGroup 6 0x22e014900b006600a4002808b0b4202c47f383cf01ee043c08c81392d6616fc228902f1acd04660148033011602c47f381df01ed043e7f38e9d008604e40c6808681ef0f3c2d08e75244a222440e8118816307dc3af823719de33ecaf480b1036a189c31280f70df65bcc20e80211a5102c60fb8237021d022e014808b1fce02c40ef8139025e38d20efce5701cf010c0fa40b19cea04e4058408b806608dc045812b094e44fa045c005005200cc11b808b01ce11442d082cd1cad04863af80350dee035a073ccfb0b7e4c9474e408b9a2a022a06bc75f046e33bc79f873c806700a43c8800501b600cc11c80d72146067c6ff8005215a31cc7af81312a923f9c39b80ab0a723c1444f845f0b69035e11c819f2a92011c7f38c47025602ac07380d708f6143c79640e79eda383c9fd8f0c81af3d8c70293fb01563c1a019c0292016035c3c885ab01b600a4002803308a204847f383cf048607a47498c550e6e2f748c3813d152e1dc41e78b8f0f220084912847b1102222414e828b0a0e228440e8b0116b62af45df80f5032e198c0ef82df05ee0c6418b848701ce2f5ca4084bf179d07a609c8c2d00863fd2090c0291cae00a43c880db0b56035c090804303ea04ec80941219cea41cc09d8143152d035e3c885ab01b600a406b8e3302aa2a5a06bc00500521e442d580db046e035c83590a31d1631cc09d804302421e4400293a5046e2a5c1c3865d0b5a00d2090c005046e0ae409d8b8f0f2e4b1a06bc03308a2035c0908e931c6a04c42878d67007e11bc66888810b7e22844734121808607d409d86c681af39d4839813b016307d401d8de8806741f474e90b7008650343f98881166500a63c880b1024200cc01480c907d2035a0d0c14926460c120bfc1490a36475c059913d02d202942a340d78f221d5c7f180052832403c3b781e91fa503263af84c105d61bdc0bf4029850a00cc09080b10f22001406b876f019200a47f183e90eae06840f482871cc507a63c88b9b0f1a4b6cba881e8850f3f8c09c87910eae0fa400282870f1a4b6cba8917d056d0a1e3c883e9028a29d20d0c791000a2a8c5cd40298ebe57a4ab284e9005208640bf8e530f4e06820bfc79105c20bb437c83eb226500a6ab295e90f2213a43d3875f000a2a8c087802922650326058812100660a1406b8e5308b61dbc7e980c91e51035e0028e8f000a40f406b8f6107aa34f469d859902fe0864a5987f71012068408c8fe2834357a4a0b840282ff0f543c8810f1fc60fa41108b26821f1d7caf4814b125219740e286e72621035eb2a916b29cd03262cc96550a26056caee88148067048414480b102420a140bf8fe3079e1664002810f01ae03240198219008604e4046818d8fee202408cd4db24cd032609080b1050a043c06b800502fe3f8c0c680c9006700cc232807681931e440028aa30a36081c040876f02fe3f8c1e785990272536c0648ac71ffa2e6c23280e32aea48c4224406b894e01aa064caa301922e5454d8ac102322b145c0834316d904565188b8281af00140bf8fe3031a081c1e785991506045410c81a11ca6010c06b808c8343055c0ad929d1ea504560bf8a83000a3f8c0c6845b0ede0f3c2cc879115460c2c0d08e310a26056c2b68287115653b44078a75165a04542a7834b173906863c8845b0ede05fc7f183cf07de166400280791e522a8c0ad81a1050e185ca7686590a9e29d2185c00515462e54a768ac102b63ca2087c0b102420a140bf8fe31ca6043c766428795462ad451c854f0cb22b248f1834b156d06361e785991d1e04e440387f71012499c0ab815b2b8e3d820bfccfb19de189431386170f22001411b8aa303ee16640bf876f08b606341038287142a0fbc0d08c8b01150a1eaf496f301ee4624a728d208343144c0ad9304831b1e44002817f0ede08dc551818d2de62ef20c6c1a102ea2b1a0bfc237000a34f40454121816204843c885ab0f2200147f183cf0b320c4c12c412181621e442d5830b000a0c6c090876f0b32090c1ea8fd28243166400290a7207a1424aa48e8f02760a1ca3787290fee2024b2a818d19a63d840ab8101028602fcb4b817f02420dac79f431b8b321e44814906f07aa0c4e3b7824286171e442d585990162001411b82b90ede429c837830b2a923a3a185c5090ede1664021813b152e3804a0792c70fee1e5c4048143032a056c7b042b98f22090c5ef83c322fa55fc8e2935905490a1e021950e850b02c47f840c995462d0a058c791000a0b8c058826d01920f5401082850ede0a1c2d582ad05720fa45cd92db2afe52fc8d88ab928c2056c79342b989f60bacba882e105da0fac5cd42858162032400282852b42221c8ee83d52832086411f82b904f90b666a88d2c850b02c4064826d0b2a1e442d58283aa920b92131d7510f0e1c7c22440c9a43e02c622782e30f220014064826305060a14058830b0ede0b64ab4815304820bac89f8ca5090e4a62185c005283208fc35f8f8e85b33f341f4875717361e3496d975122fa2a8c15bc2db0caa4e8401640b1800a399c058844f0b2a008423982d71cc10a1615b80ab0192098c14182b706160c4410382d9000a1dbc22785950f2211cc16b828485b3113c2ca82d91cd50c460028e5a861708dc67d85bf0f72300404542b784c60a2405642b5a1de12f2016c3cf0059) (ReplayFast.packedGroup 6 0x2c020d2d5c927a253ea0c7c0b5084e2bba08ac0b5000e03a49bf8115004236ecad0888723ba00841029199006b3f8401a9006831720ec7f0411581d2001c05a937f022a08442cb95a11102207c0108dbb0042081458083f30b7e3ddc7ff821f071200f49294115ab42220c8df888723ba22048de88a10042165c08a812b03160fcc2df8dbb1ffe1bb44428fe1031b121ca69418bab42220445080210b2e27d44f98091167e088c7ff8fe1031612e208ac0212b921cfc10c811507e616fc3208fff0e763f8208ac0211b76572410c82050229054e0488b3e822b09f4ae48b01152e496c08a815309de44820c5c23b0e7e2cfc09581a6830b00847284153831228a206fc5c9277d022e040842700a2102c20485e30115001e003900c8117354462f808a800f4dfc003408b88ca01a4a728cbb09ae134c26c85b101160dda003c0b500fe0fec07480072b3e4a9c25180df2402176cab4814f074a2de427a933710f249ec2b292650f6e1d8a06fc21103ca069406f941d031a288c0c5818f030a29245738ab102a641420c6c4e315fe157c2b08b0f15620efcb364007816a0fec074818d09564b4c2df80070b26037c9f18fe32c522294a9040df842207940d28b00800f4b4c2df83fb210a37f4102800727c63f8c9508223079600bc7ae80df02b602445598ad5164e0ec417c8176800f37f410282111f662bec10f932b091e1fa43f68891237a207c8ee87e3000e0d4c101829e834f18d4ada41a595f6136c27a84f315fe288c58584790d92564c46a888d0925063657780b482431724a554119861a2fea08ac21124b62c8a072c10101c903ce01d950e81d33f5c80d80b501d202cc80580ed20fe37a410280f3022a41ccab485a91fce20ec41791dd237a221c238842f071e129c0a795ee822b08148ac859d1102220c45091bd237e14d403a8fe70202534ca4684872aaa3d2a079c3ed04222c1c2e485c71f3d03a6059900b016a03a4079859d26fe00846fa908f2ad23f9c0c8810fa1be20ea079c0f3084e43d4a7284d3174503ce0108df508ee221c8ee883b27c63f9a074c0212002109c064d12121ea32ec2d892a2814f050405f94228117159426987cd0e3a074422440418b525b3201ac15307e900ce3b485ef0bc6103a016c01d04b21dbc2cc800503c1007601980290f22007401683f30ca603a4ae4401d800a1e44019917d003a165401481e10ede00b4172804b0b2a1d7c120863b167e0e1c0874033800a165401a876f03c200740148791006602d403f83e90b56128c02091331546098c0489736806b00742ca80290f2200140108033006a16ac05a80b305b203ea020c4e909e643d201ac79107d20482019c59500521e44002802d0096090491e8aa30cba16ac1398033006900b605a801d803a165401483fb0f220014045876f03c216ac2948621094600b48be87490a82153c8a98bcb26ca2aac0538bef0d920104a8c8b6f05fe123c44887e3057a0d1408a4041800a1e448be8029094609b45cd804104ba194c8788407079e4d42020cb9b06aa454c056804126a2073a020d0f108ca1832016c0290f2216ac2518621000a03243c692db2ea24e943c38aa305d20b6c32a871f04724b645fd8559015a038c0958207005a39ac7c9804103e9032601487910c4200140e0913317e2083414b8b0f0cb206d43138a3117060d2c6db82011ee5022e00e844f0b2a00a43c88005023245f406485ab0a82153c2a5862122a64d9405380f301165464b30830303ce069c737408b800a022a079c0210432194c0d390f11d09022e181808a814f461412781df015a194c30680a7054903260108595019203cc0ee8297053a2cfc58084a325be54645b581a51f5e109c5d140f38a520fec3c888c722ae093c5b582f7171e128c5e286d7091e22443f183cf057903262ca872905c61e4406481dd052e0a7459f81eb160254645b581a51f2e3f041ad8308819303cc8c387290dee231c36c9157049e1b045b5831f171e1c6c5148b7f0676032482d4119800a00a4010801d089e16543c881190b5618840c6878d2ea22a8c1748655043208e496c81a7015a038c742418d8f2216542278119031a44cc3108297036a506418141b58f2206d20c6c4a305c61bdc0ef84dd09e6175c2ee90f50812499441f80190072156416e802102564b6461684231d0904663c881e102421db401a8319031a04620f0c791055d07060e084f31779077e27484f3080d04863c88120836b2d240f7825c834f008423988810fe60224020937f1f5d06363c8829702430a9c139401d8b2a00a43c88005046e00743b782b90b56128c0a8913e803b00a43c88005046e2a8c2ca82e3004206343af8cef19f6048479f81b50bba128c89f95e902a6007489983d907ba0a2c05682d926224af41b08bd8803b1bdc26e84f32622121400e8408831b00a43c88005046e2a8c2d58595046e2cfc3c8810f07ba0a745808119006a0e045b59353034a3e0208ccb0322ae177432e410f8b2a2f7c3c88b8f04e609fc3cb875b034e4614463883f16022dac18f81a514523f04064c1890611022e3c881e104b900ce2ee8b02805300a4805808b0066043c06495ff0f22022c019810f01921d5c1f480291fce3cb4097814f14e1043e04580330f2216ac2d08791050503de09c80e6811702d4019c0330512022a058c45f2705))))) (q (q (q (ReplayFast.packedGroup 6 0x6040fb825904c6393c7f982751ff200840e7825d04ca063406b81f504d65bccab295f92bd107d601d8c85025a07d483f426b9e9607c47a840d78d1e16a406b418d88a2119401081cf007602040c6851b183611243128627262246243ac96af2cce04ac2c68c2c831b577c0c6426588ca099212ec26b04e6000c83d81f104b909ce228803b000641ec7f48597027230b2135c45108ca377413084710be21db444388c30cca18647fb42658102145428f84490c4a168c2639189092a0ac2131c2591c9e063e0c78ec884c3168c92a425d8082420212cc18103ee02b4040937f020a061401082591092097416c8faf2e4e428491288810fe65ce4921905484bb008404081f723aa50f444087f3250204e409693512e725bcc64342598042128c12c8b230bb6401401080031a5650f444087f3250204e40968fe9072a3d5a12cc02104b242746618fae84b3008422896e914e509460018e5a849f000c80b42438a2a168c82b812b2c8a4a020c7d6852929062625893d6830306040c7818883ff11940b585212362162c1259534813b056c284858f08a250f414a888110fe4a3c3b988a1101e21ec30e809c83e30b5c912418f831e06047e7418f8302063a0f0c627259a07c20c0c18103c20a0202ec13d03fe01720d8d0e3036109060108df88443000c6b441e1a6fe0782106c0051b8506c60b081b103d507be13585ec83c730846c441b1a8da525a0c0c1e1036206020eec5dd044107261988723039106c69bf81b1040e02ac0ee8e50836306c40ee845127e222048de88a1004216740c281e30ae23f820d8c1f703ba167401081ef048231b470e943d0096311c440812b11420c3c010943d110646fc440881f101e3aec01e91070402003c00692d32a9232fc2df8ee7041a06c40d9c1b306864b2a120d735004209040108cbf18420832120d5a31c7d07be0108eff1d06568c6108fad03de3d5a110d3110225083678d95a31d5906060f0937f0302301c055818483ff1ccc18441818302078200ecfed003a3f9a0f4c0212009060605681e903023084010937f03fd06060f493fd004206042b881e71dcd06062ce9159110222840c0955483d307dc0f4820d004208849bf8f5884430084002937f1ead0836648802126fe07fc02a820d197e4272106c0051fd234ac09e92a1090e12d425093870a62425a0ffcf01000a3bfa0f4c1e900424dfc79341e983d2079c64895a31ee607be0a08ccc83d3324476381e78b3a456444088a1237a078a0f0cdb903c202ac0f081e9041a02ac0f795a303ce32fc77941ef83ce05047fb93231ee9079e055845103ce07bcad18ee5045209820f7c1e71d920154010862f1eea3fbcb8882211fe9079e0f38d5f1ee907a60f48db883d71424b7141e983c202ac0f381e1015607a40ff81eb1dea07bc6108f4e83d7001477981eb27fa3d320f5c0050a4207ac77941ff83c202ac01081e9041a3fbc764810d0aba09049fa815703fd09066af862f044308c4024852100fe02fc0a0928b26d64e3c33d816706621a9c35a91550bca4682106cec927fa3c920f7c5211dea07ae9fa8157282507a60558ff505663b220f3d5a31d9107867278c071b71077e444881d1102203c45081312aaa548c0c98487276d0776228941083b72014a1e418d931e4a020a9c5212529017e227805e827f088492440cb819617da08dc699000a1a5a082c0211ffd03a6229844f1c4503262e38a5e80bf114cb56400780be001c074903b004240d49bf8dd32076165c0a98104811f008402593811fa1017e05980b500be001c7ee813f011e062204ec6672abd023e213808b0191017e07480071fba02d40478fd300be165c22781f7013a33d481585a9016601a4ad089f310fe21ec08d8f350a26557c0ee84b72062053ca5092fc823733d408d409d81d2001c7e980ed0319017e7e9809d00be3f4a047c00703b603a40038fd3031a3b640478dc8831b113c08a8fc91ae9017622e85930a12548402e889f0c325b8a04ec0ed04c9017e0109027022a3b6a02ec1610a12548409e889f114e438c43d96e3103a4d0402e809d0ada186c0ca805f28aa0ea41e4418980423f420a9c16127f104fe0038fd2822b113ca3e4007800e2a4c7fb8a93031a001c08a80411ff504560038a93022a03a40c680b503be04fc7a8877b1fd904fe2cb95a1111220740f0813f03120c942d48152831356840248883237e165c04982190b522a5c1028189241507866eb961f1b1d077e05a95ff031904fe09f8245252d046e28d807f08ca11242d4811b283a16dc17341dd93ea319a0e8d38f0381073e6a88d0a834f00fcaa2418d800e03a40e78a9320ea41b4010906303a23bcc0348deb0b1e113c10284771102220c4449411114246fc40e8e7700ea04040d381dd1e9a056cb099555031a3fa20eed48d02823fa4296813d1491069e6f5820508ee220c8df80750202221c8ee82111f42069c578955d09ce3fa4133814d1e9a04c452441d1a0da0acc6f541cf800e2a4c7f98a93022a001c05a80e9039e113ca9988812352220c8df88a10b1e09420e7c0e9022a2a4c0039533110646fc44391dd110208441f681cf040a25644ad8b0728ea18cc318827d061206260c48074839f08441f681211b4907069a3948c822b001c7f880ed1d9a56c46de4007831e045400381b58042400a0d3c2112922) (ReplayFast.packedGroup 6 0x40540029016814f032405580e1014e03a40028ed281d3057407440a781d20384064806b01fe01540028047031a3084acd97111ed622040538882831b00140c640ffac5e01aa074c0e1019201ac767805508a6001401f80ff292603a207fc453000a03fcb178f6529524e0a07fc453007e50540ab87fd24b204043ff93cf04cd038607080c900d603fc0d3805f038608e401f8047197e311c09593f11102073c432868f0802036c2df81b91d4d073e1f7888110ca10042df86570fb23a9a0e1c05f007e524c76941a7834e3b520dcc3ef08de06bc44041a7834e08e401f8451004201fc1f78047197e311c09581b90b3a4fc4440888310ca46fc20085bf035e4474756853b098e11849ad41b988a200fc1f7859d27e2220443284010b7e06bc9358ea4835f228428793b90cd9069e60f8ed281ff038406480ff00aa01ac0d39711184232fc79641a7ac5e114ca5482628303011c28640ff80d60324070962f030208c4024803f004201fc07f83ff0802121c2df818d264632fc2ce8c212b3653e44418101237e498488e80cd1e4e19ecb2c9396831b30849fa8157282a3cba0c0c06b01920384b17855d07ee06046108cbf1e250606610872127e903fe89288832b35038676780e100aa5c4480940e9ae2242d2070c06b01920384074901501fe3b3a085c209158503fe0108fff01fe08e4024902f034e16fc0fc81d51586484c0ce939681ff0fdc7bd40e99f92038622984511e11032603580e10192191400287dd2029032603580e103ee03a400280ff0216167472c803f0191042e002803f1d2a445474940ff804211ac12f8005007e18dc07f818118ba3a0c0b891b11bba16740ab816b0be217f42fc8e370772143c0989469090e131c0858cc906da1b0475082c9166647fc0ef804d1c8d060616380ff804211ac002803f1d2a39fc6ee8fc9222e171c2f8842f10d6297c3c587df0b1a168431c86111d321ca437f91da81d30384002806b01fe03a40c640ff80d60384002803f03ee03fc0ae8c5d1c4a0fdc2ce8c211c8e53e471b8101199202fcb23853082bb0b1c03540e981d23f2207fc0e1000a01ac01f8e212ce63a52070c0ad01c201ac07f8645202a405c010803f02ba50f493588811f521fcc4328233100e04ac09c963b209d057601f815d04660604a1e85bf11021fcc4328807025606bcb1d81390256351c0f880bf1fda1a3c0dc41af825658ec7164181807e57920aed26b1ef503fe05680e100d607dc72a8e591cb600847288451007e03fc119815d0b3a11bc4408865080216fc72b82d71cba1a3cb58865d1c9a1ca409e830882bb03fc11984651bba51e42f4803f2bca16fc93841058b7e23a432e40ffa4d638ea070c06b0fba307c1638e96811f1194034807f0e9a131c13081c3084a1c742fd862c80d7023c0358fce811f01ac047806b0169023e047818100d63f5206bc18f01ad01ae0358db900d6038414040fb804237ca070c06b030249f46df408b9aaa08846b5406b830201ac045802101c202ac76540e1804201540829711101a4002045c18100d6022c9bf8ff30156118c023814f28320fe4666821905360a4c182815d01f6038475c40fb860a114c40680ff192903860d1820105563b1a045c06b015601ac0c080e104ea041401081af01163bfc63680fa838334b407d408b80aa012c0a7880d188e022a0d7c021035e05cc78041af80420154b888173101a42620b9d26f283216fc10c973081c301ac0c081f726fe3fcc7648ff900aa05cc070818f8292146c60d8461098e168c943837924064e649c9417388a6035c07f81db24b10386b888ff481af01fc23084c70a2a0bcc1348261089223bc1df92c302e60bbca20408bae22406a035c0d703ea008404581f70302063c7f7803b000a0964070907520f6113c64285971e9a01ac8e540e184b2070407081cf000a06bc035c06b146d038607081cf8b2e3fd2070d1df01c1070612f91b10042073c8398c850b2e330c7a481af1f3a05a418392790381096603480810cee3fca121c5a319924d1c8fc41afa41e1fcca9640e1a95a11ba045c0d7031e07d40108005030207dc04580e12122090c84b8c8504ba3d5a070c1f70302035c0fa818f01160014070824308d60204010825d035e34a46428c86835f008492284a30042096436a8597008206ba12cd1d5004200ec0fb846f23962204116822b0fe64d449408151025a182c91a8f1a848711ac04085a30a2a344c901862909464dec937934d26ed0386010966b01c2090c847844f198629cc7d4822d0a16413a121c0e10042097c0b596ef0a42432484a8025024604ac18e40e1804259ac0408f55190a423c01084ab1992330c7d486f32971022e12f800500d23544213952f0492022c1a780e102f106be539822d1fcd038602784ab268e02fc12c840d01c21ba42f3408bab560014045927d1eca321485a408ba4fa56ac0d787f31102330cad092251f7a42e4346808a835f2a7c940418f83ea063c0fa802101ae06040d7826b1d96015401082432e224002135d27d035d098eadb901a835f0084002937f1df642446928263250206bca2189bf209e142c7d4426388a600843f887f321c6220465092592b6e11d41258157211e0eac84a41f5830207d4727425d8962146c0a28d4f26650966255968a83eb061493e8e54831b38941598e9a81af)) (q (ReplayFast.packedGroup 6 0x36b2022c04504522152074c005029233346d7818f0e26383206bc05d015e028404d804d00d607dc6db80ab029233341fd80e901ae370c6cf82290ba6371430c931f1b8103a60a48ccd0a3608e48eb8123273e50241db833103921a9c35a8b50815f0084050804d00d603a400280f701d2001404d80a1009a01ac0578d5b2da601a412f86731ab6001409c880702eb1fcc44087dd0ad103a60268db700d601346ad8dc50272583a04dc0a1009a01ac04d817501d202ac6b9820d022a3702074c175009a028402e809b015600846dd807f01d105d602680a100ba026c0108175030236ea0bacdb71b1202ac0ba812f029e506414d8d7302b228d20c0c1f70142017404d80ab01ad026e02681cf0142013403581a9013503de6b087dd1bed02be5f48d5c8137013403581b700420174050804d03ee026c6ec8de1000602bc7f4409b80420174050804d00d607dc04d92290385026e04a80af011603dc40387f311021f74a1e8e1280bb013402e8dbe813317c404d405d83020634050804d00d6017405581931b6e00146b98453027a02640b08dc0832706340c0805d00bf148423386de80bb0604050804d0156069c0c9805f0362384c6f08c331862383c02e8d8283634fc443f8d73036237020c9c04d1b8a069c035804d014206340c080ab1b6e50540ab8451027a02662ce93f1110222244508865103a064c0808267090e4a441ff8d81000202620d3c18d030207f40504181809a01ac0c08d6500864cbc40387f5224a069c00294a51c0d069e6b28e09265e583a0c0c18d0142013403581a70302073eb698d5a8303008412f81811aba3764a378069042619cc7f341819ab604f412f8005030200840b591b11b75069e026806b034e073c6ae932f01f1073e0268d5b027a013407c806a834f0634026806b034e356c026806b02e351bc3f9888102e1069e01084690a4205ac0a9912d0b16069c2638d60834f11a40b585210b16069c2638240834f010c0d341c38482000c6fb418d809a36fc0268d89009a02840c680ab184235ca0dbcd891ab651fc6e0418d80d60134050818d035300142e58d5a831b05bc0c68dbe834f1144a16418d8b3a37140c2c45108de22043f988071ab506063ee88071c0e084c70641718b3a54ccb1c846e82df19e46ed812f1b2903360668db0826730846aa40f9ac1e3824aeb8d8281ef04cc6c440cd9b662a646d540a19b6a0136026806b15260284035804d000a03341fd8fdd0d2e00a2050c0f9009a001406680f7014201ac07fc03f029e518c24384ba819b013405980a101f21d343138625009a1454002802103ee03fc67b85a3019a46249f5415f829e1d0ca0c40e18a2a098413496eb094e038207fc0a1000a07dc05740a1809a01ac07f8a9280fb1b4c43d845100fa326c08f85af014103fe0268fd501f2013403580ff057e02cc01f800501ee11bc440886507fe121c44191bf0042011caa48fcd02be067c1338141017e1a6c0c0823f083e014c9e3914f07061aac9be8c53084a3f420afc03f000a03dc237888110ca10042df813d1e42001407b83ef035e08fc7eb86f11ee103fe07c804d00d603fc65f8ec518423c8207fc00502be00840fb8fd1199201fc234851f1aa201a426384250bd23dc411f93232a6e14ea07cc04d016903de228844f2085013607f80ab0099033628a874d08d20332053c68f0ea65c942d486591e7e299c2a985b309ed01de0108f76809b03fc053806b007e07dc02680052452008403b885d01ee1b5423788810fe621941ff8401090e16fc0c2880729ce04ac09c96bd264e3cf207bc00510ba008434783271d0231343dc85bf2e5d01de914800508ca03e40b780f70e62057400291cd08de08644408d4d0fe61d7c40394e7027201dc7a140f782e207c407b92251fce220411b972c82e300fcb8f87f310ca201c1ff8401025604e424385bf2d7a3fb20b7c0050d1e0c9c228815d889e407207cd229000a03e40ae8e5a81430284aaf415d800a5bec3d1846f1cae0b5c72e40f9a452354400284972e5e16fc3dc82151d3903362d1872d0352480c98840cb800a02be6a88264809b01ac053804d015e396480d95a111021fcc40381391fd200fc432963f21f502beb2087dd1cad0136035804d034e06d2026c17101fe07dc05794791aa211a4053806b031a01346ee8261098e09a41df901f04be49e42fc815c809b3034026806908d2020401f865f08a2129c13082691bba17a407c803715764c9440385bf03ae032c066816f15b251ca0c6ce5902e303fc001806b0fba07dc0578d5108d2029c6ee8e5b04be49e40b885f9031902be010806b015e400c0d3c0210fba3942057c0a701fe11a403581f71aa201a40d38151038602bc0db901e815f197c2d1826104d2010445880ae8387029c0fb806b01fe069c0a880691aa211a43ee80031cb606de12f95fd1bba17f41dc82c3268e325a0d3c0691aa211a40db8fe91cb2070c0d3901e83872c4c4c794b2836f01a46a884690fba000c72d81a784be57f46ee85f90bfa06361dc8261098e1e0c121415d8f06090c1dc40ff814e02b4144815d01fe02b403583fb034e08c40c641a7814e5064056418d9da252f43dc415d815a029c144805501fe02b4053806b2e225064118962f07ee3f1207fc0a7101a02b2074c5a30a2a463433b81b704c10386458937a8193) (q (ReplayFast.packedGroup 6 0x10e021805908a6013423888810fe648dc6ad404380b2114c026800b1ad2381c021942c80b3002c02c826d009a0f4a02cc04d01420a44010804d0142000400580f6809b002c026805784da2a4a00ec057003a09b400580ed0135015e00e805700f90076022801d014208d4228807d00b252ec03dc0392925016602c8dbf00fa01ec04c809b80b235ca04cc01d01560282045c5970b3a381203ec04900b301340058c6b183e09b414c401d803a356c02c845100861104005801d1b850166010801d000236ea00ec45100160134635943d04da220407687f310ca00747e48e24803b09b4076803f19e64a0400e84412ace0864095963b1d81015e12695d28093002c6e1401d827e33ca005c021003a002c6dd401d800a002c6e2801d0092015c395943c80af011413680b308ca3544022826d0092007403f82e300ae146c0bf84490c96189431391892b99015e022800b1b6e36243bd80491aa2002c171800504ca3702024c00b1b7e0074aa48049055a012402b800b0b3a54ac444881d110e477400e8059033e08640738db680b31674a958889103a36246db961f1b81015e00e9549009209b40598049003a002c002846100d2131c21285e908a201fc02395ad006e05bc05b84711102221c44488a1101e477440e8db71b7e36242ce92cb0a1e039c1a5853880930074aa48044803b00140058dc5003a002c6ad401d808600740008451001650f45168cd128c6220410e85bf090e1fcc403812b2422367a00ec0010016356c13680430c1228b2005c049003a002c026805908a240bc2df803f28c6121c1548b3b00ad0166005804d003a55240108005200a0084228943d205e22042df8057264608fc0958fff00b2067c793405987de016202bd43d110e47740108fe10ec23dda024c00b01350076010800b01323942005c057015e002c03e8b3b009201341368005015a022c00e80050e623e0423b888723ba1d82045cd5100160b8c04540ad85c6002c0658049000a057400580ff00f9022e002826480fb0264188804980ae0134005808b1676012410c9418809335441f7943d08a240bc01f94631102220c8df881f090e21fc29482e312ee053c0af874d00923c4c64f8f7d0b2e01f2024c1fb2cb6039403a401d8d2e0072005c057015e18bc02480c90092002c02680ad019a0864991803f000a1ef42ce80d70b7e297a06bc12b000a01a4040853b037206740cd844f272e4072066c0051fd6001410d8f80815b02641884049815a114481785bf01ae4c8c005804900d2020410c819f0a7606740cd803f08a2518c817943d10fe01a400293970199035e026800b00923f9410d8f7a815b012404c8e548093022c056932302560134228902f0b7e0124005943d007e518c243888100d2020410c800507de067c29d819d03364e5c06b812701c1035e0ce8069033600149cb803123de50f4444881d110211446a88081043209b41f7859d079654f40d7819702ae3cb408091b106120cf41da81ed06a217a407140ad809a002ca1e808b08a240bc2df888104320fbc023819f012604ac05680d71fce165c070c1af1e4502b610c83ef04363c4c02cc59d035d015e156804c8017013415680af001601a423280810132013401f800500ae3a5c82d80591a66131c10284250bd217c48ff88b3015a3f0202cc3cb2ab211c202bc00b01320134010803f000a038410280e9089e45642ce88832cfa482c8df83c507a20f2c350922d1a0e3e5c7f385a700b2015c25f823f098e2ce2056c5bf015903a6102803f08e2518cb138881110e220c243824b101e47748df91b1245a497c0ab800d02025494a9182671e85039e1e5905281c3013473783cb0b3a556a005c00b015f5524045400b809a114481785bf013202bc7268fe501ae2fdc7f3800b1ee64c8c11f812b028206e4791400ba87a220c8df845107de07ecb2d920d00ea589c005818328da12e206bd43d110e230c440886508a240bc2df806908ca131c21285f103fe3c8c2ce813129aa06e411f8f72819b0fbc7958cdf20262fdc03e40af809a0e6ca1e40ada64608fc29d409b800a07a204cc0850117487c0264001808a0284026806b000201746ad85cb1ab61d7c11b80051a9a2204ad0943d1c1d01760268d5b00d60134050804500020174057806b00020284026817528dd01766ad80ad008600140b88e051c1207c47028e0b23e632c2000c0a1009a01ac0fb809b0a2a131c1348157019a022c76b80992da601746aa8d6d0002114c9ff92248133131c5be82610f0609a41df86f900d24dbca50824281170334130876d0b46131c1f780d72da635a46b5808b14561864a1e8461110e21fc46188470132199206bc4c7012a4f6c04587dd1c263664248943c819b0014070409b808a0284026809b00d501b6a84806d0032009423091611522050c1959467030d026e04d80af0c8a356a03dc45100f6566c29588808137026c6df95391ab6001409d80f8813703346b28d95025a026a066c005019a362409996e101f1033600284c708c201a421285e9000a03346b58d570b3a04c40c240cd846e0014b708807264a1fcc2df88812d62348c2e780cc815f35943ee8e068137039c99291f31c150176b698d552ce635a2022c04d004236ec02e80af0142026c026806b03ee02ac06b8db72442185c0a48ccd01d2063c0228d71022a) (ReplayFast.packedGroup 6 0x6a600081e4805f000401741a78002072a0c9c0012b05063e0008430831b0004857418b8002322a0c3c0011fc506160008e8e830700047464181800238c20bfc0011d2105d60008d3c82e7000469a417180023eda0b7c0012111057e000900c82bb0004855414d800242c20a4c0012051051e000903c827f000481b413380023a22093c0012149048e00090a882430004851411580023a2a087c00120d9040e000906881ff000485640fb8002429a07cc001216503de0008cdc81df000479440eb80023d82074c0011e39039e0008f5e81cb00047ae40e180023ce206fc0011b79035e0008fd2819b000480440cb80023ff2064c0011fe102be000900a815b000480840a180023b3204ec001201d026e0008cda81330004845408f8002421a045c0011be101f60008fa680f7000473e40778002421203ac001206501be0008d2080d70004846405d80023ed202cc0011f11015e0008f78809b00047d9404980023902021c0011f7100e60008cb4806b000462740218002394a00ec15101dd002669195d12a75000600e8001001236e200ed37f004200246dd40078d26001a005c4a3010211a428a85a326f6415c98187290256185c8f34009803a000400482750012010c000806b004200e4317800b2ad20644238888723ba062a005c0390c5e0024000806b004200d40c8847100163dda01ac00100d6010c004802100720ce47bb803500164892021c009004200e40218fff03ce4f8c7f0404380120004035802100723ffc7bb800b22b10026000806b04da02cc000806b00724dfc024804d00024dfc00480432b4221647fa4049800201ac021956926fe0814034800900fe00e433b80572b42221c00591dd2832010410c93611f49010e9bf8049000201ac01c8043009b221c8ee883b1fbd01269bf93e3000201ac01c804300163dd2021c00122b23fca005c883237e220440f8205043e00f406f4009801600e4317800100d609b43498021008610a48328205287a0164440888710fe220c8ee91bf107601d482281012ad2417ca4680091e89010e01c8049008655a40b98039000201ac317800b0322008408790548087002c02492a70b7e00040358021009600e402197310432087c11194bb1f250126005804300920004035802100720814a1e8881110e21fc44191dd237e20ec03a810127c6413c00484ab04ce3cf2024c00b07320122021c1e9001700e4317800100d609b4349800b009a0174021845100de55a41468325040a589a037c039000201ac136862f042208141f68b0718d652f2021c04300bb30fc005404d801600e4317800100d609b4349937f009a55a4047800700ba50f40f888871fce477441d405d800201ac01c904b20fa08141118224809b4dfc00580390c5e0004035826d0d260844102805d12b6256430c95f3287a141c44091bd0911010e0008ff88017010c01c862f000201ac136869308ca4dfc005804d00de50f44438883040a47748df807523320404823823b29a64ef417395d10bd2348a037c451000200e4317806b04da50f4440888710fe220c46191bf001201bc00381f11fe901be23284c71bba17c40ff8f24809b000483b800100d6081401c859d22b2220444188a1237a46fc29a807520960404a46804c801700e4317800100d609b49bf80690d260084108820507da256c4ac8b0712da167458080e30be2017430c845100de50f425c888700ae230c263950903fe002c2e88f1880bb18bc1f681211f450166136821123c9002622880390c320004035850f0cda582c004922c80af00047fa404d9e9e1b44a694049804201242ce8ffe809300040358021007201dc10f9701200900e60108049007236ea024c039036a00040108039000a013400e804903824192024c01d009a00040358021007209b402492a7009603ac91e820504221b34416951f1d96008413686cd0e9a00847f08225200101360108039000a401401c804d00025cd413a404d809a0004035803900423ddc010943d110e47743b095491fc101360269735000a000403580210072015c8498faf1d0a0e4cab34057800201ac01c80211ca23ddc22883a6809b00e4024c00104e900e69bf8039000236e2022c77f18fa19fc2218419280d00e69bf800100723fdc00080051ff20004035943d10fe438c87f8ec8807300047fb801d00720b8c0009323047e001403f81a31ff2333c0228ff504f63fcc04e819f1e49011600080051ff201a42328d5100d637742f885e9040a09947f9974f110e1f7c30985bf0a7500e601c804380020ab4035403980020b8c00e8ff70002010c7ba800100d608147fa8597007211da021c00100d63dd40028ff9000a08146a882651fe65d3c01cc88723ba5574aa48fde803b000490f806a8017000427384f509b62bec5118aff020611e425e934f09250006021804d0502002c02280a1003a0164229800100f60fe2005c0450142007402c8453009a002c0108df700020fe4ab480390a9236ba00ec04d1b7e0074021c00b00ad0076022804900b2114c026801d011611bc440886500ba171c1fe8c8303c50076010804d1b76017400e804505c6010c02c804d098e2df460881e3029a14840e8405d8092016402696372b3500760228043014208d402c804d003a30846cd81472761012602680488087010c02c8021009a01746b095d701f5)))) (q (q (ReplayFast.packedGroup 6 0x15402c806f03ee06040c68011802202720c6c05508ca109c11384c309a607742034181a2a6015402c806f02ea07dc0c08465084e089c65d84cb098607840ee86572606101c94e8525095205a42fd8158830302740bdc01100a901de02a80fb040e01da0bac5a700aa11a40b5919280b3015402c816d88d205ac2d3919280b31a3c346804b00b20154001809c80b3060c02c812682cf093c02a405980aa06340ae845b01be04dc02c940f044e58143f884b702ae5bc2037c05500de081c377817482c701bc1038174826f04dc02a415985ea44bc383878e827b04f401d81e482931cdc3998fe8828f1cdc22d81ff242d05062e78201148d02c601d80b0827f4124962408b845600eca2190db01161fd2098c23d0bc24b7c966865a8227142406e411182520094ac3410782d61a8c8968152820704ac9e4813081ff180c33f40e19aa2175c88d81af0c021acc8d882e9022605da03fc6290c0500c6018819b23de0bd2015c593011d004610380ca801b031401e818f01be000406480ef002208fc006401181ea031402a803d01de143c002809d000203240c783cb008e012c1f7807f01fe00ac057815b08b6164c923881710362054450880f0cda477443d853911ea15b41a58010805707dc002809d01ee037c01f84690a3e3324a9b802b2cbe1b0407080ca81ff037c077818f001b003402b40f58096035a070c2d11bba17a40ec40c58d6e0684066804b01ae0504991805700aa050401e8339278e1b7428383cb027a037c0cf821903f602bc2c9827d105e20cc45088090a6e1ae40cb404b81560152000d37f01be5cd402a80ab0096015496985bf01565cd40d4803d00020f2c02b805f106209f201ed549030d003e8c08e6c801b00f42e7820129aa352c0bd886b10c6003c006882321c206ca039c05b007e0f2c3f58072817b087c99840b38e0e5b52058d71319c502860668ce3015d025e17896fe80df35440374095827204f409940758006057a003c00704a901860a2818080b3164c0ae4055800e0282025c005028e01649c480748037000c07f40118cc209e2003c011000e02ba008c0b1101a091a003c703048e0044003813f01be004400d80e50096040c0f68094809712ac2b892a08037006c00880fb02c6012c081937f00ee17d4030404b812a006c00880fb0c32074c06f400781be015404a801b094e25dc0258007028e02cc070404b81be56dc40091bf029e333404b40078aba025400d8149028e001c02586190ede4e040888074800f025400d862f000d02ce30c81e2812b091c04a815e8163004406640958022033404a830080e30314b60402b817a06742ec82170bf601c40ea4015898a06e2008c247151a011c0088fcb030d004609e81f50166004407780150166037c02380bf03ea18640ac873b015e0ce40fb807f03ea117c00d8095188214840ab816d02ce340c9cf9259066244b440186af0d6a2abc40481ef01ea296433180ad154a041c1eb4015828203bc05881f502be0046015801108be0054015c50f0c32117c0e0802b001a204cb534159aa4207ac44f4015802a2042059c15f016302cc02b81f501be01540ac80ef183a02c20acc095197e091a059c2472a925cd4123823f033e061c991812b03ea117c04a80ef0192143c0ac83ef0eba03d405680b301be1a3c02a80b1007e07043ff861710ca4c1cb15420988c209c20ffd3950a1216420fec201008507e624c972a83eb006c04e41ab830e057c1168020826f0634103816e820309440c140e7830a081c03d408f81fe081c0474081810215da045c00f2381017e0fd803d237e2084929965a8073037c065853f00ad006e0d5803903ee006c002808b0a52017c010807f0de6039c01784ab19924dfc07b94b902be061c0658057045203bc0ac850f0ab6037c00990ea81cf00e404a80e680bf00e400d809500421c4402f408b819a006c4068020803700e400d824726fe025401c80e7019a02bc0c3800502be548444f90e32b6e1c3404540e78ae202ca00dc039012a49f400d80df048e506416980b301ce49641188801237e025e02a910700ad00e60d5803880db04e41b1406188b201848cf401b812a116400d4045800a057a01cc0c9000a2a4c0fa802101be057c4068039019a07e40c3802f00da03bc0ac80cb008a1a3488b8869101203d40564045898e061c39d80ef0a1e056401f91170b8e218c434886d095e438c404910f0fde121c04b80f5026e4ca412580ad0b1a040402284fc83f3011c7e5406d8b8e46ac0ac80ee807350540b3816d02ae02fc0a0804703ee07e406584c716fa017c05f806d28ce094c17a82cb07ee00e20fcc05511724eaa0fac00501be02bc0f6815e83e3445c0c141c38466070a0f6d3a92b6d018e5d0806305a907a68f183350891079e39a873b0245079639d822d02c2479c3fb8433221e0e120f1c3ef2795020e041851b089106f60de844883bf146c0418449282e0bf20edc5650065074631586290952103a0e7cb41052e2e4a0e5c5c9220e16ec3f441c98326483a098c13102760602073c15901cd070e29185252a6e507a0e0c66d0ffe4fca019c051006500b62ae802c836b1ab40da41a1aa9206820dcc5232a19033e35880ce836f11a41dc41b58d4a1aac35384b529710586116808c81cf058407341b1a722054a0d7c2ef0c025212000c00105f5) (q (ReplayFast.packedGroup 6 0x15400a8035011605ac0ab80df0076012c016818703ee00a423281df003604e4b4980d48053015400a8145006600d4064816b005a061c2148089079e04e4aa68028802b005401a802d030e012c04a8157013a01240a380cc809301540b580ae802b00540564035802a02b402a95c7002a00b4025804901be00ec0c3803501fa12dc2638077281e03743f8842d10de5194065403580aa00b40c3804b012a00cc00a80df006a46c4b02929d2afe00a4046403580aa0054016804b0092037c01d818700ee044c0474033805a127c9bf805503ee0054016804b006a001404580530092061c06f8077015a00cc04787370a1203ca029d15300aa11a40b5852103f2054c2249391020e259c0f0404980aa163406d86a302d606c201ac055005a012c00a80350b1a041c06d4035809600b40c3801501be057c01a8123027a05fa01ac05501be005401681870096057c0f3876703ee0f3c02c80350266040412f80650b5656ac0fc867300a6019c09a81cb009212ac94980fd09b61622032cb9305462f7202cc02d030e037c00a804b079e079c04a803b045a05843fc87f710b6202403681950646055c0a985ab039d00b602a80ab005a0082019c0e700a900b602a802d04be07dc019801900ce019404f8143017e5a5c94d949f0656519c17a403380aa0cb4a9c8033005a097c002801503ee0d3c197807d00aa050c23580c1009e12ac2dc8c7b2cf21a1c33f8097059e190c0e84033828601540168069069e354400281f7017e01f4213832123d900b6016803300b2146c03d807d80fa032203dc05522a611949c090f126060144b874059806600b40448d4f019100ce02a8033011600b40a581f70ebe57a40e284a5262202940414033805a146cb4b402d80aa07dc019802d08d205ac290808b00b2082cb90802500320194094832b0101016602a852102d608bc00a807b272201640948025062a19ccac382c104ae45541de407b80aa01ec045852102d611a400a81f70d4608242c580a70f9201ac26e80b101a65944899828f257902c602a822f02d6029c0598025062a19cc1b480b081670154290816b002a51640948025062a19cca2880b1851e44ca03dc055011614840b58469045e00540fb807b0b16132405396cf024a0dec1c683150251029e02a825b07b20cac1e0407b80aa14840b5939102224502016c033045e021400a85ab01b6029c05887290166048c07d812100f61dbc016875b0c9a0d645ea82a117c6183c58240b381be503c09d87f7221e320c29e40b1810a022c019822f01be00ec0fb80b10242006ca0781310fea032489281432c7502c602a80b3014e005404280db0b5600cc11780b1024601ec0169605054607ccb0c40b1806602c406f40b380aa00cc06f808f00ee02c664180b0814f005401993a506e245f454e403380aa00cc04e80c9040e02669bf80ca811b061c3b3803b035602343fb910f0132079c5a9809d015a1dbc0574099829a049cb5c815c80d7015400a806b01f1018602a801500c203e2045c16300a901ae103806a80f7059c093406180060532015c05508d61df431586828037015400d815c802b012c00a85a900560624064402b80aa005403087510e8e00ac0fb80df011600d408096ef0d1a04540f8886310de026403d8c1b0d82493c2fc9274813301540fb80df08aa5194a8a84b70be25a545f6408b805601f2044c7dd026d018600a85a9094e599a015c0150a3609b40fb810d01ea1a3c053942b022e48ac10c8487094616fc09580c928b6018200ac05500561a3c346801500960324080807d8fba057a026d4f502e100ae02a816d0096008400a80c9005600ce06f80cd281e1fd489294d500ad00ae02a8015019201bc01981f70056049c0028233009a01da015c05501be0054064803f0066057c002823300fa023c015850902760414992407d80aa0054019815f046607dc03780c9009b01348d8816502d25b3c1529689225e061c0cd81392aee49c2026c055046607dc0e1800504b6095c026860122361ad4b58833100b25b3c8d380a3018d016602a81650185013602a825704b601a423280e3084a132c0ac4033802a012c06487dd0041005602a804b00b20264b77804d00fa00cc02a807d0096013400a805901325bbc12f806f03ee089c12491b1096e132c0bc912f02ae1c1c01080cd015e064c06f803b01121fdc88787f110f6142409d85932b6a15ac39487ce80fb0054028889c809b011404c401580aa016404c96ef000a012c06f8427002a00cc0b88201006d00ce0198193009900ce06f807b0092016c1008032809b015406f80790116483c3f8886f04020174026807d2b52016c22a84170c2e10da045c0df0326483c3fa91bf21da01f42e4808a806f060c093816f0a5e503a019c02123ee49740e4401580aa016404c842700fe097c235806f03ee0054019803707c2082c152403780aa4d5495e403380aa454c028825f08d607dc16e80670216066c95e80370bc60474931401580aa014400a806703360e0a00ac05500b2026403781f7052608bc213807f000a033c93a862b0c5200cc25494b9002a06e417a84db0165033e02a915b019e180a03fc05505d2234403f80d8813301540ba8059009601bc0c0869100aa040406f803b011e01dc09b940d0a12164c09d800316621fd404c8187237e43dc28581fc8303) (ReplayFast.packedGroup 5 0xc0d3403b80064f7201cd15301e100de001921a806b558402a403380aa000c0764031800602d2016c0a900a900ae23580548053000c08d402780061a4a011c00307c5007600183e8802f000c12240158006035a009c00304210046051805480170814a1c8c9280130ebc1d9803318ad000e0248009000a000a004c15f0006002402b802d025a037c01d80870016542c00987f9104608ac06f802d0076442a005c00b015d0026001800b015e000c02a80df005a00eca8580b700a6032425591ef00a2056c09680870fee443c404800b04be11ac0fb801501ee00240c380d52a4202b4066868d00564e049379201297201fc2ed926500e200a2004d15301ee01443fb88090fe24384165801d14f6083a001c09d0cbe05ec001800900aa454c2138cbb002a089c26195ab08ca022c0fb81e12606038487881bd0caa0a6c375400980aa00b404280748007015401680850006057c32f808b03ee00240648017002202ba00bc02d002a539c0774011802a03bc02a87f7221e00b4064807907de1fc408f887b08b6005c32f808b03ee002410380df007604b40ad80112a16187405c80bb0136009c0568023014203342458593056a5782013c45b0ede1664895402383ee5cbc2df8022802304b409f400980aa11a401680c9002237743ee815f0012009c2e78056804f00b406f803b080221b43fd8027010d002602a800b0bd200b40428015046651e401885bf264a00245e44031846649c2008c05500160042013c05522a611a40168085002a04ac081812d26f20392011d3250059002e002815f00aa454c01185a308d2145490181f7000a037c016803b010a1f74064800b035600740c9402381ee015401680450fba0324ad58039005a01143ee80c9004e1a340fb8005095600c401180cc8063015408482a1045e0b2c01a88292bfa00c201ac2a12d21008e0168085002a061c0aa87670536008a013c005005a01f402a80272b5618ac03781f7000a332496992930072057a013c05504be49d40258027006e456c01a91b0804f015412f8027006a432201bc05504be01bc0fb81bb009606dc00280370416013402880c902be014e3ee802c809b0b140eb4037802a03bc02a802d000a04b401b95ab01921f740264037a2a60014016808501be00e40b7817100b64bc4100810f1a2600da01cc02d032600e2025c05508d2097c0dd806f03ee0b7401a92bc80930054077403580aa454c23484490afa015412f8682806718a407f402d80aa02ac01040298576015200dc05522a611ac0a880412836018a00ac04b00420054002803300f9005602a804b03ee022c00a801b00d6018423281de8037))) (q (ReplayFast.packedGroup 4 0xac25592a100a600440c383cb01be4b4c00080510032000c0d681c7040a2b3a001c019000a004401880df08224b4c015818709564a84017800f079600040c8805b00060d748f7802300760ba400480350f961f1c41480d109fe12dc20a883510e90066002803100560044969818709564a840178091001f12ac950805315de00040278093002e07340df8051034a0d0401c800f006e1d041d8802c80230094010800524de16fc06f800b007e50640a780052842000493780df04de00440758043004e0814ab48a49025e061a008c80d029e001425892b3283250848ea926f009e0044ab483a5037e00640c3803909c613d417686f902e6062c0978177145d0046015800524de037ca0c826f101a00fca1080010b7e12c420880e9002e013402e804108aa056ca198029156217c400d80112b4d00fea0c8219000a000493785bf01be068c0fd805f1062005c9b080410159001606f80c9006600140fd8031007a086c0394005819200cc02b8055000a003600680cc800b00cc00280df007e00940254055819200cc00280df007e009459d804bacbe0612012c0850061007e01980c8803300ac8ea926f0bb60e940da84e30095003e00f80250032094a001c003001d014e8a981e880a3454c0ed404d800606a2025d153072d01260018756808b) (q (ReplayFast.packedGroup 3 0x1340778057025e29243278140800b003400f80990007005400280110062000496985bf0006001c9f1804d02be033405680bd00ad001e0018029000a00c40008011030e1d9c024801d000e079c5cc40078ece00a4093814d02922e62001c0df000a4b4c2df800300160272001c65f0f22037c002803125a616fc000801100b6000c9f1817d009a08640af8057019a596c02f90eb0fda22ec418819904fa190413b87df04060f1439c8615000e236c3804003800a00c40008187000601140af4003800a00c401584ab2542014c0c383cb25a6000400880030026013489b8017159a2b5c567834702322b2a001c0050062) (ReplayFast.packedGroup 1 0xc400280010066032402380032702032a000c00501be50640a78001018a00f459d80c90026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37099 : (runProg 6 (evenMask 217) (s37099,get4 s37099 0) p37099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h68 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37099 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R (R Z7600 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R u52 Z1005 52),(R Z4680 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5956 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2642 u116 116),(R (R Z6861 u68 68) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3690,Z7767,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1229,(R Z5154 u36 36),Z1229,Z1229⟩,⟨(R u121 Z2102 121),Z6254,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2855,Z7004,Z2855,Z2855⟩⟩,⟨⟨Z565,(R Z4084 u36 36),Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z5399 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z6509,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3075 u44 44),Z7143,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z781 16),Z4380,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1539,Z5692,Z1539,Z1539⟩,⟨Z2429,(R Z6745 u68 68),Z2429,Z2429⟩,⟨Z3246,(R (R Z7499 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7631 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z1109,Z4914,Z1109,Z1109⟩,⟨Z1814,(R Z5994 u68 68),Z1814,Z1814⟩,⟨(R Z2722 u21 21),Z6895,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u72 Z332 72),Z3743,Z7796,(R u72 Z332 72)⟩,⟨(R u72 Z1246 72),Z5181,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u74 Z2152 74),(R (R Z6350 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2924 57),Z7035,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z665,Z4154,Z665,Z665⟩,⟨Z1446,(R Z5450 u56 56),Z1446,Z1446⟩,⟨(R u101 Z2317 101),(R Z6572 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R (R Z7320 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4468,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),(R Z5767 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2455 16),(R Z6794 u68 68),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3277,Z7528,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,Z7676,(R u1 Z41 1)⟩,⟨Z1141,Z5079,Z1141,Z1141⟩,⟨(R u101 Z1899 101),Z6048,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6951 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3823,Z7848,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1344,Z5297,Z1344,Z1344⟩,⟨(R u108 Z2197 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2945 121),Z7092,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4244,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,Z5492,Z1504,Z1504⟩,⟨Z2358,(R Z6628 u104 104),Z2358,Z2358⟩,⟨Z3183,Z7350,Z3183,Z3183⟩⟩,⟨⟨Z918,(R Z4540 u56 56),Z918,Z918⟩,⟨Z1603,(R Z5788 u36 36),Z1603,Z1603⟩,⟨(R u52 Z2544 52),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3305,Z7555,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7736,(R u1 Z101 1)⟩,⟨Z1193,(R Z5123 u56 56),Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z6098,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2821,Z6973,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z509 74),Z3866,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1382 91),(R Z5359 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2257 108),(R (R Z6426 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2977 121),Z7115,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4308,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1523,Z5596,Z1523,Z1523⟩,⟨Z2389,(R Z6722 u68 68),Z2389,Z2389⟩,⟨Z3205,(R Z7375 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z945 27),Z4596,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1650,Z5850,Z1650,Z1650⟩,⟨Z2586,(R Z6837 u68 68),Z2586,Z2586⟩,⟨Z3337,(R (R Z7579 u21 21) u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u1 Z7 1)⟩,⟨Z1016,(R Z4696 u56 56),Z1016,Z1016⟩,⟨(R Z1760 u102 102),(R Z5975 u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2649 52),(R Z6872 u68 68),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3696,(R Z7773 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨Z1234,(R Z5161 u56 56),Z1234,Z1234⟩,⟨Z2122,(R Z6261 u104 104),Z2122,Z2122⟩,⟨Z2887,(R Z7010 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4112,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1403 27),(R Z5408 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),Z6534,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),Z7161,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4408 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1543,(R (R Z5713 u36 36) u56 56),Z1543,Z1543⟩,⟨Z2433,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2433,Z2433⟩,⟨Z3259,(R Z7504 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3539,(R Z7644 u104 104),(R u65 Z27 65)⟩,⟨Z1113,(R Z5038 u56 56),Z1113,Z1113⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6005 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u101 Z2738 101),Z6900,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,Z3750,(R Z7807 u104 104),Z352⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5188 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2157 108),Z6360,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2932 121),Z7057,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z670,Z4182,Z670,Z670⟩,⟨Z1470,Z5461,Z1470,Z1470⟩,⟨Z2329,Z6584,Z2329,Z2329⟩,⟨Z3158,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z898,Z4492,Z898,Z898⟩,⟨(R u27 Z1571 27),(R Z5773 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2473 108),(R (R Z6798 u68 68) u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3291,Z7533,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z7692,(R u65 Z67 65)⟩,⟨Z1147,(R Z5084 u56 56),Z1147,Z1147⟩,⟨(R (R u101 Z1904 101) u102 102),Z6062,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2786,Z6957,Z2786,Z2786⟩⟩,⟨⟨(R u74 Z486 74),Z3835,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1349 74),Z5312,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2203 108),(R (R Z6408 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2949 57),(R (R Z7097 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z706,Z4272,Z706,Z706⟩,⟨Z1508,(R Z5503 u56 56),Z1508,Z1508⟩,⟨Z2365,Z6666,Z2365,Z2365⟩,⟨Z3192,Z7356,Z3192,Z3192⟩⟩,⟨⟨Z925,(R Z4556 u36 36),Z925,Z925⟩,⟨(R u16 Z1618 16),Z5805,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2554 52),(R Z6819 u68 68),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3309,Z7564,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7742 u104 104),(R u65 Z127 65)⟩,⟨Z1199,(R Z5134 u56 56),Z1199,Z1199⟩,⟨(R u101 Z1999 101),(R (R Z6117 u21 21) u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2830 u56 56),Z6982,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z3878,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5371,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2261 108),(R (R Z6438 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2981 121),Z7122,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z764,Z4328,Z764,Z764⟩,⟨Z1527,(R Z5616 u36 36),Z1527,Z1527⟩,⟨Z2404,(R Z6728 u68 68),Z2404,Z2404⟩,⟨Z3209,Z7387,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1656 u80 80),(R Z5857 u56 56),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2590 u116 116),(R Z6843 u68 68),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3352,(R (R Z7585 u21 21) u85 85),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u1 Z11 1)⟩,⟨(R (R Z1038 u68 68) u116 116),(R Z4712 u56 56),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1765,(R (R (R Z5980 u21 21) u68 68) u85 85),Z1765,Z1765⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R Z6877 u68 68),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3715,Z7784,(R u72 Z287 72)⟩,⟨Z1238,Z5169,Z1238,Z1238⟩,⟨(R (R Z2140 u10 10) u44 44),Z6272,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7015 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z639,Z4130,Z639,Z639⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2290 37),Z6546,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3112 57),Z7171,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4428,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1548,Z5735,Z1548,Z1548⟩,⟨Z2438,(R Z6770 u68 68),Z2438,Z2438⟩,⟨Z3264,Z7512,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,Z7650,(R u65 Z31 65)⟩,⟨Z1133,Z5066,Z1133,Z1133⟩,⟨(R u37 Z1881 37),(R Z6021 u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2758,(R Z6924 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3783,(R Z7816 u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5204 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2161 74),(R Z6369 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2936 121),Z7067,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4196,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1495 u85 85),(R Z5467 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨Z3169,(R (R Z7330 u21 21) u85 85),Z3169,Z3169⟩⟩,⟨⟨Z906,Z4512,Z906,Z906⟩,⟨(R u91 Z1585 91),(R Z5778 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),(R Z6804 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3295,Z7538,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,Z7700,(R u65 Z71 65)⟩,⟨(R Z1170 u21 21),Z5093,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1961 37),Z6078,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2794,(R (R Z6962 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u74 Z497 74),Z3854,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),(R Z5317 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2222,(R (R Z6413 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7102 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4284,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1512,Z5507,Z1512,Z1512⟩,⟨Z2374,Z6681,Z2374,Z2374⟩,⟨Z3196,Z7361,Z3196,Z3196⟩⟩,⟨⟨Z930,(R Z4572 u36 36),Z930,Z930⟩,⟨(R u16 Z1623 16),Z5829,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2559,(R Z6824 u68 68),Z2559,Z2559⟩,⟨Z3313,(R (R Z7569 u21 21) u85 85),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3644,(R Z7747 u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z1203,(R Z5144 u56 56),Z1203,Z1203⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6237,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2839,(R Z6993 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),Z3882,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2265 108),(R (R Z6445 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7132,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4348,Z770,Z770⟩,⟨Z1531,Z5656,Z1531,Z1531⟩,⟨Z2409,(R Z6734 u68 68),Z2409,Z2409⟩,⟨Z3220,(R (R Z7489 u21 21) u85 85),Z3220,Z3220⟩⟩,⟨⟨(R u91 Z979 91),Z4656,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5871 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,(R (R Z6848 u68 68) u104 104),Z2594,Z2594⟩,⟨Z3372,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R (R Z7622 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨Z1799,(R Z5988 u68 68),Z1799,Z1799⟩,⟨(R u37 Z2703 37),(R (R Z6888 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3721,Z7789,(R Z322 u8 8)⟩,⟨Z1242,Z5175,Z1242,Z1242⟩,⟨(R u108 Z2145 108),Z6284,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7026,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z647,Z4146,Z647,Z647⟩,⟨(R u91 Z1427 91),Z5441,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2310 101),Z6564,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),Z7310,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4452,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1554 27),(R Z5748 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u16 Z2445 16),(R Z6776 u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3270,Z7522,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7662 u104 104),Z35⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨(R u101 Z1895 101),(R Z6028 u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6931,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3811,Z7836,(R u1 Z417 1)⟩,⟨Z1307,(R Z5264 u56 56),Z1307,Z1307⟩,⟨Z2181,Z6382,Z2181,Z2181⟩,⟨(R u121 Z2941 121),Z7085,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4216 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨(R Z2353 u38 38),(R Z6621 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,(R Z7335 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z911,Z4528,Z911,Z911⟩,⟨(R u91 Z1592 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3301,(R Z7544 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7718,(R u1 Z91 1)⟩,⟨Z1181,Z5113,Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z6084,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2803 u102 102),(R (R Z6968 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u74 Z504 74),Z3861,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1378 91),Z5341,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2253 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2973 121),Z7108,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4297 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1516,(R Z5550 u36 36),Z1516,Z1516⟩,⟨(R Z2380 u102 102),(R Z6717 u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3201,Z7368,Z3201,Z3201⟩⟩,⟨⟨Z934,(R Z4584 u36 36),Z934,Z934⟩,⟨Z1634,Z5845,Z1634,Z1634⟩,⟨Z2574,(R Z6830 u68 68),Z2574,Z2574⟩,⟨Z3317,(R (R Z7575 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,Z7758,(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5150 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z6245,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2847,Z6999,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z555 91),Z4052,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),(R Z6464 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7137 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4360,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1535,(R Z5669 u36 36),Z1535,Z1535⟩,⟨Z2418,(R Z6738 u68 68),Z2418,Z2418⟩,⟨Z3234,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z989,Z4664,Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5922 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R Z6854 u68 68),Z2632,Z2632⟩,⟨Z3378,(R (R Z7595 u21 21) u85 85),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R (R Z7602 u21 21) u85 85),(R u1 Z4 1)⟩,⟨(R u52 Z1007 52),Z4684,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1737 u38 38),(R Z5966 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2644 u116 116),(R (R Z6862 u68 68) u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3691,Z7768,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1230 72),(R Z5155 u36 36),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2109 121),Z6257,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2856,Z7006,Z2856,Z2856⟩⟩,⟨⟨(R u16 Z570 16),Z4096,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1400 27),Z5401,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z6512,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3090 108),Z7144,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4384 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,(R Z5704 u56 56),Z1540,Z1540⟩,⟨Z2430,(R Z6746 u68 68),Z2430,Z2430⟩,⟨Z3251,(R (R Z7500 u21 21) u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,(R (R Z7632 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1110,(R Z4948 u56 56),Z1110,Z1110⟩,⟨Z1815,(R Z5996 u68 68),Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z6896,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z334 72),Z3746,(R Z7803 u104 104),(R u72 Z334 72)⟩,⟨(R u72 Z1247 72),(R Z5183 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2154 108),(R (R Z6352 u21 21) u85 85),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2929 57),Z7036,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,Z4164,Z666,Z666⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z6578,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),(R (R Z7321 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z883,Z4472,Z883,Z883⟩,⟨(R u27 Z1565 27),(R (R Z5770 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2462 108),(R Z6795 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3280,Z7529,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,Z7680,(R u1 Z42 1)⟩,⟨(R Z1142 u85 85),Z5080,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6050 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2780,Z6953,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1345 74),(R Z5303 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2198 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2946,Z7094,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z703 74),Z4252,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1505,Z5493,Z1505,Z1505⟩,⟨Z2359,Z6654,Z2359,Z2359⟩,⟨Z3184,Z7351,Z3184,Z3184⟩⟩,⟨⟨Z920,Z4544,Z920,Z920⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,⟨(R u52 Z2545 52),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3306,Z7556,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7738,(R u1 Z103 1)⟩,⟨Z1194,Z5125,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z6100,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,(R Z6974 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u74 Z510 74),Z3868,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1383 91),(R Z5363 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2258 108),(R (R Z6429 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2978 121),Z7116,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,Z4312,Z739,Z739⟩,⟨Z1524,(R Z5604 u56 56),Z1524,Z1524⟩,⟨Z2392,(R (R Z6723 u68 68) u104 104),Z2392,Z2392⟩,⟨Z3206,Z7383,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z954 27),Z4600,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1653 u80 80),Z5851,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2587,(R Z6839 u68 68),Z2587,Z2587⟩,⟨Z3339,(R (R (R Z7580 u21 21) u85 85) u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u1 Z8 1)⟩,⟨Z1026,Z4700,Z1026,Z1026⟩,⟨(R Z1761 u102 102),(R Z5976 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2651 52),(R Z6873 u68 68),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3707,(R Z7774 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1235 72),Z5162,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2134,(R Z6264 u104 104),Z2134,Z2134⟩,⟨Z2889,(R Z7011 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4116,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u27 Z1404 27),(R Z5412 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),Z6536,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,Z7162,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z790 16),Z4412,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1544,(R Z5714 u36 36),Z1544,Z1544⟩,⟨Z2434,(R Z6767 u68 68),Z2434,Z2434⟩,⟨Z3260,Z7506,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,Z7646,(R u65 Z28 65)⟩,⟨Z1114,Z5057,Z1114,Z1114⟩,⟨(R u37 Z1878 37),(R Z6006 u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2740 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 Z382 72),Z3752,(R Z7809 u104 104),(R u72 Z382 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5189 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6362,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u121 Z2933 121),Z7058,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,⟨Z2335,Z6592,Z2335,Z2335⟩,⟨Z3160,(R (R Z7326 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨Z901,(R Z4500 u56 56),Z901,Z901⟩,⟨(R u27 Z1572 27),(R Z5774 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6800 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3292,Z7534,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7695,(R u65 Z68 65)⟩,⟨Z1148,Z5085,Z1148,Z1148⟩,⟨Z1958,Z6066,Z1958,Z1958⟩,⟨Z2788,(R (R Z6959 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z488 74),Z3837,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1350 74),Z5314,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2205 108),(R (R Z6409 u21 21) u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2950 57),(R (R Z7098 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,(R Z4274 u36 36),Z707,Z707⟩,⟨Z1509,(R Z5504 u56 56),Z1509,Z1509⟩,⟨Z2367,Z6668,Z2367,Z2367⟩,⟨Z3193,Z7357,Z3193,Z3193⟩⟩,⟨⟨Z926,(R Z4560 u36 36),Z926,Z926⟩,⟨(R u16 Z1620 16),(R Z5813 u56 56),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2555 52),(R Z6820 u68 68),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3310,Z7565,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z7743 u104 104),(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),Z5136,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6118 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2831 u56 56),Z6983,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),(R Z5375 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2262 108),(R (R Z6439 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2982 121),Z7126,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z765,(R Z4332 u36 36),Z765,Z765⟩,⟨Z1528,(R Z5634 u56 56),Z1528,Z1528⟩,⟨Z2405,(R Z6729 u68 68),Z2405,Z2405⟩,⟨Z3210,Z7389,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),(R Z4636 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1657 u80 80),(R Z5863 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2591 u116 116),(R Z6845 u68 68),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3353,(R (R Z7586 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,(R (R Z7618 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z4716 u56 56),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R Z1786 u36 36),(R Z5984 u68 68),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R Z6881 u68 68),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z3716,Z7785,(R Z298 u102 102)⟩,⟨(R u72 Z1239 72),Z5171,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6273,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7022,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z640,Z4140,Z640,Z640⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2291 37),Z6550,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),(R (R Z7307 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4432 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1550,Z5736,Z1550,Z1550⟩,⟨(R u16 Z2439 16),(R (R Z6771 u68 68) u104 104),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3265,Z7513,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,(R Z7652 u104 104),(R u65 Z32 65)⟩,⟨Z1134,Z5067,Z1134,Z1134⟩,⟨(R u37 Z1885 37),(R Z6023 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2760,Z6926,Z2760,Z2760⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3799,(R Z7817 u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5218 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2162 74),(R Z6371 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2938 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z679,Z4200,Z679,Z679⟩,⟨Z1496,Z5474,Z1496,Z1496⟩,⟨Z2348,(R Z6609 u104 104),Z2348,Z2348⟩,⟨Z3172,(R (R Z7331 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z907,(R Z4516 u36 36),Z907,Z907⟩,⟨(R u91 Z1586 91),(R (R Z5779 u36 36) u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),(R Z6805 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3297,(R Z7540 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7702,Z88⟩,⟨Z1173,Z5095,Z1173,Z1173⟩,⟨(R u37 Z1962 37),Z6080,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2797,(R (R (R Z6963 u21 21) u85 85) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z498 74),Z3858,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1355,Z5321,Z1355,Z1355⟩,⟨(R u108 Z2250 108),(R (R Z6414 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2954 57),(R (R Z7104 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z717,Z4288,Z717,Z717⟩,⟨Z1513,Z5508,Z1513,Z1513⟩,⟨(R Z2376 u102 102),Z6682,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,(R Z7362 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z931,(R (R Z4574 u36 36) u56 56),Z931,Z931⟩,⟨(R u16 Z1625 16),Z5841,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2560,(R Z6826 u68 68),Z2560,Z2560⟩,⟨Z3314,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3645,Z7754,(R (R Z164 u8 8) u36 36)⟩,⟨Z1206,Z5146,Z1206,Z1206⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6241 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2840,Z6995,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),Z3883,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z5379 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2266 108),Z6449,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7134,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4352,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1532,(R Z5659 u56 56),Z1532,Z1532⟩,⟨Z2414,(R (R (R Z6735 u21 21) u68 68) u85 85),Z2414,Z2414⟩,⟨Z3225,(R (R Z7490 u21 21) u85 85),Z3225,Z3225⟩⟩,⟨⟨(R u91 Z980 91),(R Z4657 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5874 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2597 52),(R Z6850 u68 68),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3373,(R (R Z7591 u21 21) u85 85),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3473,(R (R Z7624 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1106,Z4728,Z1106,Z1106⟩,⟨Z1801,(R Z5989 u68 68),Z1801,Z1801⟩,⟨(R u37 Z2708 37),Z6891,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3722,Z7790,(R Z323 u8 8)⟩,⟨(R u72 Z1243 72),Z5177,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z6285,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2914 57),Z7028,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨(R u91 Z1428 91),Z5443,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2311 101),Z6566,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),Z7311,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4456 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),(R Z5749 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2449,(R Z6777 u68 68),Z2449,Z2449⟩,⟨Z3271,(R Z7523 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7664 u104 104),(R u1 Z36 1)⟩,⟨Z1138,Z5075,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z6032,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6946 u21 21) u85 85),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3813,Z7840,(R u1 Z424 1)⟩,⟨Z1329,(R (R Z5273 u36 36) u56 56),Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z6390,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2942 121),Z7086,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4228,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1501,Z5482,Z1501,Z1501⟩,⟨(R Z2354 u38 38),(R Z6622 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,Z7343,Z3178,Z3178⟩⟩,⟨⟨Z913,Z4532,Z913,Z913⟩,⟨(R u91 Z1596 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2532 121),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3302,(R Z7545 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,Z7721,(R u1 Z92 1)⟩,⟨Z1182,Z5115,Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6090,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2804 u102 102),(R (R Z6969 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u74 Z506 74),Z3862,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1379 91),(R Z5348 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2974 121),Z7109,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4299 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1517,(R Z5568 u56 56),Z1517,Z1517⟩,⟨(R Z2381 u102 102),(R (R (R Z6718 u21 21) u68 68) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3202,Z7369,Z3202,Z3202⟩⟩,⟨⟨Z935,(R Z4585 u36 36),Z935,Z935⟩,⟨Z1641,(R Z5847 u56 56),Z1641,Z1641⟩,⟨Z2577,(R Z6833 u68 68),Z2577,Z2577⟩,⟨Z3321,(R (R Z7576 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,Z7760,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5151 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),Z6249,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2852,Z7000,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z557 91),Z4064,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R Z5386 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2270 108),Z6473,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7139,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4362,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1536,(R Z5671 u36 36),Z1536,Z1536⟩,⟨Z2421,(R Z6739 u68 68),Z2421,Z2421⟩,⟨Z3237,(R (R Z7495 u21 21) u85 85),Z3237,Z3237⟩⟩,⟨⟨Z1001,Z4668,Z1001,Z1001⟩,⟨Z1712,Z5930,Z1712,Z1712⟩,⟨Z2636,(R Z6855 u68 68),Z2636,Z2636⟩,⟨Z3380,(R (R Z7596 u21 21) u85 85),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R (R Z7603 u21 21) u85 85),(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),Z4688,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1752,(R Z5973 u68 68),Z1752,Z1752⟩,⟨(R Z2645 u116 116),(R Z6869 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z247,Z3692,(R Z7770 u104 104),Z247⟩,⟨Z1232,(R Z5156 u36 36),Z1232,Z1232⟩,⟨Z2112,Z6258,Z2112,Z2112⟩,⟨Z2857,Z7007,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z582 16),Z4100,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1401 27),Z5402,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z6522,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3094 108),(R Z7147 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z784 16),Z4396,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1541,(R Z5710 u36 36),Z1541,Z1541⟩,⟨Z2431,(R Z6747 u68 68),Z2431,Z2431⟩,⟨Z3257,Z7502,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3512,Z7633,(R u65 Z25 65)⟩,⟨Z1111,Z5005,Z1111,Z1111⟩,⟨Z1817,(R (R Z5997 u68 68) u104 104),Z1817,Z1817⟩,⟨(R u101 Z2732 101),Z6898,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z335 72),Z3747,(R Z7805 u104 104),(R u72 Z335 72)⟩,⟨Z1249,Z5185,Z1249,Z1249⟩,⟨(R u108 Z2155 108),Z6356,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2930 121),Z7054,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z668,(R Z4176 u56 56),Z668,Z668⟩,⟨Z1450,(R Z5454 u36 36),Z1450,Z1450⟩,⟨(R u101 Z2322 101),Z6580,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),(R (R Z7322 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z894,(R Z4476 u36 36),Z894,Z894⟩,⟨(R u27 Z1566 27),(R Z5771 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2464,(R Z6796 u68 68),Z2464,Z2464⟩,⟨Z3283,Z7530,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7688,(R u1 Z45 1)⟩,⟨(R Z1143 u85 85),Z5081,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z6052 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2781,Z6954,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u74 Z1347 74),(R Z5307 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2200 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2947 57),(R (R Z7095 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4256,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1506,Z5496,Z1506,Z1506⟩,⟨Z2361,Z6662,Z2361,Z2361⟩,⟨Z3186,Z7353,Z3186,Z3186⟩⟩,⟨⟨Z922,Z4548,Z922,Z922⟩,⟨(R u16 Z1614 16),(R Z5798 u56 56),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2548,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2548,Z2548⟩,⟨Z3307,Z7558,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,Z7739,(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),Z5127,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z6105,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2827 u56 56),Z6976,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z511 74),Z3874,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1384 91),Z5366,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2259 108),(R (R Z6430 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2979 121),Z7118,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z761,Z4320,Z761,Z761⟩,⟨Z1525,Z5606,Z1525,Z1525⟩,⟨Z2401,(R Z6725 u68 68),Z2401,Z2401⟩,⟨Z3207,Z7385,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z964 91),(R Z4608 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1654,Z5852,Z1654,Z1654⟩,⟨(R Z2588 u116 116),(R (R Z6840 u68 68) u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3341,(R (R Z7582 u21 21) u85 85),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u1 Z9 1)⟩,⟨(R Z1036 u68 68),Z4704,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1762,(R (R (R Z5977 u21 21) u68 68) u85 85),Z1762,Z1762⟩,⟨(R u52 Z2656 52),(R Z6875 u68 68),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z272 u38 38),Z3708,(R Z7775 u104 104),(R Z272 u38 38)⟩,⟨Z1236,Z5165,Z1236,Z1236⟩,⟨(R Z2138 u44 44),Z6269,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2894,(R Z7013 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z618,Z4120,Z618,Z618⟩,⟨(R u91 Z1421 91),(R Z5413 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R Z6538 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4416,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1545,(R Z5716 u36 36),Z1545,Z1545⟩,⟨Z2435,(R Z6768 u68 68),Z2435,Z2435⟩,⟨Z3262,Z7507,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,Z7647,(R u65 Z29 65)⟩,⟨Z1115,Z5060,Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R Z6009 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z6921,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3756,(R Z7810 u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5190,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6364,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u121 Z2934 121),Z7059,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4188,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1483,Z5463,Z1483,Z1483⟩,⟨Z2341,Z6596,Z2341,Z2341⟩,⟨Z3161,(R (R Z7327 u21 21) u85 85),Z3161,Z3161⟩⟩,⟨⟨Z904,Z4504,Z904,Z904⟩,⟨(R u91 Z1580 91),(R (R Z5775 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),(R Z6801 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3293,Z7536,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3589,Z7696,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1158,Z5086,Z1158,Z1158⟩,⟨(R u37 Z1959 37),Z6068,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,(R (R Z6960 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z491 74),Z3840,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1351,Z5315,Z1351,Z1351⟩,⟨Z2207,(R (R Z6410 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4276 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1510,(R Z5505 u56 56),Z1510,Z1510⟩,⟨Z2368,Z6669,Z2368,Z2368⟩,⟨Z3194,Z7359,Z3194,Z3194⟩⟩,⟨⟨Z927,(R Z4564 u36 36),Z927,Z927⟩,⟨Z1621,Z5814,Z1621,Z1621⟩,⟨(R u52 Z2556 52),(R (R Z6821 u68 68) u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩,⟨Z3311,(R (R Z7567 u21 21) u85 85),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z7745 u104 104),(R u65 Z130 65)⟩,⟨Z1201,(R Z5138 u36 36),Z1201,Z1201⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6136,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2834,Z6986,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R Z5376 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2263 108),(R (R Z6440 u21 21) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2998,(R Z7129 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z766,Z4342,Z766,Z766⟩,⟨Z1529,Z5637,Z1529,Z1529⟩,⟨Z2406,(R Z6730 u68 68),Z2406,Z2406⟩,⟨Z3211,Z7390,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),Z4640,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1658 u80 80),(R Z5869 u56 56),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2592,(R Z6846 u68 68),Z2592,Z2592⟩,⟨Z3357,(R (R Z7587 u21 21) u85 85),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R (R Z7620 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z4717 u56 56),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1787 u36 36),(R Z5985 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z6882 u68 68),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩⟩,⟨⟨Z300,Z3718,Z7786,Z300⟩,⟨Z1240,Z5172,Z1240,Z1240⟩,⟨(R (R Z2143 u10 10) u44 44),Z6274,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R Z2909 u104 104),Z7024,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z642,Z4142,Z642,Z642⟩,⟨(R u91 Z1425 91),(R Z5433 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2304 101),Z6552,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z7308,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4444,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1551,Z5737,Z1551,Z1551⟩,⟨Z2443,(R Z6773 u68 68),Z2443,Z2443⟩,⟨Z3267,Z7516,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7657,(R u65 Z33 65)⟩,⟨Z1135,(R Z5069 u56 56),Z1135,Z1135⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6024 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2762,Z6927,Z2762,Z2762⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3805,Z7834,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5221,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2163 74),(R Z6372 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2939 121),Z7083,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4204,Z680,Z680⟩,⟨(R Z1498 u85 85),Z5475,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2350 u38 38),(R Z6612 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3173,Z7333,Z3173,Z3173⟩⟩,⟨⟨Z908,Z4520,Z908,Z908⟩,⟨(R u91 Z1590 91),(R Z5780 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2523 121),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3298,(R Z7541 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,Z7703,(R u1 Z89 1)⟩,⟨(R Z1174 u21 21),(R Z5098 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1969 37),Z6081,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2800 u102 102),(R (R Z6965 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u74 Z499 74),Z3859,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1365 27),(R Z5323 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),(R (R Z6416 u21 21) u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2955 57),(R (R Z7105 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4292,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1514,Z5529,Z1514,Z1514⟩,⟨(R Z2377 u102 102),(R Z6713 u68 68),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3199,Z7364,Z3199,Z3199⟩⟩,⟨⟨Z932,(R (R Z4576 u36 36) u56 56),Z932,Z932⟩,⟨(R u16 Z1626 16),Z5842,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2566,(R Z6827 u68 68),Z2566,Z2566⟩,⟨Z3315,(R (R Z7572 u21 21) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3649,Z7756,(R (R Z166 u8 8) u36 36)⟩,⟨Z1212,Z5147,Z1212,Z1212⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6242 u21 21) u85 85),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2841,Z6996,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z3886,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z5380 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z6456,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7135,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4356 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1533,Z5661,Z1533,Z1533⟩,⟨Z2415,(R Z6736 u68 68),Z2415,Z2415⟩,⟨Z3232,(R (R Z7491 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z982 91),(R Z4659 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5902 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2600 52),(R Z6851 u68 68),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3375,(R (R Z7592 u21 21) u85 85),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3475,(R (R Z7625 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1107,Z4732,Z1107,Z1107⟩,⟨Z1812,(R Z5990 u68 68),Z1812,Z1812⟩,⟨(R u37 Z2712 37),Z6892,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3724,Z7794,(R Z324 u8 8)⟩,⟨(R u72 Z1244 72),(R Z5179 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2148,Z6289,Z2148,Z2148⟩,⟨(R u57 Z2915 57),Z7029,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z657,(R Z4150 u36 36),Z657,Z657⟩,⟨(R u91 Z1429 91),(R Z5444 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2313 101),(R Z6569 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),(R Z7312 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4460,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z5752,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u16 Z2450 16),(R Z6778 u68 68),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3274,Z7525,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z7665 u104 104),(R u1 Z38 1)⟩,⟨Z1139,Z5077,Z1139,Z1139⟩,⟨(R u101 Z1897 101),Z6040,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6949,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3814,Z7841,(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1330 u10 10),(R Z5276 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2194 u44 44),Z6391,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7087 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4232,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1502,Z5488,Z1502,Z1502⟩,⟨(R Z2355 u38 38),(R Z6624 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3181,Z7344,Z3181,Z3181⟩⟩,⟨⟨Z914,Z4536,Z914,Z914⟩,⟨(R u91 Z1597 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2537,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2537,Z2537⟩,⟨Z3303,Z7552,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z7730,(R u1 Z99 1)⟩,⟨Z1183,Z5116,Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6092,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u102 102),(R (R Z6970 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u74 Z507 74),Z3863,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1380 91),Z5352,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2975 121),Z7112,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4300 u56 56),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z5587,Z1518,Z1518⟩,⟨Z2382,(R Z6720 u68 68),Z2382,Z2382⟩,⟨Z3203,(R Z7371 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z936,(R Z4587 u36 36),Z936,Z936⟩,⟨Z1643,(R Z5848 u56 56),Z1643,Z1643⟩,⟨Z2584,(R Z6834 u68 68),Z2584,Z2584⟩,⟨Z3322,(R (R Z7577 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3670,Z7761,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5152 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6250,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,(R Z7001 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),Z4072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z5388,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z6488,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7140,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4364,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1537,Z5688,Z1537,Z1537⟩,⟨Z2424,(R (R Z6740 u68 68) u104 104),Z2424,Z2424⟩,⟨Z3239,(R (R Z7496 u21 21) u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u52 Z1002 52),Z4672,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5946,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2639,(R (R Z6857 u68 68) u104 104),Z2639,Z2639⟩,⟨Z3382,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R (R Z7604 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z1010,Z4692,Z1010,Z1010⟩,⟨(R Z1759 u102 102),(R Z5974 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2646,(R Z6871 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3694,(R Z7771 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1233 72),Z5159,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2117,Z6260,Z2117,Z2117⟩,⟨Z2858,Z7008,Z2858,Z2858⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4108 u56 56),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1402 27),(R Z5404 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z6525,Z2276,Z2276⟩,⟨(R u108 Z3097 108),Z7158,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z787 16),Z4400,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1542,(R Z5712 u36 36),Z1542,Z1542⟩,⟨Z2432,(R Z6765 u68 68),Z2432,Z2432⟩,⟨Z3258,Z7503,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3538,Z7643,(R u65 Z26 65)⟩,⟨Z1112,(R Z5020 u36 36),Z1112,Z1112⟩,⟨(R u108 Z1846 108),(R (R Z5999 u68 68) u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),Z6899,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z336 72),Z3749,(R Z7806 u104 104),(R u72 Z336 72)⟩,⟨Z1254,(R Z5187 u56 56),Z1254,Z1254⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6358,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u121 Z2931 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,Z4180,Z669,Z669⟩,⟨(R Z1469 u21 21),(R Z5460 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,Z6582,Z2325,Z2325⟩,⟨Z3155,(R (R Z7323 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z896,Z4488,Z896,Z896⟩,⟨(R u27 Z1570 27),(R Z5772 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2467 108),(R Z6797 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3288 u56 56),(R Z7531 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3577,Z7691,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1144 u85 85),Z5082,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1903 101),Z6060,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2784,Z6956,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z450 65),Z3833,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1348,(R Z5309 u56 56),Z1348,Z1348⟩,⟨(R u108 Z2201 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2948 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z705,Z4264,Z705,Z705⟩,⟨Z1507,Z5497,Z1507,Z1507⟩,⟨Z2362,Z6665,Z2362,Z2362⟩,⟨Z3187,(R Z7354 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z924,Z4552,Z924,Z924⟩,⟨(R u16 Z1616 16),Z5799,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u52 Z2553 52),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3308,Z7560,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7740,(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),(R Z5128 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),Z6106,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2829 u56 56),Z6980,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),(R Z5369 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2260 108),(R (R Z6437 u21 21) u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2980 121),Z7119,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z763,Z4324,Z763,Z763⟩,⟨Z1526,(R Z5610 u36 36),Z1526,Z1526⟩,⟨Z2403,(R Z6726 u68 68),Z2403,Z2403⟩,⟨Z3208,Z7386,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z967 91),Z4614,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1655 u80 80),(R Z5853 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2589 u116 116),(R Z6842 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3351,(R (R Z7583 u21 21) u85 85),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u1 Z10 1)⟩,⟨(R Z1037 u116 116),Z4708,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1763 u102 102),(R (R (R Z5978 u21 21) u68 68) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2662 52),(R Z6876 u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u72 Z285 72),Z3713,Z7782,(R u72 Z285 72)⟩,⟨(R u72 Z1237 72),Z5166,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6270,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2900,(R Z7014 u104 104),Z2900,Z2900⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨(R u91 Z1422 91),(R Z5414 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R Z6539 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),Z7170,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z796 16),Z4424,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1546,(R Z5734 u56 56),Z1546,Z1546⟩,⟨Z2437,(R Z6769 u68 68),Z2437,Z2437⟩,⟨Z3263,Z7510,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,Z7649,(R u65 Z30 65)⟩,⟨Z1132,Z5065,Z1132,Z1132⟩,⟨(R u37 Z1880 37),(R Z6010 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z6922,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3763,(R Z7815 u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5192,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z6368,Z2160,Z2160⟩,⟨(R u121 Z2935 121),Z7065,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4192,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1494 u85 85),(R Z5466 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2342,Z6598,Z2342,Z2342⟩,⟨Z3168,(R (R Z7329 u21 21) u85 85),Z3168,Z3168⟩⟩,⟨⟨Z905,Z4508,Z905,Z905⟩,⟨(R u91 Z1584 91),(R Z5776 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2493 57),(R Z6803 u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3294,Z7537,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3591,Z7699,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1169 u21 21),(R Z5092 u36 36),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1960 37),(R Z6072 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2792,(R (R Z6961 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨(R u74 Z495 74),Z3841,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1352 74),Z5316,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2211,(R (R Z6411 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u57 Z2952 57),(R (R Z7101 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4280,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1511,Z5506,Z1511,Z1511⟩,⟨Z2371,Z6670,Z2371,Z2371⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨Z929,(R Z4568 u36 36),Z929,Z929⟩,⟨(R u16 Z1622 16),(R Z5819 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2557 52),(R Z6823 u68 68),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3312,(R (R Z7568 u21 21) u85 85),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3642,(R Z7746 u104 104),(R Z139 u68 68)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6159,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2837,Z6990,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z5377 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),(R (R Z6441 u21 21) u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7131,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,Z4344,Z768,Z768⟩,⟨Z1530,(R Z5649 u56 56),Z1530,Z1530⟩,⟨Z2407,(R Z6732 u68 68),Z2407,Z2407⟩,⟨Z3219,Z7395,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5870 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),(R Z6847 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3359,(R (R Z7588 u21 21) u85 85),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R (R Z7621 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z4720 u56 56),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R Z1788 u36 36),(R Z5987 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6883 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R Z321 u8 8),Z3719,Z7788,(R Z321 u8 8)⟩,⟨(R u72 Z1241 72),(R Z5174 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2144 108),Z6282,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7025,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R u91 Z1426 91),(R Z5439 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2307 101),Z6562,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),Z7309,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4448,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1552,(R Z5747 u56 56),Z1552,Z1552⟩,⟨(R u16 Z2444 16),(R Z6774 u68 68),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3268,Z7520,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7661 u104 104),(R u65 Z34 65)⟩,⟨Z1136,Z5070,Z1136,Z1136⟩,⟨(R u101 Z1894 101),(R Z6026 u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,Z6929,Z2771,Z2771⟩⟩,⟨⟨Z406,Z3810,Z7835,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5257,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z6377,Z2170,Z2170⟩,⟨(R u121 Z2940 121),Z7084,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,Z4212,Z681,Z681⟩,⟨(R Z1499 u85 85),Z5479,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2351 u38 38),(R Z6620 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,Z7334,Z3174,Z3174⟩⟩,⟨⟨Z909,Z4524,Z909,Z909⟩,⟨(R u91 Z1591 91),(R Z5782 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2525 121),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3299,(R Z7543 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,Z7704,(R u1 Z90 1)⟩,⟨Z1180,Z5100,Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z6082,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2802 u102 102),(R (R Z6966 u21 21) u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u74 Z501 74),Z3860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1377 27),Z5325,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2252 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2956 57),(R (R Z7106 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨Z1515,(R Z5546 u36 36),Z1515,Z1515⟩,⟨(R Z2379 u102 102),(R Z6715 u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3200,Z7367,Z3200,Z3200⟩⟩,⟨⟨Z933,(R Z4580 u36 36),Z933,Z933⟩,⟨Z1628,(R Z5843 u56 56),Z1628,Z1628⟩,⟨Z2573,(R Z6829 u68 68),Z2573,Z2573⟩,⟨Z3316,(R (R Z7573 u21 21) u85 85),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3651,Z7757,(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5148 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6244 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2843,Z6998,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z554 91),Z3891,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z5381 u36 36),Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z6460,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7136,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4358,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1534,(R (R Z5668 u36 36) u56 56),Z1534,Z1534⟩,⟨Z2417,(R Z6737 u68 68),Z2417,Z2417⟩,⟨Z3233,(R (R Z7492 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z985,(R Z4660 u56 56),Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5918,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2604 52),(R Z6853 u68 68),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3376,(R (R Z7594 u21 21) u85 85),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7630 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1108,Z4910,Z1108,Z1108⟩,⟨Z1813,(R Z5991 u68 68),Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R Z6893 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z331 72),Z3742,Z7795,(R u72 Z331 72)⟩,⟨Z1245,Z5180,Z1245,Z1245⟩,⟨(R u74 Z2150 74),(R (R Z6349 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2917 57),Z7030,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z660,(R Z4152 u36 36),Z660,Z660⟩,⟨(R u91 Z1430 91),Z5448,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2316 101),(R Z6570 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z7317,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4464,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1560 27),(R Z5760 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2451 16),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3276,Z7526,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,Z7673,(R u1 Z39 1)⟩,⟨Z1140,(R Z5078 u36 36),Z1140,Z1140⟩,⟨(R u101 Z1898 101),Z6046,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2778 u38 38),Z6950,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3816,Z7846,(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1331 u10 10),(R Z5294 u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2195 u44 44),Z6400,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2944 121),Z7090,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z691,(R Z4240 u56 56),Z691,Z691⟩,⟨Z1503,(R Z5490 u56 56),Z1503,Z1503⟩,⟨Z2356,(R Z6626 u104 104),Z2356,Z2356⟩,⟨Z3182,Z7347,Z3182,Z3182⟩⟩,⟨⟨Z916,(R Z4539 u56 56),Z916,Z916⟩,⟨(R u91 Z1598 91),(R Z5787 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2541,Z2541⟩,⟨Z3304,Z7554,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,Z7735,(R u1 Z100 1)⟩,⟨Z1184,Z5120,Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z6094,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,Z6972,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z508 74),Z3864,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1381 91),(R Z5353 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),(R (R Z6425 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2976 121),Z7113,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4304,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1521,(R Z5594 u56 56),Z1521,Z1521⟩,⟨Z2388,(R Z6721 u68 68),Z2388,Z2388⟩,⟨Z3204,(R Z7372 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z941 27),(R Z4588 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,(R Z5849 u56 56),Z1647,Z1647⟩,⟨Z2585,(R Z6836 u68 68),Z2585,Z2585⟩,⟨Z3326,(R (R Z7578 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3689,Z7762,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1228,(R (R Z5153 u36 36) u56 56),Z1228,Z1228⟩,⟨(R u121 Z2096 121),Z6252,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,Z7003,Z2854,Z2854⟩⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,⟨(R u27 Z1398 27),(R Z5393 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z6494,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,Z7142,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z780 16),Z4368,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1538,(R Z5689 u56 56),Z1538,Z1538⟩,⟨Z2427,(R Z6743 u68 68),Z2427,Z2427⟩,⟨Z3245,(R (R Z7498 u21 21) u85 85),Z3245,Z3245⟩⟩,⟨⟨Z1003,Z4676,Z1003,Z1003⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5954 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2641 u116 116),(R (R Z6858 u68 68) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3384,(R (R Z7599 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37099 ok37099)
