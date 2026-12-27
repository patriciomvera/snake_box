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
private def s22432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357748936804) (lf 57349) (lf 57349)) (node (lf 103915728511117) (lf 1112510066856788028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 8707863086577828479002) (lf 1761367) (lf 1761367)) (lf 8389615723)) (node (node (lf 11610988677) (lf 8412724189696705167388) (lf 11610988677) (lf 11610988677)) (node (lf 1564823) (lf 846766893925957640) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520860) (lf 140750642741316) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067577)) (node (node (lf 102815008792731) (lf 9150422829054728552500) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996946589) (lf 8117261023746805940236) (lf 103915996946589) (lf 103915996946589)) (node (lf 1099008066820014244) (lf 9445795924111591833670) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424567)) (node (node (lf 1351717) (lf 990890333708189708) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 122055320911886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 909393) (lf 3506557))) (node (node (node (lf 1597575) (lf 1117019164512288870) (lf 1597575) (lf 1597575)) (node (lf 131404458745999) (lf 1112511167039520838) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255833) (lf 8117360116132747804708) (lf 15101255833) (lf 15101255833)) (lf 70926889492541)) (node (node (lf 11812323468) (lf 8412490009113151242280) (lf 11812323468) (lf 11812323468)) (node (lf 12416622745) (lf 882802288551657480) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 129757271130206) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956119745)) (node (node (lf 6241361933) (lf 1117015866312949856) (lf 6241361933) (lf 6241361933)) (node (lf 17114341567) (lf 130851279847436) (lf 17114341567) (lf 17114341567)) (node (lf 8121016361) (lf 9445795936206219739228) (lf 8121016361) (lf 8121016361)) (lf 3293509)) (node (node (lf 125906229436549) (lf 10335182874) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 8707754993589701623822) (lf 1925259) (lf 1925259)) (lf 2007267) (lf 837755301926486044))) (node (node (node (lf 13221601413) (lf 7822176177757792567324) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 693631310173929480) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867118911640) (lf 1071946878650286116) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304224719037)) (node (node (lf 12147990681) (lf 8265096200508301541416) (lf 12147990681) (lf 12147990681)) (node (lf 1548349) (lf 1153029265336860680) (lf 1548349) (lf 1548349)) (node (lf 15101321437) (lf 8117459208518689669180) (lf 15101321437) (lf 15101321437)) (lf 3326217)) (node (node (lf 2080563215) (lf 9372081019704308629600) (lf 2080563215) (lf 2080563215)) (node (lf 106115557171377) (lf 999876089399083020) (lf 106115557171377) (lf 106115557171377)) (lf 16846282987) (lf 3490133)) (node (node (lf 11745419399) (lf 846775147242684452) (lf 11745419399) (lf 11745419399)) (node (lf 16040845519) (lf 8707601877799440515098) (lf 16040845519) (lf 16040845519)) (lf 8121131093) (lf 1116999921246863400))) (node (node (node (lf 891803995751956615) (lf 9297996768450533867548) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12685090997) (lf 1062927584632881160) (lf 12685090997) (lf 12685090997)) (node (lf 16846119067) (lf 129754184122416) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634747966)) (node (node (lf 10671546515) (lf 900825490133614636) (lf 10671546515) (lf 10671546515)) (node (lf 68723570745373) (lf 1153043558988234760) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693605) (lf 8781650085962545086532) (lf 7315693605) (lf 7315693605)) (lf 3178785)) (node (node (lf 2080612377) (lf 122057803939848) (lf 2080612377) (lf 2080612377)) (node (lf 1459212463387459588) (lf 8707556835206096961550) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1957999) (lf 3441003)) (node (node (lf 101166882300070) (lf 13288128563) (lf 101166882300070) (lf 101166882300070)) (node (lf 14832804051) (lf 8117450182627737239578) (lf 14832804051) (lf 14832804051)) (lf 16443547829) (lf 878307492533633076)))) (node (node (node (node (lf 548871) (lf 136352865214584) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 990899682174271556) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134471) (lf 96768029491236) (lf 14430134471) (lf 14430134471)) (lf 16980599019)) (node (node (lf 9961448981879698046982) (lf 9150611967044938924060) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653869361316282518) (lf 1071946878649925640) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 129755660517446) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 8043492070650799079562) (lf 1035937877941076026) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298010295745849426076) (lf 7231862344203410636812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 131407143526599) (lf 1071977664975962192) (lf 131407143526599) (lf 131407143526599)) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 1071955127001006092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490503876) (lf 8117360104038119899150) (lf 13490503876) (lf 13490503876)) (lf 7449747505) (lf 3441023))) (node (node (node (lf 1335443) (lf 8264843990133075312664) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 135805524607056) (lf 1450033) (lf 1450033)) (node (lf 15101239449) (lf 7305793448880598712356) (lf 15101239449) (lf 15101239449)) (lf 114852675792889672658288700)) (node (node (lf 1204243) (lf 7084360464600666636328) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 999895880608120840) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 140753327095916) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1157564758855778496)) (node (node (lf 12684861595) (lf 1144039663100477540) (lf 12684861595) (lf 12684861595)) (node (lf 12819226783) (lf 8117414146134136815628) (lf 12819226783) (lf 12819226783)) (lf 991273) (lf 3227975)) (node (node (lf 8412526037914533249156) (lf 882803943590625306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 8707854072781503954958) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 109961632899100))) (node (node (node (lf 1105927) (lf 8486258964412544385052) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 891789696731021320) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 9445723847825856102436) (lf 8255152219) (lf 8255152219)) (lf 139104664527069)) (node (node (lf 810733705035399300) (lf 9298167911833444024360) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 68723839311931) (lf 1062958370958917640) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 8117459212916736180292) (lf 140752589668572) (lf 140752589668572)) (lf 3260685)) (node (node (lf 87421577519247) (lf 98415686025224) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151800) (lf 8707854071681992327180) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8389501029) (lf 3539287)) (node (node (lf 1384489) (lf 90167940087844) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 107762474844186) (lf 5839167571) (lf 5839167571)) (lf 8389566517) (lf 109964250415148))) (node (node (node (lf 1188972293469052932) (lf 1008916278163537948) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443154597) (lf 10334978056) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 108864268189756) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415)) (node (node (lf 14429642887) (lf 8412670155297269645356) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187757) (lf 6493893502061884063756) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681093) (lf 990900775847329862) (lf 130307497681093) (lf 130307497681093)) (lf 3195173)) (node (node (lf 6509813785) (lf 130849870561288) (lf 6509813785) (lf 6509813785)) (node (lf 1026937276696404162) (lf 6936714440123032567822) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 69826438291503) (lf 3482023)) (node (node (lf 26941055082509) (lf 974928) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 9445615755937240875034) (lf 14832804051) (lf 14832804051)) (lf 974951) (lf 109964250529850)))) (node (node (node (node (lf 1106053) (lf 139651399532611) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1062957276212330564) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 11006509092) (lf 14430036119) (lf 14430036119)) (lf 17114816731)) (node (node (lf 10671480967) (lf 9298275991627431346204) (lf 10671480967) (lf 10671480967)) (node (lf 3825639449) (lf 13153894408) (lf 3825639449) (lf 3825639449)) (node (lf 105784551419033653416149022) (lf 14898937936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002361)) (node (node (lf 1286173) (lf 9298167925027583557696) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 8707601870102859120652) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 1153043558988234832) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375425)) (node (node (lf 125905424130211) (lf 693632411363393550) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695939) (lf 882783597659455502) (lf 1695939) (lf 1695939)) (lf 8657936465) (lf 878307490654584856))) (node (node (node (lf 872488965) (lf 6198817663272125448220) (lf 872488965) (lf 872488965)) (node (lf 4362477609) (lf 999920075568562268) (lf 4362477609) (lf 4362477609)) (node (lf 16711950537) (lf 8781532974780047196196) (lf 16711950537) (lf 16711950537)) (lf 141304224768237)) (node (node (lf 1269907) (lf 8265006128515753967656) (lf 1269907) (lf 1269907)) (node (lf 9150449853405299277976) (lf 990895278289027080) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 8191237171017337569328) (lf 6510338141) (lf 6510338141)) (lf 3252619)) (node (node (lf 121508719730843) (lf 8412724220483030745172) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 8707745985290935238668) (lf 1581121) (lf 1581121)) (lf 8255283307) (lf 3342667)) (node (node (lf 3154452519) (lf 990890334647713818) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 9445795893325266255886) (lf 7449731143) (lf 7449731143)) (lf 2056371) (lf 1144021518205829148))) (node (node (node (lf 1543626759) (lf 7822194192156302082076) (lf 1543626759) (lf 1543626759)) (node (lf 1482931) (lf 1071933684510195720) (lf 1482931) (lf 1482931)) (node (lf 14967087323) (lf 9445795905419894161444) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345131228)) (node (node (lf 954862087519223940) (lf 6862999537914772619308) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 68723570860077) (lf 130849266335752) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 999906875724660804) (lf 15772459235) (lf 15772459235)) (lf 3211535)) (node (node (lf 122608365592731) (lf 98417296834568) (lf 122608365592731) (lf 122608365592731)) (node (lf 565315) (lf 8781650055176219508748) (lf 565315) (lf 565315)) (lf 139104127639781) (lf 3342685)) (node (node (lf 2751766537) (lf 1062947929356861476) (lf 2751766537) (lf 2751766537)) (node (lf 14698569875) (lf 122056126218266) (lf 14698569875) (lf 14698569875)) (lf 16980582645) (lf 1116999921515298860))) (node (node (node (lf 1155211) (lf 1135017067730141212) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 84667764260872) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 129754989428796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881521099733975230)) (node (node (lf 3825410057) (lf 9298167914032467279916) (lf 3825410057) (lf 3825410057)) (node (lf 139100906021045) (lf 8117206980551277395980) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 1153030364848586822) (lf 134706081079461) (lf 134706081079461)) (lf 3440943)) (node (node (lf 6510092313) (lf 12013633548) (lf 6510092313) (lf 6510092313)) (node (lf 1026937276495052932) (lf 8191093037137563779086) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1144045712696983726) (lf 3252619)) (node (node (lf 59926672416781) (lf 14898937907) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810645) (lf 9445624763136495632410) (lf 1810645) (lf 1810645)) (lf 2023655) (lf 109964250579008)))) (node (node (node (node (lf 1597573) (lf 1144037459110920203) (lf 1597573) (lf 1597573)) (node (lf 131403519221927) (lf 135802974240838) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101255893) (lf 140748495257636) (lf 15101255893) (lf 15101255893)) (lf 9372081034554964132026)) (node (node (lf 13892837519) (lf 1144024267119116318) (lf 13892837519) (lf 13892837519)) (node (lf 3825541145) (lf 14898937864) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 122060555403356) (lf 140202833862815) (lf 140202833862815)) (lf 141304358969537)) (node (node (lf 33537051025421) (lf 9372081002112122585152) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 9395896332) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 8707863122861712195676) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 125905692598437) (lf 1112497969141694478) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794243) (lf 9445615749340171108366) (lf 1794243) (lf 1794243)) (lf 1007733) (lf 756690508633669660))) (node (node (node (lf 4630618117) (lf 9150296715071022415900) (lf 4630618117) (lf 4630618117)) (node (lf 11879702697) (lf 1153042462899437660) (lf 11879702697) (lf 11879702697)) (node (lf 1117015867253227720) (lf 9445624768634053771300) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 139105067180221)) (node (node (lf 14161240211) (lf 1035937876733116456) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 990899676335603720) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313297) (lf 990888681219424304) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 990895282651873420) (lf 9298185957018279116896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575985) (lf 8117459182130410602508) (lf 8657575985) (lf 8657575985)) (lf 16040960235) (lf 3260753)) (node (node (lf 11342766215) (lf 1112518860668239898) (lf 11342766215) (lf 11342766215)) (node (lf 7449731087) (lf 7305649328194964455450) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450) (lf 878296496611885096))) (node (node (node (lf 11208351879) (lf 9297942725255005323292) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 846754799297871880) (lf 1482805) (lf 1482805)) (node (lf 14967070931) (lf 108863462883376) (lf 14967070931) (lf 14967070931)) (lf 9335178535360133824700)) (node (node (lf 5838725143) (lf 7084387488397454164012) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 1071977664975962120) (lf 68723839311917) (lf 68723839311917)) (node (lf 8634112179769926238370) (lf 8191345268403510935620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162395)) (node (node (lf 999886538786652302) (lf 135801497583624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 9445804899425009385484) (lf 1728707) (lf 1728707)) (lf 130307833233580) (lf 3342687)) (node (node (lf 828759099802173604) (lf 16577331248) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 64327672045637) (lf 7231970438291049119770) (lf 64327672045637) (lf 64327672045637)) (lf 16980549861) (lf 109964250431534))) (node (node (node (lf 1206980094170578948) (lf 8265105201110486532124) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564851) (lf 1071941381091704840) (lf 1564851) (lf 1564851)) (node (lf 139103053766869) (lf 120959433146436) (lf 139103053766869) (lf 139103053766869)) (lf 8658083965)) (node (node (lf 85231410240267290920763402) (lf 1144024268192858158) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557138589) (lf 84671790792716) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260004) (lf 8707863110767084290118) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565)) (node (node (lf 11208532131) (lf 882803942651101196) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 107761669537806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9372022478413690945710) (lf 3219847)) (node (node (lf 59927477723149) (lf 1112497971423395888) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 8191345245313766752282) (lf 134705007206597) (lf 134705007206597)) (lf 16712114361) (lf 1135014321366990912))))) (node (node (node (node (node (lf 155653) (lf 126457260105830) (lf 155653) (lf 155653)) (node (lf 130304812916909) (lf 891820490371940420) (lf 130304812916909) (lf 130304812916909)) (node (lf 12618104422856248672278) (lf 8781650062872800903194) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615675)) (node (node (lf 11611119757) (lf 9150593952646429409308) (lf 11611119757) (lf 11611119757)) (node (lf 2023615) (lf 891802890870751240) (lf 2023615) (lf 2023615)) (node (lf 1135028616763703452) (lf 13288210502) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889590881)) (node (node (lf 102815008776339) (lf 1035937877538422836) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 9445426597056309575692) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892455) (lf 9445804931310846591046) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 29140078370853) (lf 1112510063635562508) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 129751902421006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909361) (lf 3539325))) (node (node (node (lf 1204363) (lf 1135043458626453624) (lf 1204363) (lf 1204363)) (node (lf 855780697969049742) (lf 1112518863621029958) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711868617) (lf 8191147092427720228900) (lf 16711868617) (lf 16711868617)) (lf 70926889361469)) (node (node (lf 11812323468) (lf 6862972514117985091624) (lf 11812323468) (lf 11812323468)) (node (lf 16711622837) (lf 891809487940616200) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 130856782774366) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1157564759124410592)) (node (node (lf 6241624093) (lf 1144037464077221984) (lf 6241624093) (lf 6241624093)) (node (lf 12819325103) (lf 140746884644876) (lf 12819325103) (lf 12819325103)) (node (lf 991333) (lf 8781713150650979549278) (lf 991333) (lf 991333)) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 12013748250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173398139018) (lf 8781541969884674048014) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 2007251) (lf 878304192388087836))) (node (node (node (lf 1351813) (lf 7895963154052764991516) (lf 1351813) (lf 1351813)) (node (lf 12953460905) (lf 9395339272) (lf 12953460905) (lf 12953460905)) (node (lf 1794139) (lf 1153011673150914596) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 12147957893) (lf 9298113868637915480104) (lf 12147957893) (lf 12147957893)) (node (lf 35738222026805) (lf 108857020432392) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490653) (lf 8191345264005464424508) (lf 141302345490653) (lf 141302345490653)) (lf 3178765)) (node (node (lf 4228112399) (lf 9150621013826612281444) (lf 4228112399) (lf 4228112399)) (node (lf 141300197728433) (lf 1062926485121794060) (lf 141300197728433) (lf 141300197728433)) (lf 1126030764565946594) (lf 3359063)) (node (node (lf 15503581351) (lf 882803944261713956) (lf 15503581351) (lf 15503581351)) (node (lf 14966972559) (lf 8781388854094412939290) (lf 14966972559) (lf 14966972559)) (lf 8121131061) (lf 878300894926897196))) (node (node (node (lf 1188963496369373188) (lf 8265006121918684200988) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416622757) (lf 1071934784021839880) (lf 12416622757) (lf 12416622757)) (node (lf 9224371956933029675162) (lf 130853695766576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358985967)) (node (node (lf 14429642899) (lf 9298023798844391161900) (lf 14429642899) (lf 14429642899)) (node (lf 95507501207548606221221916) (lf 1071986461069115400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852564517) (lf 9445732872617296904260) (lf 7852564517) (lf 7852564517)) (lf 3211553)) (node (node (lf 4362330141) (lf 129754385448968) (lf 4362330141) (lf 4362330141)) (node (lf 1459221259480481796) (lf 9445426598155821203470) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8523735147) (lf 3195245)) (node (node (lf 101166882300068) (lf 13289021510) (lf 101166882300068) (lf 101166882300068)) (node (lf 14295916741) (lf 8191237158922709663770) (lf 14295916741) (lf 14295916741)) (lf 16443416757) (lf 109964250480692)))) (node (node (node (node (lf 286739) (lf 138551888470140) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 999906875724562483) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134423) (lf 103365099356196) (lf 14430134423) (lf 14430134423)) (lf 16980599003)) (node (node (lf 9961593097067773902854) (lf 9298185919634883772444) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1515577) (lf 1153011673150554120) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 130855172161606) (lf 53332690001951) (lf 53332690001951)) (lf 8658034785)) (node (node (lf 8043618172539944263818) (lf 1144024268998164538) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808193998979228) (lf 7305649320498383061004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 127008828350631) (lf 1153042459476590672) (lf 127008828350631) (lf 127008828350631)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 1112519959240359948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 745551) (lf 8191147080333092323342) (lf 745551) (lf 745551)) (lf 1056877) (lf 3473791))) (node (node (node (lf 1597587) (lf 6862999526919656341528) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 135805658841168) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711852233) (lf 882795692287361060) (lf 16711852233) (lf 16711852233)) (lf 114852675792889672121417788)) (node (node (lf 1812127763) (lf 900818892795314216) (lf 1812127763) (lf 1812127763)) (node (lf 12416524441) (lf 1062946276330831880) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 140753461313646) (lf 1843297) (lf 1843297)) (lf 1157563659344150720)) (node (node (lf 14832345243) (lf 1117019164847833190) (lf 14832345243) (lf 14832345243)) (node (lf 17114325167) (lf 882782498147827724) (lf 17114325167) (lf 17114325167)) (lf 1621361843396968488) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 891797393312735258) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747535) (lf 8781641049076476379150) (lf 7449747535) (lf 7449747535)) (lf 2023603) (lf 109964250284060))) (node (node (node (lf 1006706695) (lf 9150341751067296202780) (lf 1006706695) (lf 1006706695)) (node (lf 483379) (lf 76971182751752) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 8707863092075386617892) (lf 6241869851) (lf 6241869851)) (lf 139104664527037)) (node (node (lf 954848893111255172) (lf 8486529186987256873000) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 33539064504365) (lf 1071965570347876360) (lf 33539064504365) (lf 33539064504365)) (node (lf 6913040483) (lf 8191246189211708604484) (lf 6913040483) (lf 6913040483)) (lf 3293453)) (node (node (lf 122606218076311) (lf 98416625664008) (lf 122606218076311) (lf 122606218076311)) (node (lf 1153027620231151792) (lf 8781641047976964751372) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7315693613) (lf 3178845)) (node (node (lf 26940786647049) (lf 135800692539428) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 108861986488346) (lf 6107619411) (lf 6107619411)) (lf 7852564565) (lf 1008900883859898412))) (node (node (node (lf 106507) (lf 1026930676673052700) (lf 106507) (lf 106507)) (node (lf 9002857885867424759972) (lf 792718200033984520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 12617121852) (lf 53332555767837) (lf 53332555767837)) (lf 140203773386943)) (node (node (lf 7895918115861830975622) (lf 9298113870836938735660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187741) (lf 7231763265011608305676) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681061) (lf 999907975236288582) (lf 130307497681061) (lf 130307497681061)) (lf 3227941)) (node (node (lf 6510092319) (lf 140749501890568) (lf 6510092319) (lf 6510092319)) (node (lf 954873085387358340) (lf 7231862345302922264590) (lf 954873085387358340) (lf 954873085387358340)) (lf 140203773485287) (lf 3391859)) (node (node (lf 59926672416805) (lf 2023504) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916741) (lf 8117459189826991996954) (lf 14295916741) (lf 14295916741)) (lf 974935) (lf 1026927929907249210)))) (node (node (node (node (lf 1138821) (lf 139651400097918) (lf 1138821) (lf 1138821)) (node (lf 11142328850567662002214) (lf 1071964475467087940) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 122609976631495) (lf 120957285662756) (lf 122609976631495) (lf 122609976631495)) (lf 17114816699)) (node (node (lf 11745222791) (lf 9372080982320913285148) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 13288128520) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186910) (lf 15838576720) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304359002337)) (node (node (lf 1946378253) (lf 9371954901322555981888) (lf 1946378253) (lf 1946378253)) (node (lf 4228341807) (lf 103363488743436) (lf 4228341807) (lf 4228341807)) (node (lf 1108012517094375590) (lf 1071986461069115472) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408193)) (node (node (lf 99517413499043) (lf 806229005224329230) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 8117450176030667472910) (lf 1794255) (lf 1794255)) (lf 1056849) (lf 109964250251288))) (node (node (node (lf 2483101701) (lf 7895918118056491204636) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 1062970470351863900) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101141145) (lf 891802891542118436) (lf 15101141145) (lf 15101141145)) (lf 141304224768221)) (node (node (lf 1728659) (lf 9298023796645367906344) (lf 1728659) (lf 1728659)) (node (lf 11585104751533025091634) (lf 1071960072789655560) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010329681) (lf 8781532981377116962864) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 12684861581) (lf 9150593983432754987092) (lf 12684861581) (lf 12684861581)) (node (lf 4362575929) (lf 8781532961585907662860) (lf 4362575929) (lf 4362575929)) (lf 7449960547) (lf 3178833)) (node (node (lf 6912598055) (lf 1112510064575086618) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 90170288537626) (lf 5302181903) (lf 5302181903)) (lf 1859795) (lf 878296495940796446))) (node (node (node (lf 2617368583) (lf 8264916049926136627228) (lf 2617368583) (lf 2617368583)) (node (lf 1532083) (lf 1152998479010824200) (lf 1532083) (lf 1532083)) (node (lf 14832853203) (lf 9445804912619148918820) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131196)) (node (node (lf 954862087519273092) (lf 7084360466799689891884) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570860061) (lf 140746078945288) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 1062957271447371844) (lf 15369789603) (lf 15369789603)) (lf 3244303)) (node (node (lf 122606218043535) (lf 90167939727368) (lf 122606218043535) (lf 122606218043535)) (node (lf 581699) (lf 9445732841830971326476) (lf 581699) (lf 581699)) (lf 139104127639725) (lf 3162463)) (node (node (lf 3288670217) (lf 1112519960850972708) (lf 3288670217) (lf 3288670217)) (node (lf 8043744303020015894674) (lf 129752707727386) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712114405) (lf 1135001673426501676))) (node (node (node (lf 1171595) (lf 1144024266984898588) (lf 1171595) (lf 1171595)) (node (lf 1515687) (lf 990876586591076360) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 140750105870396) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9445881518900173848766)) (node (node (lf 1253527) (lf 9150611975841031946284) (lf 1253527) (lf 1253527)) (node (lf 103916399599773) (lf 8190993956846249820172) (lf 103916399599773) (lf 103916399599773)) (node (lf 130307497435301) (lf 8191345269503022563398) (lf 130307497435301) (lf 130307497435301)) (lf 3457327)) (node (node (lf 1297089471254331416) (lf 16577036300) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630279) (lf 8707601871202370748430) (lf 1630279) (lf 1630279)) (lf 1076488969238724782) (lf 3408249)) (node (node (lf 33538124849165) (lf 14899634270) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416773) (lf 990876586591518746) (lf 16443416773) (lf 16443416773)) (lf 2023639) (lf 963877535526600768)))) (node (node (node (node (lf 1138823) (lf 1035953271707844708) (lf 1138823) (lf 1138823)) (node (lf 105015240155279) (lf 990900781685899334) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150857) (lf 7231916400593078714404) (lf 14430150857) (lf 14430150857)) (lf 2072701)) (node (node (lf 7600842271574514024582) (lf 9150620975343705309214) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639513) (lf 15838576648) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 129757136912476) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751841)) (node (node (lf 51129237069837) (lf 1144030867007455316) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 120955675049996) (lf 12953575611) (lf 12953575611)) (node (lf 6913040425) (lf 8781650099156684619868) (lf 6913040425) (lf 6913040425)) (lf 3195205)) (node (node (lf 125906229469349) (lf 1062927585371848718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925315) (lf 891790796914212878) (lf 1925315) (lf 1925315)) (lf 1007699) (lf 774704907143184412))) (node (node (node (lf 4630814725) (lf 9371657643955939688476) (lf 4630814725) (lf 4630814725)) (node (lf 12953460911) (lf 1071978769118249054) (lf 12953460911) (lf 12953460911)) (node (lf 1008923978503880856) (lf 990882084149657636) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139105067049149)) (node (node (lf 12147957907) (lf 1117002670025932840) (lf 12147957907) (lf 12147957907)) (node (lf 1126004373065261234) (lf 999906875724562440) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321745) (lf 1062946276331094064) (lf 6510321745) (lf 6510321745)) (lf 3211529)) (node (node (lf 1302559) (lf 9150621011627589025888) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 8191246158425383026700) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906726115) (lf 3342673)) (node (node (lf 15503532199) (lf 11006271524) (lf 15503532199) (lf 15503532199)) (node (lf 14966972615) (lf 738675006653104154) (lf 14966972615) (lf 14966972615)) (lf 2007157) (lf 109964250382376))) (node (node (node (lf 13355835527) (lf 9297969746852769595420) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593337380) (lf 882783596853706760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 11811815472) (lf 16846151899) (lf 16846151899)) (lf 9445872510601273245884)) (node (node (lf 10268893331) (lf 900822191598682156) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 1153042459476590600) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 8707854102468317904964) (lf 1876069) (lf 1876069)) (lf 3195163)) (node (node (lf 999903581552459926) (lf 107764152565768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 6051225688587089690638) (lf 1859779) (lf 1859779)) (lf 138554371817644) (lf 3514795)) (node (node (lf 828759099802173604) (lf 12616958003) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12544308438262509879364) (lf 7305757414586021543962) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980549845) (lf 1116999921649516590))) (node (node (node (lf 1206988890263601156) (lf 8412679153700431380508) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466535) (lf 1153006175592333320) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 122058944790596) (lf 139103322218653) (lf 139103322218653)) (lf 8658083961)) (node (node (lf 85232590831888008332066826) (lf 9371954891426951331886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472885) (lf 6936669403027247153164) (lf 139101174472885) (lf 139101174472885)) (node (lf 1062975421309026468) (lf 8781650087062056714310) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506485)) (node (node (lf 15235063971) (lf 891811141905858572) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 108861181181966) (lf 127008023060679) (lf 127008023060679)) (lf 909421) (lf 3391869)) (node (node (lf 103915728511141) (lf 1112519961656279088) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804037) (lf 8707854079378573721626) (lf 14832804037) (lf 14832804037)) (lf 17249018041) (lf 1144021520621748288))))) (node (node (node (node (node (lf 155655) (lf 126457260564582) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 107764152664132) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419007622332438) (lf 8781713113267584204826) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523833403)) (node (node (lf 774704907278172292) (lf 9298167905236374257692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1368215) (lf 90165322481672) (lf 1368215) (lf 1368215)) (node (lf 1135030266232471708) (lf 120959567364166) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067553)) (node (node (lf 120407194820755) (lf 1144024268595511348) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100905971869) (lf 90169349013516) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913024071) (lf 999920069864292432) (lf 6913024071) (lf 6913024071)) (lf 3522871)) (node (node (lf 55528357437477) (lf 999897532962947084) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 130851414065166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657952849) (lf 3359103))) (node (node (node (lf 1335435) (lf 1144050657881211000) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 1112519963132674118) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430052505) (lf 8781442902787499622436) (lf 14430052505) (lf 14430052505)) (lf 68726792364093)) (node (node (lf 1441934) (lf 9150368779262130241576) (lf 1441934) (lf 1441934)) (node (lf 12953526441) (lf 96762392346632) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 140752387571806) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1157564759124410560)) (node (node (lf 51131384569869) (lf 1035953272043389028) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325087) (lf 8117360102938608271372) (lf 12819325087) (lf 12819325087)) (node (lf 827433) (lf 9445804944504986124382) (lf 827433) (lf 827433)) (lf 3162439)) (node (node (lf 8412526040113757855906) (lf 846761396367941658) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695823) (lf 9445624756539425865742) (lf 1695823) (lf 1695823)) (lf 2007219) (lf 864776899690758172))) (node (node (node (lf 1613957) (lf 8264898035527627112476) (lf 1613957) (lf 1613957)) (node (lf 864788446912544936) (lf 792710503452475400) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 8707854084876131860516) (lf 6376104027) (lf 6376104027)) (lf 141304224653501)) (node (node (lf 14295670937) (lf 8486511172588747358248) (lf 14295670937) (lf 14295670937)) (node (lf 35738222026797) (lf 990900775847247880) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821471) (lf 8707854098070271393852) (lf 17248821471) (lf 17248821471)) (lf 3195149)) (node (node (lf 6375596047) (lf 9372081032898448162936) (lf 6375596047) (lf 6375596047)) (node (lf 141300197695665) (lf 1071933684510752780) (lf 141300197695665) (lf 141300197695665)) (lf 1941613) (lf 3408215)) (node (node (lf 15503515783) (lf 1112497970618089508) (lf 15503515783) (lf 15503515783)) (node (lf 16040714383) (lf 9445471640749164757018) (lf 16040714383) (lf 16040714383)) (lf 8389566565) (lf 878304193461829676))) (node (node (node (lf 1188972292462395396) (lf 9298023790048298139676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16443187381) (lf 1152999578522468360) (lf 16443187381) (lf 16443187381)) (node (lf 1810525) (lf 140749300564016) (lf 1810525) (lf 1810525)) (lf 141304358887647)) (node (node (lf 10671546503) (lf 1144024268058640428) (lf 10671546503) (lf 10671546503)) (node (lf 95509714816837451367415836) (lf 1153051255569743880) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6778560549) (lf 9445795923012080205892) (lf 6778560549) (lf 6778560549)) (lf 3277089)) (node (node (lf 6509813789) (lf 135805524606984) (lf 6509813789) (lf 6509813789)) (node (lf 11953940565910645915652) (lf 90169483231246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960495) (lf 3309933)) (node (node (lf 1417261) (lf 655411) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 8707745992987516633114) (lf 1745107) (lf 1745107)) (lf 991351) (lf 1008913530995081268)))) (node (node (node (node (lf 548883) (lf 139651399532555) (lf 548883) (lf 548883)) (node (lf 130304812884109) (lf 999906881429028932) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967038151) (lf 107763145932836) (lf 14967038151) (lf 14967038151)) (lf 16980598971)) (node (node (lf 9961593105863866925062) (lf 9150620974244193681436) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543157) (lf 11811553288) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 140750776959046) (lf 69825498701855) (lf 69825498701855)) (lf 8658034753)) (node (node (lf 8043618171440365453450) (lf 8486511182484352008250) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 738667310071709708) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 1062971565098647632) (lf 131407143297191) (lf 131407143297191)) (lf 3309885)) (node (node (lf 88255274414894044026257412) (lf 1153019920293822476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 7305757407988951777294) (lf 876635) (lf 876635)) (lf 893009) (lf 878287699444989976))) (node (node (node (lf 1597603) (lf 8265006119719660945432) (lf 1597603) (lf 1597603)) (node (lf 3288719405) (lf 140749501890640) (lf 3288719405) (lf 3288719405)) (node (lf 14295834777) (lf 8117450188125295378468) (lf 14295834777) (lf 14295834777)) (lf 114852565098911132447113276)) (node (node (lf 5570256915) (lf 7084387486198430908456) (lf 5570256915) (lf 5570256915)) (node (lf 16711622825) (lf 882808885621522440) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 882802289357127728) (lf 53332690051153) (lf 53332690051153)) (lf 3162371)) (node (node (lf 103914386186381) (lf 1144040762612105318) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 8117450174931155845132) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3162443)) (node (node (lf 8412526040113757855876) (lf 84667764465690) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436465167) (lf 9445723835731228196878) (lf 5436465167) (lf 5436465167)) (lf 2056419) (lf 1116978478823964700))) (node (node (node (lf 2617319431) (lf 9297915703657241051164) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 990868890009567240) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 8781650068370359042084) (lf 8255168603) (lf 8255168603)) (lf 139104664395965)) (node (node (lf 954862087519273106) (lf 9150611973642008690728) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 33539064504349) (lf 1153030364848504840) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181475939) (lf 9445624786226239815748) (lf 7181475939) (lf 7181475939)) (lf 3326221)) (node (node (lf 105014032031887) (lf 135800021008392) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231119024) (lf 9445723834631716569100) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 8389500973) (lf 3195229)) (node (node (lf 3288670245) (lf 999897534573559844) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 10335420442) (lf 14698586323) (lf 14698586323)) (lf 7852564533) (lf 1026927928967725100))) (node (node (node (lf 122891) (lf 1035937875927810076) (lf 122891) (lf 122891)) (node (lf 93696104730989123072213014) (lf 846761396367736840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057693) (lf 120958896275516) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 8412679162496524402732) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 7305550241306580729868) (lf 139101174472891) (lf 139101174472891)) (node (lf 125909316706469) (lf 1062958370958999622) (lf 125909316706469) (lf 125909316706469)) (lf 3309861)) (node (node (lf 6509797401) (lf 140754065293320) (lf 6509797401) (lf 6509797401)) (node (lf 1026930679425286276) (lf 7305649321597894688782) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140203773452463) (lf 3424627)) (node (node (lf 33538393350157) (lf 14764703795) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832804037) (lf 8707755000186771390490) (lf 14832804037) (lf 14832804037)) (lf 2040055) (lf 1116999922454822970)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 1153029268759904324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 129753378816036) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171)) (node (node (lf 13892706439) (lf 8486258965512056012830) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 655368) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 15972810832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002305)) (node (node (lf 4093878299) (lf 9298276011418640646208) (lf 4093878299) (lf 4093878299)) (node (lf 4228341791) (lf 107761535320076) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720617126) (lf 1153051255569743952) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522881)) (node (node (lf 125906229436579) (lf 9529876494) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925327) (lf 8191237152325639897102) (lf 1925327) (lf 1925327)) (lf 1056817) (lf 1135014318682636312))) (node (node (node (lf 4630585349) (lf 8264852999531353325596) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 1071977669606621276) (lf 11879702701) (lf 11879702701)) (node (lf 16711950489) (lf 8117459195324550135844) (lf 16711950489) (lf 16711950489)) (lf 141304224768189)) (node (node (lf 10403111059) (lf 1008916278968844328) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 891820483057057800) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510338129) (lf 8117459201921619902512) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 14832345229) (lf 9298185950421209350228) (lf 14832345229) (lf 14832345229)) (node (lf 4362575921) (lf 9445615748240659480588) (lf 4362575921) (lf 4362575921)) (lf 8255299691) (lf 3211601)) (node (node (lf 11342766243) (lf 999897533902471194) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 6493992588950267789338) (lf 7449862223) (lf 7449862223)) (lf 1859763) (lf 878307491057238046))) (node (node (node (lf 4764852231) (lf 9297933718055750565916) (lf 4764852231) (lf 4764852231)) (node (lf 1466531) (lf 693632409685573640) (lf 1466531) (lf 1466531)) (node (lf 16846135515) (lf 103365904662576) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345000124)) (node (node (lf 2080579607) (lf 900818893063749676) (lf 2080579607) (lf 2080579607)) (node (lf 35738221977645) (lf 999920069864292360) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 1071964470836330564) (lf 15504007331) (lf 15504007331)) (lf 3260687)) (node (node (lf 122608365592719) (lf 1466376) (lf 122608365592719) (lf 122608365592719)) (node (lf 1614019) (lf 8781713105571002810380) (lf 1614019) (lf 1614019)) (lf 139104127590573) (lf 3211615)) (node (node (lf 97318121824421) (lf 11811577904) (lf 97318121824421) (lf 97318121824421)) (node (lf 1744981) (lf 140747824168986) (lf 1744981) (lf 1744981)) (lf 16712114389) (lf 1135014320024813612))) (node (node (node (lf 1269899) (lf 8412670146501176623132) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 999883785980035080) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 108864805060676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9408965512754617893054)) (node (node (lf 1515673) (lf 9298185928430976794668) (lf 1515673) (lf 1515673)) (node (lf 139100906021021) (lf 8707502790911056789516) (lf 139100906021021) (lf 139100906021021)) (node (lf 134705543946405) (lf 8707854103567829532742) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 1297089473536049180) (lf 1112485874379390988) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12027736550504854511682) (lf 9445471634152094990350) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1144045712696787118) (lf 3449251)) (node (node (lf 59927477723173) (lf 15839158380) (lf 59927477723173) (lf 59927477723173)) (node (lf 1745093) (lf 999883785980477466) (lf 1745093) (lf 1745093)) (lf 13872528070710259515448) (lf 1008913531800387648)))) (node (node (node (node (lf 1204359) (lf 1117018065000661092) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 1112510067527876678) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255881) (lf 7305703376888051138596) (lf 15101255881) (lf 15101255881)) (lf 68727731888189)) (node (node (lf 11879440525) (lf 7084324435803647606824) (lf 11879440525) (lf 11879440525)) (node (lf 12953526453) (lf 15972810760) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 130856648556636) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751809)) (node (node (lf 51131384569883) (lf 1144031966519083094) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 122055186694156) (lf 12953575599) (lf 12953575599)) (node (lf 991335) (lf 9445732885811436437596) (lf 991335) (lf 991335)) (lf 3227973)) (node (node (lf 125905424130181) (lf 738675004706947098) (lf 125905424130181) (lf 125905424130181)) (node (lf 1925339) (lf 8117459183229922230286) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586) (lf 878297595318222876))) (node (node (node (lf 1155205) (lf 7084306414808068325404) (lf 1155205) (lf 1155205)) (node (lf 106114751766697) (lf 1153057310265835630) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867253227672) (lf 999889283538616356) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224719085)) (node (node (lf 12147990675) (lf 1135017068535447592) (lf 12147990675) (lf 12147990675)) (node (lf 1126003273486450842) (lf 1062957271447273480) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838173) (lf 1071953475720052784) (lf 8657838173) (lf 8657838173)) (lf 3227913)) (node (node (lf 2080595983) (lf 9298194964217533874272) (lf 2080595983) (lf 2080595983)) (node (lf 106115691421873) (lf 9445624755439914237964) (lf 106115691421873) (lf 106115691421873)) (lf 16846266603) (lf 3375445)) (node (node (lf 11745419427) (lf 12013830180) (lf 11745419427) (lf 11745419427)) (node (lf 16040714439) (lf 8117306067439661121562) (lf 16040714439) (lf 16040714439)) (lf 8389599349) (lf 1026927928699289640))) (node (node (node (lf 13355901063) (lf 900822190524940316) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950966136882) (lf 78070694395912) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 120958090969136) (lf 14967070875) (lf 14967070875)) (lf 2089087)) (node (node (lf 10671562903) (lf 8412553061706957799468) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 1062971565098647560) (lf 68723570810925) (lf 68723570810925)) (node (lf 6778806309) (lf 9445723865418042146884) (lf 6778806309) (lf 6778806309)) (lf 3277083)) (node (node (lf 999903581552459918) (lf 108863664209928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 6936669404126758780942) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 3309929)) (node (node (lf 96768366002340) (lf 12617932860) (lf 96768366002340) (lf 96768366002340)) (node (lf 1531287651155091538) (lf 8117414153830718210074) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 16980549813) (lf 1135014320159031342))) (node (node (node (lf 1206988891270258698) (lf 9150548916650155622428) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466519) (lf 11006148616) (lf 1466519) (lf 1466519)) (node (lf 1135030266232520916) (lf 129755526299716) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658083937)) (node (node (lf 85232590957989897477251082) (lf 7084387492795500675124) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557073053) (lf 7231817308207136849932) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099004218327990436) (lf 9445732873716808532038) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522869)) (node (node (lf 15235080355) (lf 1112497969007476748) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520135) (lf 9530114062) (lf 127007083520135) (lf 127007083520135)) (lf 7449976913) (lf 3416479)) (node (node (lf 97318390243469) (lf 882808893070671932) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443482325) (lf 8781641055673546145818) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664) (lf 116561655914580))))) (node (node (node (node (node (lf 286727) (lf 136352864755832) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 107760126132292) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967038163) (lf 9445795899922336022554) (lf 14967038163) (lf 14967038163)) (lf 17114833147)) (node (node (lf 1171471) (lf 9371954881531346681884) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 990882084149297160) (lf 2023591) (lf 2023591)) (node (lf 1826911) (lf 122059079008326) (lf 1826911) (lf 1826911)) (lf 8658067521)) (node (node (lf 6862900449933387776138) (lf 8265006138411358617658) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 6493992581253686394892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449927751) (lf 1062970465587003472) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 1062947927746248716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 7305703364793423233038) (lf 13490512069) (lf 13490512069)) (lf 8657952817) (lf 3383707))) (node (node (node (lf 1597579) (lf 7084252369413516525592) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 1153057307581481030) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868569) (lf 8117414159328276348964) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658419772)) (node (node (lf 1441932) (lf 6862999535715749363752) (lf 1441932) (lf 1441932)) (node (lf 12953526425) (lf 990888681219162120) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 130857722298476) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1157564759124213952)) (node (node (lf 10537361549) (lf 1117018065336205412) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 8707655913298387664908) (lf 17114325179) (lf 17114325179)) (node (lf 8120999977) (lf 9445804952201567518828) (lf 8120999977) (lf 8120999977)) (lf 3211591)) (node (node (lf 8412490009117514285188) (lf 846775146571595802) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465223) (lf 8191345238716696985614) (lf 5436465223) (lf 5436465223)) (lf 2056439) (lf 878307490923020316))) (node (node (node (lf 13221798021) (lf 8412471988117571960860) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 846753699786227720) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 8781641061171104284708) (lf 6241869907) (lf 6241869907)) (lf 141304224522429)) (node (node (lf 14295670941) (lf 9150593959243499175976) (lf 14295670941) (lf 14295670941)) (node (lf 35738222026781) (lf 999907975236206600) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821469) (lf 8781641074365243818044) (lf 17248821469) (lf 17248821469)) (lf 3244301)) (node (node (lf 52228882915343) (lf 135802974158899) (lf 52228882915343) (lf 52228882915343)) (node (lf 869299194305118384) (lf 1152998479011381260) (lf 869299194305118384) (lf 869299194305118384)) (lf 8389501035) (lf 3424599)) (node (node (lf 8486285992611741450374) (lf 90165322604580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 103364428267546) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549) (lf 878307491996762156))) (node (node (node (lf 1188972293469052934) (lf 954873082634993692) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 12685058213) (lf 738675003700232200) (lf 12685058213) (lf 12685058213)) (node (lf 53332555816989) (lf 107764756545596) (lf 53332555816989) (lf 53332555816989)) (lf 141304358887615)) (node (node (lf 14429708439) (lf 8265096202707324796972) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187765) (lf 78074720927756) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162274341) (lf 9445804930211334963268) (lf 59930162274341) (lf 59930162274341)) (lf 3326241)) (node (node (lf 4362330137) (lf 130849266098184) (lf 4362330137) (lf 4362330137)) (node (lf 125908377215173) (lf 6493992582353198022670) (lf 125908377215173) (lf 125908377215173)) (lf 8523735087) (lf 3285391)) (node (node (lf 33538393350181) (lf 1466448) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785989) (lf 8781532969282489057306) (lf 121510330785989) (lf 121510330785989)) (lf 1040503) (lf 878307492936286266)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139651399639166) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580074636) (lf 999906877402497092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038103) (lf 108862657576996) (lf 14967038103) (lf 14967038103)) (lf 17114816747)) (node (node (lf 9961593105864873598986) (lf 9298194926834138529820) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825639465) (lf 12616957960) (lf 3825639465) (lf 3825639465)) (node (lf 69825364418591) (lf 14764703824) (lf 69825364418591) (lf 69825364418591)) (lf 8657838145)) (node (node (lf 8043618172539877081226) (lf 1144024269400817728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 8117306059743079727116) (lf 4362592303) (lf 4362592303)) (node (lf 1108016365720846534) (lf 1071978764487606352) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3350935)) (node (node (lf 99517145063587) (lf 1153057303689166860) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175328519692063621130) (lf 8117414147233648443406) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 892977) (lf 878296495538143256))) (node (node (node (lf 7158066364012550996100) (lf 1144024266716463128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 140754065293392) (lf 4362477615) (lf 4362477615)) (node (lf 16711852185) (lf 8191237164420267802660) (lf 16711852185) (lf 16711852185)) (lf 114852675792886373586534460)) (node (node (lf 1237139) (lf 900825489865179176) (lf 1237139) (lf 1237139)) (node (lf 16711622809) (lf 891816085010481160) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 8117450194722365145136) (lf 70925010329693) (lf 70925010329693)) (lf 3227907)) (node (node (lf 121506572230797) (lf 1144052857240010876) (lf 121506572230797) (lf 121506572230797)) (node (lf 9371810785588751483038) (lf 8191237151226128269324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7449976939) (lf 3195211)) (node (node (lf 1368103) (lf 990876586591281178) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 8781713106670514438158) (lf 6375989319) (lf 6375989319)) (lf 2056403) (lf 1135014318951071772))) (node (node (node (lf 4764803079) (lf 900814493943431196) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 1062926485121237000) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 9445732855025110859812) (lf 6376087579) (lf 6376087579)) (lf 139104127525053)) (node (node (lf 954862087250788484) (lf 9150620980841263448104) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723570860085) (lf 122052099571720) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 990899676335702084) (lf 15504023779) (lf 15504023779)) (lf 3162383)) (node (node (lf 122606218076303) (lf 90163376324616) (lf 122606218076303) (lf 122606218076303)) (node (lf 1153027620096901296) (lf 8707863078881247084556) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13429788191944845590572) (lf 3277149)) (node (node (lf 31338833158153) (lf 999889285216452644) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698602707) (lf 120956614574106) (lf 14698602707) (lf 14698602707)) (lf 7852433461) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 1117002669220626460) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 882790193923571720) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 122058407919676) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106302)) (node (node (lf 1677910025) (lf 8412724198492798189612) (lf 1677910025) (lf 1677910025)) (node (lf 103916399665325) (lf 639588118269378572) (lf 103916399665325) (lf 103916399665325)) (node (lf 134706081079493) (lf 1071965570347958342) (lf 134706081079493) (lf 134706081079493)) (lf 3408175)) (node (node (lf 6510092317) (lf 1112467182681440268) (lf 6510092317) (lf 6510092317)) (node (lf 8412670170696942895236) (lf 738668409583337486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1144045712696983758) (lf 3539315)) (node (node (lf 59927477755949) (lf 14765416540) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 8781541976481743814682) (lf 16443482325) (lf 16443482325)) (lf 2089207) (lf 1135014320964337722)))) (node (node (node (node (lf 1335429) (lf 1135030264486920288) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 108863664291910) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 130852890460196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846119099)) (node (node (lf 11745353871) (lf 9150341752166807830558) (lf 11745353871) (lf 11745353871)) (node (lf 4362543129) (lf 14764703752) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 17180917840) (lf 123710025195679) (lf 123710025195679)) (lf 141304358969569)) (node (node (lf 6241361947) (lf 9372062987713613070400) (lf 6241361947) (lf 6241361947)) (node (lf 4228243487) (lf 108861046964236) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 1153052355081388112) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567)) (node (node (lf 99517413531813) (lf 12013649934) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695883) (lf 8707745986390446866446) (lf 1695883) (lf 1695883)) (lf 663601) (lf 878288799225069596))) (node (node (node (lf 2483134469) (lf 8412426952121298173980) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783081) (lf 1112519964609069148) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711753881) (lf 8191246171619522560036) (lf 16711753881) (lf 16711753881)) (lf 139105067180253)) (node (node (lf 14161207443) (lf 1026930677478359080) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393243) (lf 107757508788232) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838175) (lf 8191246178216592326704) (lf 8657838175) (lf 8657838175)) (lf 3383707)) (node (node (lf 14832607389) (lf 9298276022413756923988) (lf 14832607389) (lf 14832607389)) (node (lf 8657575997) (lf 891789697402585100) (lf 8657575997) (lf 8657575997)) (lf 13355992209000642732130) (lf 3244369)) (node (node (lf 11745435815) (lf 1062947928685772826) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 7231862351899992031258) (lf 6375989263) (lf 6375989263)) (lf 1728691) (lf 109964250300446))) (node (node (node (lf 10134610055) (lf 8264925057125391384604) (lf 10134610055) (lf 10134610055)) (node (lf 1466515) (lf 9529573384) (lf 1466515) (lf 1466515)) (node (lf 14832853147) (lf 107763951239216) (lf 14832853147) (lf 14832853147)) (lf 9445872513899808129212)) (node (node (lf 5838675991) (lf 9297969755648862617644) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 1062970465587003400) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772442787) (lf 1153029265336959044) (lf 15772442787) (lf 15772442787)) (lf 3326223)) (node (node (lf 855771350710796430) (lf 2023432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 9445795892225754628108) (lf 1630403) (lf 1630403)) (lf 138554371817700) (lf 3318163)) (node (node (lf 101716705222821) (lf 12013928496) (lf 101716705222821) (lf 101716705222821)) (node (lf 51132995625029) (lf 7305703371390492999706) (lf 51132995625029) (lf 51132995625029)) (lf 16712114357) (lf 878307492130979886))) (node (node (node (lf 1155085) (lf 9150539909450900865052) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 1062934181702746120) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 13153992772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 2105473)) (node (node (lf 1269787) (lf 9372080991117006307372) (lf 1269787) (lf 1269787)) (node (lf 106115557138605) (lf 9445372553860781031436) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260036) (lf 9445723866517553774662) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391797)) (node (node (lf 1297089473536032792) (lf 1112492471449255948) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12027664488512300269574) (lf 103363622961166) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1144045712428351662) (lf 3187075)) (node (node (lf 59926403915789) (lf 15972810803) (lf 59926403915789) (lf 59926403915789)) (node (lf 2007253) (lf 1071941381092147226) (lf 2007253) (lf 2007253)) (lf 17249018101) (lf 1116999922857476160)))) (node (node (node (node (lf 1335431) (lf 1135032463510175844) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 999907980940656710) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950551) (lf 792723699739787300) (lf 16711950551) (lf 16711950551)) (lf 70926889492573)) (node (node (lf 1163404) (lf 900814494748737576) (lf 1163404) (lf 1163404)) (node (lf 12416622761) (lf 17180917768) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 140752253354076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224555201)) (node (node (lf 4093878285) (lf 1035951073020133472) (lf 4093878285) (lf 4093878285)) (node (lf 12953575583) (lf 129751768203276) (lf 12953575583) (lf 12953575583)) (node (lf 843817) (lf 8781713149551467921500) (lf 843817) (lf 843817)) (lf 3260741)) (node (node (lf 125906229502117) (lf 1112479278249050138) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794187) (lf 8191246159524894654478) (lf 1794187) (lf 1794187)) (lf 2056437) (lf 878300893853155356))) (node (node (node (lf 11074117765) (lf 900812294920142876) (lf 11074117765) (lf 11074117765)) (node (lf 11879686313) (lf 639588113840177160) (lf 11879686313) (lf 11879686313)) (node (lf 1117015867253129368) (lf 1062939679261327396) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304224719069)) (node (node (lf 14295670931) (lf 1144024267790204968) (lf 14295670931) (lf 14295670931)) (node (lf 1126004372998078618) (lf 1071964470836232200) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 7305793462074738245692) (lf 8657838161) (lf 8657838161)) (lf 3260681)) (node (node (lf 6375596059) (lf 9298276029010826690656) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744817) (lf 990868890010124300) (lf 141300197744817) (lf 141300197744817)) (lf 16040943843) (lf 3391829)) (node (node (lf 15503515811) (lf 1112485875990003748) (lf 15503515811) (lf 15503515811)) (node (lf 13893165199) (lf 8191093043734633545754) (lf 13893165199) (lf 13893165199)) (lf 8121131109) (lf 1035935127954047016))) (node (node (node (lf 13356032135) (lf 8264979100320919928860) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 990869989521211400) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 122057602613296) (lf 14698569883) (lf 14698569883)) (lf 70927023726687)) (node (node (lf 10268893319) (lf 9297996777246626889772) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1071978764487606280) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693637) (lf 8707863109667572662340) (lf 7315693637) (lf 7315693637)) (lf 3326235)) (node (node (lf 999903581552427150) (lf 120958292295688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459221260487139394) (lf 7305604285601620901902) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 138554371768492) (lf 3391851)) (node (node (lf 101166412513444) (lf 13154803780) (lf 101166412513444) (lf 101166412513444)) (node (lf 1531287651155091524) (lf 8781496940485470027802) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 16443547861) (lf 878304193998700596))) (node (node (node (lf 9887652997285959254020) (lf 9371909845535072895004) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564839) (lf 792723697592205320) (lf 1564839) (lf 1564839)) (node (lf 1008927827197329564) (lf 130855037943876) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658083905)) (node (node (lf 85232590957988797898440714) (lf 8264979113515059462196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472861) (lf 693631313797922828) (lf 139101174472861) (lf 139101174472861)) (node (lf 9003074083391570215076) (lf 8781713137456840015942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031)) (node (node (lf 1017911383462019235) (lf 135799081926668) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8486466157489772093634) (lf 120955809267726) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1056879) (lf 3441021)) (node (node (lf 130304007577765) (lf 990895278289027123) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443416773) (lf 9445723842328297963546) (lf 16443416773) (lf 16443416773)) (lf 2056315) (lf 123158725681248))))))
set_option maxRecDepth 524288 in
private def p22432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab63bb86ac8e5f1ddc3a9459d8ede1672396c76d0b3914de3b085368e071d7c29b438f8e5e0e3a380c72d071d09b6381826c8d5f1c04136400f8d5e003a356c6ad001d34fe1d9806d1a7d36862f88da09ae317bc6b84d638be2358a0f1c5f103c5042e03a810a820f01d4083410d80ea0432087c075021d0e161ab838486ff0d5c1bf4d2d80e634b204dc073013519b62f7866c857f094c15f42bd84a60af233ac5ef0ce919be2f7866e821301d408443d386b20f4a042c07101090dae1aa836a8ce717bc33945138be2144a28bc5f10a2d143e2f8850e9a5717c469545118be214421c0c357070113661ad84d886d30d541b4437186aa0dc21b7c35506dd0db61aa836c82ff09540bf44178be6105a1fcc35507f116ae2d58dce8ce30d54338478b86aa1e2a718c3d508fd38be28681c69c5b1c6c35d43f9808e0fe427a83709c570ef41d14e0788aa381a714c357070e19c26cdc3bb1b35389e10b8d6e9c4b0d541f683709c470f14710c21f0ae5387e02181a68d831c3c3604e1d8c4a11ca0d6c04f1b9506960d680170349386e0a482889c0f114c2dc4dfd805602e46fe4dcd9b9a16e26f9cdf3075e0ec46874705823e381a372c26d0e2e1c1236dc7790db51afe35f86e4965300a4067458f8b1e324a57dcbdd15f6045c5944bdd822604845ee4e198d761b163bc86c49bab0d641d1476780ea37523a7c74f0ece1c7a70bc61104d51b6601886d89c2b199c11085749603047c08a81231601384e25e84729c2318843128bac9b5713046d54e0f83a6352a3b5c76b0b39383601e812701620342705c11502462fca704c01f034d381e08a8afe8d7f1d9c35f4e058072137c35840698e9a1cd2033c0690002019a701c32d04d538063648ddb02ed1d1e3ba87468577094c15d4dd98cca37626ffc4c709011b9e38786e69bfb0e8c6fdc5410a7e16e26fcc33502e937de0d48df584c60a226f9cdf119de0ed46754df187560ea467d4def81da032a6f6c5a10b5a19626f5c6650ae937a630682ba9bcf0e8c6f2c35b0b71378e15383469bc312bc2394ddf84c6033a366c70f0d9937761f6847e9bb71d9c372474d8ef21d326ecc4c50949130e2288665098612926b6c075016235b26ebc229014d3756058845d0211374e018807a9ba317cc2f7849e9b9f09ec2da85108db301e436186c50eee1de436c86bb01f600140324d1d897e34726e6c3ef0bf210f26e5c03100c91b763b386dc8c83103424f46358c6a19042dc4dc9844615e26e3c3f50195371612b8255005d36a639d8751078e0e2c2384765807236a237fc023002a0212338c04507f60daa253c7570ec9128e253839309450bbe1ca839d09410ae62f783270dfd09ae2f786708327094c177826b0572010c0c980b1005d36e61298db88d9f1b3c3bb86b89b870fc424147318e620e3a6e0c71b0e6936fe01c8dbd80f60f1c6ddc6cd0e1e1cea6dcc325057136de03286bd8ee21af23b1c7790ec536d603a8073063e039c0ab478784ea09c40ab47858f0e1e126d9c44f028e03ea6d8cda700f536be368871b8ef21c6a6d6cd390d8536a66d480789b570fc423f4da986c2369e366870f0e45369639487710da5368e3a987770e651c5638a87170f051be63ba86f88e0f1e1c3834da18376144a6cfc0d9079210126c0c5ed1b0136760ed827f0699366e20684a09b330f842dc4d978bda0ab46c04d95865615ca37ec27f04e207822fec5ed0bf91ad635a86fc84bb092412e4d938bde181c336473f8efa1cfa6c1c5f11b05364658d811715f1363e2ec86549b0f01d41298d868fa71bdc3b947cb8f961a0c3e9415d87e203420acc15905020572371c6c50ef21b8a6c6c5dd0ca9362e2ee86070ca9362626784f69b0f0c6c15c4d858bda175c15185fc9b07133c28946f78efa1bda37fc6130ce11ade35b86ff04d936062e885fc9aff16c41444d7d8c0e16e26bdc07300e2027a328c6070ca2080c32a4d7984a617bc30985b89aef094413542b38626180c12582b29aeb01cc6b9c07101451d0e3c387429ae3181c3374d6f82f2071a6b6c4570211196e12982bb0b4e0a2232bc65b0b3e195a166c83d11520b344564d6b84a60ae2280c5db0cb113ee2f881bf09aa14421a7c4fb0b4214021a5c34f04e20d2a6b4c5df09ed359e15581e09acb0d1419f82888ebb10341c046b38d661d7238ec7710e391e2e020836c842b085413686f10eea1c021c1c35707051da63c586f38ed21bca28ac25701c234ba0f1c1bb0a2907760ee827303c5358e0e184cf0a2135861a884df006a0d8a358c07b0d8e1ac438e83629abf0a741a44d5d8d92356e3b3874e9ab313840e881889aaf14e46ab802d002e05fc28984f30ade0dc42ab86110bb60f342dc4d57837e06f42b94d55806607440324d538a720e8a6a8c7210ddb1d5c3764d4f88b216e26a6c45d07451bae01b86eb00f701ac03d4d4b809e0192046c06d0119352601d81cd09ca06226a3c2a7069935162018d438b3a1d143be876a8e4b1ddc3924d418dd21de435d4d3f80aa0232699c32d0c0e34ca69ec6c31a771ddc3674d398eee1b6269bc6db0ef21b42375c1890d8e1dc43754d358792100a699c5ef09321a4c3384d31878215da697c5f103760a22696c3c5013506760c8819d005d15b62f7856d0386145a467c5190a4a233a695c1bb0a2134a614682c30675) (q (ReplayFast.packedGroup 6 0x1c742e583629eaf0e742ac4f5588ae11fa7a9c03d026a02127a8c3e107de3a0a7a7c45d1e9b049c6d94f4b9e9236ec7994f4980623d1e09080789e8b3cc41e34f4388ae043271cc3c11c713d0671a86b89e7f112c2384f3d83ee31c2791c00f0d8d130e09d84c29e1b0e24636cf23151e3c346368c6a9e7712ec09e83ad1e6e0f1a79cc6d70e7531b662a8c69074e013c79c8c0b00663a6c35c86bd1a761cdc7998c6d1b5602746378eaf16ed3ce6279858d18e13cde3998d3b1a693cd609e808a9e6712ec1e34f318d821cea78ecf1d06f13c9e1d38f269e472c4c6358a8f18d200c41d38f230d8e1b4c39b8079078e044408984b502ca34d45e38b771e2631ba797c64308f93c8e1d38f229e531cb40874e85874e00c47428f289e5b1ca439b4f2b9b7601e2791c04f0d7a1ca47914f29809e1aec3938f229e4f013c03c8f258d861b1c39286bd1e470de428f81ac9e4316346354f1f88960e3a78ec51b1a9535466a883629e3711740af4f198e360d8278bc5390ae93c5636b87309b5f00d41d98d351b5e0d8a789c14f0ecd38160208e049e0317847804d4183a23502788c0af05113c3e1b187210e461bb43608189000e0192786c03d1ca53c2e07680ce9a8300cc2708e9b1a820622784c6c100c93c1e26785b89e0b116c22c8ef29e0701541d9808a9bdf1b4438d8d60899710441c04449806a0d846f78062888f1124223803506ee018c06b84ca9bdf0f546f744cb86c20d8c1bb837907b2132c6a24dab88a204d46d54e058162383470280849e03067c6bb4ee787ea3b9a77fc10d1d42042277ec3610e9e392a77dc40d0a220e1277cc72f0e9515ae228840d09820e142b5849e864f184c193866e9def0c9408646bf8d7e05ca77ac46108be3bce27484ef0b713bc635c87251b9d3bbe7258eaf1ddb1b5c3a84eeb827a34d2774c3ed1dcf0e1c1b54ee5837e13540bf4ee3898211f2770c4db0dd53b7e22884c108fe12041f783e11bcf18dc7418de69dbb176427c4edb9d0e01fa76cc3e91d053b5e0a981550511392e2588e4a9dab04ac769c0b102193b461d1810d0c2a0aea767c6bb1d9b1b146cf4ecb832a00ba764c1d100cd3b1e09f844f01f5377e07a8dde9d8b015c02c82889d87011c230845f0f120dc270dc14d1c353a960588db3021a0534752473f8792100c1ee873f0e893b066ab84ed07f2381c1aa83f100e60f0c26083a308fa18243c480b3080d3afe3bb84a89d7b0fd41b54ebb8dca1d2420185f5088e11c236ec44b027a1b7407d4eb99bf6353275bc0f501e60a2275ac0f10dca1d22759c6f304253a461ab8e909d63017c1444eaf876e05140454ead864a0aea755c35b1ccd101e20383d29d5301541d9813d022634f60458d3d00f10ff632483fd09053a9e29c8d4d80ea3532752c72d09053a8e241810d1d430c943964e9f9ce616e274ec4f31cc93a6e0e88d4a9d33012c0314e978072137c74ace8700f136961bc8da501153a4e105803f01093a4629c8e2a9d1f07a403d45e38192178c06543b18762141c1ba4e8d807207a4745c4e51d1301ec743cda706c53a16362807a9d0714f429d85b89d030de410885030ae539fe70385b90a7a0e8a73ec4db06c539ee1c787549cf30d541d14e3f876238fa73bc40907a539d60e480649b8f01146e3470f876e1c3a739c0b307a539c601481a681a70de46d28d3e819b034c00a80cc9cdf374c70c8dca9cdb001c3754e6b806207447218e2d1b95154627484ef06ce381c2418551074539a622f85b89ccf155c6eac6490c6e381c6ea85b89cc7398c03c4e658a7207fc2ac4e638d8e1af4031470f828e022a29bc70f0a6d398632185569cbf186c2ab4e5d8d8601fa72dc04709e60dc272cc3f306d119d635586a90c0e19d272bc6910ca9373e1d88dce9cab0e542ac4e5387ea0dc2728c5390ab1393e29e853b07e70f8c1f985b89c9b112c07f4e4b888a11c2724c6cd00f1391e36180789c7f139471f4e458e4a1c62721c4e506c539060c283629c7f0d8c28387190e4a0de271ec5db0ca938ee01e80d08f170e1c3c54e398cca127a71bc0e101ca00ba71acd3b01151b7636e86d5011538960208e249a9b0f046a64e338422023270ace2d06c5381606585e1033e0a846bb4df38a4a01926f8c179005d37a622580fc871b0e34239478989da13d42dc46af8d5e1e226e7c50706f136ce05881089b3f00c403c4d57808a389269ac04b011534a61de83808efb012c046477b877e016c04d4779894a1dde309832705751dd60a3875d0ee30014045476f805203223b6c3931aad1d9603587648d6300e4358476b86a238123b0c3c51c291d7e2f58d9e8ebb01bc6d9466187761d721b0c35106c10d961a8836486bf0d441af436386a20d8a201c5eb080517d62f58d348bcb17942fa44058bd610122f3c5e70cc103e603780f881ff01bc07f40fd80de03f21bac35306e90de61a9837881f701bc07d408f80da023a12dc24904b502260368088811701b4045437786a60dda3adc30d1a5101e6035807880fb01ac03e407f80d601fa396c2531bd11c5e6f983a71be1130e1e084c28e171c5c385470f8eea1cb2357c7750d5d1b7e38786de8daf1c3c36b438f8ef20e3a374c7790dd11d063ad87408eaf1df43b547038efa1c0a3a9c77d0ef51c363ab870c801f1dc400747298ee21ca2380c7770e01) (ReplayFast.packedGroup 6 0x3c0f281ff202a276c376818d1375278622b8e2a801f41246d68247001e35b44f0904f13ee14e41de88d71ca23e3c32484eb1c0e3a4403a89a0a09f16044f2504b9b820d8a6b6c9db209626ea007cdad00720d44036824f049a01541d9800f1e461b4c088808b027635b44d0504b89ca00e40f9904b00f536b6127824b022604f47b88dad01f1412682489eca09b193c81c4e8f9d1e07a4825c6cb0dda4112248c44509213de62b384949b47368c24a44af895e3de2130c0f504c10b8e0f682e2831b00e4126824909ca07cc0c6504993ca411e0908f710d8a411a7b9c11b1ee636b472650478e6a407a726c24f04963932791c24f049a00e47918f709b2b36542b74fff81623ffc0174d2b899e34aa7fdc0431ff541161268249006e0632718cf891c623dc2821c3510ec941060208084a07f04ac6b64187849a092401b818685c7092c124811f05c540f622a8ef285c70cd41714fa3809e3e8a81dc3a71fc13b8e2288ee2a073115c0988482a06f02ec0175035875212b41e350238752408a6facdf11be940ce0258eaea06311142394f4d83e21daa6f2c3591bc93a8e09a80b108ae3a8c7a6502f84161572816c1271e2540ae0038188a053016c330502786a611141d78700a04b12641354e53808a394a7ddc4710752356c7dd4f37875a3cdc7995023896a0f1a810c0b1021d407e1d68f329e1300f404245779e121c8a2b8c577072a15c280ec0b1020d37c61ab805f1be1406e30186288a93171430185490c4d17362e6825c960301d40388afb96022bea80cc48b1fa1405e2358fbea02b1b2c03d4f3d8b92097271ac29d1b6b17746bb4c0b98163cf458947cb83ee3042149c5c3052511ee23d8656864701d41914673865619ca3c2c3ad1c6a367a2f3c7850bcd127e17b82fb0f95056603a807302b20e7c1cb8db50d3e1a5424f4ecf8062012c7678064a027136c74a50118a4a3a52807c31f06913a0615185d71aed1f3e1d98e8086070c0c24147cb8f961f3a1d0c3a103fe156a806c26b0add402e322855a86470c8c6b547598c9e156a36bc6d70eb1402601b8e8ea00f19342dc50058156035407d50038a1a0a227c9c3b71f25081e01f8206a00305340588ed0840f081c0424fcd881a3f32034c06908e50146028814101153d067a080629c1300447044fff803e13ec1c14e9b80663a6a7fec4cf0a1d085618782149de3013c7788d4a9ff7099c0d14ff982523c4a7fbcd5d00f93d6627884eb0b711b961d38f58862b092c18a86e49feb05144694ff3878a016c28483829fe300d439a87330e6e1c6c39286bd1e3a0d8a7bbc3b31eed3fbe27884eb1c0d3fb629c8f631c2e0e8a740c0551a761c94740808c9fd7112c08b80fa9fd3048c25884451c393f9e08f807e9fcb00d41b04f8980720d827bbc7251a7601547bb808b08023e227f1c04b1cd53f8602783789c6304447184fdf824239262398e490ea13f7605c83d28cc30d5c1c386609fb736b403c4fd980b63f5e1ab86609fab19142af4fd388a23cba7e8c0d90be90f7e23485c707bd0a4e14985e49d6301747584f55825e3d527e7c28503c13f3622883bb093d3f2e08c87749f9301041b84fc780960eb47a2cf4500c53f1602780629f87139474a4fc18052005c0674b2980862ca40d54fbf87920f727dec31f1f693eee39c83c69c570d5c71546cf80960eb469a86cf1f453ee60898f708703016c1df83809f6f036439f4fb5854e0d227d9c38706d13ec6120834a9d5b043475681089f5f1b1c38e8fad8076390a7d5c043019e00a40d44fa987663dda7d3c3ad078d3e4e0a38d3491c707cc03f48df826e033246cc8d916d6137c5b948d989ca13845cb48bb8f12011c1b848b99f2622ec28e88b891af07fc7b348d380963d04032415d84a2095c0ae48d191a2238c46b82c311bd234646888d9059e234a468c2c905ae23427d2c48b0e7d037e01a8e151f45036e06f80db005d3e8e01a80629f4300e403d4f9f875a023271dc25104ae38ea4e1c0350066270a7cec64709091dd669c8d3b076e1dd27cdc4df06c538b67168d4a9d2b00e474a40e381c600ba7ccc50907093e5e1ce83930be217bc2bc4089809602227cac5c905be097431786b50f053e4e294851f125536c601c8db106c13e461ce83931f1f17c42f7856e9f1b012c0324f8b80ba0e0a69bc04301911ac61a886b08ebb34dc3ae4f118086033406582511e2122de45b85250a52249a45bc8bb0a4622da71ac04b1c6a1b0a7c4c13b09413e1e08d844b01f53e1622584729f0711141d4838e9f031b1c362871d0e6a0d841e383d5095612127bfc05506f13df6228840d1c713dee01c8f469ef3197c24a4f7780aa0dda23ac74f08e9098613080c89eeb013c1bb4f7382363dc601c807883b706dc0ed4f6f88ba042a0dec02f1b8a06f414446098c12182c1d14ee7808a3b9a7b6c3190bcd3dae008801f03553da617c8348852f171c14b82d704b93d9e29c855a9ecb181c1354de1888a378278ac06d028e113c78a808a9ec711441e083a29ec300dc0fb807a9a6319946984f5f83fa0212795c1211e563cca797c4c71e5d3d76296861b0ab53d6e1e98e8285df0e54177849f065a19ba755c5391d560e8a224c6bd0891111e0278445088d3bde77b8db29eb3013c01a83510d761c9c39a806306ee0f1c07784b502da01e43b286c70e7e))) (q (ReplayFast.packedGroup 6 0xd6c0bd802ea0e70944067444d8a6a1134380507182263b1a837c29d051141b6212838485cb0ed41724e2d806a35840e98e2ca0d70f547f25069880204ec248506784c6033278ec3ab15bd0476312811d08e5351602780351e39163e831858f18b5081e099820687af0f641eb8d449f57018c03280ed03923eaa825c3e5209537d60218df4a0cb08442b850638b1a4172830c5971519417e09f844f092941762cb8c60a0b714341c250538162056a825c0b3080d1d267d68c14862b0c543a45001a0021aea2b5c3570ad5411608a8176a007016c2068384a0031c6c7d646198cd218622b5c56b1ec53fc6068802903553b4e0938ed29ee7163458f4f5580de0bca785c17301523c2a791c65d0af13b561288255035137066e08fac9d9704a408646a58cba1a92751c0dd051137e609f8df88fa71f4c1494e758052068a46fc26711bd37e608a8df882ab0554738c2210ef537d6039812b207e02c40688149029a37d24d6c3bf135911c622584708607383409384571ea60c0c7514471822e11c26a8cd51098e18cc31f8d991ea9382611081551a59373e19c84b702e902d605a810e9b4f115c2414d6d8162049c0654d37816204a469b4d51825e131c66142e580de0b92699c45d20413476093901c8c9b330c23f864d1c0d330e240848507de381a5eec11f02e9077e22b81de93ff115c76a49f7897a27c619b81748343068476549ed802a39c24f2c1d704c606924edc0491cea38224eac1f31821271e81081389377112c08d8472935f0e742ad49ad8be217cc02d83849357044408f8bdd1e26330a4d0c07f1b4e0d824a3c4ad09722b820a9c2030c9e157a079c05702a6103c05780f301d524060908e4a91fb155c1ce847c8e1b0e9c2a9c04f1fe10e961e1821f0a7237aa184d04b20450bce1d482e5889e1c02171c04f1b9d092e239838b078d091e12882530611063612b82530219038607080dd1a6d03e625a8d1c801f414c07c818d001d03fe25983c6801f003c0f2803900f61b2c38680f9049609244ed89e501fe186c08f82e481ff003c4ed80ff073a079401c807b0d961bb417989bb208a136c2ab40ff801e079401c807b0d9609246d883d50d8a1cd438682e300e6092c07f861b0c6e19242a982e5048e04441e384ab08fd03fe00781e5007201ec36586ed05e626ec82286c50e6a03fc6d84247848e0e941d383a306ae251c6f240ff87aa11f425580fe85e707fc4ea40ff89b60f1c1d585570a7227da07cc2e30c9e003c0f2803900f61b0c69c824f049609244f289011342044c07c80ff07161b1439a8f81078e0c0417982fd02d623f2480d03911ff0f546d842e391fe063447f800f0412165c17189c691ff24044ea800f03ca00e403d89ed06a201ac126824f0d861ab402486c50e6a26ac47f89e493570f0c0a78235013526960908e94933b02c4094804304ce03424cac4611cd124064d08f7313d923fe81a89f0801f003c453c077014d20ae1ce855c83bf01cc81f812b2001003e00781df132903e6127824b0072044c7ed80f8872b0e542ae47df8bc235da28ac59f0b5a13f20efc1df1ad90d061f08482855717cc073828883bf077c10f85391c460aac696877b00b2360c73242ab8a720f1410f85751f1e077c0398229048e092c19682ab0682091428a84db09e213ac74a89ff023e381c7b38e9107463c3439687e88a2b157c0d2869513590d0629c83c5043e15d419680911c4601cc123824b0492075c6978515029235ac732819b0fbe0672155c539078a087c2ba832d1f1e388c0ef8759055609141a09003201e235a155c5390eb20f1410f8575065a024409d8f8f1c46077c039824703ae34bc28a90030292403c4d5855f06ae06720efcd6d135e0d4403585391c4626740ef8d2d003a012402c805b1e46360c0888113023e3d5c08489a483bf267429c83c5135e15d4711824b04920d7419681df0ab2133c27e859f0ba6178415d89010a52229a0efc2430376077c14f82ab1ece0cb412582490e5a34cc47e882b02e223fa4cec5391c4626bc1a8806b0eb22674696804900b2016c7918d831eae35424cec5390eb20f144d785751f1e388c196899d048a0d048019059a01e3d9a801c13b048e053c0a990031355267629c83c5135e15d41968e23048606ec0ef8275053e26740ad900f06170c1c080830aa01f19147b2499d8a72053c4ce49af843e35b24d6c097048a0a7480749ab849e092c01c905900f21b0c3628d390e6a03e44d789ad209226aa6a8d059022236ca4cec1c90ab2136c4ce49ff823e04844ff499d9aa226740898e949aa300e46a850598242044c4d74d51849a09246a8818aa0af176427e50559b8240d2829c00f1329414630d855ea09f099c0d24f15876e3c5236ec1170db9405e2e790169feb0edc7fa5049874e3cca793c0311e4d38167028fc89c7f00ec71f4efb87763bea2b5c3bb0ad53f9e0188fe69ed30a747b441db855a076a7bfc3b31efd3e661de8f98880f1164203501587860554195809a9c6b0bec71a4e8f80820daa6a4c3950ab5003e00780391d1e40540f2820900f61b2c376824d13aa35244dd5015801e412432790150ab53a3e8248e8f202b14e46b64e8f801e36b632782030ab535b682789f685c7139401c8e8e801f003c0c6c9db00720632007c00f13a906360f6807b0d961c34171400f8072) (q (ReplayFast.packedGroup 6 0x94c06689ff00e609e413e83070ed616d410f877b02b6114474889f48b6b27cc02d85b504f63bea183c27b04f209bc13e8970819b16d413d861f019a26044c28987060e016c77d8765874a164c4c64307929225ec87b8f2d2091033630f80cd12b628345088a0909763d243628735060e42bc501430780b616d413d8efb074a164c50a40cd8c3e01cc12a8257019a257c7508f7b12ba1b1c1ab805b0e3a00bc0218fad12a103361a88979097604847508f7b1e961d9436386c907160eac1ea871d1bb6356c23989e30c3601cc12a825104ae0d5c02d802f008627f410f877b027605cc0ba80ed066203341838fad13990c1e129825121a204e418382031f5a27424fec5b504f63bec51d49798b6a09ec5188a3312f243cc50d4979874a164c51c461f8af6187c504876b1301187e12984bb21f6256c506897914263d2486881210d9226a46ad844b1376187c30d8625142a27f41a18665098a1a9a87dc27b04f209bc13e876b12e143e604e89d6a1e7016c77d4a3593ae43cc04e90f8943728d45148a1aa1f3268c4aa827b04f209bc13e89711b77044c6dd8d9ea1e725544eb90f313de0ea413d827904de09f47a5809d12e143de4bd8987145240ec4c4850321eb087c1e285390ae543ce12989fe9b7736ec81150eb825e43aa878c1351c7543be22e810ea1db172480d50eb88ae06325f5c11317d50b9608982e4a0db41b41c146bf8d7e019a765c05b077e26b40ea81d721d50b9669c82e5001a3b1a15bc0b1056e3b2a357c1230d5d43ae76b90d2a1cf08d43bd4fff877e0e1c02d804506ae01cc7ff50e587aa267286ac40921753f0675b8fc09453160451450918e363fc2514ca291529078e0f18ffd09f6069a514c09d1451379e0398de69c7f02c409c4a298b0238fc5148c771ca613cc7788c1094532c6487590d5145242446474a29808a04dc0ae857b1452439487350d5963231ac08f803121aa01e2875ce3f18ed43a62798e52a1cf3bc461f476f8062099c021804f035a018c0e480ed0ede3fea872c267026e19c41fd8d57019a13b4219864c9c7f02742c090e506ba43ac8768e3f212243a271fc35d0ed6439c71f50eb809e07ec8758b18a1cb16048724e3f9c7e30fa872cc6b1632047c87250e78406193c85890e6a1db38fc58650eb9c8a099c01a836306c23fc426d83d502223eac70c8f70a1d338fc61d50e78e4e0b8a6f3c3c308a213046e88de6a1cb43547b84de788a20fc48258ee30c92379a871c03500f61b1437250e1868a1aaa85dc0b92175437e0a7809aa1230b8c8488f4886cb0d9436350dd8172101a47ec4c70c8623f47a88556a1b7136c47e50d987da131c3218f2f11fa40f6229903ca1af190c2af50d58d861c9417150d38472026a71fd0d31c7e2a52869cef1156d43460a78d32a19f02c476550cd8896045c30f4ef1806607447784e459c8a0b8a71fc04f1c7d432e03d86c70d7a3a6a357c62508ed0cce19986ae98cf046447142f3889e04fc089806b076a3f6c03c800d0d861cbc17985630929238e01b88e28a8713442a1859f09f1303660681f7162925ce63381f3181925c64b989710511415e1ad839b0ab6415c2ac43658e3a0d92864c59316b1427e090909ea18f17cc21e4bcf822604845e750b180721c6c8584ea19d4241224d5c1211355401e1f88f2e8c7718ec80340f9897603e2862c4bd1a0935fe2d38d7e9fe3099c7f850c38242044c53950c187e235a285fc6d10da61c6c35e8df306c53fc60218ff0a17b3c6c08643018602033a85dc3e107a542e603b809ea16f164c57250b58b2631ca6cdc4511b353fae0eb81d505111dc609e87711fd5331608f812119893fc61b1836109b60f547f84f9d87e23e72859c2eb021d42c61b184db0abd27564ea8c6aa15f0e9c1e341bd837a070414450ad951e07cc53e422784e6089a850c55f135e4284240494788160f4a113c271044d12ce4a38ad509662b6a74fc3fd090618dc74f50ab8c463782854c4bf1b7d429e0a58288a14b080c7ea50a3873a120a850c1112025427e0898bfaa13b04f47f5509b85e20342828d05104953d060b2816d1e814266327855ca12f051478150658a06419284ac3210ae9424e08f8c6a9dab086476a507384ae41ca837c13b020d413e0948db29dab08741444ea19b763dea74bc36306c2136c1ea804303f6099c09b8ff09bef047c0908ab09b4f010c76a801f00ae37da6b4d03f13fe3a846d34d3784a241ba3b5c58d152a358439186c10b1a15141ae8e970ed604440f281f918d6044c3e58d690392019c0768d371799389e02d81d50a1a389a6b4c04304ce413c7fd802902f635a406850918e4a1b0a371c6e300f1423e0588ddea11b0d0c122508b875a1cd439987370d8a34ec35e8d9f1a6a058474c508988c60e8a843c1fb04893d060258f40a10b17bc2b850838052005c068504f83f6413a744c4db1d1142062f685ef0d5141fe7588fd6a0fb046c7674f1987aa3c62838c21d0cce15c2709c6c50e3638c2701c3571c5615d47b184551c0536661f78d989b9f044c09f8dce8c3f187c7094f0ba0e204fc78549a1807211f424083d50222268269bc2671a6d369e0958da6a06312c4818507b825612127cec1371f39414e0579052a0f30fc424242ed86360bb43964ddf8086377a83bce1b0ef53f6e0898fdb20e105de19c8176a0eb) (ReplayFast.packedGroup 6 0x8cc0e08e1f03720d54419c55b09ed129e0fc8625094d123e2478983024625da247c121023e2802246c31b091a36cc6b5448d87260e6473144898912123443c848f110d1236246848b10fd122641a8833091220ea42ac0590371214e2cf82ba90a3214c42a846910a1196e0bc865a9e3706843ef41b9818640da0dac1b9036908960db809704493c26018908a9e0f15041d14ef7936e1d42768c145088a0eb425d86d10eaa3de40474ecd829e1dea743c64318e5380601a8e871ba5354e7a481211c012c261d687190e3a34ec39287371e063ea424583c6954f065c58441b5836a00ba336c1c50341183e307866c950f01cc1e28d528ec7190c24245b38b6630840e98a868b6707340e88aa689af16cc2d68462871b1d343b1838c82ff00b40bf85b30b5a135c84448cd8a3e2332465c5290a3a148c4654d4582663512731cd6b057602c42308a1283b309fc13881d89c83051c4694e3b875a1dc480f406980d2407a718cf031e7242ba3bcc45d1a66413c3bc4e058a720f0473c44498e361122179c4b500720bca181c3f1060515461c9855093af013c4eb4dff9eee37ae1ce87ce91c73ebc4714dd987de3b8a6e2c2211a5935161068f088e2b40047c645498d0e0b2419d87150a912c2614f8db48c5718ac2cc862e9477408c79c8eae9473074c0e68a80831b01d40c64a35859e43b24b8c1e912e128ce1aa905693c301d44f04a31824e38124f9c4eb13e5287e0588ef69437114c85d4a1588be4352509c0751da115461aa85508db301bc36c46e59d421b92508c60f0745283669d854e941311740a7894a81a7015433283c10aea15bc108850301a5280e1db806d1a761c040048eae93fb07940f747718e6a1dc4399474f86c61d3c23949f58a3e40ea4f9c17b12c314244b049ef8976048482849e392a2438a4efc09d0b1d277601a86bd0e3a39047c649d7874e3d124e8c20b0ab1088e6ca8222939b15bc6ca8e168cdf0ce4639432b865619ba4e3c1e903e231124a2c68d1289245633d867f0cf22452112c32904492516343894486cb00e41b2807e938731f42708b089383137c2728b10937b115c095847e936f1b347a342b788c20ada4bdc97b207126d63218dfe93633f248208555090512064d784809353271c7b747718db634ec3b849a787d60f4a252c14f0949268e22c845b073a0f043328f670ab215bc31e8f06932f13141a549938c8a3d9a4c4c0351a8a0d8a4c3c11b1b3d26163c18626930300c403f44d5837e1354289454f827a3c0a253c07d0d961b242538d5b071b0e342a7497b826e02c484d89fe92f335242ba497183e631524b1c04304ce06aa4b0c53b09b1257e8008d5492bb0d547b1495b8c863d9a4aac11b00f125461d38f4a92970f046ec4177897a05da4a4c03f1ebd234602d83bf0705219636d80fa905b09ec13781e1105921860e88f8c8efb0eb43be485b878237aa416c25504a200fc10581a28b6b14e47b144a184f609bc12a882c859b012c04682798da61af46aa40cd8096355204ac0cd012a375a0f7c0391d2a01ec0888f80812b03342da809510b60834166418d84a6095c083818d01220e646e24095819a08a405285b500e2095412b803d010a09e40178095012226f40f785b5019a216c038825504ae021413c802f0092016c4aa89c30396019435d86b90d7a1c6c392873713be278c1d38f7506c6408c1e3840109b627cc2558f57094109e6137827b019a08a42da81d912aa09e409989bd03ce277213cc7b9039604cc114827904de0d1c4e083350f8d216e06682290b1d16d6066822904f609bc12a8251007e16d4114820b0b1d20b612885b583c2068a0f7c1ef026616d22d8c133208107be4ee80cd10b608a413c826f068e27d40f785b1010616d2413c82702d205844314827905a059441345b18b621694129825111a209f432c485b90b60334166c22904f209bc1a3827b137a27740f3833503b207341298251113a020c166485b8082082c4b045b587ea38ea13ec3fb21e103364eb80cd12ba09f44cb430787ea3a3a13ed0b912c634ec2da8307075a09f44af804b12a234d213ec307013e16d442d8127060e027c038827b04fa252c4ad89a906aa01044a4485b92e226c44a5885b12b626a242dc9b1136e16c42d2825304a2410410082410cb2269c312812310c2216c161886492c716d404f83070e66258c4b8901f1361258e80f8127136116d604f830721d6268a183c3070b1a16d22a3c3ad027a34d4368874d009601b425d811708961b74239800d0a8e0e3a2daca331e76258a183c307007a16d2123c137048d25764ae80cd013d25c613c827d04a6095c0838f1b0319258612a825109e606aa4aec9d7019a094c12b820512aa265c4ae89a321d627bc79b812720dd257679d8f5313dd2546757813b12a1256e25d80351326407c7e3803d0e6a03b438d906b20e525461298257136243bc51849499b8a3b9c030476580823ba22dac13502b9033687c85b50199187e022802e8b6b255413c826f04fa0d5403980451b8a01242da827b12e116d6022825104ae00c41fa80cf01a203b40888e62848f193c12340cda1f228d44eb89df04a603344ff85b50c3e26144bd8a29131216343b289868c3f11944a48961143e187c4da494988a225544f18465074e1b94362871b0e1a38c425583c68c3f044c76686e48b6b)))) (q (q (ReplayFast.packedGroup 6 0x6d417b87ad0f9a061413385bf066203b4341854b097a3142341c6831aa629f2341c54b1621170647a88e911ba23cc47788ed0c0617047df86830c521d043c048318186005c17b82f9010a029a40fcc1303ee326a0dac88503691eb6428881f0f5a23c240fc46f08da239a3e6c81f0f9a11b42348840903f230c464846b109907ae4e38b4903d62c3a3efd0cf056e39a23e6c85d10891eb623588ea8f570e7c1cc802e8f53303463e41d9802e1a7c1508433086a094413384c7116e367419e8d2f03b11a7e00b82f905f6031424245bf802e0bec17b855e8a4f35140534521948a074458341b5911621d42348880802f0a840da801704fe0d1a244c2d3203510863d487ab005d005e00b81b5014d040e219836a802f030408181b5018a0d2c00b869d0841005e0818017036a0d2c7a98521018a131c2428aa70911148608181b5018a0a8425588670909128e42385231095122644185291089040e08185dd01820a846da8e930cae1a746f681b5103e02ec00b884f05061eb443c80c504a221240e3c51310a61442081c0c5109e030400b831f10f206d46b38103086e10d421384a30912071c64c4103818a148426d87cd0866109408184890a4e21dc41c889110fa172c3ef45278b7e149c4208831109a1f7c421452181860a8406288710d3e09a474988370a4236243e645218a4221ba41bc2a1018a10cc2128489106e3c040424837911220dc43a888b020621ec2de87df88d23eda34fc0c505421f7c43a888b108e1f342d984330d3d20ee25884b5191d1f363e6886a903f0a840f0469f88d2040e44188810a4e211200bc84f063e040c088901d002d076641d881e802f044444380710d3e0e6c0ec80850022005c0dc41d990d206d4150884f1e0222341a586a10866076445b469f854206d4434834b0d3e221c44a886d1e02155c263887e90db156c4364895836a221c2a2886c911b0a8478081b510d20d2c3508197086622da434c111109e0c7c081901d10d2221e4438115023e2be2443cb1302262f1a43fc87f024631c2442c88508d611b449a4885926211bc49c487f98e204545fd48719f923c04820486990d221e40da81110696163c7498e810d4521b64ef80a490d304440da82a110cf36d4749858e90bb230423788c8909f0a840da83468f5b06d4150831d068d1e6618f815a8ca7017c1de905a83c71a040f1460b82f2069a247c70518d51086350848486fb17b42f786a2867f078c3428679110d078e448868b1109071e433887108d221a20dacd7b036a071c2eb80c30bda09446c28d6502f20cfc7f58241034e040c21b8427086a030434e8699018a121405d837d099e078c0e0835509ed0df611d82411fd635bc02c88cb0fd6128c04f8e930f320df4438885d05a2213a1bece0b08420df443644219c160df428f88b486fb048c08a84b517f1071e210823b0482090c0da8103018a094405d80c104d2182c329837d1092123c0e38388891f41042478afa838f030c3058243018203140da824104761084134865306fa212458080bb091a13dc6f685a9032a1094219810304a237c40e3887f10f2359418f8d1d09461eb428e879910da03e470547999e4231c21bec2690176030c12885f106fa36240d3817909aa13ec43c885286fb02ec0618355070e13546bd81a706fa00ba329c0c3018a22dc45c84cf06d613da305c1b504d2030405d80c3084209041218103018a09444ff8f530f32182c45b86711b11182e12880c5020606d41218421018602ec060826913fe09047a987990be210cc242847f073e0e6430581c11aca194a3ccc8b9109210cc24287991bba21fa3ccc60b08a2194c19f815b0f321eb63d6851f112e059446347ad9136059449d47998a5214744628165112910861208243036a03141288e5b018602ec0608085084221fc45c4421836a090c12080c30f321eb427580c104d2031412885f11c0e11fc2108e9e8f5b12340d38e5109f51e6612181b5018a094406180bb0182223445b879903c622e23cccb010f31078e0da84eb018209040618085017608ec08187ad1b06078c0e0839902191eb64678df10a211e663d685290f31233e2868539077a21e42ba41e3847609040f18d830a7209fc0e28fb510b6056c696809e911b09040428e5b10fd212644685290a3a2122446c84b0a3e2232466c55b135e3d6a465c31f02ad21fe11d8d7b0712027c6f889ad0ef635947de486d927a0b4c486448f891e3b0c0864521907e148443648798bde0c8469b41578fd6055a1bec4cf03820df42894853877a15d41ce8e771bf520ee28c85231255196e26d85230cb520d63b58c708f9b20fc293886e836b35ec1508d770b423a043ef81b504861f3240fc9270a3a24923e6c48d0a260d5c45b837d1dca06e20dac2a1018202ec0618e351d021f7c08187cd036a070424647eba17a041a0e0c1bf03811f36121839b0aae0904042865b0a461fac3e6881f05a2302a32dc7c10a4a2072081c2a10636040c4298d76891b232c46788cd1285071e150825106ae3ac40dc41c1838a06e2081c31b05420d1c06082bb1afe040c02c8949013d040e0e08d8705420c6c15d8d7f068e03042468d6b0206030c6f882510b4e3fac30a85ad0eee196c0dc81c7072215d42874233898a1a8a0e0c2a106360aec6bf859f04a20d1c2d38feb0c2a16b4396865b1b0e) (q (ReplayFast.packedGroup 6 0x175448d81830ba224bc2eb89050ba624a414682d70b99060e06e8427123a0f242e8892f086a248c23485f90ba624a42eb89050b7616942f686f50df61ad438387410f06405c1ed887303b6060c47c81c30b8224b428d88be83b717dc2eb89050ba224bc18f8325121e242c0ed8a34830717dc2e989290bae24142e8892f0306243c16b81db09be18aa0c1cfbd05820bac0c140c384b623e42eb89050492174c494892f0b8e20bc148825d0dea1bec35a87430e821e0c06181af083e248c23483df0b32137c31641af905e171c1ea880d1022247421d85eb0792035c2fa84051f7e12ac26683af088a39ec24a40c38e86175c4828291049216844388169125a248c20f891d0bd61d7c0618373035e144a157c0d501b220bc213891c84b70c7415486290ba6096c45f82370699096e292892883b70abc21a8d8112461a244974101820222620c1c2b3121506061a1867705821a8434e8923125e172417e88e50a9a1c2c17b88f910e60bac48586030c4e1dfc37c825b0302060c0ed88be85fb172416082fd05d221cc485846d09121dfc37c8f3c8e171724160854d05ee21cc175890b0566180c385898485ef11b47ca429d853a0bdc1a3487b848622fa242c3ed09091f4e3e9825c90ef3b1404d48718bd221c243ac59f0c5121c60d980c2838717c40e1828890df15bc0e1857490db22d428f891e8eb3199471c84230d511b5e26a851306b600ba2b1c445075a01b425d8ed11f0615942b1808f0dae12521cac4fd0729183e29c83c51f1e37947038a868b8306dc30743fd8c9e0ff21f4cd5707d21e22241c4550c12120a1fec75907fa1702326c267210621922f9c4db21490f86661864d07c218ea1bfc5f30be20dfa415d03d10550c0613a827102bd032e18080ca90d701141fd897a90d33c14702486787121f22432c20912c52176318863d1bc9215631c864b1bc9214e01a8f0e90a30eb43928988909f00f4093874f90960292096c12d040241022e2c55b0ab2186c26d874e8b3b00e432787590aae079474444cd8b8a1804266859c81170eb40458f39203d21363a6838f1eba11ca425c2050109212622e8108908f00d4422c04f13ea0192421c4ad088a3eea39ccd5b0e7240d2420c3c51bf6388241cc3c10e3237ac40f48378162049c01e844890632194368481f8e321c747bb8737095642ba1f4c0b3008604dc13383e901a10ff61ce83fd1db1200e02589dd0da63e7a3efc0351c2a3e323d6c05f0a1a0e0a3ccca8708aa114c7798e248e63082c7a946b789b6398234fc5391b591a0e01b90ca8c83189472442df85be16ba314c2a90bf9183e1948ea28b3316642cd83dc820304046dc40e381d2038a2d7c5c704ba1bec35a87410f060f742cd862889ff183c6c9855a89a7186c724449d83a23fd2237c52f07721cc2235c04b1e2910a62628640869f1474401433f8d7a136c1ea8faa84a724544a2891883c700c403d81d99c3206b20c2c25304a222a416788ac820702544f340df84223e7a062c49d065a039c13585af082d030e18b80d50d6d02ee02580de802f005c17c82f7030a099c05d81d9014d02ee05d801706861a7c64f80170176030c1a1833101da031425d8c96818b354c54f40bb818608ec00b833d01761a7c081834f05f20b9c17d8d7b018a134c5e781e2818b17c42f78571067e048408989b30fd626b434140c3802e0d0c13380c50d3e040c1a781850bc20bdc17c82fb018616a42f784ff1306263c25e846b03c5030e00b80c305ee0be4042842888d720c4235846f126510a600b833d04a20bec17c82f7030a17841a7810301860314133881f106e35ec269823b03c61eb469b869f0852352404f805901361e648258e830ab5134e69b80bb030a178400b82f905ce094486787df0fd60e642698854906f0d0c0428b22903f005c34f80c305f20bdc40f48318d0219ec4a0481f810a2c6a3e6c11317fd1a7e081869e891b21bc294883e83c712340f18882891b1a2c342889082070614081819b09191a0e51b8a291439127e22e90ce8853127c0908d90820710a40c285e1002e1a0c26780c304ce040c27e468388660d3c45c45c1a1461d622dfc0870149152e18e823b06990dae1b584fc89ff351482084fe89cf2fac59c434f802e061421b80c304ce031421380bb05f617842f682f704a223341b5834e893f207c58d41eb864209aa0eccd4520820d3a0e0c3210d320d320dac53912f10616062801705ee0be4061808503b2061400b826705f20bec24681c1036a10d445b41c18186005c133818506de07042df89c30b7e070400b82671381076600b80c3038207642df82f705f21f3424f801704ce07040ec85bf05ee139c4ef848d161e29342a58b2503d6072c450454b86862d342c88b3e89cf005c0ec80a50686152a24fc18501860dbc00b8267038207642df82f705f202145a48b2d09ce2c3a235c93f08d624da0e0c01704ce0704246c24303b907060c288b7002e229c1a18d84830b10dc00b883101860cf41a18425086607642df82f705ce0bec160824304ce06143418d37106e170424681c11891123616082fb05ce0bdc21984250b8213842198d210383127c246865b038120de00b81d90686152c00b826703b216fc17b82f9103e1f360428b488d0717c4246454b993e16446474185802e090c1a182f705f2021400b82fb05f2) (ReplayFast.packedGroup 6 0x2d1c25d904907ee1cd46f2874d056e2c0c0c18f3e8637031409b80c506b60d641038315131e263431d83991b850c5618a829703ca23fa18ac01900560314065829703ca3e8416b80390d8e1af40768fc5153d0bf61aa8ce50b1a335a17cc51d0a3e1f0217bc5290f7d0b860ec8fe6818b031485c82df840e2c8a062c2df018a31cc08f82e10b2e3192170c1e500fa1b0c392839b06aa0e441ab82e1199a2b04514903b19ce140c71042e180fa1b1c38e803906c61dac26d807d0d8a1cd43648d5b07360d5c17084bb1d42092c72f8d0085c3025417b89e312da0b8217bc39b06b6009c1c88357144e34047338cf685c30e6c1ad802707222b947338ada818b081c16f839b06aa00841c88357166a2cf41d382e11452294c5ac8035043e3ec404d8e210aea140c062903b0e4e1cac394871b0d821cdc7f283631f4642bc79990230b9603bc0b8873f0fe50b8610380a685bf081c5a390b918e607941038b4706aa335c01c811f00fe1b1c35e871d014e0d5466b8207168e00e45168a2f06ae33c41cd83990032009c1c8802b14522b4c68b804f06c20d8c3b58063043e0f5426d8d1501da033c2ab8eab1e2e17743284207840e325a16cc6d108921b4a163c7bd0a522072103c3550032165c63282071096081404e82c715822e647a9812719ba3cec5f442c78b2e3194103809d040a0d5c16c8ba514ca00d4163871d0e6e41247a98bac85b30d5c1d682d9159a00d416387190e461c7469d86c10e6e34d474c8169078d0b661d6859718ca081c102801910960b6416380351ea6049c56d8a7b0ee2412216cc05514760e641c887190e461c7440f8d3b0d821cdc5708f03215e05a47d142c78b2e3194103820507360d8c26d8558840f165c6328355013a0b1c4a48207026a049c16c4207840e31cc2cb8c65058e252404e835705c20b7c17b8127203e1cdc35e87350e361ccc1d6877117e2214453d42f7897604445d88ba51c224124093873516c61d347c242e18b2e3194163813512910b7e2c68d20840f081c163c59718ca006416382dd840204cc04242d999ca2b045cc8cdd0a8e2fa2163cc7305ee0d5c163835510cd0b3e20e84a8858f0b1c2cb8c6507360e4411a80830eee15d4167879d0f62159c16c8d26859f165c632823504820b1c3bb82cf07220e6c2ba809d06ae05bc0b182d91a0238c45d842d98afa32aa167c391073615d43eb87fb0ace32aa163cc730b2e319404e839900560b3c16c8083021a0b7416387a7022a2f52163c2c705920b0c3d7879f1b6a1e1c150879702ce1e3216ec02b073204341ab87e70f4604540b7816317e238c45b142d98032021416e87c50fce0b6416f87ee85bb0064042831501820be416e82fd05c20c6c16282c90fa90c6e3e382d10ff10b7616e81670f8e0b4423d87f8862b0c543e382cb0fc10c5616282c30f850bf63d982c50f690be63c882c50f1d0b760b481670fe90b3e63980191f62090c04282dd05be0b3a16ec019010a0b7c16e87c50fde153465442dd98e60b743ea82f7995207d460c42dd85a21ee43e18e810a521f42167c2cf0f8a0b743f742cf85960b3c3ea42e18cae36d4097878685bf04d432b42878be20a0c14385ef1b910b5e1ab8c8c855f0e6c1c88f8f14790a5e1aa8c80851f0f0c039845b1e0d0a360e8871484b70fb47d9425780ea115c74840b99d5a095c05c8f5881ff0ea407f42518b263192124c86f1b0615ba0dac5f1036908f67228362838f11647ac41c39b32101a0dac5ed117106be63981ed18c9067e25e8e48832f21a41b64183969a045c58141818d0a06ba0b6c29b0b861f4a080c5d309ed030e22e83c30949005e06186290d42248c00b882f02da21cc08082f9120a0a440c041018d42248c00b882f02d2226418f869d125e040415485ed068e090c120823b117e23942a68c710abe06d46358095096a31bc83f8ffd0a3e24b2080c2c10552070c34e892f0202241416782dd1216239418d8241068d04060e1869d125e0b041548e8103060d1c18d890b05a204020c1c243038622fc11d88f905823a04128869d125e030c2f68813101e0844292851f125224b412084cf11ca0b8443980c7017a19b40e3410191ca067c0cb89290a4a22fa00bc4351246040448280c1002e21cc06e81651131040621a8923030622fc147823d0d3a060449785c90cee0a3c213842f123a246c1e4846907ba16bc16f873d059e21cc3a1890b2032040211ec23d030622fc147843512460aa42178349084e246c160891d0b9e097437d8741202e3efc439846905fe24ba11ec183117e0a3c21a8923063a0c7c18d88f91132242c0d8842f084e0abc48d891d203217ac18a41838306070e061862883070aa40c182430dfa0d1a0c1c69d125e070c2e48677086a248c213842f123a246c1e4846907ba1d043c0862f146a15340c1890a83b71a7431441c385820b7416788e5121608f418d8de2835f11a4315418385d22392061c5d7120a175448d85d1125e17dc2fc8183035e243c06182c1059e242c18d8348835f175c4828183105e0a442ea891b0492174c49485d1125e059c16b82970dea1bec35a87430e8206bc20f892308d21a242d741838baa246c0c188990ba224bc21a892308d2109c48e85bb055e3e920c1c5f70bf2175c48285d5123616ec0c181c3121e0c7c7de834d05820974147887a8387))) (q (ReplayFast.packedGroup 6 0x3220dfd04d1ad106de00b81bf038a00ba0d7c0171c2e28441354199916e360c45c418182b621da0b8c51f1efd05be0e981d118450346068842d019105b608f81f900f9040601880cb824207c2062c1450ac500b61d390af1e5a0de2015c32105521a641a44027836e15ca010ca7715ae38ec5304017852e005a00cce0b18d5005e00b87f1055a1ffc1cd8391004e0064118822f0f761f64065856f044a05ac3db4019855a1ffc00b87f10d1e031401386a70d521744409831121020d6c1ac810310ba18d42dc85ff0c1a1fa417b87e3005a0064010802b02de05c421080c10f25009e00b82ad0ffe1fc434780c521020e6c1ad802d00320d64010802b004e202c355810302da04042a285570332174c3dd8d790b720a543f485ff05920cec38987530c4e060431585c90ffa11b43f180c70841040600b82ad0ffe1fc434780c5004e1aac1ad8355020220040d785250f7506be0658519100905b60138017055a1ffc3f8868f018a1aac1cd822904621eec0cc85570b1d009e08180170fe20ab43ff868f018a1a4416382e2802f0ab400b802702da0c8434a8d4702060b8c2ed85d1088105b600b8813055a1ffc33e80c50d3a08f433e80c50d3a109a013c017055a1ffc114823b0486040c3ec87bb03620bb43f48313004e204c33e85670c0a3db43b48212804f1a5417180c50ba21a2c40440179016005c0138699101205b4121820682db202c00b802702da1f6434c880906ae0d6c2b6851d100905b614e880b002e009c34c832102da0d1c13982a5035e0d6c1ac835704ea09cc20b86650a2d05b64058017004e1a6440485bd055a0c8433b87ff07360b041068793053605b43b9855b0f921d4c2a6822d197612ec315420d9016005c01386990642083214ec80b002e009c34c82ad06420a74106c20d04790a7640580170d3210fa0b6c2c1053a05b43f1420d84860e6c6f180a70b1e08342ad4027855e009c3dd42af9016005c15686a30196066417e8804855b0abc156842790120d6c1ab851d1b422012156c2af055a109c405869b1b01109e15780cb100a186c0cc82fd8a322002157c7bb040e2024157880b002e1a5c013c0270a3e2012157c20710121a6c06282af102619fc0ed87f0858f0d6c1ab85a50bb20bf416343df8bda431a1eec6070ba2395a17bc2c30eb631ac63887110afa179a163c35b06b20bdc16385f1004e17646be402786b60d5c013850e87b700e476d42f98e4a3f8217bc2f905ed06be0d782f90f7d009e1cd8019004e00841c8802b06ae21bc36b856e85fb368417e85190a3a207216fc2751f9d0a6e14d85e483330e6c1ad835505be174c0cc8832861b0c342a4433b861a0b2419d42df86b60d5416f41af8a5206ba177c39d05dd0e66101900a869b19fc4a2434180720d8a18fc4c11b350c6e01e8d6c844b08e411241db8ba2076a175c3bd0f59005e30d801685af0e2c22342d182263c2a15fcf910ed90ae61de8e0281a70ecc06942b388a60d0212cc0872171078e02c8da683830ed42264183a1d63542086c12313ed032e1ad83571b41005e062801703c6031434080cb018a0f6c00b8183064204341a68273054a06be1ad835705f2144c410410d8452031400b81c105ae0f6c0c180cb07360904121831b0ab61f042a681af03620b0408687ed06260acc3848c930de6161410941c1819608ec00b80cb018a0f6c0c18321069a0d5c1ad856d10420a9417c410d8642184c15f82eb021906be3bb8c7105a21fb20c1c6811049005e0c180cb05520f6c00b834906420e6200bc1830862032c1ed801701960aa40e081af02660c7a0d7c0cb0552060c01083910a96027c04d88750571060e06281af086e10ac06281831b0a1a143f2418384b2006401580ce8197032c0c183dd07be006401587f10856033a1efcd8503050f7621b87f087b703141ed867b0cf2208a1edc0c507b60f7c33c80c487b719e433e88168197032c1ed83dd102e0f7e218880a87bb0f6c405843702e21e521ccc4311025032e06580c485730cb481242af8ba20abc171410d873200ac08682b90211060e0c180c487b71a1c06242fb85f6357a1a1c31d21290c7e00c824101090c6e34087d08573126415c42c78cb60b1a18ac32d1ae10bf6410852310350bde17b882085c717bc3038de485bf174c27e42d78fb61a043ee42af84de16942fe423d9012081e29487ba83c7078c40a8681102d078e342868b104506be3ff86851015060e06587f90d021fda065c68d0d0e208a062c3551902081c0658a53006a060c5ab898f131a0d5c16b80c507360d641c885590ab628cc26d8f590c0e092411e8b5881970abc632803905ae03141cd80cb0ab2156c26d83630e461b343608fa11c1e06bc4b6896b10a9032e1578c6503060b5c57281d30196078a157c03903060b5c1578d1515ca2544793804f1cd61b94690811f18a21c6c74b8c72855f040c062803905ae0e6c2ac84db06c61c6439282af05c6160456942af818a28cc1cd855b0ab20d641c88357055e3d64303824919550a5e1aa83570711060e0c182df0ed60a5a0f8c1451a79060e16b820706aa31940c18b351c5a294a0c1c54505fa3d3463240cb83e232a2062c315040e0c6c5a68357167a0a5c06280190056060c5a3904901961cdc07686bd1f46294a0c1c3d5062a081c18d8b4d06ae2cf44c7898d018a) (q (ReplayFast.packedGroup 6 0x11cc30085c7079214da14ac58d0529080610085b0852b298474d8b7282d30e9c79987370d7a43a404e8b651d36295a0b0c09d16f103ee07d806902c20504874906282c3165c60483a702d23cca0a0c59718ad00862c6802119360084034803d00e216fc4258127028243a463c4141874e050472980950b0205845398bfd177a26cc019886903a23fd45fc41618a9e1b4c35e8c131d362a5a0a0cab917c230b4099c033027a0744469402180aa16040a0808700d20e9c01085bf03fa02547998a3b1c761ccc3928fa9080204cc7299041024e163403885b5180226e40a1878908b211d2099ce3b1292049c5e44021828201540108a3b011638ec09d858d0a3500862df814100aa021c03483a709763ccc51d808b1c76058439a813b052a394c26d829b024e04cc536838d00410a6e25d904104020a6c1c68a8e853700843b38adc852b2aec7a78a6e82d31cdc35e8e9b1519050602a808700d20e9c2c081691d26049c0528f33147638ec399829521d2050214ac5391d3a1f3c1e08be282d301542c08095010e00f403881691096049c51d8e3b0536058427b899f09720a545df429b94de29d453c894d052b21a472941698b2e01542c080951a8a01c40b48c1b137e30947298869184640d439983f51a7628c43878bb482d3165c0388581012a315c54689d918c6394c01988690552172a05dce4d132101a62c6816900d20e9c56b85530b02164c8118d1f1a42346433280bb13be2ea205dc3a70aa642bc01a804f01760a6c35c8df282d301a42c683a71e66154c54d406fa0ce3c42034c3a706e601a403780fb040a027452f85530b02164c8118bab175a2e9c29c8e5107820a5207dc59718b901be034803d074e0d4c25d8f330e6a154c07d884b040a044404e84cd00de112c42640fb874e3ccc39a871b1f5a1cec37387330e4a1d342a984bb1a8a173c08881270ba205a453483a71e661ccc39287350e361b6c3a6855309760d4c2258e4d08e211ec2d284730c02136c1b180010006160401683771d8e03ec4b485050a1d05a638d8fad0db61d341a989531502253c53f8a671512112c0b4847108f640146fc83b10a6a14cc1eb45d1822229f410580a5086e110c239861b1ecd173e749859714fd01a66a28071010e01544278a3b0b0201a405282050b9e2b645fe8035217e153a2e7cf671ca2136c2ec80d315aa2fe409e8dae81a7034c0a186548b9b00f43a7406980aa160451d835d00e20e9c7998e3b0aa605045368a75091214e41e080d3072229ec22180688b9740d462f41438782050a22dc45b072117261e190de8b833fe4868845d029e3afa2dec32d1e2d16ee699904f0eed143e06c83d68287116c2a08390828301540a08abf17ce3cdc51d813b1e9e33820a0c4bb00aa01b4824802d1c6228ec39a87330bd204ec0a081430e3634ec3928d3f1f5206cc2878a791e9e2b7a2dacae3175e3014027808b147604ec7a78d228b5f00d418445a58e9a3a4c088847b089614b4239861b205d168624a852d1e45166603983ed1dc6257429f8edd1aad089603882248adb14e47304567826a0fec4d845638c860df447e44a5894a319419b8c548aa312fc25a8d248a9b19246ec438d83ea1894091838c8a9704ec28d4547825a0292294d0971dda3fa20e7c087045202920b0d0490e6634ec69f8725207606cc2f483a71eea1cdc35e87350e9a3cdc0a0814300aa28ec03684bb06a600cc7c68e9902d6073c0b08eba8a372f047a78c4a882f087c17643758bd217ac1ba4335824e02c450f841682d30cd482240bb9b5e05a405d450f86a600d44eb8fe502d63ad47e844f796d638ec4278bb6899b213c52a44b997863134816884e8907120c68d44a5866a19ba24bc3c11f1e353c1c844898246045c53642a1863638341508db4890704ec09e8f4f17f911ee0378f1e88eb02cc4d3424f849e216a236c2030c723d9a234c42708c50a3e24b849b0d51005e00b828e889b005c2414447802e38da0dec0170379038e00b80e281b7005c06d41b9802e06e2220c0171e3510de00b8a86886b005c7314431802e3a9a217c0170b69068600b81a083bf005c0ef442d802e39fa215c0171fd9109e00b86088843005c7b14417802e284a1d1c0171d710e6e00b8d4c833b005c0ce4391802e0e8a017c017005d0d6e22e90b310910d6632781ef874e0d640f28db11b7e07bc1ea84ab21b50d668588735215e12ac85043578e4e1c6c1a04355841e156219dc47506bd0c4e3ae870e81a714e406940698c4612e40344311802e1e6215ec61705790bf622284ad08e50bde2818e2285db17c484242e38cca0a6a163c48b1ee90abe019828c855b191c24242a98e661cdc39286bd10890a7634a8f648537013c69d87251f3e419481d42978956058a14ac665049109d676b8876849f0e744a5422d83ca08b2126cc65047b131c0b14231a1b23192117c1d110a508b64ad8c64844b19c41fd81351aae15444d8420d802e39447b38073043e0f1487a8a8710d218246c18ef3050a09cc13f845f0301081e798903483e3049470e41c58b46118a0ddc86502ce3fea0c9c0170162187a0b5c24d049e1ab20b3c1bb1b05058e32190a103ca26840f7839d0d6d057e0a383b7023634f2072c82702d6059c0b1882881bb04d47a9807108ae005c058803d1da6042450f815f0602037407285e30326) (ReplayFast.packedGroup 6 0x31e4010895115220ec61d8802100d2113c201845b02221dac01c8cc50dca07ec848445b889e101c5bf80210806044403486e50e363e241a083d509b61c34811864d1355113e2038a96889b06f443b44079d420082201cf2700410fa61fd8d68871f06dc28b438d823e31c21afc2b707e62672118c121023e331a0b1c1c30b7100862c0823102c600847b9424d87f611341f44163880601540b18465012a01a40108593049a3a740ff8e6511ae256c26d8637131e2cd47ac838d14760d7c1c78b5307aa008c203424d849a100e0b1809500d2008420181ff1cca235c4ad84f109d618dc307859315ed100e0b1809500d200842cb859315d225d463284371fde15b20b1c16300420a6e2c08b2082c7008458d829b00aa008451d83a71c763ccc0458733027634ec3928d3f1f523dfc10884010a062c7457c816308ba16ea1e5c45d1c090b1e29c856e85370084573829b00422c6a14dc0210b022c8414d83a720921ccc3928fe10a061cd43a6855300d200841a983c508060f2c227821f162a2c7458f83f51fd20b1c589899d15f1113e010829b074e412439987251fc20f2c2c68597164d0f2e28183ca88070f141d390490e661c947f085031eea1cd420183b1043e34c4200874d0042170457c8b1f219a2c8a1efc4c507be10f42fd8ed688070e9c82487330e4a3f842818021079743d4053411d88960472171c53d08b50b1e25a872f089e04fc2d08f54855b06dc36b4069855a01a40108b04855b008403482ad058e0f2c74d86b90d7a1cdc1d383c709560b8c2388b1c858f0ab474d86b907960e9c35e8737058e0f1a1e5c2e3055a3a6c35d871b1f5a1af439b858d00d200841e5840315ea2cc45a7859920922d22201c3b105c60ab474d83a70d721c947f0850300d2008487a8ae687970ec417182ad1d361aec38d8fad074e1ae43928fe10a061af439b858d012a01a4010903501fe2c7c87a8af112de2bac86c8af687630084053438f96a610bc5a642e380420ab477880691d361aec38d8fad1666262c2c68b55012a0b8c2c98b4b21b22d62171c2ad1d361af439b9048855b01a414dc021148509360438021014508c60108b2084273bcc1b44163878212a41ce857881f707940f9821280d309344a880fb049a3c9c0348581055a0b8c29c823102c6164c6248399023e309a0b1ce8503ca165c79383730536047c0b142318b2e3c9c0818111137e08c461042e39e4e040c08889d3188e08c61f686711aae13bc2748e0708fe107474f41639e1a19c207dc24d12a2093474281e5006201a42c083a7055a08c42c982a9078e12ac0b1853905c636b46168c491faa136c1a0871901f61c8a171c3a70b0201a41568593049a00c415483c70956058c1188f271d0a079408f8213184d058e6188c4702c6314a118c2ad0b2e01a4610859304610ab61268f2700d216342c98c4518a2131c08f8f9d18e109360348a7c846301a41d38597049a306a06cc4c70ec501a62c0858d0b2e01a47428e9b03ca07cc35d86bd0d8a1cdc2c9823107620364156853904260b8c1cc8c9f130e40d45ea839b19490b8e1b98c6c855b1604034823101b216341d385971d0a07940f98f2702223a6c35d86bd0e6e164c1d883c709561ae43928fe10a0601ac1a98c71055a326c81a8467071e14b47118ca117060b8c65442ad855a32a206cc58d074e3a140f98f2702223a6c35e8737078e12ac65380d912a2327206cc4850c9e03621d8cc5518ca318c4c98c6084630e9c0348e9b0d7a1cdc1e386b90e4a3f8428185931d0a07cc0278e6b0b2e16342c08c5718fe31f487a8b790a7212ac16384710366338a109c53912b636b46394069874e00dc0348f2b152d06ce1cc8c6e80d316340348a9b012a164c4ab90d9153d03662c98e8680d301a40f981e50b1a16041d381b31f5a1c7439b8593078e12ac06c8a9a83672af4556829b157d03661ac816318e501a60348229006e16342c0806b074e0d4c03d8dbd0d861b1c2c98d3b0e4a1c747d682311a7e3c0c7d48f7f0366122c18b80d90a0a084c37886ef0e8e100c2cd83cb0e061c02118cabd096a296c55f8ac1074a2aea034c58d00d202542cb859312b208c455540698b0201a40f4858f0762315a034c037074e36f42cb84b51aea163c1d8806888e720c47814471878237fa163cd3b0e4a0b1c78143d783e62dda1d8c3a703de193c3218c5518ca07cc854438d80422c2441c8b5286ef197478b43558a720d52189c6c51e8d0c0e29c885a8537193c7b342958cd615d20b4c58118c50586272830881f71c94360884681770154189402180420c0c2c680fb0176008409a83a702c202744a48bd317063bac36986bd02d1058605d905c81f7163454d80bb804204d401e884b1d26025405d859701f626fc1128c1a81f7008404a80bb0b2e03ec09a803d10963bc462b8567044a3e444fd40fb826a00f44258959044a2a8205dc021026a3a4c01e884b00e20e9c0b085530b2e160481180bb01f5058601081351d2600f44258597017629fa07dcc23085e309205dcfad0e3a1cdc2c990af18ca12ac321907880d332cc2178cb0804303ec04e80fb00d200845bf8161013a02ea0b4cc151d362a6a05dc169074e3ccc39b86bd052a25240888127074e3ccc39a86db01761ccc392874d09760d4c2c68a6113362d842c08f752076112c23d84710a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x842df88a705522df46358a95039604d401e815d03ba2f341b989eb062204541c4883e841f136c2b641ab841e256a0cfc72f01a504ce0a1849682030ce425e817481a70f1409d809706ee1252065c0371d5100ae156802106e600ac02a80d3020604cc87480cb0376040401b80550042067c0af8bcc833f2b3c0d58bf482032a145dd8c3d0062057a065c43121d201541d98021020200dc2188055076600840658acf03a204847674101950a040461e413381a6040c015837321d2067c0dd80210266304402a80211d5e1b4c35e822282670ecc0108acf17ea04cc61e41bb9ca614e41e08f8f049219a48258ef2833f43a42188021010e213c5258b0d033e2d020d5c1d120f9067e019849c81a7008463b81bb0056021c03e80711a8a08142e6884f1ca23d9c08884db0c3617640698021033e1b443a6871b20620d8c01a8ace833f01540108eaf0a9e2fd203ec087013d019602a80211a761f3c75783c1168100ae01581030a8a0194010837300fa31ac0d58e9d033e0b5e0d88e52833f00845b7819f14b9088e74d8a9483630f1410f85391f1e43d40398869017e00b46c1828504e606020d5c02100fa31ac015854500ca088c8748aa5183e067e0f9868280fb00ac081802106e606ec10181b116f900ae2a280650042067c6358125037600ac4ea807d18561a0c55b407d80fa1b1c38e80211f5a304204dc02117223f0c5b7402b8042040c1b9838916fa010c0ff853900e60f1410f90f51f1e3c5c26a802b0356157c0d382690c0e19543b0809b00ae3faa0ddc0210446316a0cfc54500ca088c19f81bb004231dc1a98039001e080c01089c9150a04847bd8e950d861b1c26d87250d7a1c74852855f05ae310c30d819e8377080c010837304ce06ec87a8b9105b629720ddc4d503750cfe0108cad067e307c1a9c4e513490cfe0108267154a0b6e027803902423dec8218e95067e1b1a15fceaf19210ab60108c8e8447073c111409b8ec20f14039857310b6026c82982ac8447151403280771bad083628a81e282ff118c0bf83d1005d078e26b84630b4613f20e9c0b30162118a0e2c075016200ba0dcc6931ec90616111857282d700b470b40d58aae01a621381c50ca901960328068817f01d477a839080cb03540b580bf00ca0814154406580420dcc106806482f728e462a40bf8552351421b803d017e14e41e2802106e607740e481b91ca605ec7c782490cca06140938374830b0dcc1e28539049210dc30884e9007a118c2db80b3057e1eac02c835282f731ac29c83c50696129444e8555005a22cc0c2817a8373008405f82a9039207746a28c6b086e00f429c83c500e60dcc1c481d3010620fc00c80b108c206e43b084351a3a024404b82ad0ae506e61a581b91c7a0a820dcc8af117a0b6c41f417b886e14e41e280731f1e0d7c12488691c2d02fe29c83c500e60dcc02182a91a8a082c21b90e909420e247c785591ece13c42758249084e19542dc83dd0d260f341e7843880df05ec021807303c641d40d481b9017a02fc03743a7806a3bf21c6c043019e38fc0374375831a3bd21afcfc90aae176c213865486a7360c049857283a7077444f81c983a62a520b5c35300d207940108373041a0194010816a80cb008404e8b2b1496013c032895f16190196010809d1656292c01a804f167e0dcc1c4821f078a3c5c87a84d500e6010c0dd8c6b024600ac0d381ab0abe072430d86071b1a01941d286bb16821d34818402b808613540b38d83048a068c0db802b017a12321a9c35301aa008487482a91a8a31ac62d81e718210d4e2c78021152a013c1a98c7683a7074c0e88c1e86a7079429c855909b6018c0e98c5a862f074c29042a980422c6214cc437002e071a136d04b1eb10836081809d168606c687a85f1041905ae04e8b4281ab0084649406980422df2031c0350aee0d8a016c27f1b063652010c58d074e06c4010802d01aa367c0188062805b0254016802100d205ac154867107f6355c27682990222047c0898c7110d6237c4dc826c85530c5c0b58ba9004206c40188f270552408c662909f1ff2346218bc02112a206c214cc403036109b621983e0836316340d841ef80ea07ba115d02315b907be0588103008e07ec133835f20ea13b47b541b1953605ae01690e900d100b62c6802c81ab008402783a71e49018e0318f41078d018e0108dd30062013c03583a706a61ccc39b8d3b0e4a05ac35e8d3f1e060dd46e58063045606c406a8317053209b42c08eb2805b00840f7804f074e3c9401643598a72256c1e289cd086d05c629e8d98805b07bc0108d9f06b200b40b88021023e044c8608bd886b30d640168c7c86b307bc0108dd303ca367c0888171074e193c1ac86bd0e6e0f1c255848086b307bc0108dd303ca367c088876f00d100b62c681ef076207bc201802106b20e340f780210e360d0426d86c51f42079402781711eae384c255851900590ec635d8727108d0d6601081ef06b20ec40f78021006201a474b817087631c6c3724359804205c41ac858e83df2a44010825903de163c01083578ed62a6a0f7c17120c207bc17cc581153907be01081ef0c92190c31b809500d23994275860f0b2629920b8c3b1080e113c63c8021074e05c40d687df0d72146417c4171804205c42928356889f00844a88407952e101c54843b18762) (q (ReplayFast.packedGroup 6 0x1b1c36486c51d2a0e2c2c990110d7a376c6ad873509b6392462780671be605d41ba90a501de03c4026823f18de1ddc10a82c9114501260698049152d018e1de811a809301f40538063019a037c069804916fe0ef429c8073043e1dec78b813b0cba31e473c8443096a05861d48da3078d037e01b8160819b018c01b80cd075a012c0e88d551d9e234c35e873702ca3e9a066c06301a60124053818b03a20ef429c8f8f012a037c0d980cd172506ce1de853900e6087c1d2877b1e2e126c73c859319b9037e1de85391f1e02545d38cd900e6087c87a8e790ef63c5c284844302760cb40d7839913561b645fc838701bd062e2728e950b2632645bf821f074a1dec0a787cc8237087c21b877b09363c5a069c09f00c6012408d80a7088a12b41d4803701a60c4c3aa418984523a541ba820304821ddc09c885710c6217c18785488237018c024811b014e26b403983bd0a72087c78b877b02760cb40c584bb0311062e10f877b077a3c5c03980370a720e9424d8e791e8e1b1c38e8fad0b262b020c4c037012a3d1c09086c30d8e1b2469c871d1bb6390c0ba8abb1cf206bc22183991c9231bc30d82c90aae37a405f8a74823712ec0318049014e07440398037077a14e410f8f170ef60cb408d8e790886126c70b839918de04940f98e491cde186c0038ee10aad046e10f877b21ea14344d6813b043e074401b856106a6046c1d2814f1e8e1b0c3638d390d7a372c2c980051f0e2fa208dc13b045207440438037012a283c5058f4702421b2c36386c90d7e1bb435e8ddb01de03c46e581750b26001c026833119c6085408d838b1e95046e09d81d1006e392436c861b17c6386c2fd811b048a22940f285230311046e11f829f0abe0c2c26d89730dd5018e0318b1a81bf02fc2308e5881a7087c069877a80c7037c0248a43014e074401983bd0a72087c87a811b0ef615d4281813b1dce06cc7d684e50b261c8438f872310a6018c37686b31bb61b04003818b0a563b2414885c305261dcc37b84bb04ba048c16a817483672cbc33285931669037e52181b301be06ee019828d15cd037e57583db165e012c6aa85930d722cd469d80df060506ce5218049077a14e47c78095036606ec0668af28377074401983bd0a723e3c04a83ad00963e342c986b91a76023410881bb019a2d4a0ddc303163906ce52190350e6e1af401981d1032f3e3457340cd8cc20e1c008801b032d012602480031909012615480cd014e06cc0cf821f000606ec63a8e6b06220124643814f1a5906ee04a82d68367046c0cfc0031525046e22284ad0752087c1038049206a34b40cf8732819b165c001853906be0dcc001835f006e033472189b70e45033606681b3000606ec0e8811b170e41f45eb411b83a2000c04a82db13322e7c5af811b08961b6409d8593046a2e9216dc1d105b63b3a0ddc003012a2b1c0dd8ab4846b252c1818235134506ce001853903660dce5628b9d07c232d20d9c003006e40d439a87370d8a1af44aa8a6910c22d7a066c0cd00060d4c5628fe3173903360018539019a06cc1cd8cb68367000c1b9853908622b1c5cf81d11d9e164c09281b319f9033600180cd15462e1c1ed8cb4819b000c0668539158a2e741f0c04b03a239bc2c981f319ee0e6466043db8096081a066c003206a1cdc35e8a93019a2dea1afcaed1672292402583ad1aaa081c35c835f167634ec7198302840f081c6aa43cf8b2e2d9c1e78b8a87a338ec80f8dc1176905fe106855d084e05fa1e5c3d116b60f2c5ae43d182263a540ae84e50b262dd219cc039075a139419c895b0c8627f21e7c03b02c10ec601d83b08797047c47143b1a0aa390a1bbc4bf096a33f21bac4db20a10dce03a8cf3079633221afc59316790ab660782ad162d0cfe29c8e2b077a08342ab863102ff05fc23183cf0ca50ce674581f3216909462cb82508623139474a8c8505b7046c5e542bf9b0615c2156c1f318d10aa60018b1684470ea41d68b9e82bb15b44ad84db03ca0f6a05cc5390782268c1c840658abe3d5c794402b88ae10da001c15d000608147a9802a8007057401083730a72000c0ff822300ca2bbc039821f078a3c5c015895b085600b4732406580420574001822312fe07fc0818539005636b44ad8e6511ae31ac5a384eb09e218dc6bd8e0708422d0419b8065028a12dc3708175022202e4247422382ba14e4111802102ba000c74e8e6509b6424c74a8c768007057429c8003044736b401541cb839630ac7bd8c3a839700dc7a38c8e8197403c2af4003800600aa05dc21f029e0f0422e8f170eee4082001c02100062c6204dc4b713e1000e00180750a72115c21b842100422754849809b16de00dc03f86c70d7a3a6c52e409b8042026c361807f130200dc542409b80aa008469d82be80070084635800315fe2eec0f980370e0a01fc36386bd1d3629c2001c02b0042000c58c8539084201cc0108c6b02060dcc08c89d50376008405d86c3141a026a05dcfa100fe00dc6154003804231ac3828b1906e60574081802113aa000c5be81b10175000e0108003019630f20d8c21f078a3c5c21b80730a7206c42b68557035e11e41968371002234b205dcc771f863042001c0bb0eea000c72e415d82ba072c398802a8397229c154415d8056057422b8437014905760108c5b0042304445382a91a8a) (ReplayFast.packedGroup 6 0x134046c463079a0834033c3871d1d013629c8f8f012a02fc4ca84cf0ae6084402683ad059901365c98b950e720bf201bc09500e20ef429c8f8f040a3a444d784270ab2176432a80b906ba078c29c82050ab2136c01983630e3234ec04a8071077a3e3c74889af0bb202742218995099e15cc108802b0efa2dfa015c61b06760f54150401b803600ac608401b8056000c641808d003600dc34f80a10056006c06589e7086e114c22a89ad023500de02680a10056006c12b804d077a032c5e685391f1e040c0788c6b03e600dc08c807f0d8603345be404d8036013421b845308aa26b4081811a809b00ac00d8067140a013465685950356335a066c7751921006e00d80a6819700ac0338c76803700ac00d8b18811b00ac58c401b8056006c54a4049870e023200dc02b00ce00dc1de85391f1e040c02481e503e631ac06580cd18ee394423688691e0a3bcc011801b082634a41b383d2819b14e47c7810318ee394405f8bcd191e2df4648804b02bd032e1de821f0ef63c5c031832d20b101260338049013d02361de85391f1e01d405f8e790aae0db41b480110bb60e0c2848994809300ac1de821f1e2e1dec196813b21ea1424039806303a200dc03d86cb0d861b1c36486ed0e5e1af46ed8d5b030e355400386eb09b6138c26e80490406032a024c65d0a723e3c081800318d6047c0248e79035e39442ab863d047e1a444ca8139094501266678a0719a212c44808049088a0f24249406780562c64066802b00ce023434f8c6b03e6037a033c02b00ce2c62066c02b152902367d687230d9a402462d406780560d747d687230d9a072a024c445096240c424981730c36035c202855f0e8a080c3ab861d18d500ae0018067011a01240158c29138a02542c990d9187100ae0018067011a2a0c024802b0b2e3072015cb0b0d3e0ab40668b6d00e600ac2178bb91b7630da046c067011a2c12069c035217d02360338a7d00ce012404680d3014226b421b845508a6025408d80ef8b2e306a069c04900ce0234050809500e610bc4d683bd0a7216741aa84db06821c8c3668fa103ca156c1ac85091ba902361de80950a721a7c7c7808d01a607944ad8f671ca2192431b897301e213a477980fb1c0e0f9c011801306d60f4c1bd8d952019034e1de85391f1e02540268dd30d861b1469d873501a603c4077877d042215cc28480fb00263ba2077c09516e203fc86c8b7481a7023404a804d04ae2dac5db877d1f2608440778c2e811b0254026869f04ae0ef429c835d011a07947b38e510c92136c27e83411d2a133c38c85731a7608443be8b5b02322da2046c095009a1a7c12b8dd3019a1b1c3628b5b16d21c7439a81190682057426d8b7501a603fc5b8406780ce000c0468a9281f70ef429c8e911cce13bc70340f18d3e14e4217845101a603bc01184ef09d20c8c0b0408d80ce290c04680a1011a00dc0248257077a019c04a869f01e2058c85680fb0d3e095c03d86c31dce296c5378fcb1559058e1de85391f1e10bc22880d301de008c1918a9109de13a40b0c1630c6e186207dc5391f1e025455d859321b22b82078c69f006e0ce47218a5514b21c8c3668c66811b01240338095135a10dc026845508a603c404a8597011a2a82078c049012a0134033825701e214e407d84e51d2a04642ce8c5481f714e40f486b109b616741aa40f18b2e29aa046cef31aad019e03382a901f603c4046804900ce0ef429c8f8f0752095c019809503a2058486c816501fe1cdc35e819682cb2bdc7208b0282c32bac7208afc81f7012404a804d014d03c603381bb011a019c0248095009a0c5c7d6871d0e6e03fc2728597045a214a046c0f100ce012404a81d115ce0eb402580331f1a1ae469d808d042203bc58e40f180ce0124039842f1639019e0338049000603ec0b080f103ca256c1284161875200cc34f82ad096a36f207dc067009203ec0b080a1012a000c0398437085e11542298a2119963bcc729416181f6019c0198049012a000c34f82ad1ba61b1c35e816103a23e345bd416180e610bc0d88cca81f7019c024800302c203ec05041618d3e0ab406fcfaf1ba5019e0248067014201240338161086e02544d680df0b2e03c40f289710c9e20ac62b40f183a203c4107825082c3012421b845308aa01cc2178095135a019c29c80fb02c207940f4897119623bcc84c41618092019c039842f02de03ec07884db04b631ea08dcef304b503ee039842f1d1a317a033c095009a095c033869f03a2046c02580fb1cdd046e0e883d701e2164c26d856d04b62e6207dc59301f503c67368e6e81df10bc01183bd0a723e3c78b85730cd214242a6816281a710bc0128023077a14e47c785570c9218dc4b0816280cf1a7c19c83ca809b0ef429c8f8f00e643d410f84370a121dec229842d1baa399c15c85d30ab6090426386aa8093012453e804918260124582804d0092000c607404d814e0134024809f077a087c3bd8f170276197403384ad088a0582033c0631dce30ba026c0a70092019c02683a91e95019e024803100ce027a066c04b1c0214947374067877a14e47c78095074a43d410f877b0a1a3c5c0a78ed709323d1c090828b0d921b146ad87350b262f1425d818913750136026904716e101364e78229001e0ef40188561010e087c3bd8f17027612ec7a381211e56))) (q (ReplayFast.packedGroup 6 0x2ec3bd82451c360a9c1c683d501e22cac55b8ccf19a23d246ae8e4a81e33a5459f8b41074e292a070c01b005204e403a8043016237c406483bd0a723e3c08181ff13ca019470d809e81930ef410e809f0b7a1dea034c245006f087c04f4029877a14e47c78103005209fc138821d013e1dec70d80368053006c0158c6b077a14e47c7810303fe27cc01480eb019201a413187051ad63ac40d083a10f421e6c16287a505f61a540ac886f01c1032600d804303fe040c1de85391f1e00a406480d101df0bac75b40eb9cca006a073c3e51eb102be10e8f170cce362a014c043003a00a40578feb0346098c1448ed51c5d03861448eb108223adc07540d9881a12a2065c0b103fe27948538064811b2454129834d0d02245a042c1d71d620672041c21d010500ae015809e81073c5c190824480d302c403a826904c6265450f8eff1d6206842af402b805604e401bc21f0ef60ef478b832d0036389c0ff80730a723e3c08180370cd209d413689e4806f010c19681ff02b6111c0708195031e157c14e82448057006c71383bd0a723e3c081821f0ef6386c0ff81d7048a0d1478b832d1f6a052443c814f066204ec02180b101920e3408883d50056210c00d8e27077a14e47c78103043e1dec70d81d703fe09141a28e9d006e410c63c40378b262d32015cc99097636a43738174803700ac001801b190500ce13e82248037006c019802b006e316c019801b026a00ac1f880d90b2a325a01bc103006d00ce0158a95003635140158c11006602340524067913e22bc16a88aa80673b9c00d802b011a279c4d681c903ba01c474883bd0066050c0aa808508b2400c252834b0a1a142445785b906f6032a019c02b0066006c00c803d011a279c038805b01060cfc0334033811a00cc073802b13ce14e41de801b050e01c40348e9081cf00ac0198c77055e2df2019c01b00e23a4401e8033024e0632046c01b1a8a006c0818071077a08147b384271ca23a4401d808d0036037e10280488173035c052402b803600ac06b85970172000c62c40d7840a3d4a05cc0d7003600ac04a80370171035e2cb801b0056025401b8a8d003600ac3b2801b0056025401b8251003600ac04a80370ada256c26d81e503a2214c0a0403780e23a441de842f0a7208147b38f8f12b6375428489cc8057006c6a28003005600dc60740cd8c2e0aea01bc02b006e006c04a803b0173165c60440699dea1e2a01bcee7003600dc0528069012a020e02d801b00e23a441de8539007a00cc0bf4069803600ac01b80690b2e3082034c069003600ac01b884f01de0f3c2cb83d080d3016c00d803700e23a441de8095007a00cc19f8069057a020c7d884c9097612940ee88b1120e218c48882d302f500de0388e91040a3944024820c8057006c6a2802b033e006c01b80b9012a029401dc53900e20f041c88143040a3e3c01d40b9806e00ac0018c8516f60f6c6434037803600ac001809d0b2e3162015c037017200aa065c3f701e60a242fc826501ea10f44cb82b08173025406640818b2e3152015c03700560292026c05b01ad00ae7738037005602e4065801b006e077401580810099035e468841d07090136259834b09920132040c0711d22083402d8081067d032e00d809500e200cc74840b98b66073455083b1155100ce0938032807702e4065402b805600ea06ac387070100ae773802a80cf077404181d10696129441e402b806e006c0158095019a01c4748820d00ce02060408f56819b021412840cb8ab2363c4d74085803601c41de85390cca0b1c28481330c7a155c2e9823280cf016c0388e91077a14e4106833f01a9012601e8127010900ce4d6805b077a0124019404d894a22c2024c46108ba074c01e85e30f563b94836402b805600ee01b80a48057006c01580d70036016c0388e91077a14e47c78095006726547f98f990836109418d402b8036025401b804900560ef429c8f8f00e23a442ab8033019626542ed82a0806714e400d8557022201c47488037012a00ea015c3bd0a723e3c00d80711d22117401b8443012a00cc2ac89af09b6176430d8995099e15cc1088067009a00ac1178803171e079c5c4406780b63fcc7cc841b054100ce1de85391f1e006c0388e9108ba00dc04a803300ce15540668509132a035e2f085df1c1903361de80711b2a15bc0c281af04e6194c175841d08460d1c35540678066006c1de85391f1e01c47488037012a155c06580671329032e1de850909b205f40c24033803601c47488037012a14e404180330aaa00ee01d80678c7a094201dc3bd1f1e118432a89950ec2142426c872d0ae600a404b81068067006c0388e9103ca14e401b855709b608bc0198597195d00ce22e84db045e00cc01d90350e6a1ba40e8902b040d00ee2cb8cb0806f006c01b8095019601c41de85391f1e081474889af084e15642ec8655017200ec0f180711d2202541de85391f1e08144d784270ab2176432a80b908c60f34033403b822215642218095017e2a442ac84db007603341848ad4819b12ec2e24037803602540658111006d032e03883bd0a723e3c1028e91135e109c2ac85d90caa02e404e884b20821bfc00881e30bb20ef47c78995099e3e646ca872d0fd6039c0834037803601c47488095077a14e47c78205135e109c2ac85d90caa02e404e861b006e) (q (ReplayFast.packedGroup 6 0x31e656858719a902ee6a280a30b2615fc0018203096e34245a28445007204845688f491c921b2430d86871bb626bc0ba813b027e413c5fb40b380723f7a051c59318ed02864d68a24812b350c202409380422a4a042c02118e9020e0018c948057188c015408186a211aa036c10902160bc400a40698afe165465e4067819a35ac03a839080c70f14110829480c326b483b405d898e158a013c247004d01361dd842880870f0c2e0403b877e0132016c0750325009e09b83fc804b13143ac4023935a37d200dc06d08dd004e1118ceb076e2e6a001c01b21d2018c00980230006025402e802d0d2a14e41e2824903b60094013402d8a72006c01689d1004a029a016c0250006004c04a805d004618c400d802d0086059c01d80a500e214e41e2857300c2024c0ce406181663d62021c02d00e214e400980230006025402e801b008613cc31886450c86018c1e2824907120f740304063804a029201dc9f90b2e2862016c5390026008c001805d0aaa006c27980250c8a00ec0cd80630ec21cb41c4802c80c70094051403b8a72004c011801b0006025402e804309e600943188389014201cc1e280610d220922012c0030026025402e80230c62006c29c8e9d004a01c401f89d1071200ec03081db00c500ee00d8e9d002600941c48003012a017401186430c8a00ec29c89d1007e01c40c88167047241c417685711fd60f740dc808080c7000c009802500363a7404a805d0046190c322803b0a7227441c4803f1d2601c40ff8631048a01840da821d04321a6c3488d831eb21cb4124886d0726018c03380c7054602cc1e98ed501d20682031cc6f096a31aa012c01b03fe004c02e80230a7201a434a80251caa15bc78b84d5046e387a012c02300d2000c009805d0d2a076c00d8e9d0c6214e40218249004a0e5c0314069803601a4732408181b60212034c01b03fe02ec04f402b824a3922011c01300ba006c01181db00563a4c17f834b1d3a39941218389010603241a440278712009a031c095071201860da819911723d6405981b68057006c0018013012a0174011809f0056029a013c027116d00ae1e280730a7207fc10f834305f615d41218f65034a14e427584f1026500960b382370ae1008e01280230a72006c4e880a6804b03ac011c0030026025402e801b0a7213ac27984f1005604cc0118d9702ce0e241a788068047006c0018013012a01742aa853909d613c40158133078209243348f8f1eb2008c01281c30ca900960128ffa805b020407080628057004c016802b014900b629c83c5086e05ac124402b8006004c04a805d003613cc1c4802b1b2e059c034863721ea075429c80e305020a0c01680611eb20e5c059819c80d3132401b891f0a3a2482015c01b09e6004c1c4800300ba155429c8069048a027410e82191eca360c124839301ce1cb40cc8d851b0200540338301021e31bc5578b8d197e00ac5ed40e78d3e132401b886c81c7004c0b38f65047215c2033c0e100ce147c48482cb1205025604a8a16819309cc0cc40bb802643d40b38068810b038c21f408384fe0c8418e82be810331a462c81ed162d018e0408c6a80bb006c02e820b1ecd017605388d70035004e00d805d002620b4053401380ba004c00d89f3077a14e403180831aea3752041c01b0026017429c8083205e029a041c01b00c627cc2788e0701090176009801b077a14e47328f8f00b9018e1de85391f1d017600d84f113e60ef429c88d7020618dc6ea8e071eb236640118e76806f017425f84b7218900a60a7835a8027006c014820913e614e401b806301061574081864b0c72032405d841308b2194c71581e10025032629c801b0412157431c864b020627cc13b85b908b20212041c063006e006c01480e70106032205dc0bb0b71032606480a081cf006c41680a5019326b414c4063806e006c0818063077a14e47c780711d22050c0e38e6480c700dc031809e806f00a46a280a7006e006c014820913260ef429c846d01cd021629c8e2b086e35ca041c20904aa09bc13d81e11ff500de01b8527005100de0148d4500360ef429c8f8f02063994014846d1eb202cc1de85391f1e040c00d80c9006e02147f5839f082a020a042c3bd0a723e3c081801b0192021401b40e783d608ec2ba40af9d62132c144408387ca0f4a02ec0f9192d00de01b90868057012c0698f928053006c078802900ba20b4052801b135a0a6402d80711d2200fc10583bd0a72156c015842703a6039c6f887ab03423f0202ec01b01e213c4014807113e60ef429c88d702063e3c21385b91b1e02cc02e8263034202bc758405d803601c401f84f1077a235c213810313e614e47c785b9016637c474883cd0416033c02e819d01063ada02ec3bd0a723e3c01f820b003e01740d18feb0472199c78b40f18052006c1058e5081c3238446a82c311b5005600a8e74804f1bf41528026819700e47244013802600940d3402b877a00ac73840c1829a371205dc3bd135a0a1a013c2df004e0782015c32d065215d2013cd2f004d00a605383bd0a723e3c081801b03fe27cc0648029027201d405880431be200ac06380c104d2098c4ca8eb10882157c03280cb055639cc2dc86311b0a132421e402b805204e4070802b0222027c03a801b02060ef429c8f8f008607fc05880c9010a136c6f88e9d043e) (ReplayFast.packedGroup 6 0x8c51d8f5303fa16341578c4a808b00946d5809e807f0c547714025804a027401f80450b1a000c5c14045808a00fc01280230b1a012c001803d010a38ec80f8a3b18021cd40598736810b000c0714045807e00940118b7f0096000c022858d0109011602583ad000601142c68bfb01a63baa022c3ad006a3d3c09d86cf1a6a03b43688f19063500fe01f8581170900fe0228025004600fc050804b1c76407c51d8c030e6a20dc39b40a18096008c0508a3b1c76213c5e840a18afa012c0698140807f008c01280450b1a03240fe803f006a008403880a106c20d8c1ea84db01c63a4c42784bb1c76407c7e3873701da1af459489db017a2f2c6f890751df5038e71d8f3702763d3c5e940c980460094022858d090e0abc0648e3b109e2eca064ce3b0a963cda050c71d0e6e407a022cb7f008a012c51d8c98810b28ec68c404580460094022808516fd024e0ea860a810b012c243858101a6120c69a4045875a0eac5d540258046011400180850ed602840128f4901e63282012c045004602143b580f10206008c02280850142000c85c83c5043e1dac01a89ad0ef6400c09d814f0a1a427c7a38ed71d2a1b0c36486c5051634e46ed8d5b0e6a12ec7a5817504960e2c198830d0d0e03f46038fd901260092050c0030ed6326a049c5fb051d021602280031ee501162c680230536011404280e3006a3d1c36386c90d8a1c746ad873506c6136c049820313dd024e01a8f470d8e1c741b184db0d8a1cd43648d5b046212ec125861b0abe07fc7d68c16810b329c07180458b023272020c4db09a6157a011c0410046315a020c0230082008c05340418082032462e802380462a4401180450125014e2c690b6808b008c0648e29152d00ce07f8a508047032401180330042011404e8b7a808b00840258053147636ac64340338066000c77380e48067008c04e8023019201140428053014200842c08cff144a00ca050c021014215f45d140a18042012c51d857d1b5633ea022c02301923b9c05080451dce31e2050cee70afa31fa022c03d026a212c63e40238142049401080450206032409c8c750062000c096858d19b6337c1d48dbb096a2f946de80230f5104b602d80730ad631e2067c4c120963adc6e64045814204e409280210006032408180450b1a33d40678cf91b7604cc5f640cf878a01cc260845112ba374429f83ed1dc6355c7608edc808b087c001805b135a0e1c7f982eb02b20304030804507ea3adc058812d06de033c2f084f882b340a4001858d1c522fec6dd8d188273049405080c902720214001858d19b62e5c0258f091476164c7d38cdf19ca12ac7be4139824a008405080c9027205645bd80210062000c1d6804b0b1a3c247d3859314763d046808cf909861e120acce29027105068198ca0827300840018ee7173a33d450e81391b3e05b47b084e7198207bc61a4139875a00840018cf50d8634ec3be8d3520661644108813b19e6093c67b41258192049458a413387f6115c095886b1d4904b61fa908e824b032c7148b1a814302842c08c7e82370efc039845105c60e4429d84c1081a36647e982ee823313047e640a18192040c04f8ee700a6008408c8581014243642c98d02823300842c0858d19fd042e2bd8b20820f15ec64e40db8b024322066c3fb1379032606480db019a032462b40cd81920332070c53d1c9e084a064c0c901c2024a028c59100a104060108aca81ff15ec52740e19dce038207dc003153503e62c68a4e81eb15f454d40eb844e06f2064c581019103a627780e880cf0aec30a806681d33a0c05f40c981c23b9c07580e101d2163400180f1013a03d407c821f019103e68148b4e819312ec1d490230e661cbc1c380c881eb03c40018f4901e640a465040f38d8a1cd481a40f18042000c64440e981d20382075c0211915031e0fc80c681d3027c075858d1c76008477380e881d7040c2c680eb004203c47738bee81e300840018ee717d903ae09680211dce03a402580eb109e33fa075c00318e2288c0918a3107aa0ffc1f58eef074633e2074cba300062e82073c445140503862c080e101cb163463e40e387563d2a070c00318fd023e22e89a880a700846424041804201047748c5880a30edc25884451fd201443a5852f140501460a284451fd2048c3a587511a761cbc50186e71d5e014404784950a6205d40298f6d06320cca06dc02118b103360538387060d032e0108b1681930e04834877a818f04947fb81f0817700c47ef40b3824e02c422440a38cb2140427a83708107164c2bf808280d30ee47754027804e164c001857f1a1d009e2c98027000601a2013c0b301ae02cc2c980a30006009c635857f0175008e1f8802281770cdc25b8b45023e3dc43648ddb17ba04ec09f903f17ed009e2bf8203000628ac01340b3896e164c33b8003099202cc635833701760d2c06386231222364c489865f1929031e6848587197102ee0518593016619dc26480bb191e081433b800309fe0d446358337096e111409190ab0e96020c32f83b51032244c3808565047623ea05dc0a30b2602cc635857f096e000c6848b45088a048c31180ca8167164c05d8003018e19dc26480b30b0e316a059c4b70006342465e84451a8a2d1409080b31ef6186c3648ddb1b9e04040bb8bf7027603b409480b1209e039408382e9135d)))) (q (q (ReplayFast.packedGroup 6 0x5da0c2cdef2065060e3108625026501d603a8457072105fe234839082fb115c03a83911ea206fa0bdc16f1ba5045e08b812102c903ee09e80fa82ef117c2308f591ead05d623d86d11e69028e02380a282e7117c7ee406f8b5201ba0a2c3c304e903ee0a280fa82e30c9c0474019850a14447c54001800200620b7c0010f9505b60008d1282d70004635416980022d120b3c001168505960008afe82c700045a34161800228aa0afc001187d05760008cec82b300046494155800234320a9c0011a2905060008cb88273000459f41378002341a099c0011a1504be0008d04825b00045a041258002344208dc00119a504660008cce822b0004687410980023422080c0011a2d03fe00089ea81fb00045e640fb80022fd207cc00117e503d60008a9481e7000462d40f18002323a072c0011905038e0008c7681bf000464840db8002325a06bc00116f9034e0008c94819f00044f440cb800233ba064c00119d503160008ac2817b000461940b380022cda057c00119d102860008a18813f00046784067800230f202fc0011821014e0008c3a80a3000458640458002310201fc001139500e6000897e804b000458c4023826e0932010c9631a563fea00bc66510b615c41ce837b1c7100062c68023153600840008023152500060018023153a162400b8d450001005e0018023153a162400b40238b2e009200bc001008a009401180170072290c1ab8a430c9e080c00190b10e6a408c56f83ab0b0a0f1c14b8ae0807300945218023004a01140008017007203140118017008a009406d8f7a8073290c01c800301962b642c28ad515b617cc1844017808a00940118103002e00fc0288067081a194c08c8669063e0cb42f7805b1dae3e64067405180a200fe001803e802f000402280250046040c00b40339fae017c008801d07760dfc24f8129056a09840574017813e00cc033904b081a194c4d6805b02aa087c69680171d6e3e642dc83f707be014a019c0c5006600e43b580e315c5027e04f8ff91486000c059409f800602845268a7315b2044c04f40a18006028453480b301790286001840d0776016c1c284fb000602845288a410976045c06b40a18406000c8618e9509b642944b184e501410316526876b15ad027e2c28e950be62b6a033d0b901f10006012802115260004062809f004a019c2c689e10a7e000c4b2818300a5019e00080c5008a027c012802306ba019c54d857d1539019e097894908ae081437f81091dfe3d0c19282bb00ce167c2d68394818b008402280250046034c00180c901a6000c04f8045004a008c0628a432172016c10f85c91486000c08f8f7101b71b1439a876b0455034e01282f8813f009404f858d01f5027e01280450002027c54e803d026a212c07a409f804a03cc02280250046036c04f40c994921dac56440c5906a291a04fc025004603940108001008a00940118103013e379c078409f813e0146019876b0b022b8a000c025152e034c0648045004a008c028809d018a2a3c0018a57075a048c00081451531031606480d300a2022e22e83c1066901460698045004a008c04e80df011603145718ab312d2259c56f805114c503161a8857d0189022e0128a9d01be008c01280450192034c04e8a8f1e9e04ec1d58123000312ec79987350e761d3438d86e702e603b418d83d50d5e0d8453080010115037e06480d301be0112069c0250046034c52680391bee3dc4363871d01fa000c7cd8ad681fb160456c40d381920114012802301fa034c079d0b91485034e010821f01a6291c5578f7b00b603cc2e48c6e81a7290c091821f0006034c010814f0ef62a4a07ec0fd004a290c01280b3004503f60648025004603f452180250046032e7bd86c50e6a032a07ec021078611740a7808f0eee12a407e840d149103f61e1814f08ba12a407e840d020103f601c80e2818b031453040f1820215ec56440c9804a2a5c0128a69004a0114064809d1c76295a072ca6914862a741798a988193008c01280450192036e00183571485032606480db152d038e1d58f2a81b712ec54e80d787560f1c39a86c51ee2290a062c57d018a2b72069c76b1ee22b5c0798adc819712ec81a8f1d078d03262448ab1022a29ca050c0a1151102f671d8a3e8167160456c904714c502862c28a8a808b0094546403f88a2046418f900707e200fa012c0250b1e00940018168804b011404e8024810b190c86b84c70ab626bc1be847d09a205c2012c045004a008c01a8103010a000c6f3802101421c5c0598377078e1cd4362871b06c20d8c1ea84db01963dc47dc811f02a635a45ed40b380061c5c010823d167625f42d784db11f902866f38003077e028405e85810aa202cc0018dbf078e079439a90b10d8a193c7b88fb9023e077c5ef40bd800608f41d580b38752328a050c0a10006036a050cde7135a000c47e84db0b5e16045a8409f935a046a042c023004a02142c68b1f1942408c39a86c51ee2047c63880350e363a5c3a440858042008c0428c8900421dac58b4085804a040c011804500b626b41e1809f0b020214653409f80b626b41e1876b0af62c84042c21f1c12400c284850d04ea04642068669019d0116012809f01ae0214022809f00460d7405981fd014102ce0128f53013d02865c088d90b5d021604f802501ae012c022809f004a) (q (ReplayFast.packedGroup 6 0x198c2a08574800b00140aa400780e2001c263801b019a038a00dc001000e00ec31f86330036040c07a80450072022c504812d030e1c643928051016628542dc8dfb0a12388a028c001020603d41d78f751fc210042818a1b1081011600d803480831dac052403b800e131c1f8907a8037001c22b8229020603dc03e80851e5e01744da81e507aa0fb426d811101c60d9400d40358ed60562004cfc302bd001e00080fb00e2009400380e3001200be07a80f11e921b1c38e8fad00bd0026000800701c601240048103006a04dc00181ff005e02ba01ac00101ea001c07180350012056400181ff007601cc04384450242010474a403b8002001c004815903fe040c02480e3005f00bc3bd8149029a3fac122908d1aca05ac0bc811f2026387a017c00103fe040c0bb80030436085c01785111ac616b485282bb00663fac4f6809700c900ce0008149016900be00082170436016c1df803b070a10440764009800e01c4071876b0049001e0008071008a28240178033000e00040198071005e00240228a09043e012408180d505d61dec200841100c2359409d85fb004a03c406f816f01ea00c403d86c91ab61b0c3978445024212c481884930c361a92019c009008e3af2017c0330089002600080451412000c03880f5070e0024003815f03a20152003c02f02de001a017c0f50166014402781d1005d001e00080f500d6001c6e986c30e4a07440338053017a409c02783af06f214b417b400781ea05bc6e986c70d7a06b405e84e1000d01560b3813702ba07647a4402f804a372c70c817a8013000402283870142087c1e28049020600240178055068a075c12240558002386c43b402f800235ec023821f078a040c1398059012605e443b802f09ea04146fe40098002011c004805902f20712004c001008a0124081823f03f60e1c050800300de388c2a0853f01460fcc45d800902e60a2420e805480df00046c1806f0a250286000827f0ec2028483840458002042c038804901d23ffc000808b01ea00c403980af014a3d1c22284b1024215ec32086c7019605ac35e8d4b03de0112074c0010092040c08680e90103020406940e980020efc1c380d5081210640748368821b35ec00080490216040c08683bf070e035446884110812038407485591cf20da4873846107e6053428580ec821b034c084c081000102be0008109145202ba085c4c500020f0c0a7877881f70f0c0a784c50ef1012600080491452105c0b040f3809228a40b040a5814a0002076c2891aca17ec33a40eb824607e41708525094d037631183b501ba3782026c0310099039e1728e46800f07dc0188f610dd6001c36340d7841213cc72d8e4f0ab90326222802a817f043c00e90148173053c0618777011d02de0888f13022d00664d684e91ac6006428885ab0ef609fc05f815a814314fc2894087896201ca040ca2901c901f603880f280d301c403480f280e3027400040698006160c06940558bf64382026cef71201012e078890101bd01264d680a0807f047c0918138807b15ec0ac401b82560592000c00101ad00162bd81148003001400080de800b00f46d5807c8003073c03e80050092050407a8005000203e401f8119030a006a01fc3f5040228c2000c001000a04240a3804b02323b9c0578507007d012e00d8001000a0424297808101e901262df80f520661b4c35e81351292015200dc07d0036056201ec00501e1006e00280f1010e02e2006c0b7128d00262058172800b01f42df803d000a0b740b5400582460324025800501fa002402580f5007a02c4064852f00d2189406f82c1020601c406483b90002021c424845d027605440a581571dfe34d415d87770daa169c2d688931bb603ac08688590ad2036c447804d071d002609380fd009203240ac8005800a00241dc800d000b112c29783b902ea006c00286df213901a67f480e70e95003600686dc80970564024c04900be032407a804b01da03f413c806881db021c427807c809343a403e820b009203241dc80fd01c60d4407a804b00d200d40ba86d10a5a1c6c73e89d081b30eec06c40dd9df21114257404583a20112068c3e321b9032600080d2818b05ac0ac81f9004902960b68a2902b9022e0858166811305a451480b280e7045451480c8802f01cc2264007800e36da009c0f501ca1a0c02f400184b2005c081801300060294232808b004a01c40a1808900020fd48258ee701fe22ec0ac816b01ca017c0fa80fd027a112c23980f500163502044c017010e0222045c0170026021c01285470115029607880131b560092009c017002601f47738087002e022407880df02d6000c0ac8fe90e9634ec81985290189022610080a48027005c0438e29002603d403e8f5301ba029407d8d3503fa1b4c35e80558096355402f401784b2005a01fc3b300aa3692009c0870766004a019c00302b1005e07180030b1e062401280f502b236ac01980f101a2000401f80e5081a05ac31280fd089604f401a8d6109be1c6438f8723067634ec6ed8d5b0d820f54044810d023a3a6410880db095603b400b843a81a300f416e403f89be36bc09e80fc80673d3c0a58151027602c4093803d0206062c072840d0ca6022c058803304c203441448267055e00fa0c5c04b05b23c0a0c4c00301ea037c0c28158830f35840b3417783fe) (ReplayFast.packedGroup 5 0x4a00ec0010786087c0318049020609cc00a8876802f001407e4015800235ec1e183910936000410f85748023000404e8024800f0604000400580e200940028003002a00ba002c001020601440038005008a00e41df817c800b0004003801700a2053c09d80f5006200440b58103003a0efc0be8005023e1b8c04d401d8002005400b80e3029e009c0204007800e005c008816b00e200fc09d80d3003a0374078401d8002053c06f4007800e036a00bc00701b6000481f8007002201c400e80f5006205ac00b8043080210340578f4900561b0c1c587251eea039200bc001002205ac038803f002a001c07a80170ef6439c339802700a5005e0008007002201c400e80f5006205ac05780c900e5005600883e91dce00040818007002201c400b800300a200a400e816b01ea02bc06d801500e6188c22280ba805335ec00083c3029e1174068808f07220c9c05c82cf01c1007600084ab006e030c0a78170802f00040088071000e005c25580b9006d005e0008071002205ac00380f502b215ec00b81330202058c06380eb043e111404f8ecd0249005e2c581588023000404e80110049005604480008023000400a821f0206005c008805900ae024409480b1209e40747cb82b504c20a2200bc001056e3fe400b8015043e000c00380c104d600bc01684d50ae1005e0948001002a016c06089ad0006040c058802f070e03bc6e34015802a005c00e8457005200be01a80e2805300046bd83bf1dd2096c73c80470a85007600b8015008221ac07140178002005c02880150262040c327904d05660fbc741809900e9005e00a8457209d00560008103005e00ec1e1814f08ba014400a81d721a600740088057021e0ad400b4015800211740a781fb000e00a41938033021e007400a85c9202a097c10b8d7f065500a6000804d08ba053c1e180c301b212a4022841f00ba00a4046405d800207ec0a7805d00c20054173808c80c3000422e814f000e3dbc08780151ed20232026c00100a211740a783c303f6001c081804d0952103c02e8feb00da0bd41828015021d0176000821b067a0ad4197404d800211740a78327017e35c201dc02f000e00dc026861b007603d47a481210d92356c8728476809b014401781fb01ea00c4081804d025e00147a480d70d8e038c38e81291fe10136003804d007704cc041803a809b00bc07a90e5009900be000802f01a6038c5148ee701c9014e0b586570062031403f86c91ab6014c0c188f701a6036c32f80de80a7054c09b90ab02a901160008007008a040201cc00700720402028c0f300010116514809e8077041c09b40398af6054a00dc001078a))) (q (ReplayFast.packedGroup 4 0x3fa406d80f100363ba46ab83f9117602842768e07001a001a009cd7b01fe011c3648ddb0d8634e4133802310760b42007c0d30ac20424007803d000235ec1c388d1000a03542049029077e014408180e10032096c0bf8556801f15ec0ac856100a2040c00a80e30026003c06f4013802200147dc80fc801f001407e80010d92356c00880e300d60d4436181c10e5e0ed4007856100a2040c00a8a2901ea00c4089813f003a3f6c29980ab015a033c00f80db0026012c07883d909620254248401f876a197c25b905e8027040c47e84db0025007608980e6802b00041e1801101c60074801876b02b2007c00a84e500bd005600880f500620d8c39186cd002a01e200fc001001213ec0088077000a07fc765801f09b63a540108886803f07fc70f401d800200240404015800235ec1e1801100ee001408880b702263b7c07c40139d2a0042004c003002200bc00080092052150402481030006412c729878900260562004c001043e388c00e801f0012360c00a877a803f000410f801f002a34b2004c001043e01240818063003a0514001800903ae009402380e302b2009e3b58010804b098c0d44009800a03f400080110006044c012902901c61dac00440259af6000c008807701ea004c0ae815f009e39ac0e8811b12ba0152009c01102de) (q (ReplayFast.packedGroup 2 0x1a4000858e8007029c000c0170002000c007400182b2003c000805f0022044c07a803100f200147ed800b0d961bb40fb80f5002200c46ac40058012037a000c00f0012037c007800101ea00440188fdb0152009c07183f51bbe011c09f811300f21b246ad8ddb0012087c1e28103000a03fc009816b0136) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22432 : (runProg 6 (evenMask 217) (s22432,get4 s22432 0) p22432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h52 h56 h68 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4568 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1135,Z6512,Z1135,Z1135⟩,⟨Z2170,Z7389,Z2170,Z2170⟩,(R u57 Z3110 57)⟩,⟨⟨(R u72 Z285 72),Z5172,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1388 91),(R Z6795 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2379 u102 102),(R (R Z7596 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u56 Z3275 56)⟩,⟨⟨Z647,Z5595,Z647,Z647⟩,⟨Z1543,Z6926,Z1543,Z1543⟩,⟨(R Z2593 u116 116),Z7795,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3575⟩,⟨⟨Z883,Z6078,Z883,Z883⟩,⟨Z1813,(R (R Z7102 u21 21) u85 85),Z1813,Z1813⟩,(R u56 (R u52 Z2865 52) 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4700,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1194,Z6584,Z1194,Z1194⟩,⟨(R u108 Z2256 108),Z7506,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3173⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z5321,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨(R u91 Z1423 91),(R Z6819 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R (R Z7624 u21 21) u85 85),Z2430,Z2430⟩,Z3309⟩,⟨⟨(R u16 Z686 16),(R Z5771 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1586 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2656 52),Z7841,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3639⟩,⟨⟨Z929,(R (R Z6241 u21 21) u85 85),Z929,Z929⟩,⟨(R u101 Z1903 101),Z7142,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2932 121),Z4142⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5079,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1241 72),(R Z6715 u68 68),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2275 108),(R Z7544 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3197⟩,⟨⟨(R u74 Z497 74),Z5383,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1500,(R Z6847 u68 68),Z1500,Z1500⟩,⟨(R u108 Z2462 108),Z7699,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3359⟩,⟨⟨(R u16 Z729 16),Z5852,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1643,(R Z7011 u104 104),Z1643,Z1643⟩,(R u101 Z2740 101),Z3713⟩,⟨⟨(R u91 Z979 91),Z6358,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1998 101),Z7317,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2949 57),Z4304⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5136,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u74 Z1345 74),(R Z6745 u68 68),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2322 101),(R (R Z7575 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3233⟩,⟨⟨(R u91 Z550 91),(R Z5454 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1520,(R Z6877 u68 68),Z1520,Z1520⟩,⟨(R u52 Z2554 52),Z7761,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3469⟩,⟨⟨(R u16 Z778 16),(R Z6010 u68 68),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7065,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2806,Z3805⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R (R Z6413 u21 21) u85 85),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u108 Z2144 108),Z7356,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2981 121),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4580 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,Z6546,Z1139,Z1139⟩,⟨(R u108 Z2198 108),(R (R Z7489 u21 21) u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z321 u8 8),Z5180,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1393 91),(R Z6804 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,(R (R Z7602 u21 21) u85 85),Z2388,Z2388⟩,Z3280⟩,⟨⟨Z666,(R Z5667 u36 36),Z666,Z666⟩,⟨Z1551,Z6949,Z1551,Z1551⟩,⟨Z2632,(R Z7806 u104 104),Z2632,Z2632⟩,Z3594⟩,⟨⟨Z906,Z6094,Z906,Z906⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7112,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,(R u56 Z2869 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4914,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,(R Z6620 u104 104),Z1201,Z1201⟩,⟨(R u108 Z2262 108),Z7522,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3181⟩,⟨⟨Z406,Z5341,Z406,Z406⟩,⟨(R u91 Z1427 91),(R Z6824 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R (R Z7631 u21 21) u85 85),Z2434,Z2434⟩,(R Z3315 u120 120)⟩,⟨⟨(R u74 Z703 74),(R Z5778 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1596 91),Z6986,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u52 Z2665 52) 56),Z3645⟩,⟨⟨Z933,Z6254,Z933,Z933⟩,⟨(R u37 Z1960 37),Z7160,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2936 121),(R Z4150 u36 36)⟩⟩,⟨⟨⟨Z88,Z5083,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6722 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z7556,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3201⟩,⟨⟨(R u74 Z506 74),Z5401,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1504,(R Z6853 u68 68),Z1504,Z1504⟩,⟨(R (R Z2485 u80 80) u104 104),Z7735,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3376⟩,⟨⟨Z761,(R Z5954 u68 68),Z761,Z761⟩,⟨(R Z1655 u80 80),Z7024,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 Z2764 56),Z3724⟩,⟨⟨Z989,(R Z6371 u104 104),Z989,Z989⟩,⟨(R u57 Z2067 57),(R (R Z7322 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2953 57),(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5150 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1353 74),(R (R (R Z6766 u21 21) u68 68) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2341,(R (R Z7579 u21 21) u85 85),Z2341,Z2341⟩,Z3251⟩,⟨⟨(R u91 Z558 91),Z5475,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1528,Z6889,Z1528,Z1528⟩,⟨Z2573,(R Z7770 u104 104),Z2573,Z2573⟩,Z3489⟩,⟨⟨(R u16 Z784 16),(R Z6023 u68 68),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1759 u102 102),Z7084,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2824,Z3830⟩,⟨⟨Z1107,(R (R (R Z6419 u21 21) u85 85) u104 104),Z1107,Z1107⟩,⟨(R u74 Z2150 74),Z7361,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4476 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4587 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,Z6558,Z1148,Z1148⟩,⟨(R u108 Z2205 108),(R (R (R Z7493 u21 21) u85 85) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u72 Z331 72),Z5190,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1397 27),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2404,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2404,Z2404⟩,Z3291⟩,⟨⟨Z671,Z5736,Z671,Z671⟩,⟨(R u27 Z1560 27),Z6956,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u116 116),(R Z7811 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3614⟩,⟨⟨Z913,Z6105,Z913,Z913⟩,⟨(R u101 Z1894 101),(R Z7129 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 Z2873 56),Z4080⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5057,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 Z1219 56),Z6654,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2266 108),Z7529,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3186⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5366,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1446,(R Z6833 u68 68),Z1446,Z1446⟩,⟨(R u16 Z2439 16),Z7647,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3322⟩,⟨⟨Z707,Z5796,Z707,Z707⟩,⟨Z1606,Z6998,Z1606,Z1606⟩,(R u37 Z2708 37),Z3670⟩,⟨⟨(R u27 Z941 27),Z6270,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),Z7171,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2941 121),Z4188⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5093,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6729 u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2304 101),Z7565,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3205⟩,⟨⟨(R u74 Z510 74),Z5431,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1509,(R (R Z6861 u68 68) u104 104),Z1509,Z1509⟩,⟨(R u121 Z2519 121),(R Z7743 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3384⟩,⟨⟨Z766,(R Z5974 u68 68),Z766,Z766⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7029,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2784,Z3749⟩,⟨⟨(R u52 Z1005 52),Z6390,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2109 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2973 121),Z4360⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5155 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),(R (R Z6771 u68 68) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R (R Z7585 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3260⟩,⟨⟨(R u16 Z582 16),Z5492,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1533,Z6895,Z1533,Z1533⟩,⟨Z2585,(R Z7775 u104 104),Z2585,Z2585⟩,Z3539⟩,⟨⟨(R u16 Z796 16),(R (R Z6050 u21 21) u85 85),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1763 u102 102),Z7090,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2854 u120 120),Z3854⟩,⟨⟨Z1111,(R (R Z6429 u21 21) u85 85),Z1111,Z1111⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7369,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4669,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1181,(R Z6572 u104 104),Z1181,Z1181⟩,⟨(R u108 Z2250 108),(R (R Z7500 u21 21) u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3155⟩,⟨⟨(R u72 Z335 72),(R Z5276 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1402 27),(R (R (R Z6813 u21 21) u68 68) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,(R (R Z7618 u21 21) u85 85),Z2418,Z2418⟩,Z3297⟩,⟨⟨Z679,Z5752,Z679,Z679⟩,⟨(R u27 Z1571 27),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7834,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3632⟩,⟨⟨Z922,Z6136,Z922,Z922⟩,⟨(R u101 Z1898 101),Z7136,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2915 57),Z4126⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5070,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1233 72),Z6670,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2270 108),Z7538,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3193⟩,⟨⟨(R u65 Z450 65),(R Z5377 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u85 85),(R Z6842 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2449,(R Z7661 u104 104),Z2449,Z2449⟩,Z3351⟩,⟨⟨(R Z721 u80 80),Z5841,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1626 16),Z7003,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u101 Z2729 101),Z3692⟩,⟨⟨(R u91 Z970 91),Z6284,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1974 37),Z7311,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121),Z4256⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5113,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,(R Z6737 u68 68),Z1307,Z1307⟩,⟨(R u101 Z2313 101),(R (R Z7569 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3209⟩,⟨⟨(R u27 Z531 27),Z5443,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,(R Z6872 u68 68),Z1515,Z1515⟩,⟨Z2537,Z7754,Z2537,Z2537⟩,Z3441⟩,⟨⟨(R Z772 u80 80),(R Z5984 u68 68),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7036,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2802 u102 102) u120 120),Z3757⟩,⟨⟨(R Z1036 u68 68),(R (R Z6404 u21 21) u85 85),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2134,Z7343,Z2134,Z2134⟩,(R u121 Z2977 121),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5165,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R Z6777 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2361,(R (R Z7591 u21 21) u85 85),Z2361,Z2361⟩,(R u56 Z3266 56)⟩,⟨⟨Z639,(R Z5550 u36 36),Z639,Z639⟩,⟨Z1538,(R (R Z6919 u21 21) u85 85),Z1538,Z1538⟩,⟨(R Z2589 u116 116),Z7788,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3566⟩,⟨⟨(R u65 Z859 65),Z6062,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1788 u36 36),(R (R Z7097 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2858,Z3868⟩,⟨⟨Z1115,Z6460,Z1115,Z1115⟩,⟨Z2160,Z7383,Z2160,Z2160⟩,(R u108 Z3094 108),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4570 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1136,Z6534,Z1136,Z1136⟩,⟨(R Z2193 u44 44),Z7390,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z287 72),Z5175,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1389 91),(R Z6797 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2380 u102 102),(R (R (R Z7597 u21 21) u85 85) u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3276⟩,⟨⟨Z656,(R Z5612 u36 36),Z656,Z656⟩,⟨Z1544,Z6931,Z1544,Z1544⟩,⟨Z2594,Z7796,Z2594,Z2594⟩,Z3577⟩,⟨⟨Z894,Z6080,Z894,Z894⟩,⟨Z1814,(R (R Z7104 u21 21) u85 85),Z1814,Z1814⟩,(R u56 (R u52 Z2866 52) 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4724,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u85 85),Z6592,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2257 108),Z7507,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3174⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z5328,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u91 Z1424 91),(R Z6820 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R (R Z7625 u21 21) u85 85),Z2431,Z2431⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 Z687 16),(R Z5773 u36 36),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1590 91),(R (R Z6970 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7846,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3641⟩,⟨⟨Z930,(R (R Z6242 u21 21) u85 85),Z930,Z930⟩,⟨(R (R u101 Z1904 101) u102 102),Z7143,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u121 Z2933 121),Z4144⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5080,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u72 Z1244 72),(R (R (R Z6718 u21 21) u68 68) u85 85),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2276,(R Z7545 u104 104),Z2276,Z2276⟩,Z3198⟩,⟨⟨(R u74 Z499 74),Z5388,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1501,(R (R Z6848 u68 68) u104 104),Z1501,Z1501⟩,⟨Z2464,Z7718,Z2464,Z2464⟩,Z3372⟩,⟨⟨(R u16 Z732 16),Z5854,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1647,(R Z7013 u104 104),Z1647,Z1647⟩,(R Z2748 u85 85),Z3716⟩,⟨⟨(R u91 Z980 91),Z6362,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1999 101),Z7318,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2950 57),Z4320⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5141,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u74 Z1347 74),(R Z6746 u68 68),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2325,(R (R Z7576 u21 21) u85 85),Z2325,Z2325⟩,Z3239⟩,⟨⟨(R u91 Z554 91),Z5462,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1521,(R Z6881 u68 68),Z1521,Z1521⟩,⟨(R u52 Z2556 52),Z7762,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3470⟩,⟨⟨(R u16 Z780 16),(R Z6018 u68 68),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7067,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 Z2808 56),Z3811⟩,⟨⟨(R (R Z1041 u68 68) u116 116),(R (R Z6414 u21 21) u85 85),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u108 Z2145 108),Z7357,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2982 121),(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4584 u36 36),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,Z6549,Z1140,Z1140⟩,⟨(R u108 Z2200 108),(R (R Z7490 u21 21) u85 85),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z322 u8 8),Z5181,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1394,(R Z6805 u68 68),Z1394,Z1394⟩,⟨Z2389,(R (R Z7603 u21 21) u85 85),Z2389,Z2389⟩,(R u56 Z3281 56)⟩,⟨⟨Z668,(R Z5671 u36 36),Z668,Z668⟩,⟨Z1552,Z6950,Z1552,Z1552⟩,⟨Z2636,(R Z7807 u104 104),Z2636,Z2636⟩,Z3596⟩,⟨⟨Z907,Z6096,Z907,Z907⟩,⟨(R u37 Z1879 37),Z7113,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 (R u52 Z2870 52) 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4979,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,(R Z6624 u104 104),Z1202,Z1202⟩,⟨(R u108 Z2263 108),(R Z7523 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3182⟩,⟨⟨(R u1 Z417 1),(R Z5342 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1428 91),(R Z6826 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z7632 u21 21) u85 85),Z2435,Z2435⟩,(R Z3316 u120 120)⟩,⟨⟨(R u74 Z704 74),(R Z5780 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1597 91),(R Z6993 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 (R Z2671 u36 36) 52),Z3651⟩,⟨⟨Z934,Z6257,Z934,Z934⟩,⟨(R u37 Z1961 37),Z7161,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2938 121),(R Z4152 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5085,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6723 u68 68) u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z7558,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3202⟩,⟨⟨(R u74 Z507 74),Z5403,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1505,(R Z6854 u68 68),Z1505,Z1505⟩,⟨(R u57 Z2490 57),Z7736,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3378⟩,⟨⟨Z763,(R Z5966 u68 68),Z763,Z763⟩,⟨(R Z1656 u80 80),Z7025,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 Z2766 56),Z3742⟩,⟨⟨Z1001,(R Z6372 u104 104),Z1001,Z1001⟩,⟨(R u57 Z2076 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z2954 57),Z4342⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5151 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1355,(R Z6767 u68 68),Z1355,Z1355⟩,⟨Z2342,(R (R (R Z7580 u21 21) u85 85) u104 104),Z2342,Z2342⟩,Z3257⟩,⟨⟨Z560,Z5479,Z560,Z560⟩,⟨Z1529,Z6891,Z1529,Z1529⟩,⟨Z2574,(R Z7771 u104 104),Z2574,Z2574⟩,Z3491⟩,⟨⟨(R u16 Z787 16),(R Z6026 u68 68),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u102 102),Z7085,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2843,Z3835⟩,⟨⟨Z1108,(R (R (R Z6420 u21 21) u85 85) u104 104),Z1108,Z1108⟩,⟨(R u74 Z2152 74),Z7364,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 (R u27 Z3015 27) 57),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4588 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1170 u21 21),Z6562,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2207,(R (R Z7495 u21 21) u85 85),Z2207,Z2207⟩,(R u121 Z3144 121)⟩,⟨⟨(R u72 Z332 72),Z5192,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1398 27),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2405,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2405,Z2405⟩,Z3293⟩,⟨⟨(R u16 Z673 16),Z5737,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1564 27),(R (R Z6960 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u116 116),(R Z7815 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3615⟩,⟨⟨Z914,Z6106,Z914,Z914⟩,⟨(R u101 Z1895 101),Z7131,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R u52 Z2876 52) 56),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5065,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1229,Z6662,Z1229,Z1229⟩,⟨(R u108 Z2267 108),(R Z7531 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3187⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5371,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1469 u21 21),(R Z6837 u68 68),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2443,Z7650,Z2443,Z2443⟩,Z3326⟩,⟨⟨(R u74 Z714 74),Z5799,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u16 Z1618 16),Z6999,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u37 Z2712 37),Z3689⟩,⟨⟨(R u27 Z954 27),Z6272,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),(R (R Z7307 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2942 121),Z4196⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5095,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6730 u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2307 101),Z7566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3206⟩,⟨⟨(R u74 Z511 74),Z5432,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1510,(R (R Z6862 u68 68) u104 104),Z1510,Z1510⟩,⟨(R u121 Z2523 121),(R Z7745 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3385⟩,⟨⟨Z768,(R Z5975 u68 68),Z768,Z768⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7030,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2788,Z3750⟩,⟨⟨(R u52 Z1008 52),Z6396,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z2112,(R (R Z7329 u21 21) u85 85),Z2112,Z2112⟩,(R u121 Z2974 121),Z4362⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5156 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),(R Z6773 u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R (R Z7587 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3262⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5496,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨Z1534,Z6896,Z1534,Z1534⟩,⟨Z2586,Z7782,Z2586,Z2586⟩,Z3540⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z6052 u21 21) u85 85),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1765,Z7092,Z1765,Z1765⟩,(R Z2855 u120 120),Z3859⟩,⟨⟨Z1112,(R (R Z6430 u21 21) u85 85),Z1112,Z1112⟩,⟨(R u108 Z2157 108),(R Z7371 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,Z6578,Z1182,Z1182⟩,⟨(R u108 Z2251 108),Z7502,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3158⟩,⟨⟨Z352,Z5304,Z352,Z352⟩,⟨(R u27 Z1404 27),(R (R (R Z6815 u21 21) u68 68) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R (R Z7620 u21 21) u85 85),Z2424,Z2424⟩,Z3302⟩,⟨⟨Z680,(R Z5760 u36 36),Z680,Z680⟩,⟨(R u91 Z1580 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2651 52),Z7835,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3633⟩,⟨⟨Z924,Z6159,Z924,Z924⟩,⟨(R u101 Z1899 101),(R Z7137 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57),Z4130⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5072,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1235 72),Z6682,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2271 108),(R Z7540 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3194⟩,⟨⟨(R u74 Z488 74),(R Z5379 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1495 u85 85),(R Z6843 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u16 Z2450 16),(R Z7664 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3352⟩,⟨⟨Z724,Z5844,Z724,Z724⟩,⟨Z1628,Z7004,Z1628,Z1628⟩,(R u101 Z2732 101),Z3696⟩,⟨⟨(R u91 Z971 91),(R (R Z6349 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1995 101),(R Z7312 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2946,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5125,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1329,(R Z6738 u68 68),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3210⟩,⟨⟨(R u91 Z541 91),(R Z5444 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1516,(R Z6873 u68 68),Z1516,Z1516⟩,⟨Z2541,Z7756,Z2541,Z2541⟩,Z3443⟩,⟨⟨(R Z773 u80 80),(R Z5990 u68 68),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7054,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2803 u102 102) u120 120),Z3763⟩,⟨⟨(R Z1037 u116 116),(R (R Z6405 u21 21) u85 85),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2138 u44 44),Z7344,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2978 121),Z4412⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5166,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z6778 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R (R Z7592 u21 21) u85 85),Z2371,Z2371⟩,(R u56 Z3269 56)⟩,⟨⟨Z640,Z5571,Z640,Z640⟩,⟨Z1539,Z6921,Z1539,Z1539⟩,⟨(R Z2590 u116 116),Z7789,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3569⟩,⟨⟨(R u65 Z866 65),Z6066,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,(R (R Z7098 u21 21) u85 85),Z1799,Z1799⟩,(R u56 (R u52 Z2860 52) 56),Z3874⟩,⟨⟨Z1132,Z6488,Z1132,Z1132⟩,⟨(R u74 Z2161 74),Z7385,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u108 Z3097 108),Z4552⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4572 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,(R Z6538 u104 104),Z1137,Z1137⟩,⟨(R Z2194 u44 44),Z7395,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z298 u102 102),Z5176,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1390 91),(R (R Z6798 u68 68) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2381 u102 102),(R (R Z7599 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u56 Z3278 56)⟩,⟨⟨Z657,(R Z5616 u36 36),Z657,Z657⟩,⟨Z1545,(R (R Z6946 u21 21) u85 85),Z1545,Z1545⟩,⟨(R u52 Z2597 52),(R Z7803 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3579⟩,⟨⟨Z896,Z6082,Z896,Z896⟩,⟨Z1817,(R (R Z7105 u21 21) u85 85),Z1817,Z1817⟩,(R u56 Z2867 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4728,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1199,Z6596,Z1199,Z1199⟩,⟨(R u108 Z2258 108),Z7510,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3178⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z5337,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1425 91),(R (R Z6821 u68 68) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,(R (R Z7626 u21 21) u85 85),Z2432,Z2432⟩,(R Z3312 u120 120)⟩,⟨⟨Z691,(R Z5774 u36 36),Z691,Z691⟩,⟨(R u91 Z1591 91),Z6976,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7848,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3642⟩,⟨⟨Z931,Z6249,Z931,Z931⟩,⟨Z1958,Z7144,Z1958,Z1958⟩,(R u121 Z2934 121),Z4146⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5081,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1249 u120 120),(R Z6719 u68 68),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2278 37),Z7554,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3199⟩,⟨⟨(R u74 Z501 74),Z5398,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1502,(R Z6850 u68 68),Z1502,Z1502⟩,⟨(R u108 Z2467 108),Z7720,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3373⟩,⟨⟨(R u16 Z733 16),Z5872,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1650,(R Z7014 u104 104),Z1650,Z1650⟩,Z2753,Z3718⟩,⟨⟨(R u91 Z982 91),Z6368,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2000 101),Z7319,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57),Z4324⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5146,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u74 Z1349 74),(R Z6747 u68 68),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2329,(R (R Z7577 u21 21) u85 85),Z2329,Z2329⟩,Z3245⟩,⟨⟨(R u91 Z555 91),(R Z5472 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1525,(R Z6882 u68 68),Z1525,Z1525⟩,⟨(R u52 Z2557 52),Z7767,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3472⟩,⟨⟨(R u16 Z781 16),(R Z6020 u68 68),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1737 u38 38),(R (R Z7082 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 Z2810 56),Z3816⟩,⟨⟨Z1095,(R (R (R Z6417 u21 21) u85 85) u104 104),Z1095,Z1095⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7359,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4444⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4585 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1141,Z6550,Z1141,Z1141⟩,⟨(R u108 Z2201 108),(R (R Z7491 u21 21) u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z323 u8 8),Z5184,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1395 27),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R (R Z7604 u21 21) u85 85),Z2392,Z2392⟩,(R u56 Z3282 56)⟩,⟨⟨Z669,Z5688,Z669,Z669⟩,⟨(R u27 Z1554 27),(R Z6951 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,(R Z7809 u104 104),Z2639,Z2639⟩,Z3603⟩,⟨⟨Z908,Z6098,Z908,Z908⟩,⟨(R u37 Z1885 37),Z7119,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 (R u52 Z2871 52) 56),Z4052⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5005,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1205 56),(R Z6626 u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2264 108),Z7525,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3183⟩,⟨⟨(R u1 Z424 1),Z5352,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1429 91),(R Z6829 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R Z7644 u104 104),Z2437,Z2437⟩,Z3317⟩,⟨⟨Z705,(R Z5782 u36 36),Z705,Z705⟩,⟨(R u91 Z1598 91),Z6995,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z3661⟩,⟨⟨Z935,(R Z6261 u104 104),Z935,Z935⟩,⟨(R u37 Z1962 37),Z7162,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2939 121),Z4178⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5086,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6725 u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),Z7559,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3203⟩,⟨⟨(R u74 Z508 74),Z5405,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1506,(R Z6855 u68 68),Z1506,Z1506⟩,⟨(R u57 Z2493 57),Z7740,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3380⟩,⟨⟨Z764,(R Z5968 u68 68),Z764,Z764⟩,⟨(R Z1657 u80 80),Z7026,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 Z2768 56),Z3743⟩,⟨⟨(R u52 Z1002 52),Z6382,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u121 Z2096 121),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2955 57),Z4348⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5152 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1377 27),(R Z6768 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2345,(R (R Z7582 u21 21) u85 85),Z2345,Z2345⟩,Z3258⟩,⟨⟨Z565,Z5482,Z565,Z565⟩,⟨Z1530,Z6892,Z1530,Z1530⟩,⟨Z2577,(R Z7773 u104 104),Z2577,Z2577⟩,Z3495⟩,⟨⟨(R u16 Z790 16),(R Z6028 u68 68),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1761 u102 102),Z7086,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2850,Z3837⟩,⟨⟨Z1109,(R (R Z6425 u21 21) u85 85),Z1109,Z1109⟩,⟨(R u108 Z2154 108),Z7367,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4664,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,Z6566,Z1173,Z1173⟩,⟨Z2211,(R (R Z7498 u21 21) u85 85),Z2211,Z2211⟩,(R u121 Z3149 121)⟩,⟨⟨(R u72 Z333 72),Z5203,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u27 Z1399 27),(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2406,Z2406⟩,Z3294⟩,⟨⟨(R u16 Z674 16),Z5750,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1565 27),(R (R Z6961 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u116 116),(R Z7816 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3619⟩,⟨⟨Z918,(R (R Z6117 u21 21) u85 85),Z918,Z918⟩,⟨(R u101 Z1896 101),Z7132,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 (R u52 Z2877 52) 56),Z4116⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5066,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1230 72),Z6666,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2268 108),Z7533,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3188⟩,⟨⟨(R u65 Z443 65),(R Z5375 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1476,(R Z6839 u68 68),Z1476,Z1476⟩,⟨(R u16 Z2444 16),Z7654,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3339⟩,⟨⟨(R u74 Z715 74),Z5805,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u16 Z1620 16),Z7000,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u37 Z2714 37),Z3690⟩,⟨⟨(R u91 Z964 91),Z6274,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),Z7308,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2943 121),Z4212⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5100,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6732 u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2310 101),(R (R Z7567 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3207⟩,⟨⟨(R u27 Z518 27),(R Z5433 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1511,(R Z6869 u68 68),Z1511,Z1511⟩,⟨(R u121 Z2529 121),(R Z7746 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩,⟨⟨Z770,(R (R (R Z5978 u21 21) u68 68) u85 85),Z770,Z770⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7034,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2797,Z3752⟩,⟨⟨Z1016,(R (R Z6401 u21 21) u85 85),Z1016,Z1016⟩,⟨Z2117,(R (R Z7331 u21 21) u85 85),Z2117,Z2117⟩,(R u121 Z2975 121),Z4364⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z5159,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),(R Z6774 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R (R Z7588 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3263⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z5497,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1536,Z6898,Z1536,Z1536⟩,⟨Z2587,Z7784,Z2587,Z2587⟩,Z3563⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z6056,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1786 u36 36),Z7094,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2856 u120 120),Z3861⟩,⟨⟨Z1113,(R (R Z6438 u21 21) u85 85),Z1113,Z1113⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z7372 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R Z3075 u44 44),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,Z6580,Z1183,Z1183⟩,⟨(R u108 Z2254 108),Z7503,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3168⟩,⟨⟨(R u72 Z382 72),Z5316,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1421 91),(R (R (R Z6816 u21 21) u68 68) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,(R (R Z7621 u21 21) u85 85),Z2427,Z2427⟩,Z3303⟩,⟨⟨Z681,(R Z5767 u36 36),Z681,Z681⟩,⟨(R u91 Z1584 91),(R (R Z6966 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7836,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3635⟩,⟨⟨Z925,Z6237,Z925,Z925⟩,⟨(R u101 Z1901 101),Z7139,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57),Z4136⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5077,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1238,Z6712,Z1238,Z1238⟩,⟨(R u108 Z2272 108),(R Z7541 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3195⟩,⟨⟨(R u74 Z491 74),(R Z5380 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1498 u85 85),(R Z6845 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2451 16),(R Z7665 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3353⟩,⟨⟨(R u16 Z726 16),Z5845,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1634,Z7008,Z1634,Z1634⟩,(R u101 Z2734 101),Z3707⟩,⟨⟨(R u91 Z973 91),(R (R Z6350 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1996 101),Z7314,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2947 57),Z4292⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5128 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1330 u10 10),(R (R Z6740 u68 68) u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),(R (R Z7572 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3211⟩,⟨⟨(R u91 Z544 91),Z5448,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,(R Z6875 u68 68),Z1518,Z1518⟩,⟨(R u52 Z2545 52),Z7758,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3446⟩,⟨⟨(R Z774 u80 80),(R Z5994 u68 68),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z7057,Z1712,Z1712⟩,(R Z2804 u102 102),Z3799⟩,⟨⟨(R (R Z1038 u68 68) u116 116),(R (R Z6406 u21 21) u85 85),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7347,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z2979 121),Z4416⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5169,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R (R (R Z6793 u21 21) u68 68) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2376 u102 102),(R (R Z7594 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u56 Z3272 56)⟩,⟨⟨Z642,Z5587,Z642,Z642⟩,⟨Z1540,Z6922,Z1540,Z1540⟩,⟨(R Z2591 u116 116),Z7790,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3570⟩,⟨⟨(R u65 Z872 65),Z6068,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1801,(R (R (R Z7099 u21 21) u85 85) u104 104),Z1801,Z1801⟩,(R u56 Z2862 56),Z3875⟩,⟨⟨Z1133,Z6494,Z1133,Z1133⟩,⟨(R u74 Z2162 74),Z7386,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R Z3100 u116 116),(R Z4556 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4578 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1138,(R Z6539 u104 104),Z1138,Z1138⟩,⟨(R u108 Z2197 108),Z7396,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z300,Z5177,Z300,Z300⟩,⟨(R u91 Z1391 91),(R Z6800 u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R Z7600 u21 21) u85 85),Z2382,Z2382⟩,(R u56 Z3279 56)⟩,⟨⟨Z665,Z5656,Z665,Z665⟩,⟨Z1548,Z6947,Z1548,Z1548⟩,⟨(R u52 Z2600 52),(R Z7805 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3589⟩,⟨⟨Z904,Z6090,Z904,Z904⟩,⟨(R u108 Z1846 108),Z7109,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 Z2868 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4910,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),Z6600,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2259 108),Z7516,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3180⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z5340,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1426 91),(R Z6823 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,(R (R Z7630 u21 21) u85 85),Z2433,Z2433⟩,(R Z3314 u120 120)⟩,⟨⟨(R u74 Z702 74),(R Z5776 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1592 91),Z6979,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2662 52),Z7852,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3644⟩,⟨⟨Z932,Z6250,Z932,Z932⟩,⟨(R u37 Z1959 37),Z7158,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2935 121),Z4148⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z6720 u68 68),Z1254,Z1254⟩,⟨(R u37 Z2281 37),Z7555,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3200⟩,⟨⟨(R u74 Z504 74),Z5400,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1503,(R Z6851 u68 68),Z1503,Z1503⟩,⟨(R u108 Z2473 108),Z7721,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3375⟩,⟨⟨Z739,Z5918,Z739,Z739⟩,⟨(R Z1653 u80 80),(R Z7015 u104 104),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u56 Z2755 56),Z3719⟩,⟨⟨Z985,(R Z6369 u104 104),Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7321 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2952 57),Z4328⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5148 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z1350 74),(R Z6765 u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2333,(R (R Z7578 u21 21) u85 85),Z2333,Z2333⟩,Z3246⟩,⟨⟨(R u91 Z557 91),Z5474,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1527,(R (R Z6888 u21 21) u85 85),Z1527,Z1527⟩,⟨Z2560,Z7768,Z2560,Z2560⟩,Z3475⟩,⟨⟨(R u16 Z783 16),(R Z6021 u68 68),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1752,Z7083,Z1752,Z1752⟩,(R u56 Z2815 56),Z3823⟩,⟨⟨Z1106,(R (R (R Z6418 u21 21) u85 85) u104 104),Z1106,Z1106⟩,⟨Z2148,Z7360,Z2148,Z2148⟩,(R u57 (R u27 Z3012 27) 57),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4586 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u85 85),Z6551,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z2203 108),(R (R Z7492 u21 21) u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z324 u8 8),Z5185,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1396 27),(R (R (R Z6807 u21 21) u68 68) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2401,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2401,Z2401⟩,(R u56 Z3284 56)⟩,⟨⟨Z670,(R Z5716 u36 36),Z670,Z670⟩,⟨(R u27 Z1558 27),Z6953,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2641 u116 116),(R Z7810 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3613⟩,⟨⟨Z911,Z6100,Z911,Z911⟩,⟨(R (R u37 Z1888 37) u38 38),Z7122,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 (R u52 Z2872 52) 56),Z4064⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5020 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 Z1210 56),(R Z6628 u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2265 108),Z7526,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3184⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5363 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1430 91),(R Z6830 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z7646,Z2438,Z2438⟩,Z3321⟩,⟨⟨Z706,(R Z5788 u36 36),Z706,Z706⟩,⟨Z1603,Z6996,Z1603,Z1603⟩,(R u37 Z2703 37),Z3663⟩,⟨⟨Z936,Z6269,Z936,Z936⟩,⟨(R u37 Z1969 37),Z7170,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2940 121),Z4184⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5092 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6728 u68 68),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),Z7560,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204⟩,⟨⟨(R u74 Z509 74),Z5409,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1507,(R (R Z6858 u68 68) u104 104),Z1507,Z1507⟩,⟨(R u121 Z2516 121),(R Z7742 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩,⟨⟨Z765,(R Z5973 u68 68),Z765,Z765⟩,⟨(R Z1658 u80 80),Z7028,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2778 u38 38),Z3746⟩,⟨⟨Z1003,Z6383,Z1003,Z1003⟩,⟨(R u121 Z2102 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2956 57),Z4358⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5154 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1378 91),(R Z6769 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,(R (R Z7583 u21 21) u85 85),Z2348,Z2348⟩,Z3259⟩,⟨⟨(R u16 Z570 16),Z5488,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1531,(R Z6893 u104 104),Z1531,Z1531⟩,⟨Z2584,(R Z7774 u104 104),Z2584,Z2584⟩,Z3538⟩,⟨⟨(R u16 Z793 16),Z6032,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1762,(R Z7087 u104 104),Z1762,Z1762⟩,(R Z2853 u120 120),Z3841⟩,⟨⟨Z1110,(R (R Z6426 u21 21) u85 85),Z1110,Z1110⟩,⟨(R u108 Z2155 108),Z7368,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1180,(R Z6570 u104 104),Z1180,Z1180⟩,⟨Z2222,(R (R Z7499 u21 21) u85 85),Z2222,Z2222⟩,(R u121 Z3150 121)⟩,⟨⟨(R u72 Z334 72),Z5205,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1400 27),(R (R (R Z6812 u21 21) u68 68) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2412,Z2412⟩,Z3296⟩,⟨⟨(R u16 Z675 16),Z5751,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1570 27),(R (R Z6962 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,(R Z7817 u104 104),Z2646,Z2646⟩,Z3620⟩,⟨⟨Z920,(R (R Z6118 u21 21) u85 85),Z920,Z920⟩,⟨(R u101 Z1897 101),Z7134,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u56 (R u52 Z2878 52) 56),Z4124⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1232,Z6668,Z1232,Z1232⟩,⟨(R u108 Z2269 108),Z7534,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3192⟩,⟨⟨(R u65 Z447 65),(R Z5376 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1483,(R (R Z6840 u68 68) u104 104),Z1483,Z1483⟩,⟨(R u16 Z2445 16),Z7655,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3341⟩,⟨⟨(R u74 Z716 74),Z5814,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u16 Z1622 16),(R Z7001 u104 104),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R Z2722 u21 21),Z3691⟩,⟨⟨(R u91 Z967 91),Z6282,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),Z7310,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2944 121),(R Z4216 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5108,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6735 u21 21) u68 68) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2311 101),(R (R Z7568 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3208⟩,⟨⟨(R u27 Z522 27),Z5441,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,(R Z6871 u68 68),Z1513,Z1513⟩,⟨(R u121 Z2532 121),(R Z7747 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3390⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5980 u21 21) u68 68) u85 85),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7035,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2800 u102 102) u120 120),Z3756⟩,⟨⟨Z1026,(R (R Z6402 u21 21) u85 85),Z1026,Z1026⟩,⟨Z2122,Z7334,Z2122,Z2122⟩,(R u121 Z2976 121),Z4380⟩⟩,⟨⟨⟨Z247,Z5162,Z247,Z247⟩,⟨(R u91 Z1382 91),(R Z6776 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R (R (R Z7589 u21 21) u85 85) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3264⟩,⟨⟨Z618,Z5508,Z618,Z618⟩,⟨Z1537,Z6900,Z1537,Z1537⟩,⟨(R Z2588 u116 116),Z7786,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3564⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6060,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1787 u36 36),(R (R Z7096 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2857 u120 120),Z3866⟩,⟨⟨Z1114,(R (R Z6441 u21 21) u85 85),Z1114,Z1114⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z7375 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u108 Z3090 108),Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4688,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1184,Z6582,Z1184,Z1184⟩,⟨(R u108 Z2255 108),(R Z7504 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3172⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R Z5317 u36 36),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u91 Z1422 91),(R (R (R Z6817 u21 21) u68 68) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,(R (R Z7622 u21 21) u85 85),Z2429,Z2429⟩,Z3306⟩,⟨⟨(R u16 Z685 16),(R Z5769 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1585 91),(R (R Z6968 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7840,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3637⟩,⟨⟨Z927,Z6240,Z927,Z927⟩,⟨(R u101 Z1902 101),Z7140,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2931 121),Z4140⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5078 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1239 72),(R Z6713 u68 68),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u108 Z2274 108),(R Z7543 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3196⟩,⟨⟨(R u74 Z495 74),(R Z5381 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1499 u85 85),(R Z6846 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u16 Z2455 16),Z7688,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3355⟩,⟨⟨(R u16 Z728 16),Z5850,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1641,(R Z7010 u104 104),Z1641,Z1641⟩,(R u101 Z2738 101),Z3708⟩,⟨⟨(R u91 Z977 91),Z6356,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1997 101),Z7315,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2948 57),Z4296⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5131,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,(R Z6742 u68 68),Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R (R Z7573 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3219⟩,⟨⟨(R u91 Z546 91),Z5452,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1519,(R Z6876 u68 68),Z1519,Z1519⟩,⟨(R u52 Z2553 52),Z7760,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3449⟩,⟨⟨(R Z775 u80 80),(R Z6006 u68 68),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7059,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z3803⟩,⟨⟨(R (R Z1039 u68 68) u116 116),(R (R Z6410 u21 21) u85 85),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R (R Z2143 u10 10) u44 44),Z7351,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,(R u121 Z2980 121),Z4424⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5171,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1387 91),(R Z6794 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2377 u102 102),(R (R Z7595 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u56 Z3273 56)⟩,⟨⟨Z643,Z5591,Z643,Z643⟩,⟨Z1542,(R Z6924 u104 104),Z1542,Z1542⟩,⟨Z2592,Z7794,Z2592,Z2592⟩,Z3572⟩,⟨⟨(R Z878 u85 85),(R Z6072 u104 104),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1812,(R (R Z7101 u21 21) u85 85),Z1812,Z1812⟩,(R u56 (R u52 Z2864 52) 56),Z3876⟩,⟨⟨Z1134,Z6509,Z1134,Z1134⟩,⟨(R u74 Z2163 74),Z7387,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3105,(R Z4564 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22432 ok22432)
