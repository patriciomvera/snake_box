import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s28547 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 417827) (lf 9150611967044938924060) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 1044956067815817308) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 1153049056546455584) (lf 2023639) (lf 2023639))) (node (node (lf 1204243) (lf 1144021519011135528) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 891787497708224520) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 1071978764487606314) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6241394717) (lf 139651400097918) (lf 6241394717) (lf 6241394717)) (node (lf 11806492703664571351072) (lf 999897532694511624) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 131407143526599) (lf 1152999578522697742) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326221) (lf 8781641085360360095824) (lf 3326221) (lf 3326221))) (node (node (lf 8412526037914533249156) (lf 900825488791437336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 135800692441124) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 8707854079378573721626) (lf 140203773452495) (lf 140203773452495)) (lf 3178833))) (node (node (node (lf 1597579) (lf 878304192388087836) (lf 1597579) (lf 1597579)) (node (lf 417831) (lf 1008916278968844328) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 639585916024897544) (lf 14698569883) (lf 14698569883)) (node (lf 16980599019) (lf 936838887815807012) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838725143) (lf 1026927929504596020) (lf 5838725143) (lf 5838725143)) (node (lf 4094074909) (lf 1144037464077221984) (lf 4094074909) (lf 4094074909)) (node (lf 70925010313249) (lf 9445669789237164769288) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 8781541995173441486908) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52231030448159) (lf 1135024766928781398) (lf 52231030448159) (lf 52231030448159)) (node (lf 1630279) (lf 135799216046094) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 8560226076996030562318) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 8781713156148537688168) (lf 3277089) (lf 3277089))) (node (node (lf 10920940896786378440740) (lf 9150593950447406153752) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1712209) (lf 140746078707754) (lf 1712209) (lf 1712209)) (node (lf 70926084153425) (lf 108856349114400) (lf 70926084153425) (lf 70926084153425)) (lf 3342687))) (node (node (node (lf 10134610055) (lf 1116999920441557020) (lf 10134610055) (lf 10134610055)) (node (lf 2023575) (lf 7084360467899201519662) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 74769609523208) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 8781650068370359042084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165338640520) (lf 1135014320964337722) (lf 101165338640520) (lf 101165338640520)) (node (lf 1135012671898730652) (lf 9150593984532266614870) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15504023779) (lf 6051225688587089690638) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002361) (lf 1044956066809086020) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18144022470681) (lf 125357412712548) (lf 18144022470681) (lf 18144022470681)) (node (lf 127557309112518) (lf 990876586591281178) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925227) (lf 846761396367786010) (lf 1925227) (lf 1925227)) (lf 3391797)) (node (node (lf 3959808043) (lf 756690506821730332) (lf 3959808043) (lf 3959808043)) (node (lf 14430134419) (lf 122057803939908) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1153024867290284064) (lf 2056419) (lf 2056419)) (lf 3391859))) (node (node (node (lf 1269899) (lf 1144021518340046878) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1144024268595511348) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 8117306057544056471560) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 129749620391978) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618172539944263818) (lf 1144019867797536832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 135805256138803) (lf 12953575583) (lf 12953575583)) (node (lf 134705812644005) (lf 738668407033200654) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162371) (lf 8707800060372300988486) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 1144050654123114616) (lf 1351717) (lf 1351717)) (node (lf 1925327) (lf 114354578415648) (lf 1925327) (lf 1925327)) (node (lf 138554371817700) (lf 1153006175592464410) (lf 138554371817700) (lf 138554371817700)) (lf 3440961)) (node (node (lf 11745419407) (lf 8265006121918684200988) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 999907980940656710) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 999913472794427424) (lf 16712114405) (lf 16712114405)) (lf 3383707)))) (node (node (node (node (lf 1161964990027153414) (lf 1026904287253135384) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1466531) (lf 1134992876326748188) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1112519964609069148) (lf 8120967193) (lf 8120967193)) (node (lf 141303956283625) (lf 846766893926006820) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 1035935128356700206) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 1008922878186094676) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 1044909887320522760) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 1153051255569743914) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6241624093) (lf 1026937276360065108) (lf 6241624093) (lf 6241624093)) (node (lf 141300197728441) (lf 1071955126732570632) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076843046387410583718) (lf 891790796243107854) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260687) (lf 8781650092559614853200) (lf 3260687) (lf 3260687))) (node (node (lf 3154452519) (lf 963880281621315608) (lf 3154452519) (lf 3154452519)) (node (lf 6375989263) (lf 1044925280483172388) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983726) (lf 90162772344864) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3293521))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515699) (lf 1117002670025932840) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 639585918440816648) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 1062939679261229092) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 1144039663100477540) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010214945) (lf 8781641045777941495816) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590897) (lf 999907975236206660) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 86441664369572614550798358) (lf 1035951072684589152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127008023060679) (lf 999897533097164814) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 8560280120191559106574) (lf 128108608659625) (lf 128108608659625)) (lf 3408169)) (node (node (lf 92919941079177) (lf 1143997876692451352) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513271053890756686) (lf 891816085010481203) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323209296) (lf 127550328487968) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3457381))) (node (node (node (lf 13356032135) (lf 878300893987373086) (lf 13356032135) (lf 13356032135)) (node (lf 3825639465) (lf 9371954891426951331886) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344028) (lf 936823494652723208) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 8781713118765142343716) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 101165338640520) (lf 963877535526600768) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592315) (lf 1144037459111051360) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 738668406630514702) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1044957166320730180) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 53328528793625) (lf 1135032463510175844) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044949476249747592) (lf 1071941381091909658) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726115) (lf 1044919782924877850) (lf 15906726115) (lf 15906726115)) (lf 3359031)) (node (node (lf 499755) (lf 7084360458003596869660) (lf 499755) (lf 499755)) (node (lf 6241820741) (lf 127551335628868) (lf 6241820741) (lf 6241820741)) (node (lf 1728691) (lf 122052099473440) (lf 1728691) (lf 1728691)) (lf 3408249))) (node (node (node (lf 1216014782356905990) (lf 878307491728326696) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711622809) (lf 9298023806540972556346) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 9445471630853560107016) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 990900775847247914) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830107) (lf 123158724870211) (lf 2214830107) (lf 2214830107)) (node (lf 17114325179) (lf 135798813097992) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004452) (lf 7674584203072756809742) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3547567) (lf 8707854103567829532742) (lf 3547567) (lf 3547567))) (node (node (lf 6778429477) (lf 7084252369413516525592) (lf 6778429477) (lf 6778429477)) (node (lf 1925339) (lf 120958292295712) (lf 1925339) (lf 1925339)) (node (lf 138554371768524) (lf 891797393312874522) (lf 138554371768524) (lf 138554371768524)) (lf 3195205)) (node (node (lf 16040452239) (lf 1008916278163537948) (lf 16040452239) (lf 16040452239)) (node (lf 118211661586583) (lf 1071965574978715718) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 1153035862406725664) (lf 16980549845) (lf 16980549845)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 107212585173016) (lf 1335429) (lf 1335429)) (node (lf 103916265447589) (lf 1008893185466564638) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 1062971565098647603) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 1044925280483098660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704687641) (lf 1144021519413788718) (lf 5704687641) (lf 5704687641)) (node (lf 4094124061) (lf 1008923977697722454) (lf 4094124061) (lf 4094124061)) (node (lf 70925010329681) (lf 7674737322161552801800) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881518900173848766) (lf 990895278289092668) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 120958896808090) (lf 1135023667417153620) (lf 120958896808090) (lf 120958896808090)) (node (lf 565315) (lf 98415820406798) (lf 565315) (lf 565315)) (node (lf 62129454243941) (lf 1044913185855406094) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277077) (lf 8781713142954398154832) (lf 3277077) (lf 3277077))) (node (node (lf 11745419427) (lf 1144024266716463128) (lf 11745419427) (lf 11745419427)) (node (lf 16040730831) (lf 12013043754) (lf 16040730831) (lf 16040730831)) (node (lf 70926084202605) (lf 936838887815544864) (lf 70926084202605) (lf 70926084202605)) (lf 3195229))) (node (node (node (lf 1006706695) (lf 1008892087766876188) (lf 1006706695) (lf 1006706695)) (node (lf 2023609) (lf 9371954888128416448552) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 8781289765007005958152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 8560181053094384680996) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021021) (lf 139651399532656) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 8781650052977196253192) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889525313) (lf 1153030364848504900) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606218043535) (lf 1117015865977405536) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 738675004706947098) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 8781650056275731136526) (lf 136904835899593) (lf 136904835899593)) (lf 3162411)) (node (node (lf 11342749833) (lf 9150296715071022415900) (lf 11342749833) (lf 11342749833)) (node (lf 15101206735) (lf 1044938474622779443) (lf 15101206735) (lf 15101206735)) (node (lf 1007715) (lf 103358656905248) (lf 1007715) (lf 1007715)) (lf 3285391))) (node (node (node (lf 145138219294726) (lf 954870333990141982) (lf 145138219294726) (lf 145138219294726)) (node (lf 8120705081) (lf 8412553066105004310580) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1062924286098145288) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 1044938474622779434) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10404368998033204142098) (lf 1026926277485690944) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341807) (lf 1035953266137808996) (lf 4228341807) (lf 4228341807)) (node (lf 59930162274341) (lf 891790796242812942) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224555201) (lf 1062977062656868420) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53330676293657) (lf 1117019164512288870) (lf 53330676293657) (lf 53330676293657)) (node (lf 1486246157188972610) (lf 98417296834592) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1941613) (lf 738675004102967322) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 892965) (lf 810733702350274588) (lf 892965) (lf 892965)) (node (lf 696389) (lf 130853897093188) (lf 696389) (lf 696389)) (node (lf 8121131109) (lf 140746078847008) (lf 8121131109) (lf 8121131109)) (lf 3539321))) (node (node (node (lf 11745353871) (lf 963877533915988008) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558541550665770) (lf 1008908578629353530) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 936823494652805128) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872510601273245884) (lf 990906273405468714) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6241361947) (lf 126457260105830) (lf 6241361947) (lf 6241361947)) (node (lf 1581121) (lf 846775145363636232) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 8781388847497343172622) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227913) (lf 8781650087062056714310) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 8264852997332330070040) (lf 125906229436579) (lf 125906229436579)) (node (lf 14832771277) (lf 135805524607008) (lf 14832771277) (lf 14832771277)) (node (lf 69826572574767) (lf 1044919782925172762) (lf 69826572574767) (lf 69826572574767)) (lf 3342661)) (node (node (lf 12953444521) (lf 8265096193911231774748) (lf 12953444521) (lf 12953444521)) (node (lf 1108003719927611542) (lf 1112511167710609488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 1071977664975962144) (lf 16443416757) (lf 16443416757)) (lf 878287699444989976)))) (node (node (node (node (lf 1335431) (lf 711654512359882780) (lf 1335431) (lf 1335431)) (node (lf 1098979476296319140) (lf 900818892795314216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853147) (lf 1153049056546455603) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 7305757420083579682852) (lf 8523849851) (lf 8523849851))) (node (node (lf 1243039680132481042) (lf 954870335466537012) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 68723839311925) (lf 1035951073020133472) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 8117504215927661133832) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841393) (lf 1071960072789721148) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 18144022454287) (lf 1026938375871692886) (lf 18144022454287) (lf 18144022454287)) (node (lf 1859779) (lf 78068748468238) (lf 1859779) (lf 1859779)) (node (lf 62129454243881) (lf 8117459183229922230286) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326235) (lf 8781650099156684619868) (lf 3326235) (lf 3326235))) (node (node (lf 15503515783) (lf 8265105198911463276568) (lf 15503515783) (lf 15503515783)) (node (lf 13893165199) (lf 120952453488682) (lf 13893165199) (lf 13893165199)) (node (lf 70926084202577) (lf 1071946878649925664) (lf 70926084202577) (lf 70926084202577)) (lf 3162463))) (node (node (node (lf 4764852231) (lf 1035935127148740636) (lf 4764852231) (lf 4764852231)) (node (lf 1564839) (lf 1035920280788975656) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 7305604282303086018568) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492541) (lf 8191345250811324891172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2214797321) (lf 1035935129162006586) (lf 2214797321) (lf 2214797321)) (node (lf 139100905971869) (lf 9150548947436481200212) (lf 139100905971869) (lf 139100905971869)) (node (lf 1153045214564942032) (lf 8781713103371979554824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926620958785) (lf 1062963868517138500) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 999903581552459926) (lf 1144037463741677664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 128107132035271) (lf 135800021352474) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 8781713106670514438158) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359023)) (node (node (lf 128104447385737) (lf 900812294920142876) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 114361222430788) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 999902477677985824) (lf 2007267) (lf 2007267)) (lf 3457393))) (node (node (node (lf 13490266249) (lf 1026907585788018718) (lf 13490266249) (lf 13490266249)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 6936714436824497684488) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224653533) (lf 108856349327402) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 102815008792731) (lf 107215269527616) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 1144050653250650224) (lf 8523341871) (lf 8523341871)) (node (lf 128108474425509) (lf 1044913185855111182) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770506747171569856) (lf 1153051255569743940) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10625756967207516209176) (lf 136352529055856) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925325) (lf 103358119960608) (lf 1925325) (lf 1925325)) (node (lf 8389501029) (lf 8707601877799440515098) (lf 8389501029) (lf 8389501029)) (lf 3309885)) (node (node (lf 61026049777679) (lf 8264979100320919928860) (lf 61026049777679) (lf 61026049777679)) (node (lf 134155184283858) (lf 936857579513495603) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 1062958370958917664) (lf 8389566549) (lf 8389566549)) (lf 3416479))) (node (node (node (lf 14026924169) (lf 1035935127954047016) (lf 14026924169) (lf 14026924169)) (node (lf 855787295844221082) (lf 109964048597056) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 1152996279987814408) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457138711704186634616894) (lf 1071971067906097194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270365) (lf 136352864755832) (lf 270365) (lf 270365)) (node (lf 11806492703664705601592) (lf 936823494652878856) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608643271) (lf 936826793187688462) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195149) (lf 9445795924111591833670) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436549) (lf 900815593186639896) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 90163376373796) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332567638062) (lf 8707800036183045177370) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293511)) (node (node (lf 12886327464) (lf 9298167905236374257692) (lf 12886327464) (lf 12886327464)) (node (lf 8120885333) (lf 1071971067906097203) (lf 8120885333) (lf 8120885333)) (node (lf 974935) (lf 1071978764487606304) (lf 974935) (lf 974935)) (lf 878300893584719896))))) (node (node (node (node (node (lf 286727) (lf 963877532842246168) (lf 286727) (lf 286727)) (node (lf 417811) (lf 1035913683719208988) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 1062970465587003443) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 1071986461069115424) (lf 2039929) (lf 2039929))) (node (node (lf 221203) (lf 878300895061114926) (lf 221203) (lf 221203)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 936823494653018120) (lf 6510338141) (lf 6510338141)) (node (lf 141304358756543) (lf 1071984262045827114) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51131384602653) (lf 963886881576763476) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575613) (lf 1112516660436992008) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 846754799835119630) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162383) (lf 9445723872015111913552) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682161262724) (lf 8265006119719660945432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731143) (lf 936838887815667748) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 9445723842328297963546) (lf 140203773452463) (lf 140203773452463)) (lf 3211601))) (node (node (node (lf 1335443) (lf 864776899690758172) (lf 1335443) (lf 1335443)) (node (lf 417815) (lf 1026930677478359080) (lf 417815) (lf 417815)) (node (lf 16846119067) (lf 6051171642093026263048) (lf 16846119067) (lf 16846119067)) (node (lf 16980599003) (lf 990882084149559332) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 1035935128759353396) (lf 10268893331) (lf 10268893331)) (node (lf 8389107765) (lf 1035953272043389028) (lf 8389107765) (lf 8389107765)) (node (lf 8657838161) (lf 8191345235418162102280) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 8560280145480326545468) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52228882915351) (lf 1144031966183538774) (lf 52228882915351) (lf 52228882915351)) (node (lf 12027736550504854511682) (lf 936826793187762190) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 8707800029585975410702) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326241) (lf 9445795942803289505896) (lf 3326241) (lf 3326241))) (node (node (lf 10920940896786378440712) (lf 9371954879332323426328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756686) (lf 140754065293354) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 111225898279995991999184976) (lf 114354578341920) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 1135014318951071772) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361316282518) (lf 1008916279371497518) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 846751500763136008) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 8707908128071660404772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268885128) (lf 1144021520219095098) (lf 10268885128) (lf 10268885128)) (node (lf 1135011022429913244) (lf 1035951067114553440) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15772475619) (lf 6936669404126758780942) (lf 15772475619) (lf 15772475619)) (node (lf 141304359002337) (lf 1062970465587003460) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 35736342749213) (lf 1117018061242564708) (lf 35736342749213) (lf 35736342749213)) (node (lf 114362699792520) (lf 990890334647713818) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449976939) (lf 84666959003674) (lf 7449976939) (lf 7449976939)) (lf 3424565)) (node (node (lf 10994736881380318601250) (lf 9150341751067296202780) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043744303020015894674) (lf 135804584968260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 108856349327392) (lf 2056403) (lf 2056403)) (lf 3424627))) (node (node (node (lf 2195484) (lf 878297596123529256) (lf 2195484) (lf 2195484)) (node (lf 16711688377) (lf 8486511179185817124916) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 8191093033839028895752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 130849266237482) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8043618171440365453450) (lf 1144021520621748288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 135805658841139) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 6936714440123032567822) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 8781587036667273412678) (lf 3227907) (lf 3227907))) (node (node (lf 3557105701) (lf 1144050657881211000) (lf 3557105701) (lf 3557105701)) (node (lf 1695883) (lf 114361222430752) (lf 1695883) (lf 1695883)) (node (lf 130307833233612) (lf 846761396904886298) (lf 130307833233612) (lf 130307833233612)) (lf 3522881)) (node (node (lf 16040452263) (lf 864776897878818844) (lf 16040452263) (lf 16040452263)) (node (lf 6376054855) (lf 1112516664597741638) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 1044949469739221024) (lf 16712114389) (lf 16712114389)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1026927927625547800) (lf 1106053) (lf 1106053)) (node (lf 1466515) (lf 9298275991627431346204) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1153042459476590643) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 90164517224484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 945853788618670227) (lf 107214061568046) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723839311931) (lf 116561655234644) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338129) (lf 1062924286098440200) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 1153052355081388074) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121508719730843) (lf 1035944475614822484) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559293) (lf 1153057303420731400) (lf 17248559293) (lf 17248559293)) (node (lf 9076870068535266164902) (lf 936826793187901454) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326223) (lf 9445732879214366670928) (lf 3326223) (lf 3326223))) (node (node (lf 6912548903) (lf 1008916277895102488) (lf 6912548903) (lf 6912548903)) (node (lf 7449731087) (lf 1062947929356861476) (lf 7449731087) (lf 7449731087)) (node (lf 1076488969238724782) (lf 846766893925957664) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342673))) (node (node (node (lf 11074084997) (lf 954870333855924252) (lf 11074084997) (lf 11074084997)) (node (lf 1564857) (lf 1144024267790204968) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 8117206978352254140424) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 1071946878650187812) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472891) (lf 126457259884646) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212113) (lf 9445723832432693313544) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889590881) (lf 1044943972181000260) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 87421577519247) (lf 123154631360608) (lf 87421577519247) (lf 87421577519247)) (node (lf 118210990497927) (lf 1044913185855266830) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 8707854072781503954958) (lf 136904835915977) (lf 136904835915977)) (lf 3424553)) (node (node (lf 128104447402149) (lf 7084261378811794538524) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271053890756686) (lf 990895278289027123) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132188991568) (lf 129749620178976) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 837756401438113822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120639541) (lf 7084387492795500675124) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 990866690986475528) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 9445795905419894161444) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12349284488) (lf 1008911878976176192) (lf 12349284488) (lf 12349284488)) (node (lf 4362592303) (lf 9298276029010826690656) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 78068144406542) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358772929) (lf 1062971565098647620) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53330676293663) (lf 1144039659006836836) (lf 53330676293663) (lf 53330676293663)) (node (lf 127557309112456) (lf 1153006175592538138) (lf 127557309112456) (lf 127557309112456)) (node (lf 16846266603) (lf 1062934181702795290) (lf 16846266603) (lf 16846266603)) (lf 3408183)) (node (node (lf 7315365931) (lf 900818891990007836) (lf 7315365931) (lf 7315365931)) (node (lf 7852499029) (lf 135805256138820) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056518695862450) (lf 127550328700960) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3424633))) (node (node (node (lf 1216014783430647814) (lf 109962438205480) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9150449853405299277976) (lf 1008916280176803898) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 846751500763217928) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345000124) (lf 999907975236206634) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830107) (lf 123158725681248) (lf 2214830107) (lf 2214830107)) (node (lf 12819226783) (lf 74770213584904) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 8117306060842591354894) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 9445723866517553774662) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927599102173218) (lf 7822122132363240767512) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1794187) (lf 135804584968224) (lf 1794187) (lf 1794187)) (node (lf 1957999) (lf 936833390257668122) (lf 1957999) (lf 1957999)) (lf 3227973)) (node (node (lf 131403384938639) (lf 109961632677916) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 1153030368271532102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 999920069864292384) (lf 16980549813) (lf 16980549813)) (lf 3277185)))) (node (node (node (node (lf 1597573) (lf 1116999920173121560) (lf 1597573) (lf 1597573)) (node (lf 134702859460773) (lf 9371954882630858309662) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967087323) (lf 1071978764487606323) (lf 14967087323) (lf 14967087323)) (node (lf 1121531563521933496) (lf 1071946878649974820) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5704687645) (lf 878304193998700596) (lf 5704687645) (lf 5704687645)) (node (lf 8389107771) (lf 1117010368754810966) (lf 8389107771) (lf 8389107771)) (node (lf 53332689952801) (lf 8117459179931387346952) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 999902477678051388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120958896808090) (lf 1144030866671910996) (lf 120958896808090) (lf 120958896808090)) (node (lf 581699) (lf 135799215751182) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 1062927584633323534) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326229) (lf 9445795929609149972560) (lf 3326229) (lf 3326229))) (node (node (lf 15503515811) (lf 7896161310237346398232) (lf 15503515811) (lf 15503515811)) (node (lf 14027448463) (lf 16576446506) (lf 14027448463) (lf 14027448463)) (node (lf 62129856946257) (lf 990882084149297184) (lf 62129856946257) (lf 62129856946257)) (lf 3244381))) (node (node (node (lf 2617319431) (lf 1008913529384468508) (lf 2617319431) (lf 2617319431)) (node (lf 1564851) (lf 8486529186987256873000) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 9445372551661757775880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 8117504231320823922724) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 1144050658216755320) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564942032) (lf 9445732839631948070920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889394241) (lf 990906273405468740) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122608365592719) (lf 1135030264486920288) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 84665818234906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 8707908115977032499214) (lf 136904835899561) (lf 136904835899561)) (lf 3195179)) (node (node (lf 15637749925) (lf 9297870667660967264284) (lf 15637749925) (lf 15637749925)) (node (lf 15101206729) (lf 1071960072789655603) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 891816085010481184) (lf 679987) (lf 679987)) (lf 3309935))) (node (node (node (lf 145138219417609) (lf 963877533244899358) (lf 145138219417609) (lf 145138219417609)) (node (lf 3825541145) (lf 837768494254080052) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701911) (lf 1071931485487104008) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224719085) (lf 1062952873400696874) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10404369013426501156891) (lf 1026927930309902400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 9150621013826612281444) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280644) (lf 936826793187606542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141303956119745) (lf 1071984262045827140) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1695949) (lf 135800692178976) (lf 1695949) (lf 1695949)) (node (lf 68727060930661) (lf 6936714446720102334490) (lf 68727060930661) (lf 68727060930661)) (lf 3440955)) (node (node (lf 892989) (lf 9150395794262824747036) (lf 892989) (lf 892989)) (node (lf 6241820741) (lf 135805658841156) (lf 6241820741) (lf 6241820741)) (node (lf 8121131093) (lf 936857579513495584) (lf 8121131093) (lf 8121131093)) (lf 3187075))) (node (node (node (lf 13892837519) (lf 1008913530189774888) (lf 13892837519) (lf 13892837519)) (node (lf 94905178124558541550665754) (lf 9371954898024021098554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 990866690986557448) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 999913472794427434) (lf 2089087) (lf 2089087))) (node (node (lf 4093878299) (lf 126457260564582) (lf 4093878299) (lf 4093878299)) (node (lf 70922862567457) (lf 98415418048520) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118798886) (lf 9445471634152094990350) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260681) (lf 9445732873716808532038) (lf 3260681) (lf 3260681))) (node (node (lf 99517145063557) (lf 9297870665461944008728) (lf 99517145063557) (lf 99517145063557)) (node (lf 15906513101) (lf 130849266098208) (lf 15906513101) (lf 15906513101)) (node (lf 69826438291503) (lf 1071941381092048922) (lf 69826438291503) (lf 69826438291503)) (lf 3162439)) (node (node (lf 1433769) (lf 8265105201110486532124) (lf 1433769) (lf 1433769)) (node (lf 1108007568553853078) (lf 1044949469739221043) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 1153042459476590624) (lf 991351) (lf 991351)) (lf 711652313336627224)))) (node (node (node (node (lf 1597575) (lf 756690508633669660) (lf 1597575) (lf 1597575)) (node (lf 466995) (lf 8264952085320225423400) (lf 466995) (lf 466995)) (node (lf 14967070931) (lf 1153057309863182440) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 8560136017098110894116) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243039680132513810) (lf 963877534721294388) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 4362575901) (lf 123158725001312) (lf 4362575901) (lf 4362575901)) (node (lf 6510321697) (lf 8560226073697495678984) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841345) (lf 1153024867290349628) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 52229017165851) (lf 1035945575126450262) (lf 52229017165851) (lf 52229017165851)) (node (lf 1459221260487139394) (lf 98415820488718) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66527500754985) (lf 8707754993589701623822) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490079) (lf 9445732885811436437596) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 127550328561706) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186217) (lf 1153011673150554144) (lf 70926084186217) (lf 70926084186217)) (lf 3211615))) (node (node (node (lf 10134560903) (lf 85771236016156) (lf 10134560903) (lf 10134560903)) (node (lf 1564823) (lf 9150620980841263448104) (lf 1564823) (lf 1564823)) (node (lf 139103322218709) (lf 8117261021547782684680) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 8560280132286187012132) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 270361) (lf 107214866874426) (lf 270361) (lf 270361)) (node (lf 864795044787683484) (lf 8486511196778003169364) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140752589668560) (lf 9445795890026731372552) (lf 140752589668560) (lf 140752589668560)) (node (lf 70926084087873) (lf 1071971067906097220) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 999903581552459918) (lf 1035953267949748324) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912455614601) (lf 891797393312735258) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425576) (lf 9445804900524521013262) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440943)) (node (node (lf 15637881001) (lf 8264898035527627112476) (lf 15637881001) (lf 15637881001)) (node (lf 14698586323) (lf 135803645329476) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1044938474622779424) (lf 2007251) (lf 2007251)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 107212987826206) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622761) (lf 954873084245606452) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 738665110243147784) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653501) (lf 114354578554922) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 102814874558611) (lf 1116998270033264704) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 135798813253640) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681061) (lf 1062927584633028622) (lf 130307497681061) (lf 130307497681061)) (node (lf 1157564759124213952) (lf 8117504250012521594950) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11208532131) (lf 138551552344176) (lf 11208532131) (lf 11208532131)) (node (lf 1679499) (lf 103366105989152) (lf 1679499) (lf 1679499)) (node (lf 139104127639781) (lf 891797393312661530) (lf 139104127639781) (lf 139104127639781)) (lf 3350935)) (node (node (lf 11142112669538808283150) (lf 837755300114546716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376307922) (lf 936857586157355078) (lf 16376307922) (lf 16376307922)) (node (lf 8389566517) (lf 1071965570347876384) (lf 8389566517) (lf 8389566517)) (lf 3441021))) (node (node (node (lf 1712271) (lf 107213658914856) (lf 1712271) (lf 1712271)) (node (lf 1126004373065261234) (lf 1144024269400817728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 846751501300236296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 1153035862406725674) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 4093911069) (lf 136352865214584) (lf 4093911069) (lf 4093911069)) (node (lf 96718788228421268288241696) (lf 990866690986631176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777095) (lf 990869989521440782) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244301) (lf 8191345275000580702288) (lf 3244301) (lf 3244301))) (node (node (lf 810740302977712260) (lf 6862999526919656341528) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6376005711) (lf 98417296883748) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 8781587012478017601562) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3342663)) (node (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 999920075568562268) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 1153043558988234784) (lf 2040055) (lf 2040055)) (lf 864774700667502616))))) (node (node (node (node (node (lf 548871) (lf 1008889888743620632) (lf 548871) (lf 548871)) (node (lf 1482931) (lf 9150620974244193681436) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 1062970470351863900) (lf 6510256153) (lf 6510256153)) (node (lf 8658034793) (lf 1153051255569743904) (lf 8658034793) (lf 8658034793))) (node (node (lf 10403111059) (lf 109964250431534) (lf 10403111059) (lf 10403111059)) (node (lf 35738222026805) (lf 1144019866925006912) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 990866690986770440) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824415) (lf 1153049056546455594) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 499741) (lf 1008922877850550356) (lf 499741) (lf 499741)) (node (lf 17248559295) (lf 1062947927477813256) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394310) (lf 8117414147233648443406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211535) (lf 8560289163674697580624) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682362613892) (lf 9298023787849274884120) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302181903) (lf 936847139790258212) (lf 5302181903) (lf 5302181903)) (node (lf 140203773255855) (lf 8560289133987883630618) (lf 140203773255855) (lf 140203773255855)) (lf 3244369))) (node (node (node (lf 1597587) (lf 878307490923020316) (lf 1597587) (lf 1597587)) (node (lf 516135) (lf 1035937876733116456) (lf 516135) (lf 516135)) (node (lf 9224371956933029675162) (lf 639585916695986184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 999889283538518052) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671562903) (lf 107214464221236) (lf 10671562903) (lf 10671562903)) (node (lf 95509714830349899919687708) (lf 125357748256868) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 6510223393) (lf 8560280116893024223240) (lf 6510223393) (lf 6510223393)) (node (lf 70927023743041) (lf 936857579513495620) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 1026943869671735392) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512300269574) (lf 990869989521514510) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835916005) (lf 8781587005880947834894) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309861) (lf 9445804952201567518828) (lf 3309861) (lf 3309861))) (node (node (lf 10920940896786378424328) (lf 1116976278525575192) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 184724396580942) (lf 103366106054716) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380161132323242088) (lf 120952453414944) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391845))) (node (node (node (lf 13355835527) (lf 1144021518205829148) (lf 13355835527) (lf 13355835527)) (node (lf 1515577) (lf 1144024268192858158) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344076) (lf 74771354353672) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852675792886373586534460) (lf 8781695104366632828964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12349284502) (lf 109964250579008) (lf 12349284502) (lf 12349284502)) (node (lf 1135012671898681500) (lf 1117015860944175200) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15504007331) (lf 693632412504244238) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002305) (lf 1071977664975962180) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 53328528793629) (lf 1117018065000661092) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044949476249747592) (lf 999883785980239898) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960491) (lf 936833390257373210) (lf 7449960491) (lf 7449960491)) (lf 3473717)) (node (node (lf 4093992997) (lf 6641611578635998052380) (lf 4093992997) (lf 4093992997)) (node (lf 1744981) (lf 127550328700979) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 114354578554912) (lf 1859795) (lf 1859795)) (lf 3252619))) (node (node (node (lf 1171471) (lf 878300894658461736) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 1008905280094470196) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 8560027915313891016712) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104127525053) (lf 140746078847018) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8043618172539877081226) (lf 116561655914580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 140754065293363) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 738668408778031118) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3318163) (lf 9445669823322025230406) (lf 3318163) (lf 3318163))) (node (node (lf 6778331173) (lf 1144052856904466556) (lf 6778331173) (lf 6778331173)) (node (lf 1794243) (lf 135803645329440) (lf 1794243) (lf 1794243)) (node (lf 138554371817676) (lf 8117414153830718210074) (lf 138554371817676) (lf 138554371817676)) (lf 3547567)) (node (node (lf 12819226767) (lf 9150449837458353291292) (lf 12819226767) (lf 12819226767)) (node (lf 103367511432038389123694614) (lf 1062958375723958342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114357) (lf 1062963868517138464) (lf 16712114357) (lf 16712114357)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 1035935126880305176) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 8265006123018195828766) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 1044957166320730163) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284712) (lf 891802890870800420) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3557007385) (lf 1116999921649516590) (lf 3557007385) (lf 3557007385)) (node (lf 4094124085) (lf 1117009269243183188) (lf 4094124085) (lf 4094124085)) (node (lf 8657838175) (lf 1071931485487398920) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 891816085010546748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12617752730) (lf 116561319690324) (lf 12617752730) (lf 12617752730)) (node (lf 17248559289) (lf 806229005224329230) (lf 17248559289) (lf 17248559289)) (node (lf 9076870067985174806694) (lf 990869989521653774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195157) (lf 8707908152260916215888) (lf 3195157) (lf 3195157))) (node (node (lf 6912598055) (lf 109961364242456) (lf 6912598055) (lf 6912598055)) (node (lf 14027448519) (lf 1071946878650048548) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696787118) (lf 90164517175328) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3424599))) (node (node (node (lf 11006967941) (lf 963856091493089308) (lf 11006967941) (lf 11006967941)) (node (lf 1515687) (lf 8265096200508301541416) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 8559928836122088685576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 7674737337554715590692) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665309) (lf 1117019164847833190) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 8560289124092278980616) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 1062958370958917700) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014032031887) (lf 123158389456992) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023109831) (lf 84665818152986) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 8781641049076476379150) (lf 136904835915945) (lf 136904835915945)) (lf 3457321)) (node (node (lf 15637749927) (lf 7822131141761518780444) (lf 15637749927) (lf 15637749927)) (node (lf 184725470445649) (lf 990895284127760444) (lf 184725470445649) (lf 184725470445649)) (node (lf 1007733) (lf 130849266024480) (lf 1007733) (lf 1007733)) (lf 3408231))) (node (node (node (lf 1122313) (lf 864777999202385950) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 7896044232040197341236) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 999873890375434248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 103358656905258) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 32437673631771) (lf 1008911876090257472) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592287) (lf 9372063005305799114848) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971941) (lf 846754799298019342) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751841) (lf 1071978764487606340) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 35736342732825) (lf 1144039662764933220) (lf 35736342732825) (lf 35736342732825)) (node (lf 745551) (lf 1153057304628690970) (lf 745551) (lf 745551)) (node (lf 16040943843) (lf 1071941381091754010) (lf 16040943843) (lf 16040943843)) (lf 3424567)) (node (node (lf 892971) (lf 8264952078723155656732) (lf 892971) (lf 892971)) (node (lf 761941) (lf 129754385449028) (lf 761941) (lf 761941)) (node (lf 2007157) (lf 129749620391968) (lf 2007157) (lf 2007157)) (lf 3449251))) (node (node (node (lf 1216014783430770703) (lf 109964250382376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1531963) (lf 1035937877941076026) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 74771354435592) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445872513899808129212) (lf 1071965570347876394) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521691) (lf 125357748478052) (lf 51129505521691) (lf 51129505521691)) (node (lf 17114325167) (lf 98415417835528) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611172) (lf 8560027918612425900046) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178761) (lf 8560289158177139441734) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063587) (lf 8264843990133075312664) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925259) (lf 127550328561696) (lf 1925259) (lf 1925259)) (node (lf 69826572574823) (lf 990876586591420442) (lf 69826572574823) (lf 69826572574823)) (lf 3260741)) (node (node (lf 131404458745999) (lf 1117002669220626460) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951430) (lf 1153057307581481030) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 1044956066809085984) (lf 16443547861) (lf 16443547861)) (lf 3309953)))) (node (node (node (node (lf 1138823) (lf 1135014318682636312) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 1144001175227334686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 1071984262045827123) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315186360) (lf 1153011673150603300) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1243022086335823890) (lf 878307492533633076) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 4362575925) (lf 1144031966519083094) (lf 4362575925) (lf 4362575925)) (node (lf 70925010329633) (lf 8707754990291166740488) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 1044938474622844988) (lf 2105473) (lf 2105473))) (node (node (lf 14765490333) (lf 1008923977362178134) (lf 14765490333) (lf 14765490333)) (node (lf 1630403) (lf 738668407637180430) (lf 1630403) (lf 1630403)) (node (lf 57731273498665) (lf 1071934784022282254) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162395) (lf 8560289170271767347292) (lf 3162395) (lf 3162395))) (node (node (lf 11745419399) (lf 8265096191712208519192) (lf 11745419399) (lf 11745419399)) (node (lf 14966972615) (lf 114354578415658) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202601) (lf 1044925280483049504) (lf 70926084202601) (lf 70926084202601)) (lf 3277149))) (node (node (node (lf 4764803079) (lf 1026906486276390940) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 1026913081534218280) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 693629111553441800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889607277) (lf 8560226089090658467876) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 1144052857240010876) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095056) (lf 8707908112678497615880) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926621089889) (lf 999913472794427460) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 855771350710796430) (lf 1144037459983581280) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 846761396367941658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474212521) (lf 8781695092272004923406) (lf 128108474212521) (lf 128108474212521)) (lf 3244331)) (node (node (lf 101716168319113) (lf 6641584557038233780252) (lf 101716168319113) (lf 101716168319113)) (node (lf 1008921229322191048) (lf 108863664209988) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 111830139851395718072385586) (lf 936852081955274784) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3375473))) (node (node (node (lf 11342651529) (lf 1008893187278503966) (lf 11342651529) (lf 11342651529)) (node (lf 8120639529) (lf 9150422829054728552500) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001951) (lf 1152996279987732488) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224719069) (lf 1071960072789655594) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 1117018059967430756) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 990869989521358862) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410592) (lf 1153049056546455620) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10625756967207516225564) (lf 1144040762276560998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1679555) (lf 3422896160) (lf 1679555) (lf 1679555)) (node (lf 7584194661) (lf 8117306067439661121562) (lf 7584194661) (lf 7584194661)) (lf 3473723)) (node (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 140749501890628) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131061) (lf 990900775847247904) (lf 8121131061) (lf 8121131061)) (lf 3219847))) (node (node (node (lf 7600842271574514024582) (lf 1026913083346157608) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138001528627387) (lf 954873085050912832) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612319) (lf 1044909887320309768) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023726687) (lf 1044949469739221034) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6241361947) (lf 13422911600) (lf 6241361947) (lf 6241361947)) (node (lf 70922862534689) (lf 135798813392904) (lf 70922862534689) (lf 70922862534689)) (node (lf 108203214755541699262988326) (lf 846754799298101262) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326217) (lf 8781695123058330501190) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 15906611405) (lf 130853897093152) (lf 15906611405) (lf 15906611405)) (node (lf 110621361578709332567834702) (lf 8117459189826991996954) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211591)) (node (node (lf 1581231) (lf 1008892085954936860) (lf 1581231) (lf 1581231)) (node (lf 9076798001593970114710) (lf 1112516665268830288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 1044957166320730144) (lf 1040503) (lf 1040503)) (lf 878288798956634136)))) (node (node (node (node (lf 1204363) (lf 878294296783290396) (lf 1204363) (lf 1204363)) (node (lf 516153) (lf 900825489865179176) (lf 516153) (lf 516153)) (node (lf 16846151899) (lf 1153052355081388083) (lf 16846151899) (lf 16846151899)) (node (lf 8523833403) (lf 8781496945983028166692) (lf 8523833403) (lf 8523833403))) (node (node (lf 1243039680132513816) (lf 1008913530995081268) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 8389140541) (lf 1117015866312949856) (lf 8389140541) (lf 8389140541)) (node (lf 70925010313297) (lf 8707800026287440527368) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808625) (lf 8117459208518689669180) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 52229017165847) (lf 117660831318102) (lf 52229017165847) (lf 52229017165847)) (node (lf 178126521409602) (lf 846754799298174990) (lf 178126521409602) (lf 178126521409602)) (node (lf 66528037642341) (lf 9445624756539425865742) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178785) (lf 9445777921807710224476) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 8486511163792654336024) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 129754385449002) (lf 14966972559) (lf 14966972559)) (node (lf 62129722695761) (lf 103358119886880) (lf 62129722695761) (lf 62129722695761)) (lf 3277151))) (node (node (node (lf 11208302727) (lf 107212853608476) (lf 11208302727) (lf 11208302727)) (node (lf 2023615) (lf 1116985074618597416) (lf 2023615) (lf 2023615)) (node (lf 123709890928797) (lf 8191047997842755108872) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 9445723847825856102436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 204809) (lf 1116994971498381370) (lf 204809) (lf 204809)) (node (lf 1135012671898730676) (lf 9150593983432754987092) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140752589652176) (lf 9445804897225986129928) (lf 140752589652176) (lf 140752589652176)) (node (lf 116061638510494949099438144) (lf 1153035862406725700) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 999903581552427150) (lf 1035953271707844708) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128106595147913) (lf 891811142845382682) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 738675003700281370) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457327)) (node (node (lf 15637749897) (lf 8412471988117571960860) (lf 15637749897) (lf 15637749897)) (node (lf 14295916691) (lf 120958292295748) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 1062952873400696864) (lf 2007219) (lf 2007219)) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 1135014319085289502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622745) (lf 1008916279774150708) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424664186958) (lf 7305649318299359805448) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224522429) (lf 120952453627946) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6862900449933387776138) (lf 1116999922857476160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 135802974158899) (lf 12953575611) (lf 12953575611)) (node (lf 134706081112293) (lf 1071934784021987342) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564758855778496) (lf 8191291226307494019142) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15235063971) (lf 139651063988336) (lf 15235063971) (lf 15235063971)) (node (lf 1695939) (lf 12013043744) (lf 1695939) (lf 1695939)) (node (lf 139104127590605) (lf 936833390257455130) (lf 139104127590605) (lf 139104127590605)) (lf 3375425)) (node (node (lf 11142328850567594852390) (lf 9150422815860589019164) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134155184283858) (lf 936857582130823238) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564565) (lf 1153030364848504864) (lf 7852564565) (lf 7852564565)) (lf 3539325))) (node (node (node (lf 1712265) (lf 1116999921246863400) (lf 1712265) (lf 1712265)) (node (lf 9224227824150620029082) (lf 1008911877164236864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161129118) (lf 8117414143935113560072) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358985951) (lf 999920069864292394) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6241394717) (lf 138551888470140) (lf 6241394717) (lf 6241394717)) (node (lf 11806492703664705601568) (lf 990890333439754248) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131407277777063) (lf 1044913185855193102) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260685) (lf 8560280156475442823248) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682362613922) (lf 900818891721572376) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7449747535) (lf 846766893926080548) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 8191345245313766752282) (lf 131407411994799) (lf 131407411994799)) (lf 3162443)) (node (node (lf 434227) (lf 8486529180390187106332) (lf 434227) (lf 434227)) (node (lf 8120967255) (lf 1044956066809086003) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 1062977062656868384) (lf 2089207) (lf 2089207)) (lf 878307490654584856))))) (node (node (node (node (node (lf 286739) (lf 1008913529116033048) (lf 286739) (lf 286739)) (node (lf 1532083) (lf 1116978477548830748) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1071977664975962163) (lf 8120868889) (lf 8120868889)) (node (lf 113643749955258445950943288) (lf 1153052355081388064) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 1026916381881040942) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 9372062987713613070400) (lf 4362575931) (lf 4362575931)) (node (lf 70925010329693) (lf 999873890375729160) (lf 70925010329693) (lf 70925010329693)) (node (lf 140204578824383) (lf 1071986461069115434) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 761885) (lf 1026937272601968724) (lf 761885) (lf 761885)) (node (lf 12953559225) (lf 1071931485487259656) (lf 12953559225) (lf 12953559225)) (node (lf 9076870068535266394278) (lf 8560136005003482988558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244303) (lf 8707863116264642429008) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 954873082366558232) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 990882084149420068) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696983758) (lf 9445777885523826507802) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3260753))) (node (node (node (lf 1597603) (lf 109961632899100) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123072213014) (lf 109962437984296) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1810525) (lf 6936615357632695353352) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 1044925280483311652) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893319) (lf 1116999922052169780) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 1117018065336205412) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838113) (lf 8707854069482969071624) (lf 8657838113) (lf 8657838113)) (node (lf 70927023611969) (lf 990900775847247940) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52231030431771) (lf 1026943873429831776) (lf 52231030431771) (lf 52231030431771)) (node (lf 12027736546106338197510) (lf 990890333842407438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659657) (lf 8191345238716696985614) (lf 128108608659657) (lf 128108608659657)) (lf 3375401)) (node (node (lf 11342766245) (lf 1134990677303492632) (lf 11342766245) (lf 11342766245)) (node (lf 184725470322766) (lf 135802303053884) (lf 184725470322766) (lf 184725470322766)) (node (lf 13577380161132323242064) (lf 122052099260448) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3424613))) (node (node (node (lf 13355901063) (lf 878294296917508126) (lf 13355901063) (lf 13355901063)) (node (lf 4362543157) (lf 1008901981559586862) (lf 4362543157) (lf 4362543157)) (node (lf 8265136760400524181660) (lf 891787497707929608) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 9445777891021384646692) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 101165338640520) (lf 954870336271843392) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 1135030259722092640) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 7674539167076483022862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969569) (lf 1153042459476590660) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 35736342749209) (lf 1135032459752079460) (lf 35736342749209) (lf 35736342749209)) (node (lf 127556839325832) (lf 1044919782925033498) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 990876586591125530) (lf 16040960235) (lf 16040960235)) (lf 3522869)) (node (node (lf 352293) (lf 6862999529118679597084) (lf 352293) (lf 352293)) (node (lf 5704933445) (lf 127555362160708) (lf 5704933445) (lf 5704933445)) (node (lf 1859763) (lf 120952453627936) (lf 1859763) (lf 1859763)) (lf 3375481))) (node (node (node (lf 25840603750407) (lf 878304193193394216) (lf 25840603750407) (lf 25840603750407)) (node (lf 16711622825) (lf 9371954894725486215220) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 8707601867903835865096) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513900345131228) (lf 936857579513495594) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286173) (lf 117661167542358) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 98415417753608) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040484) (lf 7305649321597894688782) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326211) (lf 8560280150977884684358) (lf 3326211) (lf 3326211))) (node (node (lf 55528894308389) (lf 5829873772398985314328) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925315) (lf 120952453488672) (lf 1925315) (lf 1925315)) (node (lf 1135037413930598604) (lf 8560136011600552755226) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3178821)) (node (node (lf 16040583343) (lf 963880281889751068) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631495) (lf 1071965570347876403) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 1071971067906097184) (lf 16980549861) (lf 16980549861)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 83572212760600) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337380) (lf 1144024267119116318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 1112516666208354398) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 936838887815594020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5704491033) (lf 1135014320159031342) (lf 5704491033) (lf 5704491033)) (node (lf 68723570860085) (lf 1144030867007455316) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 1152996279988027400) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099733975230) (lf 936852081955340348) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14765236378) (lf 1117009268907638868) (lf 14765236378) (lf 14765236378)) (node (lf 1153027620231151800) (lf 78068748386318) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 999877188910612494) (lf 1908841) (lf 1908841)) (node (lf 3227925) (lf 9445777915210640457808) (lf 3227925) (lf 3227925))) (node (node (lf 15503532199) (lf 1117002668952191000) (lf 15503532199) (lf 15503532199)) (node (lf 14966989007) (lf 103358119960618) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712428351662) (lf 891802890870751264) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3178845))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 1515671) (lf 1008898683024703528) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 8707502788712033533960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 8117459195324550135844) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546503) (lf 109964250529850) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021045) (lf 136352864600176) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490641) (lf 8707863076682223829000) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926889525345) (lf 1071965570347876420) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 122606218076303) (lf 1117015862219309152) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093634) (lf 98416625713178) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608430249) (lf 8707863079980758712334) (lf 128108608430249) (lf 128108608430249)) (lf 3522857)) (node (node (lf 12416524453) (lf 8264852999531353325596) (lf 12416524453) (lf 12416524453)) (node (lf 14027448521) (lf 1112510066856788028) (lf 14027448521) (lf 14027448521)) (node (lf 958563) (lf 140746078634016) (lf 958563) (lf 958563)) (lf 3424615))) (node (node (node (lf 145137145552902) (lf 878307491057238046) (lf 145137145552902) (lf 145137145552902)) (node (lf 4362543129) (lf 8264979113515059462196) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 1044909887320227848) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067180221) (lf 891816085010481194) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404224882845128286226) (lf 1008913531800387648) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523358271) (lf 9372081019704308629600) (lf 8523358271) (lf 8523358271)) (node (lf 57731139018789) (lf 78069889237006) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751809) (lf 1153043558988234820) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 53330676293661) (lf 126456924340326) (lf 53330676293661) (lf 53330676293661)) (node (lf 876635) (lf 90163376324640) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 1153006175592382490) (lf 16846282987) (lf 16846282987)) (lf 3359035)) (node (node (lf 499749) (lf 8412526031313100505116) (lf 499749) (lf 499749)) (node (lf 7852433477) (lf 135805524607044) (lf 7852433477) (lf 7852433477)) (node (lf 8389599349) (lf 130849266237472) (lf 8389599349) (lf 8389599349)) (lf 3473785))) (node (node (node (lf 10671480967) (lf 954870334661230632) (lf 10671480967) (lf 10671480967)) (node (lf 33539064422427) (lf 1144024268998164538) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025097375) (lf 891787497708011528) (lf 123710025097375) (lf 123710025097375)) (node (lf 9335178535360133824700) (lf 1153030364848504874) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 237595) (lf 125357748936804) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 846751500763291656) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8707601871202370748430) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8707863110767084290118) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130211) (lf 9150287705672744402968) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478226382986) (lf 129754385448992) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129856897071) (lf 999883785980379162) (lf 62129856897071) (lf 62129856897071)) (lf 3293509)) (node (node (lf 1071961176664227982) (lf 1144024266984898588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 999913472794427443) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 1062970465587003424) (lf 16443547829) (lf 16443547829)) (lf 702645114081869848)))) (node (node (node (node (lf 1204359) (lf 1144021517937393688) (lf 1204359) (lf 1204359)) (node (lf 1098981675520925874) (lf 6862999535715749363752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846135515) (lf 1112519965414375528) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 846766894463025188) (lf 2056315) (lf 2056315))) (node (node (lf 1243039678521868306) (lf 109964250480692) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 35738221977629) (lf 1026943873765376096) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 8781541966586139164680) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841401) (lf 1062952873400762428) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302559) (lf 1026938372113596502) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 806234502782550030) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1152999578522910734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195163) (lf 8707863122861712195676) (lf 3195163) (lf 3195163))) (node (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 114361222430762) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 1062939679260966944) (lf 62129856913489) (lf 62129856913489)) (lf 3342685))) (node (node (node (lf 1543626759) (lf 1026927927893983260) (lf 1543626759) (lf 1543626759)) (node (lf 1466519) (lf 9150611973642008690728) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 693629113969360904) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889492573) (lf 8707800041680603316260) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253401) (lf 1026922978950807610) (lf 1253401) (lf 1253401)) (node (lf 139101174472861) (lf 8265105231896812109908) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668572) (lf 9445777875628221857800) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926621089857) (lf 1044949469739221060) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 999886538786652302) (lf 1144037459110920259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8486466157489704943750) (lf 98416626008090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 9445777878926756741134) (lf 136904835670185) (lf 136904835670185)) (lf 3309867)) (node (node (lf 128105521160357) (lf 6862945485923151052828) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839167571) (lf 135802974158916) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 990895278289027104) (lf 2056437) (lf 2056437)) (lf 3408241))) (node (node (node (lf 13490135177) (lf 1008913529518686238) (lf 13490135177) (lf 13490135177)) (node (lf 8120639513) (lf 9297996781644673400884) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701855) (lf 738665108498317320) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719037) (lf 1153024867290284074) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87421711769747) (lf 105562445316160) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 1117019159479058534) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132963) (lf 999877188910317582) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564759124410560) (lf 1071986461069115460) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10625756967207516225560) (lf 136348770959472) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1794253) (lf 12012830752) (lf 1794253) (lf 1794253)) (node (lf 8389533805) (lf 8560027925209495666714) (lf 8389533805) (lf 8389533805)) (lf 3506491)) (node (node (lf 61026049810447) (lf 900822190524940316) (lf 61026049810447) (lf 61026049810447)) (node (lf 14765695186) (lf 140754065293380) (lf 14765695186) (lf 14765695186)) (node (lf 8389566565) (lf 1044943972181000224) (lf 8389566565) (lf 8389566565)) (lf 3391869))) (node (node (node (lf 1171593) (lf 1026927928699289640) (lf 1171593) (lf 1171593)) (node (lf 138001394393243) (lf 1008916280579457088) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 1071931485487185928) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634747966) (lf 1062963868517138474) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51131384569883) (lf 13423370352) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806208975238779568160) (lf 891811141637423112) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 131407277777123) (lf 78069889318926) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178765) (lf 8781713137456840015942) (lf 3178765) (lf 3178765))) (node (node (lf 125905424130181) (lf 6641611576436974796824) (lf 125905424130181) (lf 125905424130181)) (node (lf 1695823) (lf 140754065293344) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 8191291202118238208026) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227975)) (node (node (lf 1581225) (lf 9150593952646429409308) (lf 1581225) (lf 1581225)) (node (lf 6510272597) (lf 1062963873282097232) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 1062971565098647584) (lf 974951) (lf 974951)) (lf 878294296514854936)))) (node (node (node (node (lf 1335435) (lf 878300893853155356) (lf 1335435) (lf 1335435)) (node (lf 516147) (lf 954873083440300072) (lf 516147) (lf 516147)) (node (lf 14967070875) (lf 1153057310265835630) (lf 14967070875) (lf 14967070875)) (node (lf 17114833147) (lf 891802890871013412) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080579607) (lf 1026919680415924276) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311901) (lf 1135030264822464608) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555735073) (lf 8781587002582412951560) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808609) (lf 8560181066288524214332) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 52229017165839) (lf 1117010368419266646) (lf 52229017165839) (lf 52229017165839)) (node (lf 178127595151426) (lf 98415820701710) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454227497) (lf 8117504219226196017166) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211553) (lf 8781713150650979549278) (lf 3211553) (lf 3211553))) (node (node (lf 57727112224777) (lf 1008889886931681304) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714383) (lf 130849266098218) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186193) (lf 4563746848) (lf 70926084186193) (lf 70926084186193)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1116978478823964700) (lf 13355786375) (lf 13355786375)) (node (lf 1368215) (lf 6862999539014284247086) (lf 1368215) (lf 1368215)) (node (lf 139103322218701) (lf 738665108095631368) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672658419772) (lf 8560289139485441769508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797321) (lf 1116999922454822970) (lf 2214797321) (lf 2214797321)) (node (lf 9298023808194401697948) (lf 1008923971792142422) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 693632410088325134) (lf 6913040483) (lf 6913040483)) (node (lf 116061638501487749844697152) (lf 999920069864292420) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 8191210140077751713934) (lf 125353654616164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035209) (lf 936833390257528858) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020815994978472) (lf 84665214173210) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375413)) (node (node (lf 8560118005452542083208) (lf 8486258964412544385052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698602707) (lf 135804450734148) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 1071960072789655584) (lf 2023603) (lf 2023603)) (lf 3359091))) (node (node (node (lf 1171595) (lf 1144001176099864606) (lf 1171595) (lf 1171595)) (node (lf 16711622837) (lf 1035937877538422836) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 7674584199774221926408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 127550328700970) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8043492070650799079562) (lf 1135014321366990912) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 135803645329459) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 1152999578522615822) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157563659344150720) (lf 8560226107782356140102) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1017911383462019235) (lf 1135043458626453624) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794255) (lf 135802974158880) (lf 1794255) (lf 1794255)) (node (lf 1135037413930598604) (lf 1062934181702877210) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408193)) (node (node (lf 11142328850567594819598) (lf 9371783744745506291740) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376365269) (lf 990900781685899334) (lf 16376365269) (lf 16376365269)) (node (lf 16980582645) (lf 990906273405468704) (lf 16980582645) (lf 16980582645)) (lf 3359103))) (node (node (node (lf 13959807112) (lf 1135014319756378152) (lf 13959807112) (lf 13959807112)) (node (lf 1126003273486450842) (lf 9150593972437638709312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 8560136001704948105224) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358887647) (lf 1044956066809085994) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4093911069) (lf 139651399639166) (lf 4093911069) (lf 4093911069)) (node (lf 11806492703664705568800) (lf 1112510063367127048) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108608413863) (lf 1062927584633110542) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293453) (lf 8707854109065387671632) (lf 3293453) (lf 3293453))) (node (node (lf 1026913085091496068) (lf 810731503327019032) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436465167) (lf 98417297096740) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485231) (lf 8560280126788628873242) (lf 140203773485231) (lf 140203773485231)) (lf 3195211)) (node (node (lf 483379) (lf 1026906484464451612) (lf 483379) (lf 483379)) (node (lf 6510272537) (lf 1044956071842349148) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 1071984262045827104) (lf 2023655) (lf 2023655)) (lf 109964250251288))))))
set_option maxRecDepth 524288 in
private def p28547 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8607f80f31a891c5e3ea87168de71bcc39050418c121b7a6b2d04101d604046b250419b6e03d46a0503f8dde1be63ea86f8a07b0c5c1b7503b9d2218dc74d4f39840e3ce23cac7950f621db281cc413088d4076314868e8e63407439841ed8d0207b42c6427d840e0b9c13e50378df21f543779035817e013a819c0ff021203cc6a3503184de36aa3d7c7cd0f5d40be1dc85ca8f831f042da47a3803205fa38dc7a30e351bce3d886f2a05b0f34217502b893610ba814c0bf00a5409e08d848f1e991e461a683c9075a10bc3c88782a04b0f14226470d8faa1c32811c3c91f8d408637e900102b13f163008fc4a03f02ec04b409b81361c3e3e2870e8e2b1c5480ec7d30ecd1e363e6878c84f7081c13d501b84d2090a391c75b0e4540662a7854d0b95405e80a8ee3070e3b7280ac37d06f63bc2809c0b901060252808c02506dd403e33f858ca01b189413d500b8632172a804c48f017e0562803c487086140163ad8700a0070d347e650018f621c823c8c7d50f210fc630083f09fff12941d64ffd9f5605ea7fdc4130cfe12b423e4ff989520eb27fbc4a307593fd630085fd08fd3fce30085fd08f1171e11a85c70a0d3fc61378d9e8caf125c2528dc68c97192c32b85ca9fdf26442048ab29fdb0d541ad8feb841608240144fe9892e12946f54fe789463b1a7f2c78b0f2e0e941a6842e9e173f947858f1b8916125c78d4f0b9fca3c0c2418f0a9fcb123425184991df53f8e07c80629fc3062c7934fdf86c20da423d4fdd815a0fba7cdc5fd05d23e6a347c5fd0d1d3f6e30c85f50d3215c433b4fd9840a097410b427980c2081c13c4703809e1c0c3e986ec9faf1be43ea86ef009d3f5618883a5063a3f4e3b487829fa30e947a9c7010eb61e2a13cc2e704f118462fd86108b7717ec2dd48cb8df60144378c7c50de121562fd8f52909b02947e880c48ff709a47a947f38fe6232c42a88048fe721343f987fa909b054442649998042007c006801506c602a44cc427383fe09ca7e8c06100be217e117822b0269212e16482cf10961d1c42f47df8fc21f7a7e7c411024a03427e6c08301a13f2e38287698faa1da27e4cf450ded3f1e1888fc39f86018a2ddc5370b753f1605883b907e13f0e18e8fc18e021d6c3b84fbf8eee1f1438347638ec61d943ee47438f9a1d0a3a7c7e10e9d1fce0a587f290ab051c0a888549f7b01841578f889f5f063c2844f97847603027a7c4d70b95255e2fd82671f2d24ae2fd85330c1d23862fd8f9691b70bb42c548d791b624ac4ab86b911ad236e46d88e10d6a232a470c6b70d7224aa1efc8e107bd24d60d082271e9e1c9a470cfaf11c11d1e17489348dd31ba43a34fbb8bfa187c3454fa581f23e927dcc205056a09642f582169f6f148c47a472d8f761cb27dac06100be11c409b493580c2081c315828091c3238435c89349f671d843e5c7cd0f953ec62f3866a909b05244264faf8d3e1a844654f9f80c2081c7cf4fad8e5a1eec3e74fab840a096410b47419b1607246c4413b8e821f2209bc137047604ea7d2c1071f493ea637c87d50e3d04fe177813e9f4f1ba43b14fa580c203bc6a34fa39afe03ac6f64fa1898213927cfc2dd04f104fe030805f016204fa3dfc5fb0bca097c30746eb8dd61efc2da4f9d898214223a0c7d90e813e6e315868e8e931bac3a482269f331d84395c7cd0e551eae3f087aa9f2f177c30747b98f761ee2497c61f0b950bde3ae82f691b7236c35d892e827f11dc09f4f3b840e3cea7cac2070bfa18ac2e54f9382ca058c44f4215840a085210cc205043109c616881c10c3607fc1384f3b8c563cea7c8c61f0d193e3e13280a9018d066e0ad819a9f1b1db4388c7b10e213e2e1dc83da8ce3106406f466d8ce216dc3364f89840e189413f4f878c0202a41dc83ee9f0b17ec2f0899a9f07081c13c4f818bf63e027b8c2ff044e3d3c3ae44ed8bf63dc2273c5ff0326131428340cb89ce16e427640c3819608bc0614f8184ce178c3094f7f95062b2435b8acc9efb17b42724f7b8d960b8c3474305861a0c14121476b8f8a1daa30ac2630c291d36113873b0f9a1d32199c315066525862fd85bb84ce18521efc961125e1a9c46d43d787ae16ec1ef4f798b6e170c1ea4f778fce1cf63dd873c9eeb082c0558f3c9343063c285499b84ce184a4ccc0a5014611ec1b58028932f26644cb899b07ee26827b9c2690c293dc613486129333264c4cc83f91329264e1fe840313253dbe0cb84c10a0d3db62f0860c9ed702c423b82ef07de170c3474f698622132c18f4f6784b20c3a7b2c6fd1ec71ec43ca4f618622134418f4737833e0142372c6e50e6d3d7e2a3836e8e4b1dbc3cf87249ebb106c2e54f5b8cbe172a7acc5470ac51cce3ea87329eaf107c1b74f55806a01427a9c5df0c211dce3e987729ea3089c39f8f4f8fc21d227a6c0b902a53d2e01c806a9e7f0bbc30f8f3e9e931bdc7a3c7d30e053d163e987149e871c5c3ea87048c8310a42ec86409e830b240ff81c1050e09c279fc5fd08e21b0c3474f3d8bfe063c1214f3b85d20a0279cc2e90c5609f279bc39f00e93cd60b7817700513cce166814b05fd3cc613080c895af17f42c18a3d832e143251dca3d15ae147c51d4a3d8a22145451e4f2f831e141a796c511097e1352795c1bb035a090a794c247050a0be2793c4bf09e5) (q (ReplayFast.packedGroup 6 0x14547aa512d895a112a392c725063d44ae7a3806ca253151c2c64fcb9f960c7a893c3c920561e5418e512580720e1403451238e16439a888c0bf2221436e07190db01bd420e1e9905f0f2a420a890c24b0be5447e0eb8f4a8e631cc418f511d812e0004027400980121dc418f511b81060342866cfe1219a1c1a829c031206a414c82f5119883204f417380e2a22f1e7c31f46f38de6054a88acfa705f1400e01890350dde1bb438b8f472005444e08c8fe08e131c240365111806243da815c3c92055443e05883f2a1e30e1c3734f8d87a243c47c6831c8e271c4c3cb510d85ca09ea885c0f90625442609881330485420e2449082a20f40fc0c25063830a00d41c083e320c544162098444a2070f9c1e150d5a1aa0612880c1710051034608d841101a143fe07c90cea1fb01040218242a0b30e0c82c50fb825a411281bc031206d407e00c81809d1f0f3480f4db59d1e36d287cc3e90785432e18a90caa1ef047c24790f5a1ce054c384d0010e1143ce032807ea1e30f4480f50ef805606c402e50ed8092090a875c0f92129439e1c490e6a00704648018068a1d3020c04b50e7823e01a2872c2e704f5438e18c90a2a1c301a47a4806286270c4c84a4e8f9d1e437e07c87d8a1bb151c7abc0611ead436e17387b0a1b302fc80b50d7899643268648062a1ab434437750d38e0a434637c8fe2a19f40dc03150cd8de240d23ebc3970fad432e2a390429f833f0482d47118e221bf2858c5e5216143267e0831ea18f152c862c5490b952b663028ad8a18715941b78633081610ca7e7c08301de3f3a860c17b02fe138c10b50bf8cb2159204cc023010205ec1068098a17b0c9c0ea84ef0b1542ee1f183249eb70dd41b7844b0a963d6a85cc4170b96152c1b74f2780be0e7c2a384df1e4d427e188909ea16f1be485ac10700c53fee2a38ffaa13b0e2484e50b389be0dd40d985690a7e004432f86592163097c30850af804605fa856c25f042d42ae1938fbf1e953c9e79390a2a1531da480a50a7833e41ec8298050a14b10842e550a386ea157c81ec65f0c9a105c81e85caa1430b943d84fcd81de3f327ebc107017a3f5c031503fa07e018a84fc10707a63f0a84ec12500d1426e32985caa1330dd484bc6590abd42561e88fc2a127187c349509185d218ac3494f4f89ba3d3a847c4c10a0d4236360866aa1170e2c0eb8992a1130d4c1b08562a10f0ee41f750858be23f62841c40d085d41a62069068a1031dc483fd00500c541f618e87730ecd41ee267831ea0f3137c2b150778df2018a83ac5e90cd541ce3b986ec877b0ef404550718cfe11e2057c0ab015e00a2837cf4700d141b62f683dc865f13ec197506b8ece103c3735069890610ba7abc39b1ead419e01f8028a0cb414c18f50638dda1dcc1924f2782ba3c9a830c51f00a1417e1e4831ca0bb103c069505b87a60c6a82cc4f1064d405e018804ea02b0f4418e500d87c61f527fdc39709f6162a7f0c03100d13ca61cb83309e4f136427b84c6932700c403547ed8732011403a47eb80ae0cc23f0c62b05d209ea3ecc3d11f8d1f5e27d83328fab00e41924791892e1e423e9c3790e011f361bc83a683db0e7c0f647c58bee3f823e1c5f107b51f0620489928c0f17dc79344f58bee13d2279c5f709e50c76188831c86370c4418d431f86220c7a1f2c5f907c917ce2f986068cf317d433c46778bea19da191c31306450c9e1898326841f07f4107432586260c923ddc2c91e511ec6103900c8f4f405c1bc90148ecb0e6c7fd472f8eca1cba2dac7cd0b691d6e3e687a680131d6c00447198eb61c62389c75b0e251c2e3ad870a86a31f541a847a98f761ea23d2c7d90f811e7e3ec87d68f331f643d247518fb21d4239cc7e10e711dfe3cf87ec8eb31e7c3ac477d8f621faa371c7c50dc51dde3e287768dcf1f4c37346e18fa61b823a5c7d30f3116d63e185b486a31dfc1a846e78efa0d42113c74b044d002637380088dc71b8c00446e18dc200227eec06100be04da7a5c3851e951fee2fd87fa9fb70b647ed4faf8bfe3eba7cec3c11fb93e462fe8f909257099c4954f7b8bfe3e727b9c5fd1ef519c603086709ed717f47b54f6f8bf63dca7b6c5fb1ed918562fd8614933717ec4cd4f378bfe3dba4d0c5ff1341038603080e081bb018406e40e380c2038a072c06101c90cde18a8336865f0c541974f2f80be3cda03ac05f00e91a2e2fe868a8503081c140427f840e09fa349c5fd0d251a362fe868c81bf018406f43c3862e0f0a309c5fb0c25183e2fd860e8c1b17ec30646918bfa1a42045c20b0115085e10282168a1317fc2844a3d8bfe28f2286c5ff0a1914162ff85048b8f17fc79745078bfe141a285c5ff0a150cd618a833486630c5419844c78632131a0afc20902bd0fb630083ec87eb18041fa43ef8c020fba1f9c60107e516fe2df85c690970b344254f858a663e1282bc3c5088d1e763d8879ca0ab0c4405e83d1009e0c74829c7690ddd410e1cb836e95b319d456c4417882e410a828c35306be111a827c1e103351ece3cf87b2a09b19d42bc504b873e41260f4858a807b062449a403b807600f4121493580a2013c12989348deb1d6c37a470180c61c043ad878b074d411e05e804e830b00d481a417d836e090a008c185002205f2822c12b0485410e20a85caa02f405c1c083831e11) (ReplayFast.packedGroup 6 0x41bc03151158fbe19da3f4d1150fd149ae2289262a4d33f4c1d4526789920f1418d5265847e07ba931c61d0cf1498603082b90882044281fc031207e014292fc5f11f15497626490c8a4b7179492a525985c20c3a92bcfdd0fe5495612f8612a4a7097c2f28214a4a30e1485e524f8d1e161a926c5f11f55492e1b6835b2493196c2b252478e560682922c2e51f05490e3328564a4830c5418b91daa47f1b0442a523d805608440da817aa47713fc0cd52398cc6172a91bc41b08f148d62818242a38b0e248e250198b96406418c9172a467127c1d44f4d81fa3d32914c4a5245148c686883a8a45f02ec0a9457b82be00a22bac0450f1215ec3d9834f0ae948b601c9058a19b00c4866522b86ce00a2914d0d10759489e24b83cd1511489686883a6a44717947ec52219cc2072474b521f8ef61c2c88f8e608f47002c3d1521d8032139c199521b807241643bd870b071601aa90cc4c10a09485e1bf8031074e44ec0284f558f9a44ec7aa5073806a3d548399058a42b09bc07b80d4a3e315148f8521389c6136c2e55211a33642d22bdc3990f121e043d9874b08c2117408b83e100ea0cdc0ea84ef0af5483e1be837b1d991e661ab8798a41b0d2c1c68346a2c70df482f8fd322c513d625f84f4a25f1e0c3c087850ed21dcc378912f063d482e1be859307514046030842304ee40423eac3850fa9475e25280bf23ad48261be83a6a24344847b450bd80723d1c3b990bd00d5481e0bf801102ba084c2e55123a01a00e4891877a8fab1dcc7a380390faa01a41f091a6a40b00c48535107806a0c9a82bc0e720ad1e560809106885b0c743ca842ca407137c2b0520182021e5e3cb8430a3ff107c1f38089078547f61b984af07691e4e3c9876b063547ee7e48062a3f33cac12191f7860e07e28fac65b0ac144e620984ad227143b602390eca3e704bc07251f18cea15d28f7c5a1075947b601890fe8757128c1d551e5a3ca47ae86f8dbca3d3015c06151e782c638a2130c2e304c1470e1708139045e0c3a7e8cfd12385479618881052129410e18a9042a3c703e40828dbca3c30c74047804ea3bf03ac03151dd808a0e64198432f872e0cba130c261061d476e05483f087630cc41d883950975476683b871ea023404407151d780620dfc8a6d14d009d407e005901e9f2f09847cb830ea3ab045c79751d386fe47461e884a51fa9439607190e501bd473e1bc91cd894a0e928e5c493074947261c287d4a38f0dfc1d251c5824a3f828e1c10500c54706332866309c946fe21d85e90ccd46f623882ef0d2146ee1f787c0a3730a6c150829114952ab65568a290a2e28928a5c031229601428dbc37b236b122c1d2504187de0cda053c6552081028e05380a300511c0e018870300d546ce26b8416952702b4014498f8be208624c5c6550bda11224c4c9891526262c1fe898e952710041ff8a9c93132a444c48409152546c61bf806ca35f0dfc1d351219fa60e9a560c0ef1f8d1f762ea91208dd31ba43ee4a038a36280a556c5230a322ab255ec36906be2ae62ff85fd0b0d2ade0238332954f0d941b5823700963faa4cbc52b0c251f064cb87c1154e0ffc1fd8abc954f2ae42028ac08f83101c3e08401156d2a9627b84169447288c5538aa50a422aba553c51f0a462a9a511ca271452147451151ad87220ed28d5ce3b23530f348d1506f806241bc37b5153a2a6389a83fcfd100c5118e08b83e108c51e5e83f8796a34f045c23d5153a2a638d41b8909f1c7546961e9840d090a468e08390b51eca10ba8a9cd95094a45648d08d5706a60dfc1bd837d06f233b471f8e451c6204bc0229152a343020c0748f8ca32310341bd83509c874644721444f80720c9a224c44906ae113a8cfc4970749400e0749002a0d30f3483444338f2a10ca8cec31d0f2a10ba8cdcf53075100f6018899300d2014402782d7013e00f28ccc48b1fa942de1d290b70f050c9601a8324a32f125c1e48fd4a32b3f4c18e519381ea018a17fc24d05fd46460e68e10a31f1a44345822b0b6e18422b4c537133515862b083590ad146360cb8506a31708fc2844f738c3e11a47b95189883e03820c8c0291fd6064412142ff83463e6417f46218c42188c1b7518780e204f216cc2d90ced1f5e19e803f0fad461630f86c30ccd460e30e8272a3030acc187517f8c3219da17dc2cd05f545f615c8fd884fb036413e4aa3954628a4512851314452a8e8be85210a362a8a8becaad0a2a2a9a8bdc37f074e44fc03551798a8e15928bbc61f0d1d45d61b983b4a00f10348035173882645c61cd836ea2df0df42cb83a6a2db44fc7a5516b806a45a682c859722cf44d43e6516585de1a4a8b1c49d074716641d14fdf86c23f7c23c82ef0d19438e2a390e306dd458639687448e53068439484d48f330da42b147298f321ca28afc37922bb12948ac515b895a41c28acc3a521a343443c15157a2aa3d4c89e4fe5a00a3f928aac10100c5454e0f48074a2a30de48a7c4a5030a453689d83a4a0e30e6c838514ba0de1bb28a4c5fb0a7543162b485630c4243128a3c1d11ca545167dc8010a2871b8c37d514186d2157a89fc70b0f1544f624f83a4a2771bd43c5512fa25e0c9a898c37922621f4a89cc659088944de3d880e4a26b1ddc3c251339ea6018a898c03500c61bdc37d87730de20c9c28c8f54a25f))) (q (q (ReplayFast.packedGroup 6 0xc4410182010072002285dc37f1f93128c7ea4067840607fc88d806701ab04640318fc9019d019e188820303fe08047e080630dfe1bdc3728f45019e035403390baa23703ac0798b58a1770d3c0e18b5481373c9485d837f23a20f445b38b2d1faa026c1ba84190902039c082844b0cca2d6287ac3d1233143a63fd853ea17701f41e8809b01f22d8204dc20303fa026c03150a98f06420e25291c6a0af19947255033863e3f4c8b7500b8dee1d2c2304fe583ae070a7eec5ef09c93f0610182012286018a46dc8db0b0d3ef6015927c9f6b130429485c69f4b2dcc10181fd1fc603e437d870f017602527cfc48107493e4e1bf91969e4b080c0fe90b507a63c927b9cfc121693d062ce9120971b2e340e38b9e9e4b041c04dc09b0df53a6e18e905700c53a2625883b49d0f1c4404a4e57806a013a729c379220d392e20c810b0899392607e90829b83122420691a28e3f000438f870d012d36f613486109acb0dfc8ae4d61894a48ba6afc38d066135661ca836e807b1d9c3b88f470dea00f267fc43706dd251e4a38dc099df0dec24283a493370dec8e54999881a10c24a5c1012045251e86f8e9a92870c5c805493fa1521e0a49dc0e9223524961a683a4922f03a487449078bc61832476c37d0b260e9a468c58b0b120bbc2a788b788e21a3a404c0351011227e24b90b5020e0f347f24887833e485a43ac37f227921661c48068909b00c482a484b81f2444241ac11f21e9163e1ca839b0a0916262c783610b1104ee948813b0fb920261c090ba8fd3041c0828c7c8e8f02a406245858d223e6c17182c08aff15fc2c2836e8e87175c30d85530c7d1cb68198d648c8306342b7860685cb0a742ac863e84f31744290821584aa17ca02dc36d06b6007c006836300b608544a182e510ea07dc0f988d1127e158c44386b70c8207040e388b704f21d1c0c1894b0b1a3ef42b889470aae3c92320c21512860b9443a81f711a224fc35b835b06da158c02d8061003e00346b08e8903a6155c0e88e57128e09e40c182b901de20d2172c05b06da0d6c17286410ac6071c0e88e888c830b94006801f033a05fc02d836d06b6158c13c42e586da0d6c2b1893f042a250c02d86b70d521ad434e88d1128e24944a58f730c3e245c8df83f9120d085602d836d06b6007c00690b1030624fc2b18215128e4a2c2ef885511a2099c43a8f9304f21a9435d894b124a1d1c30f91850cd2110415d42799c96073470a421586b60db42b1893f00b60d8c2ab821504f221d40fb81f30a5a2344443893b0b161ac42b78f2484f30854287893f0aae016c858889f0bb60a8c1ad836d0ac6007c006818304923e4c1078e4b0e8a1ac439688d1034207d40c48886842b24fc2ab835b06da158c00f800d00b642c40c189610c2a21d44688f930d62392a09fc7b90b49016e02d88b7027e3e7c4689245110e01847c48947053a09e4425874712961a5410a889f048e0be449f875d0fbe3f6a10ac05b116e018409f827f0b6e3e0c1158f9f003e0034320817f042904fe02d88b70e8e252c34a805f05060c2c46882cf027e3ef44a3864110ea093417c875d0fbe45fc2b5874305ca24fc0f7856d032e24ea3a1c13f061607e4320c05b116e3ef44a3874712964a541b6836303e624fc2c686d7110e155c2f292550ae23a1c0d981c71c9104fe02d88b70e8e252c18588d1059e0a0c34a889f048e0be43ae87df027e07cc49f88871fb6251c158865d1f4a20d209fc8d10e8e252c1678695113e091c17c87610e86018443a8f93041e176c4a3862505020b940fc405b80b62344185929500b6234409f801f001a07dc0fa817f127e221c94781c11ca504fe02d88d1252a0c2c8a381f5110d016e94a805b0c822134404889f048e0a1c1648695027e051c42c87e91e81213600f800d00b6060c94a884d027e2164030805f11da26640e68d59023233ba4ccc06100be338408c8d5091db018402f81d1038e33fc08c8d5e8c831904492474f8bc615a2320c05b252a04fc0a5815110b22134404413fa50a4a0202dc28705924a5434a806100be266c02d8875049a0be43ae875f0e9e1f7c3cf88ed124a190442c8fdd08a2498c4a5813f05de245c09a83ff13322022320c92502960a1c0308dbd0c8220d40668d4b03a234f2320c925050e0bc434a82b9128e186c32089070be2086412f86de91db0a1c164869500c223b47a08859019a20d493089470c3624fc9438427021d3d067da8fdd24d6252a476d183253a09ca02dc05f00b6249447683b300b201fa4cdc00d003e05fc94d828705921a5449f82f90eba1d3c3ef899b03e6221c93c8f41253b252c30d86c3128d266e492805b91da016c4cd853712854a6e128824f128620242f281b309d94a662e785230be54a5e0c481a0a52b0db41ad8562a5271d8c31f52918baa083a947c259251b17ac10a528b8d9e098c42a5289888212f2940c01f001a060c9405147913e007c006818303820a348a38e089ca7251c2ab82931ca54a1e2ab86b10c8536f66de81cd1b394a160e89283838e36aa940cd97039a362293fc1d1039a383a93ec1b102fd49ee2ef860ca4f315c4352861d05b149160309244a4ef186c139527585da1a424cdc05b128617944cd405b87fa102448b880900b63e3a939c6b1060149c6172858ca4df007c006926da16225840c0506f86fe) (ReplayFast.packedGroup 6 0x7e4183830b0262088c34785610b6e17042744131822e07ec0978131246a2cb20b5c547073e2b942c682ef2096010458a81f7031e06fc117825b02d604e411183e5857a036416242238cb645da0b5c0090ad6087c110804100f62b942a3904b031e25dc0ef873b0f1a2c540df825b022e44841cf858d0b66088c0ff81fd08a204bc23b816b165a293419083e492ef2c540df826504b607dc0ff81fd148228fc4bb816b029a03644e24ae580f601040ea81e904062e344e884c9173615149228b6693a31584332865b01f2018c37c878313a245bc1be91fd24662ff23acc5ff22911b8656d8adf15c62b7457285991ea9010602086e116b207245aa46e1808201ec0fd86e109be06cc3cc856100222bbc59883750cb241e41b0854116760a943d18074854b18cc0ff820103fa07540f287b11682018c37f86e50eb2070c5c78ba105e60a925a0c0e7223603fc0708b34967701c40fc8b3384b24962598cc1d16622e7a577c4df0ac206cc00885eb03d20e7c2a38ab91e4e16340fc861f0d8a19aa370c04104072bbc5c781c716f9033e08b820303fe307493580630dee1be47a28783019e1b84598c37d22ae2e640e48baa8e6b19c459a40418e6a010426f81b30ac22c1e00882b503f101060208b4e81bb13ec82540418e6a01ec58a804101ba2c1c1ba8665224215841b08369099201d40179184960f0c4407c8fc1005e01d41a9836107321594583865b17292c1e5f38035160d0376020807b022e03741ba8665224215841b484c913a6080c0ff80e70216018c37b8f45019e2cc40e38b3293a7112c2268481078a0c6c3b58785171a27441be83a481bb01bc03980410e6a01ec06e865b061615840fc85350a6606b47da86d7066617f459d40dd822e080c0ff80dd00c61bdc37c8f450f06033c4e986e197f2301c5a4812f19de304a06ec1010dc1010639a81fb06220e7c2a3904b1572163427d84fd22422cec7978017005e01047e091f901ce498c17480dc967701ec0fd811705de2cb409591f8965b080c0ff926300c61bdc37c8f450f06033c5a08b3f23c22cea39ac28300f6143c0ea81e503d201c40fa81f30e6a058426f87990ac2004432d8f9105720abc07089df01f203bc59649df8436088410f81ff13b6277c4db89d503421a947cc82f88e6b2d3c5c48c0b0a820da45c687350cb61584606c4c923311cd60ff8201172a19942b084c90e6a27440e1837d174216648a34b4f96aa071c5a74c0b971215945f7c6650cb62e345cac0f913a7274c4e84b8986ea2e3407c89d113a6196c92e856093a70df403186f90f060e9c89e8599181527465c181c71729273e2679032936b080c0ff80eb00c61bdc37c8f450f06033c068811700ea0e746098bef22de303213ec1fd0ac615841a983750c4a2bac03a926b04fa273c4e889b50e4b147c0b28b8882d72c540ce81f7037e096c13382b1099205aa158c1fd0ac615841ba865b0562498c4e7872513a6272428e86b7183149ae07f8101175505ae0b58b4f166203ac8645263820203ac5a0416b840207f40b5472585620abc4e8416b8e4a05aa826c387209949860e48db4a4ab179c2744b6783fe08045ca87318e62070a58ecf2516cd2c5603b8009162a2c6658e81c91631460e07f90c8983b36d40e48b94982b47f4591918296572fe460a8be7183a168459551fd8b2e166460c4b9f976607245cf4b2b97f22c8e5d487cc962b47f43328375001245e42b084c900ee3e9458c81c7162a2de4595807d20662c8a8fecf2523f9493618f8fd319dd491681981c717112e6e5cd8b9ea3fb00248fe5243899248563198560a3fb01dc59245859f761612172c5d705c9448e1c29122a3e30e1c8f851e186f244f209dc24b0275472e2079214a30f3db493751818d524a62806c38520192a9e11a8aa6a2fb09648c0502585d6461a320c5110c81113e1c2844e9fcb0e3c8fe49978bc6265a3e2c5150f893e761ce813305da01d257dc2b324992bae15a928e8ff71b343fd498f84ba263a495c5eb22f903563008f9c81371784495406786c21592004c09b00ce3c940ff820101aa132457d80090cca472c8bc854106d23e9439a918500623f9457540098622080c100800895f70c44101820106ea00260048afa970f19942b046e1970e2e6206ac09b00ce3c941888203040215843328afb00621b847e086ed0ece478204dc09b00ce07fc10080d506ea19948e5854106d2151c7d2856109921cd47f2807d17351cd639a86e50ed61bfc18d806301ce40928e5d12100cd2e6e5cd90331729466607c90c8813703545bc9199038e026c5a7519981362d528c2c311040608043708fc10ece039c812831a81ab3c945b3809b81aa026a5c3c1c7170d00260188008a3072f648a3cba9074d44861ba924281ab080c0ff80eb01a91b8e10b801080cf019c37181c92241450e18a836ea2431b8c1888aeb00623f0407f8b54a1d307245994b47967e40cc5a34ba99fa60c7a5bcc375037a00ac26f80111eb205fc0ad815d0ac219645d4801916f12ea619e850d216214ea5bcd0e900b92bbe0e781c916f1019e033809a8dc72e3c7928bab00ce2cd420c806106ea0c4410181ff040244845d490cb1f4a15140eb81c30e6a1b8c018809b15dd44861ba83110406080401c86e30e6a450c2649120a28707fc10085631eb215047f28fa4a243)) (q (ReplayFast.packedGroup 6 0x2d3e27b858696970f8c4734b4985c61a425a3c37d0b262be25a2c6490caa4062316c03520a909fe316827e96830cc419b84fb06952cfe2818336864b1e0c3b4831d0f0a1bc43c0877306f20c941fd8e5696770de48cb4b35a206172a598c02f23a92cb6209912c96571a1431847ad8b060cda101c4a504051e963d287ad0f892c96200891c963b13442658d9496333eb42f94b15840a08240c04b0f9fa641ea583c1b50352090a136c26d03852be649f83a684070f441014a3f804605ea3a8c399147d10be06a802881db103c076842e82fb06ac0be419b89fa066a22fc11b0822117a113c751044d2bbe20c80e095d7042c2244ae5822e1fb206ec54701b92b8e179815495c303bc07c8adf820e351a56ec17922012b6e00790ae94ab0814104818294a309f40718089218d293e0e481cf1c1d293620780f5086129061ab83690ac928fe2ff8601008a0cda50bc107020a36da4efcdbf021237c24eec3b907a90eae1be85990755274e4e98e1d0392384a4edc37d06f2325a4e9c1cf038e395210dc3750cca086c89049d1820e37b24e2c5ff066d26de1ba90b880cf0d4c03349b587060c924bdc37912ef00d48974925873a07a42a3900e8f2331d40e48c7e8f1b31f40e48c728e772ea44cd47359b2a1cc60e38da88e4b104437346e1881a15148784095817240d400080948b6700d482c42b1835e0302152c925086109f6105820701c509966c980f51a79096e21190a484370da42254203863a3f4c1d6420186ae45020fdd15502021be43c187912465077e08290c880330df48cb40098012006458c80090032077c26490c901f22c3a0efc009003215843328f25164905ae2f582168267466c031413186960cca067c013004e05ea060c211002101ce868916e80df0d4c1b0856680830cdc1a3401980322d5402081c916b10106020801916da01ec5b08b1d06ea19942b09179099240cc5b9401982d601ec02080c100de01cc09884c909c6033c09981d503f2077c03a800b00323ff20efc04100f603040398131099201bc09981d50fda25dc1ba837706c2159432c8b2b182a3072099cb9b03fe08045cf85450e61033e09884c900e601bc060816b00f6010458a831103e625dc0678017005e3f0407380ff01d61cd2067c3750fda0674264805f03f601d44da835d06c204cc79a85650112193432c80ce826301cc03780c100f60c443cc856116620dd432c856306c215041528075002e00bc7e080e701fe03ac0ef4073981a04c4141806f018205ac0b0804103fe158400880730c9e196c15c82af056a1efc0f280f913b627744db868d0a46277a098c06f018205ac03d8041162a0c440f985b300e613243f6819d00be07ec03a89b506a60d741b081331e6a1594044864f0cb6033e370921280e70c4407c8fc1005e422403a406f818205ac03d80410262033c03780730992432407f8bb3176240cc6da40738ac2004432c8b3a80df2c54060807b0262033c038804100de26d4039816b035e069c10184c9026604b4095821a840706741ba85610ac619642a485c7040643a459a420383f604b4095816d0406090a098cc0d0261087e25d844a843707ec847816d04860cdc56d8ae115c62b7c8b58adc84070cdc3704133968e2d22098c07102d6158458385610cb619940388041018201ec03789b500e605ac58a81af034e07dc4ab813105de04ca098c19d0ac2196c33281fb026205b410183370a92141a099c12d02662d2459f8b4b168a12e425486751efd080e2b183550ac2196c4ab819d0cca017c0fd813102da0cdc2738f3d1eea00a40958173056206fe08782ba82db180405882428263045c0fd8b2d0dc24112060c31103d21cec2a3839f03d2163455c816b00f6017c58a81fb03fe0bbc060813103f205b426484e309b643249358375082e45e4865836f06861ec4457416d8ac200443628b3a8263151c1cf81e90b1a0bbc037904b00be07ec0ff81fd035e07dc79e8f75025602947c1813102ea224c79a41318ac23d643c6835502da05cc01440c18a8e0e7c0f4858d05de2ae4825807b00822c5489081bf03f20c1c18581310d1e12e411185c30b6e158430784c9018204ac93190c8818307ec1218503068a0fd40608988837f151c890839f03d21634177806f022e2ae4825816b00f6017c0fd81af1e7a3dd4098812b04462cb42b083151e6905ae5a7807b00822c54572816b04062e3410d89d109922e6c3f69245037e2be45f9819f1705086e020816b171a080c572807b00de26d45f7856109922d1c10d81f906162e541ba810b0832274a10dc04115ca05ac03d806f136a2c545c6820317de15842648b47025604bc5cd8073033a07dc7da83e50bde13a42e29041037f491457c8bf320e62f620b5cae500820c442a3904b02d606fc7978017005e010c0228fc11ef6039c88d80ff0f32077e06f8b34837f05ac2a3839f15ca1634825856b0082002410d8221043e07fc0fe806f05de06fc0fc825b098213a42db85e70bc217bc13d8a55147e294c52b8a172302077c39e87ce84b707fc0fe856104fa2bac5288a530e4a285a0dfcb1503ee063c0df825b04ca1e342b0917909920dd44bbd26b21911e3617781ff03fa1ec479f8a4b12f60544527416b95ca0c440b5873b9e5e16ce01780f91f8105ae2a39121073e2b942c68ab9209601ec02082ef02d6) (ReplayFast.packedGroup 6 0x7e40f7c22d03dd086e5c3900d043538760d984df2406004456d87991c3941ae1ba85611482403422540a7a20201f43918311014e43ac6f240a7a20241ac391837f213e441405391d11bdd441639191e4814f44041889095037a41ac07c872301de352c20c837f202a0f4487a876721763f546fb8f471c0a12040ab8aeb0cba0c2c0ea8ba1014e01b41a98f8b234d3a6e18883d11f8642ec74d506b8e4641ac03e8d22a0d71c8c66d906b23a144063918311220243ac6285101909a43c639190df19b543a69069143068d435e51e853a98330e3c2558c18a17b07e40f7c22b03dd42e62b08661218942be0808109199942a65c3827b0f62152c2af50a586d21132698c37d1a6141ae1be83791a721f5c68d504f95361ac453b504b89923d62820c783239940e681b8062a01b039c92e4fff895640e27e9c0eb1b013f3661f81c718813f2e6f780f51a953dae0e38cfa9cff071c73f421b970e132418f876b0f0a471c240821a9ed303ac5c6cb8d00c53d4e19e83309e9736940e38d929e574a0c6cb4f27a42a0a926cecd8b038e3672635cc59038e31aa67acce3038e33d22b3c66506ea159a743cd911d07071c6d14e6f838e31c2736ccc9038e332a709c1c71ce131de0e38c728e471e2c03e872300ee1e2a391c72318ee074c6da4c778e46074c0e68cf518ee3672704c2e30b19369e1fb91c899fb0e141cd90bc992f078c64b4b8d8df242a229ec5ff0bf614f239cc205041205ea391c78b00ee1e2c03e87230e722e32391cb8d039a368c3918cca971b1e2c03e90df171a07346d4878b036207347fe8da3202a1d9c3b58f470f0a46bc79385931b5e36b40ab87d703aa3d2c6d04c9783ce090a5c6c1d1208a2e346768c771c692e36822878b192e2e32678d09f1c65325e0e681d11c1e31de07c8c76971b074467480f91fc6432437c85550f0648245c64c7780c6432437c85550f0646ba637c875180f3d4c8aa4b8d99d233c43e687d719cd2d1e84f8c4a8f17437c0e680331881076642a86110bc61132019c0330f1602540ec478b806601ec0ec81cd03a247b467041d980f607344268cca806700cc7b48771200a1e2c7f1901880671e2c01981d88f1700cc3c581cd18ea3da43b890051fc631025a0d109126b01140d38503209d1e2e01981cd0f1624d45a0809581f202e47f190c90df61324378870f00a62e3404a4b419b52132c2ce8f691e822c8c3b3834d06fe0dec6d08f451996369c3f68117025e3f3469f493583aa24d45a08b4703d21ce480b8e82968f1ce467e4b419b52332c26581e9206636b23c5c1cd006641140e88e110e7303e486b472386fe3d020cdc10b15b619c2019c03317f200cc0cd81b324fd066e019819b24fe3034008820d09eb03e405c90ff1fc600047434325a3b2054a0cdd019006701fc0198325039a066c27a81e9180e06cc637872306f2325c91244f589ea066a192c03300fe0e643a88045064a13d40f484fb1e5e2d042c480b105de11dc7b583ef0b923cac391c1cd03a63f4c0fc44f5839a405c63b43258066066e0e68c408087010c0cd403380fe07340e98033036613d4192872322a2393c0fc830b1cde43448064723839a07a480b91511cd90c960d981d3039a1c8c6ce8da103f20c2c1928dae8e4707a46d08fcb1b5913d627a8fe30df61be43b58783063e15547ff45438d9a42c227ac07f008a1d4401981b303a6073427a923b0fda150c6ce87ed008a0e640d98dad09f607e45a0858906163daa2a1c1b311da1e0c37c876900c60c7c2648d9d0022081415890fb01de34fa27ac1e9168e36b2019c1cd03a201fc8208033208a45440e681d11c1900ce0e981cd03a2382403f80450fda1d441cc81cd03a200cc27d8b4116f6162405882ef1ed63cac0abc30b03f100ce287807f00ca073419087ed022e411401981d11c2500ce0e8859311da1e0c3c487850f161da43d986f10e460c7c81a8033017e40a42528157049a068439387ab0e7213d42a182cb03b541160e681d11b1141060f48d891c26405e86888ec9fc30dfc3c187810f0a1be47a386f100c63f840a09016a03307346d1500d8b3e3fe27fec1cd19953f4e1858c6a92f725ec3e64b99927e0eaa192c32517313f2e19288ec956f13ec1978ab70b0e236c1f785c30d1d3f062f78fd89f6b00fc19a4f99a0d6417a7bad0ed07d60cda793c59f235d3c960828db49d3704144a34e558bfa162270ec2af01c5325e2cf8c78983b081410382ba9833104c3ea4c1586521f02609c5fb0bfa1b720ecc1cd1ce9013e1c580310dee1bec7a386f100d201ac0ec804e9817125c934905e980f07440e68c5697f307346384bf384b603925f7d195074d2f9e383877720192f663d887e10db524d6018837f22f6264c2aa8fca85af079c340858883b3027c16b81d912692ece37c87691d35031e11680c697630dc425891ac975701141984ba18832042c2254b9f86e23a225cdc3710956441204cc00f01312e662cf8ff6972b14d41a54b8f81d6054a4ccc48913312bae32e8aea971b0674106801085570b7415587b097133b7c6f190d51935034607591fb01a127fe29089fe81a303ac0684b838bce13aa5bec21104d5150e1be854296e7160c23c4b6d879210cc82f4097817a03c404b45778b0614ea2a1c5430aed2d9e32e86de96c324fc8db4b5981f6025a5aac527066d)))) (q (q (q (ReplayFast.packedGroup 6 0x15ea8f0c6652405137626e89b69aeb03ac6ba442f808a0e6418a805f085d014e0cf8052885f2eac90e842ea3671bdc8aa46f38de6014a0d3c04507321d440d381af221247e28b5c3070c2144761e6911ca29f421c22650d78986141a80bc5ef0b952fe617787ec8067405c03b8bf9039a01dc019505f8dfa3d8c24d8434806700cc72d5019838e31b270ac4dd2365357e0e68c6c9343268490c8c5f89ce05fa627c0eb1ad91df635f877d0f0d2e2649f916e8e033ee40fc462d8c5a01dc3808c4901f2320c3918c9d1abe497403b8c5f18e12aae09780748e031c04316832100ee00d45558033171247842d987750df21da46278063212a19947924c4f9fc6417c6ef47018c5a1c04190856b00ee313c70a901921ae1c8c64e50d78366137c9018375170e00442b185eb1f72085c2a481f904be435a80cc0771abd385662787010c5a01dc01a803323c2137c86a8da31c2a317e5c39260989f18b403b8c83155743543168dc48f1740646f2462d98be0c8403b862d068a1e2c1c191d08f17453c03b878b18a22d1c5558b9923f63152555cc4f0b2e13c4190856b24322aaa8a7c0770f160e0c8a7916b070637f48d3909f074a0eac6f6848122363802316cc5f0e0218b41c191d100ee1e2c62884df213e312c5c38d04a34f1e0c3c286f90ed21bc4031831d011e395a62fd1e518bd3a1e24f921098bf01dc6228c5f1cdf3734633c1cd1b3d317e8b587011b9606cc26f920300222b6c3cc8fb903f201c46cf89d31ba216643e980e701de037c6a149d3a3ea07246d8470180ee3a1c4e98c5f00ee39bc1c1878b18ce453c3804c67a1aa319a737c077234d274e4e98e6ea29312b41eb49d39d0e0e0c8e892088e033f241c180f90e0243242cc84c922922e1c4e95149a29247d46554b6786162d9a904ce8700ee18b47e651fd86ea2e8262fcd9121aa317a8fdc6590ac147e60f980748f37046c49d84110f3547961c1915ca08341040314e8780ee3a1c62d90d51b193a1e74391e51cdd0eb62548599075947968f291f1838e367a8f2c383229d3a1e1c18077190645746224e6f9cde435474351e3883e04bc06f51e1a1fe3792737c0771cdd47560e78db4a32b01dc8ca8dc4a0e7067c83951a78c5a30fa8cdc6e10f1e26628cad0d5190516762ce92288acf431c2b3445f88be24ea8c7c1c71b5941a67f186f90f06266a3d0d0690df91c660e38e5888bf117c38c87a0a17f0d841a990bea30b07440e68e0aa2f712ec564512da25a073c8a1c1c91c1544b670b81c71c9944061be915ca0831be482050699ec641a287ac31906aa0d9c2b292550ac543c601587388f371c5c3cd8460874712a41d14fd382023f4a132c10104c943ae16283e5021d42f607c8f8c9a6734cc70881c91c352e765cc894697172e740e38b8aa15f2dbc5b88242a12b1da461d49d381f2432426489d29f93301c8f04f4b86fa4742786c4cf23312e863328ba09ca316548f849e793ce27b41fe89e88ca3194491c4d05988607246204aada15e335407f8d04944f2ab45578aab0a36289a70ad09f1bbd1c1e38287071e8e1da43788781063e41841d34d5fa13e3262575c21b0622440487890950e46478c39180ef01ce03e46a58aeb00fa3792575c37f0e46427c6f78419202a0f4487a876b21763f546fb87851c0a12048b7830b0cba2bac70182c50be23e2c8384cd98b42251a27ac1af034e090a10dccd90436029c27a4d33838e073c72844f589ea427c77e8d3300fa3292699d09f006243fc6f644f586fe427c8e88dec843734cc27a80a70436357c26490c901f201f46f14d5f970e357c0e4807d1ce9357e03e8db4843713d466c80a71a66086c6af84c92192367607c81051b75357e1ba89d31eb215840d880111f7a197c7d5821702b642f2699c0a709ea33644268c4f01f243242648b870f21338601f833b1abd336605390df19b130ee18f84c90ac113d605387231a661c8c27a8f0d109a01f465a44f58e46474c6fe40a789ea01f40538c3b19c20c4484f8d9d21d6377a6cec37f23a20dfc84f8e1509be36940e48db723ea36746f94e15a13e3d2a6cec3d11f91338661d84f5014e2de46708d9d149f293c6da4d9d970e132486480f91d0d274e1ba8f590ac2274c32c8d9d1fc61be43c183ab128e07240e78e149b3b367474dc1c9039e3622670c21b19c2132418f876b0f0a471c74d912b8902446e32c906a99c3086c2b086591d3530ee61d8ce099eb0de41d24ce1a02a1dc48028fe318e7427c66a4c3b89ea029c61d84c9223644b261dcb8716f233820cad18f156106460c8819504851e3605e83d1130d13d603f80a709ea33d484f884d0f1a137c528cc7718c11e3684f837318e62bfc3c681c70f3215847ac85630cc2318465481b300220e2c0eb82b9055e312c5288fe318761bdc08c912a99eb13d4053807f06e6213467a84c909be432407c8fcc99eb2e1c2b08f5918d6197c8a144f5814e01fc67a84f5213e30aa27ac4f50992432484f80f919a913d684f8cfb038e33ac0d98011041a13d466a4cf5a23633d4264912da25a432267ac3730ac23d6432f914319c333d40e481cf19c1452663e81cf18c131ae63581c9039e315a8a2c1b309be45149014c79928e072463c5143836600447dc900d042d44be0e48cf8a25b03e40828ccca23719945c392030992432407c8e6ca01b) (ReplayFast.packedGroup 6 0x1bc405c80f9223926561e6899496d300d45b44db986d249426d3c4ab17170e3c1da47638bd23e2a322c37f00c63f1c83f8b8b0ded190e358828b05f21d8c3a145ad8c8616b43224d958bee09340c58f7086030bb484942fd8d823eea10ec301043a0bf2525c2a30526292a6b0c3930769295e143829d052a295a6acc03905f7266c89f90e6849f02fc37941ab849e0bea021c1ab00850ef626d83bc841303e41044d5784aa4602676c0a520492d460588b5096c702545b14bf7812a2fda632c37521c515d61c3857497f72c549034be9a09e2a7a5f2d1eb1d2d2f8681b915497bf125c8164ba18cf6161a5c5c7731b4d2dee01c867f073616342c381d509de42aa5bac511063d2dbe593894689bb135c26e43bd82ba14041de4b6986f245325adc58711b640725acc3c90202417c8aa4b5781de1f62023c047010a0cc4058867096a311ac8434b3d80ee2baa3d0d08106350e8e247922e870342d408387a08103020471f8b5119da365408f83810746433463243a3874601f471a4809806a20243bd86f5208d15f62be819721ad2bb6206848b23510c9607c83248f1f472c3c749b38cb2290422540818102390a4c9d0d31325020659e80811aae2bb437b8f4707022d446768d95222626ca5a8c07b167b38d41d1caed0df21e0c1c083a5094a36520acc4c90ac502067088b3d0102056471d408181020e8c71a415982b234ca040c08119da384457686f71e8e454c5a88e450a8e43d47ab4b51a11626ce03e8c648103384459e808116ae056471d83a39b2a2bb437c8783070244f20acc41f15da1be43c1838122a62e8408584ab095a037c6ca8e351c8e009486e83a31c8902064d98e11167a2bb437c87830dfa400437d870f0702454c70d8d9500f601dc71a8c6502b202040a583a482b30e048cf8e3a81f704548c4408181f60e7420f806101720564240847d0fc2039400b802501023e7486e836f16b2152c1e28a870d1926ce6ca89b31c36041457686fd200201ec6b08e34936736547088b3d15da1bf4800915301f22d4471d86651742042c5968e4b090226cc723890702aa1ab44d84b5195da2d5c37e9001093e01dc7a68c64967b107c0308aed0dee3d1c08b812f19da0e048a9806d224a075c71890cb1c892cbe20f8061062a3562576cfe31b291e5632d917887031e541c08ced071238fc1bf8e3506ee0d348a983b5090212ac8d54795870233b41c28e3106fe38d419d8c65109a389a1c0ce4300be454c6ca8b2f1c620e041bc83831c7e38d4722807918ca1e5471d90f515d92cbe59e8e3f06f638d41c38e4500be454c8658d95069a2cbc6ab84191c7604048aa86fd1ec62d4259ecb3d1c8a0df45abc07b1c692cf602f837722a6151c8658b3d03d21fb25a8d02b1c4d2d0e23987ac967b01c423a858c965f24ec0758f450e3a01e48138c64950f0dd489c44c58326131428449d580ee086a4e4c5230fb90bee0a382fa8f4b17dc25f87a48b9317242de83d4938f46e44ea89c7050e27224eac295051a2752150c2a11399131e2638a8714fe1a945664b299b72437c7494a878d461aec54344c78d6e1ad434e8a8285430a3415089d8877b152426340c7847e031a06bc0ab01ae0ef24e8c41320e23f143b2446d81f22742233c46d08ce0dba593c3750cb245e2045c3c1015a022a42cc03110b12c6e2f18610962f02545dc4b0d8a8e398a584d1671ca52c1617182dd0c612c06022839906652bf61bf899295ef0e6c8074af18366137c0084aed8a8e45ca4c1c54706ea45ca4b4c6930da910c61a6919c828310c40a4814113c110c64c1814512d1025604a843115e22bb45828ae517152bb60e681d115da2b945bd4af18742013403f443195e2025421883a11ed201fc58d8ae5038e2c5a218caf1012a2bdc57e8fe30df21e0c2188b4310ea2c32218cfe30dfa3d8c07c8117040e082c072841f08622c9c5948b01133110c620580f9023e2fec24f8431160318cc5204afd81f22bf257bc09515e2081c1058af723ca106407380e5022e2bf67f186fd2002358257bcd6516192bc65788b57038e2b945a84af1812a2b9e1d0807e95cb06c48784095874216f411485c9046e01dc04a8ae716ba03243918b6f15ca2d5c5ba837d232e2da40e381c916a22d6c8f083db06961e32572c72316de427c1048b6921920dd4825420981ce041c0778b6923ca2cba04ad06900ee02541048ae522a21c8c7e48b0515e22bf2572c20704162f8484f8bdf082647cc57b420995e643545da409595ca2c0403b831500be08241058045005200b404a909f15f92c0644f8bbc95cb01dc18a805f0412082c0228029005a2c045848af3094a3f8c07c80b920fe1bf41be900117a2054c0f48ae4961301dc18a805f0412082c0228029005a2c243918077012a2c12584c41300be01dc86780951e962c22580cb01012a2f0257bc0770e462f941ba831108262bc48a88b3d01d6018c8648fc30df213241e2878315ee0e941be8f5917d12bde1ba84810952111432c8bea95e301dc1d08af715da151c89081c915e12f965f291511609433e1ba90ca81a303440758001219d2bde03b8b090c5a2bda906c1e9073e151c2c5520986f64562833c20904160c5483351e5883209f28e5cf45239543160d984df24060ae40084bab86ea431432f85608af701141cc831500be2eac19980d509fe)) (q (ReplayFast.packedGroup 6 0x43b419b4129819a04a287ed0fd00e948ae049808f0ff148a62c381970b192a6654d8a210a322a6290ac4c50a120c640144f8d8a8e161a77cc7231df120d624780f901763e340008834899b3b0c2668e22a40f191c2af51f38a8e0dd41cf8ab91286105c6b84ffd9ffa35c28f7c1c91ab947ae26491f4a3cb2b1456386ad14f9472e1748280a39303e407789b2827b08bc115813ca38b156c2ae836e9f8b19947e24ffd882a0dac1af84dc962710849094b119ffa0d9c1aa8b13162215941698272a3730d9c1aa8564a3570b4c2b24ffd9ffa336a5d0c36706320c5c1ae84e10a4e2e842e5427384e633328cec5e907a94606323865312851d5e27888d48e3716ec46242d38c9e19844a142738392332a094c2d304e604a438d8756a2cf0b8409e513f8a8e0dcc7ab406986fe01a489f8874a273107c06f4db987361d9c6dc87d4a11719fc5944fd18d921a323eac7670ed61f543c2848119e938d61f383369a9f2c4c3a88b5e9a9b0e3c20d836e9a970efc9094d499ba2351e84f8df29a8b42543c14d43895a38d26a0c04d07a202f406183db130d34fe1b98f588093012428183329a7b028c0624c3589223f4256fc30b0dad26ce89c8d4b13661da48b38d43187619948ce49b3a272352c3c18d3d00c6039c56f8c351a8a422c6a6837d06ea0eac1d28d4f090226ca69ec7832272352c69f8d49186a351437d876b1a860c7c26491ab1a8e0dd46a08d3d24063d6432c9180a35730d444f8d449a831bec3b5831f099244e46a58b87039e35028c0cd4f075635328b3cc3522ce351269fcc351a8a46046a6916f0f061be40318adf2272352c69f81c91a82199484a8d42a30330d46a29167211734fc0e681c91a96350465fc547224130d661a91391a9530d68c08d4d00f601f465f8c351a86467484587050df21da4031831f15c2467e2648b86a33b35040e48d3ea303350c8ce91811a8d46762a38d3f224207246a05181884e2b84811508ba11634fa24ec49d23dd459e44f8d46a2a703d4207919ca29b0d2c8ee513d8c9e172a89cc1cd1a7d3d462a384b515ee12f267fc1fd059a3d4487b443f887e33fa88ec2ed0c3e45dc7c8866b130619a288bc6c122ed444e131860ea21f098c3698b1aa03b0b8c80e50f78bb60a6410750f18bc636f2599c2b3166542b62f290aca1cf036403881369527179412f8218816702cc54950e381463ed2866cf6f09da177c36d50ab8f521d12852c6271f761592849c38d06760ed2104c2090fb1421e03d8aeaa09710ec1ea4b9780fa02545cb8ae520954206103820b083e47ca82fd1930df61c3c04bc083012d269630285951349413e1b88da6a097071c5c25045839a2e42098c045073204c26c1c72f0fa2085256ac49d094237124f9c0eb1b0527ae4f889f307f227da4dcc9ed1372148c4f54a0b81f23732504ca0913ee2b544fa4a099412282c3578a0695a705e40b885ef040a2b746278ad32089282635a8a08a08b18c44a1503b86aa15942754fc59f8a44826bacd751ba940de171868ea01f18a47ae41a9805606a27e9c10701f2371a7e5cfd31f953cae8228f2a9f470e541a24c4f86da48aa569c36b06ca00a20d4c1a9201d27f67d189fd020235224fec0f51f451c466278dc680df01bc815914108f9027608390b50e2202724dfc9bf15a628024dfc9fd137a144c4df49fd8a3614844fe503193e2174c4fb502d8ae20b62722c5531c8a16924fcc523042927664ec829313f13fa62458fe8a0570d4c1ab847c906320c441f4b3f80920e5c59f4a098d56282256ac6a915a920c641484031061356681389d51b963adc7648d591d55409e03b89d51a21409607f80f31a85403e0ad817e9fe30d541b284469f9f18b46234fc586b242927dac25d018936ee7da8331072e139a6d4cda91ace03fc6a44da981e603ac6dd4d8789be14fa31cc63920762f9231cc63b0c723b0a56aca0b0d6a27e251dc1c903a63982502cda9039236ea4ebc9eb13ae27b44f7869d1b0d280e5028a03137e145c4e04a038a46280a502c9c3140e14645024a37899228ec51b4ad3940a14544e14a3b8a42147443d4a3790fa256428f8944946728cc51d8ad5146e2b4a7e1c2dd04f5025e1e680969f3b041c8984f71a26a4722587cb0f236d1c767a2871d07453d7e24f810108611c7e08f90f70e3e0e8a713c03920b2165c7134f499e92439a7abc60d1eda177c2af4f4d86fe1d9c3b58f470ee61e1489291c908aa0e927a1c37907362dec92889470f0216843e64e9788760f5a2e8c5d10a3a17ca313c6270d1510c61e48431232d38d61ba84130cb22a1c22583c51c691b8618886e09d270f4c8d1474d86e615920edc74d03b535c602f839f1ebd17562ea87dd09a3445c3e444cd89a21334760426f9cbe09bc6b844cb8996372a742c46b221d392e2e285c10849391e7f88d429b0b2f948188d4a963b2c742658dfc8f270f243c9843495a316dc2e084ea946f146451b4a39862a391a51ac11f02323612519ca3315a228d42898a3895a3148428d8ad09467148c28b851d1465132e2658d97099e3732723c38d06dd132e26584cd1b1914b62968fae8b5315b433b85a91c8b1ee43f34d87928e361c1378e849c87059c0404e3fa24a44fc67a4e3b8392251a71ac0e71f8d38c62c68587032e1422713d135235d386e7e78f43238938468aa86fb0e1e) (ReplayFast.packedGroup 6 0x156c009836f0b1e11bc17e432d876a0e341c8921885fb05dc020858103be289c2ff83930056003426d84df0ab615742f385bf082e0bf482189d685fb262428441df8b020e4c0ef80410c9a1964332802b0026003426f855b0aba132419684131b4e45cc1b7839505fa16fc90983ab066a16c41dc89e70436041474a4335888e039c8648ed51da63aac2cc87d2865b0cd42ff83930082004c00684db0ab615742f3832d06de0ed42df8416865b10dc19a85810726010401584df065a0e5c4ebd08f1313031c4c44437866a077c32c8665037e136c26f855b0a12486491483770722086c21b433583be137c19a802b04363b2464488091d5510de7648eb71d2a30d476a43358726077c020864d0056002c26f81610aba13241998335072e0d7c1c686010b7e484c1dc844701ce43246888bc519122f24769804f00c50eae6908c9b109a3ada1c9c65909be156c2ae8f5709be136c0bb86590082004c006855b087e0e4c1d589d7087610dc3268a270bfe003c26d84df08de0f0c2df921288df0cb48c583f28757163c7b68a2687271104009800d0ab610fc02086590cca06fc00784df072611bc7b6867107550e4e22081df0082196433281bf02f200ac26f85e707263e244f789c722260eaa4f7cb291ace341c70d8c7e8727003c1c949d78882004c006855b087e010432c8665037e05dc00784df071a0e4490c8f6d144e0e4c1d5cf891b52275a1c9c441086e199486d41df8082004c006855b0aba077c6b08393087d077e32c84df1eda0104326866502ee179c1d5839f073a0e6490c8a2703be3e2c21d85b11b3a279a1d5c65909be3db4020864d005605dc009800d0016136c2ad855d0bce0dbc2df91f3141e105c19885ff144e0bf20efc4df09920eac4a381df1da90eae1bb83ab1d923adc61a8e9487570c7c3b5878506ee43240738f251f3e414217ecb0317962fd460d8c1717c6469c1d540418bce15742ad84df001a00ac0bc82fd0016136c874835f141e105c2ff80409397086c688466b87260e641a245818cb2137c2ad855d1ead0bf632c866505fa08cc114820704120c3c086866a85fb106487441bf82f200ac009800d09be156c2ae82fd037e08cc2c089ed0cb210644e58f9093db00ac319820915e62ef4083866f22aa435437e8bb51ec62cbc4cc8bc08b03081c2c0865b0cb21b1408982090cd7271c5d245818466187c0158013001a18cc3478f911306272c205820917aa2ef48e483018cde12843cb41bf85fa187c2fe8179005605dc009800d09b6137c2ad855d0bce132490989ed0b02272c20584210602407420b8f9b037e19aa180c6330cb6196436281130e5a3ce44e38b2906023a443cb84891b61272e1b7904307220d122c0c61f0bfa003c4e58fbb22ca1a4c848865b0cb21b145f989ef02261cb44e38a030b023a524f6c5fd201e35347d1836e8b03196432d861f0bfa003c8b2909117e60c0639690c885fb05dc2c089ed0d8a0bf418081f885fb27b4361855d235a16fc2ae85810c3e17f40bc817709b6137c2ad85e705f927b62c0861f0bfa05e40bb84db09be156c2ae85e70d1e08cc17ec2fd2425160630f8013001a136c2ad855d0bce119c2c0839b0d1219fc8ba8a210b7f02541048bb88b03156c2ae817709b6137c2f385bf1396289c2c08f9105c628aa4e5c6c111c208ac7c845bf8bfa004c00685bf0b1e403c1b745818d061b1432c865b0ab61574009800d08ce137c264858117b205e408a89c68b033a547b98ea285fb187c2fe800f02c2160417e8fbb22ca1a4c84886950cb619643628bf313de044c3968a2714c11606009800d02c2291434a865b0cb21a0436286c114de16043d8836f0842044c39689ed138e272c4dc813a94df058451381f90afe10840898f390e5a29864f689c70276272a522c61f144240dc515c2ed03f128a6006800b072e0cc41df90ca944345dc009800d0bfa1a348079170942f2ffc84f8bc6941f18043118d4a8a1728a450f84031441130e284850b09861a241cd858c93df08e4340850680b7016c47a851d11f1272601f81990a111ebe7a48fe28c0f217c92c4221897e1ebc2da82210c0d263e30f85df0d8219a22d8c44320e90ab635782ac85cb05942ac85d70a4209e43e787c90f521e7c26a85b105c9174612885d11f664952337c20916b9097e312866e82bb097c0bd801102ba1784272492b81f2285a0d2cb19034923fe03d862c8e93027c1668748841f176c0b1820f22c24a5a36cc5ad0dd2083a1ecc20f21563cb2156c4290b590a5e35882f8829f1f743e88fa70f7501561ec8ab3052e298402a87d11f4e29ec55086b904a223fc49586d9128e053c4f782ad14de0b2417c492b91fe24ac50748ff853a0a6c55a892b13dd0f667f78aa080ab2a849308a7b15421ae42018a8f120223fc12e898f00aa28ac13c8aa902e205e469e405587fa015454a429795662a8453d86b9052e0ff454a840913220f64515805580aa3e3a1eccab313922ac214bcab314f62a8414b86b90fa23e9c1ec8a0f93de053e0a7821c87b31f447d38ab30812264414b86b904a2495479982f90f76291450782c714de029406c807102690a5e14b829913de2ad42018a8f07fa110c2f483d8a4c310244c843d987b20ee454a525585960be2922c5232477058c09d52398316068a91ac09b0ac148ce209844aa45f))) (q (q (ReplayFast.packedGroup 6 0x141e14682a31181128646e87fd0802232221bc36706ba10da244ce3b1cc9121e0e68e6488df0d9c1aa91aa834b09540d2446d86ce0d540e781c70aca251c5d182d2886f2ae460f4433862a0d021e1c8df11520a1446043af91d60fdc20283ab91ce49043ff4393920a243c1bbc317062a10241fe880123b6240a196c5e709c90c061f184831229082e0ef891f07f6204a0efc3f9080e200a0dfc50f068d065e01f8f5281e3018420c90ce818f103c0788bde809f0f5c1e1403d807a4392020c687225100f610580892425002e26f802b007a002c03d834a8017077c18081970016191c32d803d008205e40158177002600342ad855d1256045403186fb0dfa1bc47b1807f075e430c1e2804f03f244344e38db121b2340a027c03d005601fc1d983af0082002c32d81151256013c0df817709b6137c2ad86cf03ea280c89483930a0e0ca406387c083bf0c040cb800b0cb60104015863315e62bd43f490b50dfa3d8c0ef846f190e26646224301a13e065e005865b0082065c74881c91cb9065e26490c90082082400586470cb6003c0828baf06ee484a027c00b0cb6010426f84c9009e3a8c0828196809f137c3198107009e427c764840d0f2e12246e5404f8082137c26481df142e3dcc5e5846e8017002c02084df08da00f426f800b00820c0450b802b002600342ad855d0c6613248648ec117963b5485a804f0dfa19ac7b1836f0c42401c909841b1d910c0600580410056004c00684df0ab6157431984c9194a322465b831f020e0f4c3b6842d1ec632b4861838f03bd013e26f8bc717922f140b086331a22018c37e804f1ec63b4c80384331d91065e8648ec0801713242ad803d032e08240ef8013001a15741d790c906de002c083804100562bfc1d591c8801701042ae8013001a077c01e83af0992156c0cb820906de283c864831f0ece1dcc00585b123920eac2ff8ab9066e302407c85b316bd065e0ef8437060200f40208013001a156c2ae8633075e0dbc196840b177e065c243432d8082004c006855b0aba0dbc19689ed07550cb60ef855d001a156c009836f081610dc1808041005618cc8e484a1190a0cb464344a1808247242ae8013001a156c1b7840b03be10dc1808633090e3afc6b68e1b00f63432243c797090e12846e44301808205dc009800d0ab61574319838f06de102c20f858f2392188c23783011779188e2ff85fb021e280a2c7c00d0ab6004c2ae838f06de107c26491c9219110b62068487085911be009800d0ab615744be443783be004c006855b0aba10dc6a6838f06de188420f846f17aa2f5c909446f89920824864921301de2d3221bc041099210dc18f8771200a3f8c6a444379d9e0e0476343ab8c462c4a1c9c78d0a09077e01e802b09be0d2a0cbc107177d00f602081770026003400584db09be156c2ae803d08de065c0ef8393045208d44708a270b1e3dec1b7846506610e4e0bb8041007a11bc0cb81df09be156c2ae83ab1301065e0bb846f007a01040cb81df8cb61b340ef437781ce1cb421090da83bf045449589b8832f065c01e8481008218cc1bb843707262f040ef8bbc872705dc23781bf09b6137c2ad855d07261e342828980886f3acc0ef8eb486ef065c2378041037e00ac0bb84df0ab61574264831f04121dbc3b387b30ee616c44c084ef131210dc2c0878d06ee32648838eda931313bc0cb846f0082136c26f8505072639c477d8f031ca23c024c0cf57144d1e361c885808b6313247b94581a4523dec2c34197807a01042c08177007a11bc04a86d10d9a289c0fc84db09be46340cb84371ef516061d084b288df160401e80410026003426f855b0aba18cc264846f0f1a16c24becd4d071e1884909478d89021e3475b81070f251e36240838f06de11b420587968b6311bc020802b0026003426f855b0aba179c77e8ec1194a35346a0446f807a010401584df0c6613243c6846f0b622ffc78a839310123b9a1c9c00d0016156c2ae8a39071a0e4a2d8c4811ee63b240efc40d020e1e5a01ec0410056137c0b0855d0992077c2d8897d00791e3677e8eb71e0a041c1e9840d07e500f6237878d1ac20ed41bb89811d8230045fe803d1a5126067b98ec91a2200c43d78dca807b00f418f497d97161e3677e8f731d6d16c60ef85818082137c264889f1d82142e23690c888df32947b98c88886f00342ad855d20862af421b4433837e156c1d58432886f00342ad855d1452410c311921288670e6c2c343f38866416a196c4870f2d0bf6367911283bf01040df81790056137c2ad855d0bce0f5c0ef85fb0c263d5c94590cd045e08a432d864724260bf41968db5086e0fcc1e68eb287e70f241f9443794b60a5453a43f38f1a3262196c013001a003c1da8d4d06be0e341f983c285fb15742ad802b02f206fc02081df2516137c7ab90cd0cb60bf41e8804107ae05e452d8987011a3f1a17ec2fd07ae489a17ecc851d2202f44be82951301077e02083d702f205dc26f855d144e0cb417e809503be0f441e683ab1d7e122c1bd8a5d012641fa1d5c5ff0026003426d84df0ab615742c7836f0c42106c9094393941e0cc219ac41d24250bf61eb833505f9077e0ef8a1e866b142c1e881de85fb0f5c759850b079a077e5458523151901060bb80410b02077c51385ff09b6179c2ae84df07260cb42df8417001a) (ReplayFast.packedGroup 6 0x7dc51b4ab383ea1632558c1f50b1528de0bd9185146d2aa6048882a8fd309bc0ac836506aa0c6418b80250fd247247e98a0b01c611342aa85571292257c2f6869d1f2a2592550c811011a2292547c4711f35166e2cd8a3b84de20de91081cd147639322cdc26f02b22a3c41b82b705520acc0fb81f51542033c2cd8e611c52228443381c110c5166e2cd8559928215644ad4a37819e238673081c71c5120de547826f06ca0d5441b830703ee2a84311911311c2178c2268fd28c4728dc3114aa18632009c00980cb09ca084c0bd4837951e09bc0fb883d103a146428f8523107220dc42085e11f412a562f483da951f397c13781cd1da12a360268342951703346b148a182c605944504a7b918a14c421b4a758a6223f2243c487086d29be4828091100d29861fc891494b717a48254a4585de3e42515c26710a9288620087f6943f0c6418a88d51f5e21a2234c46907d927be4a8851d12791f563ea8a2112b11456288851510f527b62fe861f1285091e12390f691970c5402c83448eaf0c545db84f117a516c64af829d11b911b618a8e8d09e23a62137c5b11196287c236836706aa09bc2b1446d862a0c642828159045208cc3378ba5176a2f1c5e8830f05e61d5a137c36706aa05642d88a1f0aca43d423688cb062e484c4f7826e88db0c5418c8505176e2f2c4f68bd284df16c487a826f0523009c00987bf013605ea137c36706aa05642d88a1f0aca189418a83190a0a232c1b28025145611b452d8a4512c6230c28b8e951da60a44146826f0ade211445580e511220bac8be4a458d3a291445f81f11452223252dc9510d3a2552522c69d0ada21f428c8ed2945705642d88a1f06ce0d542b2862521ea0c5418c850512b2253c4ae88bb0d422364514888b03e23ee40674a29838215cc7314a218a3621ea447c88b111a1aa44474a1f919616c41b3835506ba0c5455c8a21143e2f1c50b858113de45e2510c36706aa3d5a50fc35d06ce2ae44658355143e13bc2c585870fc228a428c85170a22251443e88bf03e245e451088dc94530d7450f84ef11960d9c2c387e10b162ae41aa89591176144c28d894110f607c48bc88d9144327bc1438ba4943f0d741b38ab9119616c40ac8319062a287c510894f1f5e142451b8235245225044f788f707661aaa510ca1f119616c418c8315144208141038229046608d45d28509061e156c45c4a2186ba0d9c55c815906320c545158faf0a1228dc9148a29128a27bc35583b3144128ae1ae836715720d542c3917913de3d62514c1590d52148c43b89ef10fd288647d852310d9287e18a85b111962c5c1ae8367157246e450b89ef0b01285e1aa83670ac527be1b38355063200841ae903d0c3e3ec2465c5b102b20d9c1ae88cb179627bc507cab917a527be18a8bb70bfe27b62788595129d232e2d8836700260c5487a912108de19bc39c8b9715e62ed45de819d0b6700d446591548b630d9c1aa90790b6216cc2378b7f038e2e424f3c46d12ba256435088d893af187c236498990f6059c45244a995aa3acc2548dc693030d9c1b28263160a0c3a21bc43712b6256435688d88d571aac49889330d5224b23f4c843107a1aa442046ab8d56256c35a895e8d571abc35589588f1b23ac47e86af11ed1a1e30f846d12ba1a844ac45b39702071c5c9446d88da1a9435b89628b630d9c1aa90792259122624486a50d622592244c95d0d36256a243c53111ed11b6471869d11b910de21b88df0d52237221bc6b70d62257a191c6b7126105660ac8489090e056476c8bd717aa11ba0acc48702b20c8c21b8cbb21aa381221bc36706aa158c26485650b62143c0ac820908da0e84864831f04361d9c3168773086e1a1c169898088db08242d8836706aa158c26f850f0646086c3c685b308da31a23c6c07b1bd116ce1b383550ac6132418f87710dea06140ac45b18646121c0ac85b10b663c4c65d91511c0916ce10485b10fd21e3419188f702b20d9c1aa856309920c7c3b38773131216cc2cb8ca0931343d41b383550aca158c18b835d062a10dc2379213128e187c0e485811d151fa6243815906ce0d5418c802106ba3c3c7008c1b1e463f242b2903d1e3916c62d887e88f1b0c5419183450fd20c5419183450b63421c0ac82090b6200d418a836706aa0c5c2b1856521ea132418f87670ee6416421b846f2426251c30f81c90f1a3a2a2d8c48706462c2c65d846f18f1121e391848682b30c547588ef9062a3ac46ee8bed17d60d9c1aa91b905a6251c07f815921910c8e18a832300ee34747588ddd17da2fac1b38355063200841ae807d1dca2bac7c990831dd61e0c81e9094864701f41918de92216275a191c37913ae01f48cb809506ca00841ae831500ee086c575850f0682262447d832316ee37cc58880390b6245a418f8e0709923192191c379239e12943c187811faa1da43b983f9063e144c19149d780fa37448af8ebc933323ec1fe88e69313004c00d8f6f12c201724c0c0ff128d25f648283b311c9213e03b83428293052442b8151109d1fa603d821a8fab145c28c887c8edb063c2864687862a37741b3835d00ee18b462a8e071ca613bc824466b912a0a3c4564623928221dc29189448b630c546ee836506ba3d343ea8dfa8b1f0a1c14988de8ab70a1c1468894829305240a388ce8a0f141c45482931125)) (q (ReplayFast.packedGroup 6 0x22da0ecc31507660d02077c1d92162056435680cd01de0a441e8890e85230c5c144c5f107b903be073836506aa0c5c07741d981ce056417881d9104a10da0ecc1590d620f5c0ec426fa4562264046880083b3243404988a4819b0a4407380cd03b2198c137882505120f5c243428982b209bc14482910cc61a6c454859b011a20522cdc0cd04de198c454829121e220ba144c291019a198c2cd8895011a024c3fe90f1118d09f6352868684df0a2406685fb06320c5c31b80cd0bbe0a44073826f06ca0094334862504f90a2606685df0522039c137836706aa0d7433686a70ccd0766331859b03b21acc44a88df019a0a44073826f02b20c6418b88250c720afc7ca85e305110766066829101ce09bc1b283550bbe187c4f6866704520762359c0cd0522039c1b283550d6643c4226871a905f024c48846b38cc60a4435982910cc605643588aa0904b0d941aa831715e6113238dcfd305211ace40a808d11511a7e34f895b0d7624ca34fc6b10d6624b2331d0b10199133618b83da819b05640668b04888f0d9401280e3151e037a077c7c30899033607780cd004a0a44073836504de209413ec0e3239103a62f4831707a903362cd80cd112a03a41eb88c7080e0fe43fe9241119103a60ac859b052203a422388e30d3e233c21d828881d3039c1b2827d166e03a433744478c3e17f44a185e90513024c46340cd82b20c5c35086b7152a0a447e9829101ce0d941aa8447019a039c1b28025090e3cfc06f8f39099a0a24449809311610a261448a8a899b21240498850819b0d941aa80e7088e0c6418b80250cc6121c2fe8f3f1f2a194406f8b3710b6033445d44879226024c45540ef8522166c0ac88dd0e36133421d890f090e0564148859b11ba1c6c21d890f01ce09bc1b28025104a038c077808f102503be2f5820506320c5c7ec865101de2ce2412c5eb0c4a0abc33444cd862e4674137866d0522039c1b3835506ba1334353d01123911336487826f0522199c2f584878126229a148c59b02b2209414884cd090e10dc22086a70e37275c49846a782b2166c4128291099a121c21b84410d721adc496469786323f72243c697099a0a44412826f02b2121c220898f0d4b1a9c35d86a51271121e38d882f099a166c13781590632009c00990b1030229d42f086b1090d1c6e0ac84cd033a1c6c50f4697945613340ac8697105e29d4358859b04de0c64013801302fe1784243c48709c928ae26681590d2e287e4178a750d622c2a191c9d7064624b24ebc6bb0d722562439c9051262101c1fc88072482245238dc82505221104266815914561c6a353c95d0d4e24b238dc87b0d7621ca34bc5fb05220c6418b86378ca208a442a44cd8b3609bc0ac8319099a18dc27580cb0bce29ea31bc59b11a6133414888250b3609bc0ac88d90c6e237c21b85531c522d342cd871a8c6f0c6418b8441119e1a8c35a88e311ba17f44c78651208a2f32266c825004e004c26686370d2e0ae40c146378c6e1a5e2cd84cd02b210dc34b90b116251a5e013801324d918de14888250b3609bc0ac8441119e236435186b511c6263c46e44cd852220942cd826f02b2133431b84410bce19a4467861f0d0f238c35188d88c6f166c1378159063210dc2f08686899b2094148810b0b3609bc0ac8319099a18dc109868794f6139231bc8df02b2009c00982bd02f6026c46e86971e76238a266c31923820ae456a4291904a166c1378159004e004c343829111be19b415c882f02f6060c2f3809b0cce275c46c42918b3609bc0ac82911552032c46984cd0c6e3b4446c85110a3e287a554c15904de0a44588859b155220cc4698b19169b05944344b198a6e2312148c1590c66166c21b86332162166c013801316260a440c14b1382b2009c0098a7b118a14dc0c04b119c5218dc7114b0b8b7623da234c317062a11a2554c1590c662c12343c8250b3609bc0ac802700262aa4585866d057220bc0c185e70d0e199a585caa902b22c162cd8436960717bc27545918f5616443e24aff8bc60f52419c319106529d6137831915fe178453a84e495ff009c00990b1030216ec47e4aa9804e004c4178aa9030605fc0d987be9553009c009809b216205ea419c5e109d520be13788e0904b166c1378159104a20bc57f884110661acc3538843108a177c30f866690672bfc42088332162207a419c83315fe2104417831716061fc458288430bbe0f745544b05841a2bfc420882f0b362094137815906320c5c319869b0c72211415f8f950bc62aa2581caff1082166c41281590ff6210c358883c95ff166c4128aff02b120be2cd882502b220bc4208aff8d6e20f2417c59b104a056441788330d7620f2417c59b104a2bd43fd87f1087620ac1b28355062e0c540ec822f07e20fec4174af582b20d941aa831710861134356884115e7178c1ed4a3b87f6247251bc95912ba1a5c4ad4a298d3e25623f4c90d080a20422cdc59b04de1fa45148af306ca009415382b301c6472441e4a298fd2166c1378319062a07d444581f710f628dc12c830f04720b8c16e8abd12ba22ec2868a29129d28de56a88a502c638a470b81cb1c151fa651d87e90b3609bc15a8af2906f0ad47b347e9946e42c451b826f106e0acc3f44af395aa23868c288e095ab06cc0674abd86ce0d7455ac2df1c1128de13780270026) (ReplayFast.packedGroup 6 0xa6447e85e70d862404167885b0fa23e9c17c853d2302172c32482830bce097c14388ae8a7b23dc1b3835d0bfe2ae429e8c170ada23ca42dc5f30ba6223c472429985e21a5430188f70c66355c3b686d70fa23e9c33388af0c5619ac44b829924890eae1fc84070755144e2878319062a16f42f3851310b522ee2ef89ed045248fa297c319062a14ba45bc2050bd6172a450c61f0bbe4232441c47d01d21ab23ddc8c907ee231a352c319062a40b433b88830ad615b451e88a28b270a143dd8db517ca1d742c9911486470c8c46788dd0d6a236213ec27d0d4a233a201c377072649042018a6090571cb4415489d913a1a8c34e8930913b28a4496488f862e296a130c6c504c122262f489ec90bb058c452485b86320c5c33486230bfe1a6c2f3892e90a31a7435a89388d370c6418a87a90a0915ce28d869b12b9146e2b88573129d068e12a818b0a36360c0d1482f88a2115c229885d0e7a24823e2c7ab0ada1f12412c95907f2247240fc9110aa62432334c7d510f2253c2918950878719a41e147e98fd2059c452855311511fa643f855310f51ea61b380130042006c1ae8025062a48a490a85868a273ebc289478d86322c0a335c319062e081480b46698cd219aa3b6c5fb0bfa1b5a3aac95904df09bc48e46ab8d56144c4ac4749928a202c20089188a271aac4a7851312811aae4f785110a2e2512299c5330d551d1618c83150ed914be0c7852f0a110dde1c98377080e10144984377900e0ddc40946ad8e8a200c35688008e8b1d1435683ff12091d1648a840512051cfe23e86b38e7e1acc48a8409123d1cfe403881307fa200a23ec365062e0d7418a83ed07e202c423e473d862e0c5405883f48e370c5c18a83ec8dd7176c2e788a68d6710041ff89308d5b0fec1fb88068137026c0ec88de89ab076426a89648d570d9c1aa83190bc2159427245598ab21a9e2ab855512910b261648642814b02948b3469f88aa248a343c2550d0d1a6e2b789548d1b15b4444466985320a2c4494225849a19a43b08667044a22fc343c1a31f5a355a333c24d0ccd0896126822503160a5c14588b88cd31f2c3958d570346062c4a8466785920a2c14b46398a1e076434a8319062a28f4292856b11de391433b463585920a2c17c46119282146449e45bb86d23f7a17bc23705ed09f6240827c86ef100c1bb452d8a96481a243c03f1b7511be14e8a4a84e30a4c1384437872245d20f5c3711ffd010e0f5804285fb177c17e4049872e01220ecc63303b10e161c28b7a882b0e5c55b43d9882a087a17bc22f1ee90b7607e8e8e851f12b44e8426586ea42a2124c42704c9083e18c83150a5907660ac81d9041e1aaa119c0570685083e1198315041e0ecc1a1420f82b20924354820f1022015c119420f8492056426a81d9041e11a43548b2484df1004408424982b2076416e888f12b21354107823304de0d9c1aa83b303ee159443e855704920624141828f117e0b4413881c10eaa39dc39e859903b90b760fa826e8467076411988fa811b0234420428f85c618ac14082a9088d09263f08be5052622fa119c1590d5223da107c9630d5225720ecc26f04c617ec26a8319062a07644c0830f046608e417182dd157a250c85888ab118614342e685e1051e24042dd824883b30bdc137826309aa0d9c1ae8283041e07642dd852b0a6242c430885cd0b6e09241718ab11fa105a6450887702d22192124c95d110225544a688ab0aa609240b383d8841f135448085fb019a0824237820f00f62bac066420f84de0a0c2fd80cd041211bc0fb843704de0bdc077836506aa006c1ae81f500fe01d42388487097216dc22691131666143c442886d041e225a21bcb3d0199083e124820e85ef05643c680cd04de098c0ac84d50c6a082417185fb06ce0d9418b835d062a0bdc30a91db0c2214ac2db90370d1a11ec2c580a5192d0bde137826316360564013801305ee10dc3df85370a6205fc5494437913a1abc45242f782b229bc35787e884df026c0ac826f086e026c31c88950bb6236446281d90b7614c4287852b10d2234c46a824902ce062c2a982f68cc704944d94639a16210de21b815885130c5c21e828884df233c35788d8811f09bc3fc881f011e2262137c26f105602443f84637862e2bfa31ac95d0d5e24e22c8c4071029135626a81590ce6164451b459b862e1f0a2c8c69d0d32257a26ac15901de13544888699121913561e880cc891303bc472409b85e2056421b809b02b2122434f88fd0a620762244c09b02b2252434f895b01de24442ee88fd03b216ec287852b10fe42c44a9824d031622a425f816703421ca42c8872681df0c5c579409b82b21a7c04d80ef0b3618dc31c81590d620c6418a8489121a25042348ad70bb223dc48e894f0b7617e41db8515097e21ec85888a503fa059c123873f0e8a1bac3d4863509a918e60ac86b10bc236f4244890d102211a451d409b8b36056404d86390912056435891bd11ee0d740ec852b11a118e634f81588137056404d869e8c6f0c5c2f1863715ea0f5217bc4bf0e51026e2cd81590d620c6418b84891116216c23482cb123a17e405086391282026c2f0887b1b7a3e541268189102222ec0a381ff05161d2417b463982b21ac447b85bb10f642c41268189114a059c67f4637862e10f457f459b82b20bc421b448785de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1924071425f863214c42724217811e0984119829f0646053c2c9805904be085c301925302d2039c29e82aa8647081c31282ba85570c5470c8db500ee1914671425f8466023c60983228467023c130823302b24a2c165423384120d74130808f06ca097c18a814f109e1b3c1558217011e053c1b2802500fe015c11980e50e7a1aca119c0570d9e0adc08886490caa08cc4a142afa51609f210bc08f062e085c54a8ff0846718043594217829e0c54119808f04c2220a071c0571105023e0478543029e09840478441004a14cc4478fb90bd60d944f38159055e085c11882510c4a1924071882b0e5a1fc42038840855f023c0128441029e3ee413089e702b208141b28319062e0abc32e864b01c617fc22384c915c24322220c08f08820ae408a408f829e0c541a1814f00b2023c2208315068212f408a8319062e196c06786030eb205a4268864a811f053c2998e97011d111e18a83410686016429d42bb8bf6177c4a1426180360d74219850f04c23cfc15d81f500ea086a15dc2611e7e1b0c2b185fd0c3e094401282bb050614f43368f39088219c215dc2610d86187c2fe82510ab6167c22382ba8b3f098436192888ab7098436181590ac6187c8df846917ca36d42cf890d131e167c4124261829e098402c85928a7b156c45682951125098645d82610a7a05642fe861f04a2158c067860302d20c6418b82091112168a29ec5fd06470c6418b82090c95098629e85e90ac6263c31b8159064609841bb4637862a0c642b1898f086617f430f8251019e180c29d8ad70d8a07e2301c3191705168e32888730946126471942bba3960aea2b1c36706aa08240b285628b270c541a14533862a08ca289c9891281134604a8b84886710cc0a7448986ca0d7433e8478848f176c12386e90c7d115e22b88df0546225222bc29d052a22a217cc36706aa0d74570901112550b960658697019d0b6646f88dd10d222540b182a3027507760ee895e85a305a404042cb913a258c428895c853f0c8c36e8158852f0a5c49c869f10c10a5e14b885708a6214a14bc45708b6245213cc1f10b1909c61b2835d04bf11f423c42578a7e1d1429c425186320c5c45b424b86ce0d542b1866c841f0c5c83641dd8aae25620e0c5cf04a213442f941658bce27b20a7c24b11d6070446288f70d7605640a786db0dba177c48082cf18260d741aa83b506320c5c10491810c96172c30b86250c9222bc2c988972446220a0a7c1c1049623ac46288f70d7605641b3835506320c5c0a788fd0dbe05942a8855f0a6617844368f95049a22bc14586350ebe1e7c15685ad11ca109c31b41658382092c47588c511ee1aec0ac814f0dbe23f418c831702ca14cc2f084e5106621b47ca850f0a4a058412688af11e618d40c592470ec105960a781c1049623ac46288f70d76056436f88fd0632009c0098317062a23bc2a985d703ba21b4126851f02ca23cc56b88850596190c4578f950bca18243e2416591de23dc436851f097e062c0b2872883bb053c47e88f70aa6070412588eb118a1aec0ac86df041e23cc28881f3110a19042b787ab0f6a16920a7c2090382231412588eb11ee1aec0ac86c111f6304c18c831713da192c2f58513112e053c12f41c184ae092c47581f503ee082447b888510da062415588af03820b4413889010d4615c430e82d91eee0772138c6c513da05642ef86b511f5095e47e81d904ae1b2447b88fb03ea07dc138886d0ea61f2c6ab4271910a0764185827104bf1f84457425784960d941ae847d08f2239c12b88f3120223ac229836706aa0d741da88f70b0e15b478484a51bf1095e48088eb08fa239c229836506ba11e447e836706aa095c1da88f70d361494477855f0aa63c1c2528df684af2664475424b84be09e447d829f052e095c12587ff112e166c7da88e501520fe44734297852e23ec47b89010d3a05641728319062e0bc436b885b0fa23e9c17c8283050e22bc1038625052a225c2f585cb047a1ec217cc2cf0d3a0be214fc8f704be09e447d82e5053e1a5436186cb11fa23142e782510be61f447d381f3110a0a7492a42e586320c5428785171f5e23ca14fc1590d6e0a5e0fb88c484f309e448086c703b222ec47e427984be099c13c88fd0d9a215213cc25f041e23dc479856d090218cc0ec86990c3214cc36988ef118a154c2eb8511059e45fc3f187e70f3e1ee431f863d0b460a7c218425f91ee120418a886d04be23ec13c88fd03b21a5436986c7118a24041268619059e0a5c34d87a911e615b428c818b0b5245fc77a8cf50fca1f9c3c1872b0f721da40d08f610b490a5e12f88fb04f223f40ec86d3118a1b1c48082cf0c3221b447b824d0d2a0b9414b875d0fbe3f6c33b88850ada18e447942e584f223f412f88fb03b21b4c14e88c484f3097c47d87fb0ffe12242a18091112d097e43688f7004e004c301852304be14fc47782e511fa09e40ac86b70d3a231448082e3106e1f1644b81811c8509e647b86950d8609e4480869b0f8e1f1447942e591de23dc291836706aa18cc0ec86a90aa6157c45f86cb05ca231245fc8f712021a6c3d488f30ada3c8212fc25f11ee05640ec869d11fa24042f3853d841227b212fc8f710da097c46286d10d9623f44808d570f8e1f7c7ed81f511090a662ab85aa84bf1a54436825511ee148c18c83170412) (ReplayFast.packedGroup 6 0x23c046809b03b218241aa836701c6157c3b6869506ca0c6418b8025062a053c36d84450a563e5407283c9180a300c6c089430cfa0fb478b88c910e2246c091811b024e3652155c3c9076e0f1408b872300f2023c046809b03b218241aa836701c6157c3b6835d05561b1c0a7852b05f20ecc2c38bf71286185c1fd83cf10221fdc406881710160afe2b68fa50f490aae1f08723011e0d541b380e30abe0d941ae8315088a11ec77483e31e2d09be1fb892c841f01e4047808d0136076430484cc83bf0be40a741d981c6023c046809b029e1b7c36b82f908d21d24047808d01361b5c071814f0dbe11a417c81d903be0acc2a9891d080225620efc07901c614ec277814f011e023404d86df0dae11a417c8481041e09bc0ef8cf50f061da4105831c83bf053c047808d01361b7c36b846905f2077c1aa836701c6157c64e80771a46082c83e844e853b0de467a9135064d09be0a7808f011a026c36f86d708d20be424081df06aa0d9c071855f062a3b8464a80771a360dfc1058fd4841f0c540a781df15190766047808d01361b5c0a786df08d20be416a4187855614544a7851f10f101e6219802106ce0d941aa814f21d201e4071808f0abe2baa09dcde51e0e3b848918d2281c7076409d829d01c6023c046809b029e1b7c4ac82f908d209ba09dc18703b2023c046809b06ba083c09d81df0a622e7a09dc319030e17b418b829d1f2a0764287808f011a026c18a814f0a660d0c29a85310a4e013436f8469057e0ba4112813b10f90ba604684a0857f023c16a429d83b2023c046809b01c61b5a0c3c1d9030e038c0efc08f011a026c0a783b30dbd061e047808d013607640a785310dae061c18c83170bde3e5426481df07860b02148c9110aae24320efc319011e023404d81d9029e14c436b8317030e17bc7ca829106ce0d542b2876d0cd619f418a867b0f4e1b7c23482f9090213246da8be5074a07743c1876903be0c6a148c08d011e163c456829d1181061e047814f011a026c0ec85310dbe1b5c17c85270a6a09ac1488187057e1f820c3c08f011a026c3b681d9029e14d429886df0dae0be4234826b05220ba410380250a1e006c18a8471068602d402682430eaa061c1e88911121e1a1c43742bf85d218ac0478469011a026c3b6836706ba1a4c2c582bf21ce0b1215fc207029e0be400d8025016a325a148c08f011a13241bb829107260afc6da439386ee023c046814f09920e4c15fc2bf0787039c8644393811e023404d81d90a621b7c24086d709922f945d4808f011a026c18a88ed074a33d41bd908b1d410a461bb808f029e023404d81d90a621b7c24086d70eda132418b8315052236d404a8f4f0cfa19ec3d38ba907490dde046808f07850a46047836706aa0234924809a84fb058c45141a58a4606920ecc14f08660764047808d01360d9c1b28355062e008418a83b321d21b7c02b85e10c2608bc1f886ac83b30c5c2f683da81df17b41b383550632009c009856520763df429a817a811b0d541b3808f04fa0e4c2f6855f011a0a441bb81d901de1b542ac81f703ea055c5f287e10a0d0e4e266827c81df03bc13e4377811a09f4047836706ca009c009835d12660ddc4af85e304c6256c0a78b1b132e1d3c36486130522254c43f847d12ca11e42c3853111520604417856d1292059c7204377811e02344998317062a0e4c49091db06ed0e4e046808f07fa24ca1bbc40910290cb618b831508ee0fb2148c36506aa2bec225829082772884438408d84fa166c047827d221e053c18a83b30686016417c832d03b21bac34a86cb011a22ac45287f910ca229c30c89f908021f1c44d87df16a21a9416d8848811b023c13e910f029e0cb415182f902760234409413b83b21a5418a83b30682143c1a1805905f20c5c3ee813b0f921e7c1ed83d70bda109c256871b0e92144c2a985ac865b0c5417c910f062e257c40a8401124211a41f6914909a9023618b83db07ae17c421e808d114d0b56490895f08022052165c67d1e9d0ace4088553101509f6159827d011e0cb416a82cb03b10cb6159814f04960be61d985328567023c13e85fd0d92076410482d1056647a40a742b392220d941aa8815012222a42f282b31286113417c884285ab0b544af42d185c6098c364830e85971b2c1bb40cb819e032c168427d862a09f40a783b306820b2c13e42d58b222442165c14f0a1e275416542d3829e0b2e1d9859284fb09f40a742af8a62157a155c61110ed09f68f4847d0d59098618c83150d563ebc311424b862e0c54201839306ee24c41fb91db123d08ce18c832c842f1eec4674159908a208441e81591071038e298814e811f023c071908682b30b542d440e3811e038c074c3b3029d038e07480e30bfa0d9c1aa831900420d741048165207a0b4c12540e981c6187c2fe825106320c5c36286531f2a14f432c80e30bfa1b0432d918101d22eb41e4839281c7038c323815904120aea0acc08f06aa0d7407183b50cb20d9418b829f02b20cfc23e80e908f208248c082411e6246ea0acc08f01c60564104918082b31a6c14f835d06ca18041208ff303ee19a4607829700f6459a071c15905960abc0ac408f84c2023c11980e304fa0562071c08f04c2053c2c9805701c6196444140e3829e09840478233053e164c02c82170026177c12f8b150576)) (q (ReplayFast.packedGroup 6 0x3bc2e680690506115c7e1850680d305240348126829301e40ee91e7114d01a60ce8079019a1a5418a924504aa08540d188a911321f3c3e487d10aae1ee43cf8fa71d5a2f9414c85a5055a16b401a830b11fe0b646898b69035601a4939412780f2033434a895924762292049c319002616f439c84ea811f023403c83670632004c0a4808f03b2024c2de8bc7207614d439c4093811e07640468079019a024c29a88cb076607dc36f4093811e07640a4808d00f2033434a831910f621fc43e8557024e2f940e084eb0f1a17b4432886f0baa0244049861b0fee207443382f905521b7a0e0c87b03b221fc2ab812700f22f3c172808d019a1a540678ba10cd63b5c30b856f0382218c0fa8868824f01e443d81d910fe155c5e782e5011a033418c831705460a4c43288670bde1e347ca8ba1024e22020ecc4ef011a01e406683670632004c18b835d0466180c29a873910f605942c388810ada2f4c76b864b1d32072e0e58e62811f05240468079019a0d9c1aa8565011e14d45e38bcb2301023e1b383550aca053c009808f0e720712047c87b09de01e4066836706ba05948c08587011e22020e2c07916fe07145c8414f80f2033432d8ba5174e46020a4c13f0a1e01e4066836706aa0c6418b835d0faa159487a85e70cb605d40a48ab90f5246043628f950a7a2e920a4c079019a196c3ab846d2302081c0fb853c827f143c046836706ca0d5401082e5027701648744123862e0c5419691db02921fd4403814b0ff903a62b9888b0ae61a34448408d811a2394074808d11ca0ebc47b8079019a1a5436986c70d9a231448088fd059e048c7c2886d027623cc2b6851922fe1f9c2ab813e8277149434d412380f2033436688fd0d8e240430c86d3118a0b3c47b836706aa0d742af88ef0aa6048c768813b0c7222142c685711dad04ee48088f700f20d9c1ae88f30b0e049e2b68ed6824723dc28785110d3623ca074c3ab11f5038e03c80cd062e17a41ee86491285023618b808d07b502861598814811b17b42f1808c81373ab41f18eca811f15b45e9408d87ae028403c808d013609845e5808e814301e4066835506ba3a2204dc08d07ae01e4066835d0a722e7c2ff808f80f2033447788f70aa623f42f48649162e250a046c3d700f203341b39099062e0c5475688fb11de23dc28e8ed104ae0a3c1f68b4b1d9501e6050807900b2053a03cc2d30142023c046809b029e1b7c29b80788143038c047808d01360c6418b831500f2076430480e901421b6c7ca812323b6083c10b824d024e24744908919059222ca093c08f011a026c03c81d90c121db439180e90142053c09180570412250c30b8315062e476c1078593042e0e8418c86db1f2a143c34a81270b561edc3de879f1f4e04ec1fb83c9079e18f4499413b9222199c458412784de2432091c08d011e026c05086db00f20764304876d062e0c5410489430cfa0fb410786ac81431c8c03c808f011a026c0ec860906aa0d9c071855f062e0d7418a84810d8e02841e283d5096212b40a7859300ee14ac2c387a71faa0c5409d40a183be023c046809b03b21b1c074807906ce038c1ae80a110221ffc40a88171016200429586190bb20f1c2c382bf10190286047808d01360764363848101421c8c03c850f06aa0d9c071855f0d2a0d7418a81231222243446389130c320b3c0a7897d0a56164c03b8587121615b42d48d391c7e3bda091c3fb024d03a60508315108e03a47428871041e21bc0a782f907f61fda074c08f10fe038c43b85d70142211c046886910f601e404d81d90c121a5418c8317029e1b6c2958f95065a21e443388710bee12fc0ff861b05161d0c3ed85b5076e0aaa050c079011e023404d81d90c120c5c09180e901420aae1ed886e81d3048c046820f118d028612682d501420aac18c808f011a026c03c81d90c120c5c07486db1f2a053c29587230eda1a5410489430c2e0b6c0ff82ff05160ba431a85d725250ba616680e3011e023404d8695124e0ba449e42ff859a023c046809b0d2a254c49982e98296365216dc2cd01420d541b380e3011e157c046809b0d2a22d445c814b08aa30446ca42d580f2023c046809b03b20c5c18a82ab07da0c6430480e90db63e54071891d11922484438891911660b34126864285570234047809b01d21b6c08b807903b218243b68365062e0d7418a847b044319f41f88237128503a6091872300f2023c046809b03b21824287835506ce038c2af876d0d2a0c5c18a86c7029e14ac17c83b30b262fdc02689430556185c16d80e907da1144256867907aa1f9443788c712161cac126923881d3023c046809b03b21b1c03c80e9029e14ac17c83b30b26013415582db0a1e1a5446488711236088440140e981d2023c046809b03b21b1c1b2835d022e0f8423f84810e4601e41aa836701c6157c18a814f0b2601dc29582f9009a161c155845b1dde3c7c7838d2f0a3645b467a42ab80f2143c047808d01361a54471888112aa205c16682218316051c17f41238556048c093c08f011a026c0ec86c709021c8c1aa836701c6157c18b83150792049c1f684af095a053c2c980771dd23bfc6958f7119e9049e1e783c707921c8c0ec80790a1e038c047808d01361a5448e89211232248c2fa8619029e18f429587db123615b4110412385560f1408b872300f2) (ReplayFast.packedGroup 6 0x1a4049836706aa157c18a80791d5a1144009831707da0f8c01089208127023400985cd00360d9c12f874d003601e406686cf012501a600985cd003617ec03c8b171286114404680cd06aa0c5403483e306823ab4298852c80d3004c00d808d062e0c5401283ed0682248429880218bae2462009c01b011a01e4066836706aa0c5c1ae8315004a004c1d986c7068214c4295855f0b0e01a422883ed00423ab476b83e3123a246c2b6892280d301e4066801b00260d9c363835d011a0c541d983410a56161c1aa80250a62157c24080211d5a3b2c76b8eb9070612b41d28ec3180e3732013c10120ed008600d8013011a0c541d983410a6200942ac40138136009400d808d00f203341b38355004214c4304855f01c60284009802701963b2c067802500d20c5c1fb87c3103e0322065c35506ce006c0468021004a14c42af8079062a032c1f18ead00d2123c6e140cb80f2033400d80210c1217ec046853101c6028400989430c2e14ac28780250d2a247449089151232246c2418553097e18f4269875b0fb5004e04d807900260c541028bb5162a2f045bf83e301950286071801b0bf601e406684890142250a071c01b0bf601e40668317062a0fb4110847c8043026c00d8079019a0c6418b831500420fb423e83f10cfe1b2411785050246184c6e585e1030d008600d8021062e2bcc356409b8036023418a80590a6e0d1a013c025003617ec0468079019a0d9c1aa802700260c5429886090abe06044a18489013638a470f8e2507c6033e48e89210aa6246204dc079019a006c2fd8609128612240468531062e032c1ed809a8197226c48c816710e1026e1aa8367004a157c03c831501921fa404d40c9924e0fdc48440a1804a006c046807906ce0d540138013040a08dc11485bd0c2615a429881810abe2dfc5e687e900d224641ff8b9701920282012c01b011a01e406680130d9e177c0498569004a081458a816916fd009600d808d019614ac2878079019a1b34360847d04e20c8c2fd869506ca0c6418b8025062a0aec32580e30c2e1924356805706860e8406780e919da0a5c0728ebf1ade2ca407b811502b1033e03c80cd00360d9c360835d011a032c29585870d9a11f413883151d8a3abc1808ecc819701e4066801b0d9a1b0423e85df0bf6008430986ad0452038a010c08d06ce0d941aa802100ae43a2049c01b0bbe0c8c2fd808d00f2033412f8647029e094429e4069925a24cc2a98926803702341b38355062a01a4065801b01260ecc2af85270681024e065809300f21b7c066401b8196024c03c80cd0dbe006c04682f9101a254404980cb00f2033436b84690802246a065c09300d2006c0a780cb11aa033c102820711460a1445c40cf8036032c067892900d201e4066865306ca0d748c089ed0c023fcc4aa891b08a62f0a067c01b019625440348079019a02341d9888f162e242c8c0860107f2246a065c06900f2033432c808d0bfe460458b83b3027d024e0348079019a024c3688659019e17fc06540cf80f2033404986c500d2196436881f501d204fc0779180819704fc8c04093a37201a600d808d00d2143c04985350a5e253c49e8555024d024e034801b011a009c00980cb0a4e024c4a78879019e155c4a9860302f63ee40658093003601a40468527129e21e4067855712a6009c009860302f625440a482f9111e2034203890a819f02342938079019a0c545e78ead019e2e8476b88ff1a26487c22740cf80f21e3413e8e288197004c01380ce80d301e40668319062a04ec172862302c601a45e580cb0ab2141434d867b04a101a600d894f04c2058c03486a68293081403c80cd02921b7a0b2c0771a11058e03c82611da105262f589ed053d04ee046836706ca0d54010813a827f172412540ef80f20d9c1ae8a0e811f07cc2c5401b89de006c50b808f01de156409340cf82fe033a093c0791da214ec0d988e081df006c0478a1709de01a429d81b3019f01e4470408f89de1aaa034c079019a0c6418b8bcb178e3b4432581d31d29006e1b383550036159400d808f033a01e40668013062e191c03487d50e72137c5e5921280d3053c03c80cd0cb6191c1b3831706ba43d40e28f4f02ca08c455c8bd317024a340b1885d0ada22aa00dc08f033a023403c80cd062a0b940498069019e138409380ef027e05245d081a100363ab476b83830616023403c80cd0dbe0b0424083b301ce41fc75c41a180f2033418c83171f2a0a9c36b401b833a033c049813f0292008400d802515a6023403c80cd06161b7c16082f908d20a241058290829301e4066830b0ed904fe03c80cd06320c5c3258bcf039a2e4a093c127011e0674172806909c2024c09f84ef00f203341b38319062e0d744ac814902ca161c4b1856d17a6192c74c414992b2023403c80cd06320c5c0ee895f17ca0c2c36f86d711ba0be47ca88131b9a02e4112412780d2023c0ce809305ca023403c80cd050603bc4ac81270b6207745e78ba103ea3b5c2b7888c824f0a0c0778959011e067404984ef00f20d9c1ae81650b0e258c2b681cb1dad03be047819d05ca01a427080cf02c2024c09f818b00f2033434a825503421c9c39787ab0fa217cc2d785d30b9e13cc0778165024e24342b68912824f4214447873e81df0c5c1ed891080d304fc047808d0632180c56884eb0f1a))) (q (q (ReplayFast.packedGroup 6 0x104c1ce813a824f01dc672412380ee344a04dc3e108bd01461cd8ab91eba04ea01ac0510246014444f8dd5024e049401a8c4700ee33441bf83751b862c9c7ac809b1bb9048e0918dd8824f014409f80511bb6049c092c051027e014401a8c47041e375c5bc812482470144091420f80a2375401a8c4700ee33447c98dc28417193c8bc401380264712103c013087d02be00980ae83bf004c87140b3802602ca0eec013223907660098d3c8147004c05141cb802635c20e2c01321b9070600984668357004c4c141a3802613720d0c01315b9066600989b68327004c2bf419180263faa0c0c0130c4105660098f5a8283004c79a413b80260dba014c013005103de33f84b480a301443918c6680a300d402881811b9901460a0803501ee311403b8ccf0276373c2a391211b8e0de485b8dc7074212a42428050827701dc6678e271b9604ec382911f1b3d04ee37c91f11b1a2de485a8dc681ef050407b8665032103de0a080f713aa01dc0ac854718e604ec2d08d4723ea196c2648067063e49443b34159828203dc4ea807702b2165c84f8df082b30de45918bef099205648fa8e2719be458c66a40f7806a03dc2a39121168d064684a878319ea1204835418b810e484a0a0c14102ff36c40e48d9e8283050401a817f03032cf4628417f82fe06044ea818b06ea2c9c7ac84c9164616844a381c91b5d062e2a389d500ee062c0c88aad032604240e48da4832700e46db8f43165212147a68b750539064603b864504e5062e3e9813b155906060bf81b113aa01dc01581810316165c0828dbe8317143c4d083a11646132400890ad06822a8a0c0c6450fa6165c66e417f806a341207bc035074203dc6298c211c4e086a0acc3d31be1052e26f920315b605263cc90da828305046c681cf1b61050601a81490282052c03b89d502b22baa0a0cc3f1b1601dc0828140829300d40a44159899e073c4e78b231b7e16845b740519b9201446e841498292056403b89d5139e133c83d90c9155a277c7a68db9039e2ca20acc0350297073c6214149987e362c6c98077021205063228cc88277151c1bc87cd228e1e04264908924a101462a38384808717fc72a40358086058401a8043250a0e84026809500a204ec03f8547073e483455c84f702910146021816100a200d6795804d074201fc0a5804302c2050401a920d09de394c3bd86f50e6e1cd20a5c0430282463c839873080a3010c0289284827701341d0807f008604ec8c740518282052c02683a100fe151c01a837903d20e7c9069129157213bc27e8e530eea1dec3bb86f90ed21bd43c28051074a06740fc81590ac2132418f865682b30b8c1cf81e9012a1b1430f868f02d20c1c4958062829701341d0807f02820de409d8df1232e373a021c141006a010c0a58dcb226245a46e78d9f039a07246e68db10a8e44847e9414b8086050401a8379029605643918aeb1bfa04ec2d0817f1c0a07a46d581c917ca055c0ce80510dde1bb43b48773063e144472941598e4605620a5c04302820e842a881590296060431680928303013404a83a103020dd40c58f5922f2138c26d864d23e601fa0c5c3791bfe16844bb8e0722560e920c0c0350302062c277920d04361464288906500a1062e01a8e53053a1dd43bd86f90ed21bd4031831f063a41842158dec830337fc7ce8df0829705042a88159008602042cb85a11b32366c593814a82c719fc2c04043808639bc02181411b1a01341d0818b1b9e18b403f404382820e840b180430c5a2baa021c18102c6050439181b30a1e380c10d804303263814287821b03d236ac0d981570321064e1cf81e916e20de404a81f9234e0e942488df703260c1c1818168832736ac0c8c1c917c905a688490fc82c706040a08169009a0e840b141698a1e01341d0818b02d218b410d418b80fe061e5789203036607a438041818a1e050401a809516a61c8c10d8d970276366490684ef09ee394c14e81490eea364c37c876900c610ac18e417f9c063d046ff416986f2059e8cb8df082c70d0c859415986f2451c5f787cd12f62c247aa84bf0bba1e140c586f10e52094c72b414f8826456a0a5cd93167636320a4c0130a8e0e7c02f83751ffa428a0a0cdc30e4637640a085471b4207246d99121213e37520a0c3a1009a376c03f813b82760e843168125074218b40918dd909be227c6d08dd503922e1c6d9413b874218b409d813f8246376209dc3a10c5a375c093d16f0f061be40318da1039236cc0838dd50cca42546e141259b1e071c6d04123839a368207bc0771f9e314a077c18f0a523dea074c1d72361038e2d08ff8819f04941c480f521c103360a0814b028e050c4b640cb8bda40ba064d211069a468a050cedb09063b7204dc4c90b42451a049c5970435023689983ac80f31adc2e840698026064c0cc8028804b004c1768190804308e402486928037288c7bd8a268027009400985cd011a006c010855104be0c5c1ed801300d225242ee891080d3004c2ec8092804301e4066801b00d21b1c010802506ce0d5404d85651d95026e00985cd014101a601080250026173400d85fb011a01e40668355062e0c5403483b3162e0d044a185310a5a3b2c25683d51d860f2c48880938bae2422034c021004a004c2e6801b011a01e4066836706aa1b6c13882631d960abc3094021804a) (ReplayFast.packedGroup 6 0x378a017c217018e00bc12481cb0a1e32fc0cf91431c2d09260178249039600bc65f912d05ca037465f80f1072e0dd42a391791eb2197c26484e9063e432426087670b163d1c0ea8afd198203cc671424f823e03fc16a40c7818e00ba124c2e5197e31aa0e5c1cb005e085c063ccbf018d072e01782e5197e0374896821b20f61dac137878504e503761cb80f106ea07a406e81cb0fda44a41778241827202c48a6402f85ca085c017824f18ba316c630824904820982124cc61049209867c98c228493318c1248c60849f00bc44f824f04c238e4675803105f6364a130c02f113e388c017889f049e33ac018837f042e38bc1cb821b0e0e2bf40ea824b225238f433985a1235e485c8a38789033a14843bf81f905e2128c35e424f805e227c12790691b25093e44f802f1c72085c717806505ca0d740f489250fda38f46c9812f01c60d946aa4249849e24940f487ed025e0acc12486fd0df23d8c3c1849d1b36127c16c424f833e0202017c2e5113e00bc63b41cb872e072a0cfc0dd043500be0cf802f161e227c130402f833e227c017824f09160e0a127c89f005e0dbc017889f033e11441cb821b03d203743f691291bda0bbc39d84c9039e15841118ea2833f227c017824f06fe00c41bb819f240a221c39b903f2296168437686f11e8e1e1457e91c703aa051475f824b1be50dde032837706f20e5c1c1838509f63e3433f8fe6870b475c6f64383a38e1e047f08f4715fa07547fd8dec86f3019410d437784363afa127c89f005e0b941ae8377049e3fa41bc84a519a9093e1bb819f049e3dac1bcc1e9124a1fb40978dc71d8e1c4489980e2849f349c0f487ed1bd6045c07c824e86ef41ec26781c70ed643243c282731cfa33ec0f489250fda37cc09789f286bb0d741b741cb83d2072c3f6847522510dbe68680dd1d810d761cb821b03d203743f691291e2a0c9e23b914c85ff11dc19b42d9864e432212ac3e108b90906206848506f607a43f682550f3a1e1c8db402f805e085c0d6c1c71cd100be17282ff06ba00bc0d6894b006906b62a3839f03d21634021920d012a085c16c84fd006a127c8aa86fd1ec63aa449286891d6206b40b491f71d1a090431d8a4d1ad10b6610b8eaa805f0d741b781e9042e1c6485381c705b200bc735812f1e5d0dbe10b8035093e04042188c8086bb0dec8ab803485ff0b9410b889f1926346417f821b1d4d0bfe9028ea685cb01dc17282ff063332fc52742e586de0bfc18c87d706ba38cc77e907b0ee24014172435d86de252c1ae436f85fe388417f82da813b0f3405d809c86bb0bfc6e283190fae378c6c884cf1ee6377a17fc31906ba0bfc1b78cbf0fae03c41bb83790102073c683437986f233040e78cc286f303ac8ef90c9164e1be4267878301c633ca1bbccc9039e32fc66642ff86320d7407887d70a8e0dbc17f91211a650bfe65f82ff06ee3da46a981c91aa10dde3a082ff964e0bfa1b7c35d06cf32fc896436581d644ca1aec35d06ca0d9c7af8f6b19d50d9e1ae8e6c86cb0d7467281c719ed0d761ae91d306ca0984711436598de0d761bf83190fae0d741aa83651f26364c6f684cf20f6451c3b585a10f0a37cc1d2830b0cb619fc24086da86cb3e4c6c981cf1b6d0d7618c87d706aa0d746c98ded161e37aa1aecf9306ab47c46c64343827a4962196c21706590c9e2648f2685db0f4c1768f728647133c8a343198646085c1938318865b071c7334327997e085c0e38e69213e3962063c0c71c3207247064323842e031c18ccce71c5a35946c740839d1a396475380831ad10c5e2f08612862b10347494303967e090a180d1c90fb10bfe1bf84cf039e33648a342d9899e071c8648e6901ea356a169cf7b0b11031e0e381cf1c9d020e04180c6815f151c2c59129098a1a040578f3c807700ec0438028818f1e3c06342ab8ac21e6489b42178a8e0b6416985bf049a36d410b82ab06ea3d648bc84c909b6138c32691f31a16460c6694217849a36d410b82ab06ea3d640e284c90e420be686482ae842f093415583751eb23c9426490c9042e3712176d24308690ba61728d9122aa38ca172ce8322aa384a16dc1c71cb50b4e2a382d305b34484155424183d204bc1cd841f048244a216ac49515c50b4e1268a4e859f1ad44f242bfa0020e8a15dc11f0cc500e601c82be842f09348918eb480a3085c0284255873e045c038825508c10aae12682ab0576326486a8dde857f2f9c84e42bb8556093403b8d1f0a8e377c01c824d1fc61ebc37b8cfd1df50ace8c991551365090608a8240855f072472d42ab855600e42a3824d213e371485a87af0dee33f475a42ab849a427c8ca8d0a85471e54860429f80ae1f0214ec6c322ed0a6656283b3155d0a5e4e089bd0a3a270a149c3d307e50a4611c8f7b11b50a3e4cd8cae8513357c645428586ea415a13ec6950975083e1ba820e8467152c119406980d24852139c5a11fed09c60798b2884df073c0ddc547164e44844a341ad873a06b40dd816884c3071c72e424d8642093212fcd370b3234d212bc1d119150956339912884a3191c36b424da2be00d2125c54715ed09063f080e0847b468401a41638736058a10bc39b042d08ce20e813a84630e74555422583ea1b72110c2ef2251085e20e854f02750856120823d026a3fd2091c1231915083e2a39096827f)) (q (ReplayFast.packedGroup 6 0x15442b580550d2a1b6c1bb8583066e27740568091013e3fa40a48405134e25fc2ed84290db1027e53e8a1114ca28bc4cf8ac3059a027c0a381fd1b2902460488fe90b4e05243db87bd0f3e3e9c15680c71e6608740a88972818f10144c240ad8992142c76083811d9102460568519143625d40488a2c815b267455d809114c5015604e802f002a157410882bd247a06d414183970a8e15447cd858700aa121c02b8f6d04d5015601f8161065243bc7b78f0b048e015430c8a9e8157151c55c85610cc244f2024c41b066901061f2813480531efc4b08010802b00a404e802f077a0e5c2a385bf157201041058f592426138c1f38051002a0b92020c049013a01048fa84bc80830d6c024809d0aba010418584bc80830e5c2df802f0542060c0ba82c50082043a024c09d00520e5c2a38ab90b7e00bc1de804904163d6490984e307ce014400a80c6809300bc04e80290b7e04441cb854715720ef402485610562198432790ed0b960f9c0634049805e027401483970a8e2ae402483070b7e07d403f8b410fd9012601785bf02220d5c1ad83970a8e2ae4150818302ee05bc27a80ab016611ea014c049013a00a43ca83970a8e082c81b8ab2809302740148795096600bc1de83970a8e2ae42df80291eb2138c0b691c900523d64264809d0f2a08840c58205009202b20c1c3970a8e2ae42df802f0222060c1504205805e16fc1cb8547157200a47ac83bd09c605b4087418b805e00a47ac84e3013a1e5430640498092281c35c89e280931aec1674029813a00a432d8049022245da056c9f713ea1adc4f040498a8e00a41cb858d24522ae404e855d0c9e198401783bd0562079c2df90ed0482090a014c35706b600bc04e83970a8e2ae42b08049040a08440b8817904b60a9c55a90ed0052062c1cb8ab9156a43b418590370b860b9405683ee8317151c55c92290c62062c12142c38cf61a0490990ed0052021c1e0830284f3496c36b425b805e02742b0804902f205c40ba8211040a0e5c2a38ab906b6096c0fc424794ee2a7c52e8be9048d0126017809d0ac20e5c2a38ab906b616fc0248111030613d40208087021e484c16182c50c5609e212dc34b072e079c64b90ed01660cc2024c34b005e02740e5839704de16fc2b084e30a8e2ae41de82a1096a0c1c18580491e160aa412d8ae113d10aa608782a917e50a5614a8a7886f30e5c01f82e900560174794816f01662c1a07bc6df01ee1b5a16cc397007e0ba4030906702d902d61f480b484430b6411041cb801e28fa0b6c06103950126024816c86ef1b6c36f868120350dbe3f092711f050d962a384b51ea219fc038832c86bb47941ae8acb0d6e2a021aec6b10d5e1aa453f42f98d321abc54142eb883a2caa174c60113890946128909b0dad0a5614a828714a50b5636f867b21350b4617782eb0b1908867818f731d79027608a809c829343247598dc51b823ad204ec09d029104461cb81e705f608843f6409d9256044410682d109924324759809d1b890b4601782d1036242b46da81a1039239d2168c02f05a2158427181751f560a82168c16b1f7206bc150c1f903d201fa14bc057090d096e12d80de829304446da892b0292132417c41498b7e00bc1cb8561029200447c481f7138d098600f817a8483172c1f482e483bb131c7bf8ac50d4229f20d0c2970342148c4ff41a1940e147c500411185aa09042df802f077a0e5c2a3872d02220bec7c181dd09c60984150802b007e06c41eb82d1218205ec42f90ad1f823eac87781f904f601440d0835701161eb419642d1872e151c55c8023003e01441ab855d16562cd2150c24100fd098601781dd09c60b541cb824105f601fc15081b104c10a868568fc11fd20b4213dc7ef107e20ec40c881b1046148c0a38a0484c304dc7c181110e5a098402b8fe9096a13b44dc82a1135e281451a8d0684c33fa41eb84b513e225b404889cc83bb090416a802f04f60984174802f1eb20d6c3cc85610a8e1e8c0088fb90bd63f640fc807f21de0cb433f81dc865b0e5c2c3832908fd0c9e4b389ad080e26c2130c02f0ac20e5c17d85bf10be04d40b5823f002209840d8834a84f700bc2b082e902221cb400890ad0bd63f647f4827a863320fc41684010fdd0bee017826f05d306c403f42e586960cc216ac02f072e04542df81490482132449582e52192072467b8b8d1b3d05260a482d500810b968648e911a0636c4899887485b7295c2378a59051a29a216cd0c91d9e2bb47634183835e43b40a040418a8e2ae40078023010a02240bd8183242606bc27a8c9700810b562b0814902d606bc56d414982921582137c1e704dd0b4608a892b04f70f5c25a89f113ee101c4b6426fa2520b8c0fc4261872e151c55c816d03ce08820b6c16d21da3ca2120c39700ee07a43f6912905de0984120839703d244a43f68077064d0986017839703d244a43f087ed05de24d42a38ab90b7e04bc87d81af03f20c3416884b922ee09bc495811504c23c6c4ec426f83d21fb41cb912905de04bc8bb894704c324ac08a8a088493287414a8a18833f1f84938827a818f0d2c794402f805e0c64063802f1c42031c0178cf0818f00bc19680c7005e143c0cf82da8397096c86540c7805e031c16d40cf8062033a063c02f018e32fc8ea40c7805e031c83d8771200a0ba2063cefd1296) (ReplayFast.packedGroup 6 0x6c403b80a080bb003404e405584920a5428c8a6d051a297a01dc09517b500760068547003a0e6c03391790ac200bc1ad801d001a015434485fd00de1a14909803b00ba136c015839b0a8e07d42c584c5139205ec0ef834121dd01be8bc856100fe003400e839b00ba015434485fd09920dd430a821703d2483425e8f7b045a43f4097810f00de2b84504405d803a0e6c006854700ba019e33f85810ac101762b0800d0682019c03b805c81433db400d804e812300d46e940678ac2019c047c00d241a03bc1504067801a0d242b0805d803a0e6c2a3805d001a03bc047405d8ac23db40068217009e07e40f1801a80833a7484f8e8c807b08e417182df05a500ee01581b502de00ec583401d805e00742a38067001a00f401581b10082017418681f50b161314860405d805e003400e856122f2015402087e1007a06c42648b27042e07e42c1801505b642b4495811514060172020c02f003a00f40d88561001a45e402a8b27042e055c2c180410d8e35641a08a991fd2028201ec02f003a151c0338ab90ac200348bc80550cf60a445208b27014a0244150830d00fe07a490690fd1ef608fc09c8115007902460068090814b1584006830b013b0a84048c0ef241a01fa037ceeb1ee63ac202ecee71ee63aaa02ac54706a6160200ec00d005e085c2a3917900ce15841ba84c909b6138c2c08f9b00ba00ac0d884b91e16007402a81f50b16131428489c902f608fc1a08fb521dd01561ae8ee51dd63ac49268ef2803b1efc889801d00a90176033800d0a8e15842c082910d1e170c8bc8375068a12cc7b68f791e160fb45448a9d07f22a4202ac2bd0029013e10d8eaa803b1efc88982da802b36d474e8b29249a3a32006c02f001a00542df839709f63e3430f854711b62ae426f83bd003a0bdc33f817d0a7642c42ef901f1c6a172a00ec3970a8e13ec46d8f8d1572137c7fd83bd22ee0a7488b86c50aee0b540db817d07d248ba00ac00d240600ba006c04f172e005400681ab009e00bc02a8659230e19941cb80f11f12193432f801d00be104c01f82e9077a172c1f39103088610ec23d885f0c0e05ac46b89c7128d015600a837522f1007e92f8444801b0e5c027803f05d200bc015801501e20dd41de8547197e01dc0d88ae522f2003417d8b27026e40f48bb84bb1eae007c1ef81bb218200ac00f817b04ba043492b827b01e626ca006c375072e151c65f8f5915722ad459384e3061e06bc006404f802a037403f402386ea3d62006c3bd0452096420b90cf001a098200ac02f072e027400a802b007e0ba40118091009e06c42a3801115b63ee415383d704020bac8818bfa809f00bc8fa84bd005629541cb803f05d20ef4027868900aa01742e583e7246d01761098661057a0b9c037404f805e47d425e805d036a00ac52a81a9072e00fc17483bd04861584330864f0b96106c027405d805e0304017802b14aa1e6402e4091802a0294048839704dd024600a8091014b06c40174091805e027400a802303520e5c01f82e9005629540608243012202a43f54091805e0054011809d005629541eb81a9072e00fc17480c1048602448fa84b90f82008c017809d002a00ac52a8397077a0fa40554091805e027401191f5005101562a3864f04ea0baa011c397002a00fc174802f005602741de84e300461e5416c80551eda12f40d8809080ab00bc00a81b100a9028e04f8d0f1b9204646b7409f8576333c08d8cc480ab00bc04e80230f2a00540158f0b09c6015488984b9077a0b640268161041645e481b82b707ae2b844dd89f5206227ec4fb869d03490156017801503620152043c64f04ea0af202ac09d00461e5400a83971eda09bc01783bd09c600ac16c80550e720e5c01f82e90a8e45e43278223242648a412183e90662021c01f8077026e015c05a4055807e00ac1cb822b247a084400f826b00aa432c3278425077e1faa048c5470e720124821801f02f60f5c2b282b9239220c202ac17b057a007c140862f2195008e01784e3013a157402a84bd0046184c020c30b01ed008e011801500aa00bc04e835b06ae1574015803f1fda12f433f8547045e08ac108830901ee09a41bc832d06ca010202ac547072e0054011802f00aa024455a802b007e3fb41ab82e903ea162c89485030d0a090c909804f87d6021c0274091805e00ac01f8fed06ae01761cb803f05d200bc0d881f90222325c1f58b7305ed0156017809d0046157427183bd04220c1c16282bd07ae43ac087902b23fe3e52011c4b5005e027400a809100aa0c2c785807709c6184c015803f1fda0d5c1ad839705d20ef41eb805d014a0764062802301520aa406f8ae113d50176017801501220f5c02a81b109c6184c2a38397005600fc02e81f5182a162a048c055060e027202ac02f002a00ac01f8fed0aba0d5c1ad84e3072e0ba402a8613012212cc36b82c30cf61a041eb802302b6484c87c8242812300bc04e8015007e15741ad809102ea050415e82c501b6043a048c02f013a005402a84e30c2600ac01f8fed06b60e5c17481f9192e024405482970145024601f839705d200ac01f8fed0aba0d6c1eb809102e202cc3e0409183960af416290eb021e02d413b921280ab12d404e802f002a01dc09e81b503f2157410882c501ce0914116822f005600fc7f684e309920e5c174828302c2)))) (q (q (q (ReplayFast.packedGroup 6 0x19c8b58acc814b2e1c2648665148212ec3328375001a47f42228d7b078a24ec38a831a80f300bc0508695092a009c0068ebb0cea01e41578db480f3003475d83870f36023c6b5402780f2028401780271b6a0bcc4a580ff014a01dc64c80630dfa400480440a581fe347c0318fa9049d01e6050802f004e36d41798695097212540068ebb0cea029403c40278d2a12e40508495005e003401380b30cea02a475d40b38d2a01e456482f11f7649d41ae923503f102a60068e491e01009e054869509720284017800d016602e42ca80270c5a165424a8695016a252c73840b5801a02d477e8edb01821a4493a8bf88183071c71990c501f227ea05ac6e12365009e24a80271ce233e420681010169009e18880c1004e071c6744027870e047c0eb81c700da38cc01387048183030468f8d210202480c319919a81830e1c08f81d721a601b205cc00d092a0c5478040b58712047c80580628167125433a86991e02103490040a9814200bc052c00d1d661a5425c8e5b0202103475d83870cea125434a854522aa1e5c37b86b10dce24dc5a488cc814300bc6e28695014202941ba8311001a379c1c38b6516c619948908b871b4615042a584c9038e364490983d9021626cc3928767063d02966da81c91b4502866ef840d1bbe1a547858e92813f189c34586290275021e50a8343150900be043802f0142027c248800d01520294056c0f90119020e1cc80450cea0dec248808281530dec054409f8142021c1bd84910d2a003404f867506ea02b2052c67506f6124401a804507320ea4041c781010615d43a581d509de1fb423183368143021c050859906f6124400680a509224822052c0a5074902862cc85a1005e017c0438491012a1a540068dcf17a63b4c03b824d191a3abc06883991ae6028474c82f301fe02be03180b9204102861ba8665170e042c1ec81a2805f021c01780a10cea0dd42488695015902ae1d481330f06039c3b480aa815b0034852917a8143124400680a106f6124400680a9a46202a2055cb8724ce3f12054c3a9014b1e0c3b48c3b0cca36fc0e48dac81430dec04fd2311b9d023e25d91fc805f023c017409d849e03fc8ec402f8b321684043800d1b9e3454769811f005e3a6407f906f191a073c5bc8e2a805f00343329203005d021e2488695001a12e404e86750b322b2403c869121222d243458fbb24ea08ec11c82c705de29c41ae85c30b822b1c5238a1103fe005414580870fda00d41fa850d05ea047408d8abf158649dc2fc818d044d021e28784910b3219d456482ef142218a490180870436027a043c5b70456038408a8219010d027600680a106f612440069159013902861bd8dcf22ae3b1204ed1a51be1023e2d0821a81070e64022859909220e1c33a87890f0215d43d9874b09de413419b834f04a901e65648b4914f900be71581c71cc50056348868b045616dc307400d802a00340c3802e80df09fc1b7406986be2d6a014cf6d0051019e35882f880bb18040654055a27e0052027c41b22050106133815c807b0c447cc403b8472130a00ecb1d0995006e24b8430801b00340179145002900360178015003a2de40178015042e003400e92030076196c287801b0372143c08a814b13aa020a01dc217001a0074017801509be06e40fc92030a1e008c25e85770036049425281dd1dd631bc68e4023a16221540db8010803b00bc00a81b30541006e10d8ea4802b00bc10b800d0076007401186530cb60054362830d0036422489481f10dc5006e00a8023042e003401d801d0d8a01742ae802f00160c340fa8589098a0a8a00ac02f042e003401d801d0046191c32d86590a8e00547ac908906b6067c55c801b03da01dc0f4920d0542063c0d790fd015e43ec020401b8046151c01780152112085c006803b003a196c01e824b0cfe161c2628fbd068a013c0f9801a807b008c01780152112085c006803b003a196c32c863300fe06c47de84c51f1a2284519803d1d3d01060b98113138e010200dc011215a288a00ac023001a151c0b1801500ee023a00ac02f042e003401d801d0992008c32d86590c6601fc0d881f903ce078c3d88015007a0d047bd801b215a015201ecedf1dda3b9c206848502121e5a011c023042e003401d801d005e00f41cf805f0a8e07a455a88370b1a07dc8bb80110a8e136c271855d00a100f601e839b0046085c006803b003a00bc2a38ab500ce00ac0d881f5106e162c262817a80cf00f410b800d0076007401182fd005e0d14027806703ee288a033c54709b6138c2ae805111f223d47db851710d603bc478403d8046085c006803b003a00bc2a3807f036200f48448011156a20da01ec02f036200ac0118217001a00ec00e803d22ee20dc0bd84c503ea162202ec0ef03e21622011c05d042e0034017802300ee06c47de8011098a1efc519804e8047008c1cd8547157200bc10b800d007601fc0f4920d0542063c26181af02d1008e02e8023042e003401d801d00ce255c02e802f0a8e06c4844834500d207a425c8f0b1486163454d8a9d152e29dc7cd8079050e29aa034c00d00ce00bc0d8834500ba085c01d801d12ae013c2598f0b15362a7428e8a9680cf017410b800d0076007401785471eb207e48448adb0f460d6c0f391770b0e0a84015806880bb085c006802f00ba06c40fc81e30682) (ReplayFast.packedGroup 6 0x4c408b812f0a063f2c159910921921bdc37d86fd0df209147a286f120023d8c3c1801d093e07ec8ab8155054a0d3416480d30189007626489b3003a41741588d8480bb0e840068aeb03d20174039c03500e304040464027874200343918071004e0dec78b40718e460e840068aeb049a3ba46f781e90fda04bc7e5808c80bb0e7c0f4804501661fb2029c0eb01ae00841d085bf213e041402990df1be1014e1268053006a01740398ee680bb09341d080711c5e137c734805d00123bac8fa81c91d39017626f81b315b61e8c844805d015a04bc057807480bb0df402e4071849a06b2029c07100a6020c86880fa810737b46d28deb22de165c8198083099237cc0e4810881f745bc4cd8f1480a701c41d081310226014c0d3801115b6083407d8ae100c61bec37c870f0f0645bc6f690131afd03ee09791390ac20ae407d411389923cdc81990c90fda04bc4fe405380a60452038c07106fa3fa449f83a4821347d46db4071823a137c084812500e202b407d4071a4062bc426f81b306fa0e8408990c5056a47d41eb8ae1018607e425e90b1019a01c41934125824a07246db412589be47d45cc8df2823b04240e38115a1be364a089c72d2081042686f8da4804f37bc0139158820b437c6f740fb825e03ec3f690a10ac103ae01080eb213e213469640eb80422e2410d40e18b2e2be206bc7230043008444f8c8501ae0e840068288803f04c41a584e7003e477206bcc8d01ae32242cb837d244a3112020c04116f903660908b8681af0a2463681c718b6031e0e491e118f500be252802e811f151406c402195ce008404781e9018d023e573802103d20e84006808f1b9a282c046408f80422b9c63384a518ce07a404740c7818e00d2046c4a50119031e25280bf21fe2cc4192408d818e018a02ec035049a35d48204021913e0e842df8ae7022a03ac010824d0249008601083a1049a373c1cc808d0696044c58091dd243a3b5c00f813880430e64126808d07420d2c58091dd243a04741ba801f085e008433280d700ba10640858047229d035e332837d1b9637246cf8597074e020c24581c7026637446c680e723f60c2c0bc82c480430e841a5839906ea2c0402f817f00ba106409d80c3017e152c2be90d70042041202ec37d01c2473200fc3750732011402f841307ce08cc09d85490afa431c2e387ed0cbe11ac084801f02b2035c02e8c4f002200b2075c24d01d604967579101006903ae08a80eb1b9e049409cd20f22b90496126808d02263b5c7318121170e04460e48e9881d7045408e839906ea01141d08125001204440758b8723c219948908a4109ae152c016857b172a149c19b80d500ba313c222815f097607840ab40eb86fa44b426f879901d504468f88110824b0df4126808d082604845c3817f01d747343c1912d0df215840d9806315b6039c07580ff21b6358a090c399008a017c0d183e716aa477208ec37d023a45746e6411d874200cc63341159d8a0df48ae8dc6822337440888d8c8227073473141118cb2480a084c41307ce11ac0cc865f088904164c889790ae22632047c7ed022e023a029c105017e014c73f4105838e369207bc25f0b2e168469d40efa122161432d82c081c31e0c37c80e081db0aec42c40e1a392018a013c0271e2d03761d685990105036e06a83ef0842037a06cc1d7209900be628802f06490346000806a8197196c13c82c481931c4c07640c5818a26ca063c6fb0dfa1bc480080c5817e40d45988152816b121467788e90169030666d800d19b9014e8b7913b00a502e689c91890112072c56d8277202d02d68c88782816713ec17f8588815f079415540ada18a3872050c37b014102ae6a2916e8153128c302877d04e502961e68497019102861bf8d30813b44cc8b7406780ce25a2047c0bf064902363a88bb6810f40946d8404b846e08d4025819080cf1b7c17186d4805f02ec6284027890a124c6f740158cea123434a8ac916923eec00a835c8013002403380271652072473940278012019c6f08eb517e200bc34a8027234235da033c009010e003401780670d2a023c046408780ce00bc0048695001a37e45b58027165204142cc837d094604ca013c5bf004d019e0178009001a019c043808d9652027407f808c813b07247404087805e0dd434a86651482021c073821e810f0034004802f00ce021c92e8b86810f3b346b780eb0119019e6fc8dc913660df42cc84a3015609c4099402f8d2a3c2c0048067005e3ad477d8079820245547b282ec805f0024033800d015a00ba033c009001a37e46f08deb22c63722017cecd1ebe3c62013c3750cca0a1408591210ac20f642f690c68013009c01780a100f2021c052800d00ce36d404e83750d2a003433a80671b6a0bcc24a800901fe02a425d90a5150627ec50980d9166629cc1468a66815336d41ba86950c5a19d417984950242047425d8117001a429403b80651b6a2a0c0e48f97134607dc0fa8a3114921fb40c4825317ba076a052c067001a36d404e867505e60dd424a869504fa00348528db51506470c509811b23dd021e006802f0142009c03c80671b6a027433a82f30d2a086c2ca8db506ea00348528087023e44ba04ec2f3092a03fc04e8d2500ee02bc64f40678d2a003424a80a50cea12ec1ba8695214a19945208b870166111456785ed0d52)) (q (ReplayFast.packedGroup 6 0x5b60839023015102b60e380ac81f7086c07d407380e63f34018905506a905ae0e380ae82d3071c099407380e601f40e3809c82cf086c6e5407380fa01ca0b2c3730019058e1c8800c8173468405c4067896219648fd874d09c6152c0338f850c26098c806409f901e027c4d44161895648ca0afc66506ea0c2c59680ef019505769168fbf223d056e0f592330bd23e2c007c00f08f50016002878a82b300147924155800a49fa0a5c0051e2105260028db4828f00146f34141800a327209ec0051c6d04e60028ee08267001473b4129800a3792093c0051dfd04960028efa824700146f04121800a320a08ec0051d7104560028ea4822700147594109800a3ad2082c0051d7903ee0028eb681ef00146e240eb800a342a074c0051775038e0028eba81c3001478440dd800a327a06cc0051e01035e0028de881a300146ef40c5800a35aa060c0051ab902e60028cc6816b00146bc40b3800a35ea057c00518e102b60028e708157001473340a9800a396a052c0051ce502860028e7a813b00146d14095800a33e2049c0051cf1023e0028ee2811b00146484085800a3262041c005189102060028e2080e700146c84053800a383a027c0051c6500de0028cd2806b0014690402f800a33a2013c0051a3d008e0028d22803f165456c400f948a11e2002c0050046143c4ea800e800b009c00283a1003e003400780771a29009e00780770046143c10d800f004600141d0802f08a2009c6868cf70a8a0934684833d096a02d2013c035004d00be0178035814e008a017c37d000a343c667824d1a12009c686802f1a2e1664743402f8046007c007833d007e0e5419984ff09f20cc41f383eb000a33dc5908095009e0c1434182510a4a47d40e48d02804f003c011800519ee007c5bc81c7024d008e0078077004600141d0801f001a154468a80271a5a3d7c0604027800a0e8400f80230aa203041d08023000a007c0068d15004e02848e840278742008c002801f001a34546a180f70405008e8808023001e00145c490268047003c03b8ccf000b35940118027003e00141bf83a1001a059a013c00506fe0e8400f800d07a242ec7ea912b1c0d008e1d0801f001a373c002cd65000a019410d800506fe0382002c035001e009c00f81b1000a137c901833d1b3e14fc4e98022800b372c2cb916f000a02946e340058f023d1c3c487b30f0600bc6e480051ba2023c6cf4005803e0dd41bf86590aca367c2a081d701d201ac2bc800508b20d42017c7811e8e1e243d987830e661be41bf84511b3e15140eb80e900d615e40e48003006e070c031861d0251009e6b2806506aa029c0328027005e0e8400f800d231e0194013802f0b2e1cc2027c00f037a0cf401f801f012a0e540cb833307d60f9c27c83050486182c29f82cb04a100be1d0801f001a36340498d98804f0d54039835500ca029c1aa837f00ca009c6058d92804f0e8400f800d1b3202040279033099200bc8fd8b870c66014c0138d8a80e70dfc03283230435007e0078b3d001e007c6e6804d0246420c00f90d11b99007e0078b3d001e01dc007808300e6333c252859d1a221f5c00f8d14810701cc1268165001d01ce0328aeb1aca319a01dc1e700760b5a038c23b24c9017606882dc808304645c7402180420d8c1ca8f87090e48f40ec4021807e0cc490e923d0e8d007e868920a8037107c09d400f801e008200ccb430325003e126800f0032023400d8085003e47f42408285078a0e84006800f0032276c7ea401f801e0064126823d1871006e00c800f074200344ed80a88033021400780210036006400f805d21a20272017c0ab0435007e332801f0742003484a8783133632c41be83ad074a44ac659401f8cca31341bd90950f0646d200cc021001e021400d801900ba01cc7af802080330e8403f83a1001a00640178ca31952037400f402fa2ae04041be8040803f328c65591eb0e750066625801918a5006e042800f00420e842df801b003e2bac00f8083008a01c40f48f2f022e1c8c01740838e4631447a58cb8803f0e8400f86650742003410d90951a861e0c8b78c5301c632f200fc00d0ea2036400f401b8042003c05780ad0036020c02281e90461006e0398ae1003502be1d0800d015b02b408380f9189502b6020837d0036474462540a9849a465c649409d8e460a3a00ec41307360854256814f0eca19fc1f583e7026a2d1400e408d8e463252042c02121be003c68240838742003457540738e46329a038c3a1001a01763918c50809f027410d4041803632a200ec2e10db5003e573801d00420e842df800f21be010402740539c02273c6cd404f874200240278b611bf5013e1d0800d009e0df41bd8df8809f196488d84811a8a0e92020d0df006a0e840068751003e04845c380411a863a6c5ce8dbe80831d44090837500be0e74209813b0466069c90191fb17562b6c1f3804f087616ea007c021001e437c3918052801f008486f8ae7003a00841d085bf1e5600d40d3824d00ca353c8828723060204bc08587ed2272066c05c81e103ca07d4061800f010a136402090ae80a72d846fb4027853602a2012c5fd0049007601083a100a600343918aeb03d2009c00e83a1001a01c48d28df6803b0e840298021001a2bac01381e900e60e842df802100a6009c0068aeb00ba07a439187510fda) (ReplayFast.packedGroup 6 0xe441b99079005a02cc32f804b030600f43268003021a010400683910a8e14d42938163249d012e55c813b00962a9403440b3811600f42a380ab001a0dcc83c802d000632fc0868047016201942af80b706d602cc22540b78a8e00341c88ab906e604ec0258e1481630ce420a40ab807a000c0458cbf021a011c00683910a8e02ac1a3817f030e19340588206815700f4001808b197e043402380550186028432680ab016302c401e8003011632fc08680c3001a495c059c3b3008102c681b81f5031102ae006839106e6151c09d820700d210e460a817e8143061c01e4093853e05fa023c00d06e6083c32c84b1003501060bc88268037112c224898b07760f6a001c01b0002010400190df1d8a2f8464640038002006c020803d008e0dcc030806b000612ac8fe80f90fb20444586406b8002437c766884b1919011e01e800101c6037482990d92072036437780ff212a19940a440418036010403e800101c6252c06c40418082006c03e82830002038c0ac87d88083006c01e804706c20004035838d071e0104766910b1de101ae1ba800101c6442c020808f165e0382023c01b007a00040358047095647f486f8e98808f006c035800100ca01045948ecd021603e418980471de101ae00090df01c5006e049803d0a8e00341b98061072204ec205817d0142040c00d808b224e01aa052c4c90305028601e817d0a8e00341b98061072204ec20c8093050624ac04580a11946213475f40a1a22220d46424093811600f40be80a10126006c59440a1811600f42a3800d06e601841c8813b083205f40498b291256444463e4093807a151c006837300c20e4409d841902fa030c01e800d07220dcc2a383d7249212dc034818322ea149c1a380551829022e01e808580fa0032038c3d712d60f341e88ec480db02dc0a8806280d72f84643406392e228340a689ae80bb123c24d8124809f0dc40f5876302c1011e19d8ce1008e035488c80da807732348018d72803b0e6c0a78765016204d4168803b06da0d6400e403d80ca2bac01e807d009e47b4645404f8316013a029cbe11879013e027807d0079013e8f68d5e809b4684059403da1be00c6056811c805705a409e4025839a024a00fc33f22e9006e1e680fd01761c7a001c38f0035000600190df0002030c026850f006200f4012802b00060e2c03280bb18da075c0e6815d191632041c6801f0956013c64780291349013e20991fb150e138c1e28f8b08f6045c03687050e1a245c0e48c3723fa31ea00fc3710ad6019c8528029003d013601e802500560004032804d043631b40e680c71915013601e80250002000c6448c75039a03e41e88cb50f22467c3d0404181f23f8c08f82bf0df900f60128001000600f486f8c84807b00040128003007a030c1eb806b01760f341d98986807f06cc26f8af124060dcc6c390890a860ed201ec12112960212018c00121e500ae01e8025a3da000a000c04d007a01f4000402182ea02a2000c00100060e2c4a58177216a1bdc37d8f470e1e0172000c0650002143c0b780010a1e01945bc80530002143c032821b0159000603280fb000615ac0008113036200ac0189198800300043ec80f900050006031800100ca05ec0278003071615ac0bb80a102920094082860501f204142538029005602ec01f80c5050a042c4b78057004100fe08c870900810096332803f172e06c4015924b217e47d40ab815f09c6136c0f78071231a042c309833715be022c01240a1839202a2000c06502f6013c001838b022a0004055406380ca05ec02781b10056000c2b5832109e248b4891921b068226840ae8a250eea1de43bd80a502ee1be43b490950efe1c2c6a18063063e18cc89280a1028a050c28f85210d7d05ee03280bd8aa22bac056c1cd0151014e10d811c809f2bac08e403d80ca00f4027807d00a501ae24d83d7018602ec4ca4053843601aa027c03d00ca086c05e403d800600f4027807d00d6252c528404f800602f44a580ad009d00f601e800300a601f40358f0d18ae072462c8c0d170d01ae80c8c5a80a7000c05e8f0d00060e2c029800183ae07240a48665212a1c140358001217902f60408073838e02a201ec06515d600f403e825718b500f608e81d1010100c628784c918be05ea001c003006202f482a8d9e80070194001803d0436063a01ec21b01ed000e03981910cde0e2c0cb8373033601f41c68c4515d231041e88545202a1dbc3b386e51e8e000c1eb8c4b007a1b8468289b3189a01848ff8233242642e2001c1d70a8a0e2c001419b832e066c03e8c468337065c91687750ed201f480a8c44832f0e2c07b809d07a215140eb90150ede1d9c3b886e51e8e401400190b501a1000e7e3806d00d6039c8e48117000609b4577419381ee00c46e18fd7208e20246e386ed183237220c8c19100ca2bac05e8d9e8323019457580f7031f01f462240bd871602f20c6c3d11ad90396210842324261e62003c00704da03920bdc4c902f6496c008401f9912323c00f8c86802b15ac00a418b80ca2baa065c30b019501a61b4806882c7058c137416582ca1e520c4c1632251061e0b29178830734fc006417f886e00320bec165038905ee2648a3282f301848e4417783ae02a20bac1c9029102f60eb80bc82e7086c6e641719b8e481462540bd817a1c0a0b7c21b0225))) (q (q (ReplayFast.packedGroup 6 0x467b4063800230aa030c001184d016e0008ce480b3000461140578002308202ac00119bd014e0008cce80a3000466e404f8002340a026c0011999012e0008cd48093000468b404780023452020c001185100f60008cca8077000466b40378002343a01ac0011a1100ce0008d00805f0004612402d800230b2015c00119e5009e0008c32804b0004686402380ee001a008c71d1275001e0008011000d008633a8387092a1e6a008c00101d602f4011800d004a001492e8001004e00d405e8023004a06c400680211f7a00448fd809509ce1efc0e489bf0292042c05c4027800202f4011800d16f20012012c0f90043000401b401f80020034002401b8b8a16e426d8566803305240e98132800f02540e3802e800b000c0758aeb000603ac0018027006e126c03c40038006034486f811280070064001801d003e455437d86f1030a023c019813880070e64022801900ee001424d8101004202ec8aa86ff0df61bf4372870f2002054c08b87ed23f20754001800700660092003c49b029600ac09983cd23520b7404c85450816001a001c003039a006a002c0190009008603b81410066037200cc077005a02ec08080c32046008481183d7079a05b400c896b038e4314040402d820e408c07b401f80ee0374316808c803b051c31680908037126c05780c1079a032404b40198696261a009c00d0239000e82f80b4800300040018013003a0004001801b0027000c009835500ca029c01e8547005a004c01d83910032000c032816700820f2418e87670ee24014023801f24a2363a023c03b06e6151c0019205039e310c92480470c66061a00fc3730a8e362415981c900c205f40c181871b1628e400f924900d101060b88d92807b004c0018f2a8027000c337803b07220064032802d007a010401c854706e6061c0c18ab90c66132400989b3081e012400592490e5a0a4c62280cf1b910126207800301ea2db46e884990f2d004e03080e50025011e1e48c55093210b48a98c4d02fa26ca020c02d0032000c6e3884d189500f62a8803c80732bac6e6401d98a621346e740198032000c0008dcf0002000c00c801d109a314a00ec0010006006400dc07d028d006600c800300ca059c10d80f706e2367c0e681730a8e41e41b3401980320e6c03280030a1e006c337801d007a06ac02a8cbf00de00e46e88db10c0a391c45e403980ca000c016884d188a012c575401b803205f401e4019805a010400c850f0006019410d81931889006600180650032010400d89b3008e37d401c8dd6808f00b403280030032010400d834717620e44024854702fe01540c3804700b6081a00dc3710722006c2a3803c808300b40018041009226cc65f804b009a372459480f3014a4322026c9b30576104407687050e2e1da402680871b62391c069404d814a0c7a025ccbf1a09012600189b300ca2bac6228e1b1b910106078803d800601945758e6e8077000c0068004805b01f400180850009006e0308419027500660068aeb01ed000e00080190096000c00d80e70fb200ea00dc003007a0064016804100362b84000804b01860122025c019000601f40164049817601c200dc38f06e6104c00d84ab02b501060018019005a01f4035401b86e61964258844b00364502016c001009a038a00fc5e7098213a200cc00300822b84087803d001a0dcc2a38065003e002c00c8085018600b40c388552516177c114885f009203344b3806d135501261c883b3104e07045a78050805b00f40208003021e2b841eb801f00320214061800d07220dcc2a380a1005a05fc3e080490a4e060a024c5870b1611cc23b81f50fe604ea016c547001a0dcc83c802d072201941d98183104e179c26b813b00a211941978aa6803300f400f800b00820f5c006839106e6151c02a808b018601240bf87c1068e0ca419585870b1611dc0fa87f300310126050803d0006007c005804115c2043c006839106e6151c1d98827030207040c181890b0e179c7d881f509823074028400b801a0e442a3824b1fca12bc33f8587001614ac112400b801a3f94257867f0096194c1c885470b0e092c55c807d068e07cc2808329030613a4838800b0e720122025c00d0722151c2c383730abe1b6c36a852704c60c5a00fc04107ae00f40068391009612dc0bf80a1009e007c0298182809f00f402084b702fe0194001813715c2043c006839106e6151c02a804f2126015c02c8047064e068451a404f80ca000c09b8ae1021e030c0278326809700f40c1808b018602840258065000604dc02083d715c2043c01e805302fe120436683270232047c05180791af9014e0618065000604dc02083d715c2043c01e800d0722151c298852700a60c9c2c5834d0232047c0ea89931879014e0328003026e0f5c29883270232047c05191271af9012e0258065000604dc02083d715c2043c01e800d07220dcc2a380a10c66014c031813b1052206408c80a316b20632031c647001a0e442a38e4b084a0efc6708e310d862284049405380ca000c09b8ae1021e030c027832712ce26b4366928b080a018a027c119023e014c6be404b82ca00f2023c581052245da020c08b018600f400683910a8e000c0328041082606ac2559121021a011c0f5804f08f6217c58d91c90631010601e8547001a000c0458cbf021a011c05580b100ca) (ReplayFast.packedGroup 5 0x3c65f804d039200f2008caeb00a6003e86f801f00de002c003802701f200dc0119063002200d403480f10055002e016806500160734037400b801e00bc0168023095606ac0bf800b0176012425391e91009003e003800e805f014c016c00721be003c1e88ac1136605f4575400780fa001a015c03f004e00bc00780150056437c01b402b805a00ac042402d8106019c023402b817e0e341b9802b21be0122015c6750b2a00b47b7809e802b00ec02980570106143c02a8675091a18142ca80150766065414c400f8082003c012800f0082008686f804a801f008c8278021037e016401184ab001e00e401e805320d619940e4804c801f008c0108059209e00bc013850f095601cc022800f1a862a1c032802b1f02178c309830d201900ae5b381c9009d003e1b8850f071e12ac2098ff3006200b40248033176641ac0e386ef0c9a003c015902906520f9c0ce9213146500b62ca802c8043008c020802f004e0164042802104360092010c4ab00ae0dc41c783b50672086c037803500ca061401a84ab0dda1dcc4da83e10392013c33291210042152c2dd4059839a1c8c03240578436014a01fc339007e029c023c05b038e0192020c07f004d00be02890df008d00b625386050531009e013802d00f201ec0a0402d839a02bc03d802e80531534284402780ae004c03d802f004e015c009807b00ae018c080849b0052060c0c38041099218cc3c940298102018a013c0570026021c013865900f6016490181870082350c033402780ae021c0308cbf00d60164013807123c2030c05d8029134a00b2030c0570026072403d806080d701ac02b408782d601ec0e3802e810712c488d408180fe109c00080810106252c0204083884e01f4000408180fa015a03fd09f1c22014a039caeb00dd01b603d80008047008c03f406b80f6004a008c11b00210106090807b0081015e041807b00ad011603d820900d500c6483927b173500862b084af1fca0c2c03e83470a621b7a00fc1cd00c9006614181c90031006e02f813e8027437c002c01301c601cc040802100da017c0748b17006202a40e481cd0292047431681150732001400f801b008a06642718b86808b0ee48a6403180ee01b2010c0f7015200840e38080802702b40094021806202a40ba806d001a038c3168115008a03a458b8023000a007c1ba8665050a006c0628087020a0084084813108264634222834b0fda11ac1d8408780da0034071862d022a008c543834b0212123c8ee83870135001600691e10003000400240858002272a03cc001185d01c60008c3080df0004689406d800203aa035c001163d01a60008cc480cb)) (q (ReplayFast.packedGroup 4 0x3c00080030011000600780050046003c00980010016052400680188017001c00785bf002600040f48043073e005418580170fda00440fc81b3001613d2008c007001e004c00081e9002e1fb41858010802f001c03b8027001e004c08b812d0002000c00b85bf03d2010c1cf8015001a055c0ce84f51e56055405f86f30202049a00bc05d01a2120c09140138026003c0154013802e000c32c80130616042c07782c501962b7c9018a928027003c0a4801303920272009c00f0025005e007800521be00343918128802b001c117823b025643f2008c00703d2003c0068077004e07e40ce8011001e0552008c127025216cc09c400b800e08e40f6802905ad000e003800b001e000c008817d002e478c07380050e463f1c1e481268017001c03d8007073a04bc005801f00e9002e00381e1001607a403b802b06ea006c86b80050262437c00e400b800e107c097800f004208c40f2801501be4624044800b00570094002400b800e002c1ce841f025e3fd4840837504663d3c13240258e46437c0944015801e0052011d0df01ad0086003800f003f005c8f1801581ce1f640024011800e08c40f4806c801f01ec003400b80be001e003800b00420092003c007020e408c02940079c22001c013400b803e0044007800b00460054028401f8022) (ReplayFast.packedGroup 0 0x700f60004002800321be26ca001cb57000900060078005004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28547 : (runProg 6 (evenMask 217) (s28547,get4 s28547 0) p28547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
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
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h80 h85 h88 h98 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s28547 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5180,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),Z6659,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7485 u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z406,Z4312,Z406,Z406⟩,⟨(R Z1499 u85 85),Z5736,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R Z6839 u98 98),Z2435,Z2435⟩,⟨Z3246,(R Z7625 u85 85),Z3246,Z3246⟩⟩,⟨⟨(R u6 Z686 6),(R Z4588 u36 36),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1632 u24 24),Z6010,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨Z2632,(R Z7106 u85 85),Z2632,Z2632⟩,⟨Z3380,Z7806,Z3380,Z3380⟩⟩,⟨⟨Z933,(R Z5002 u36 36),Z933,Z933⟩,⟨(R u37 Z1969 37),(R Z6364 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2849,Z7385,Z2849,Z2849⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4144,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1368 27),(R Z5375 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),(R Z6733 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3136 121),(R Z7523 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4448,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u22 Z1517 22),(R Z5773 u36 36),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2451,Z6862,Z2451,Z2451⟩,⟨Z3271,Z7703,Z3271,Z3271⟩⟩,⟨⟨Z734,Z4644,Z734,Z734⟩,⟨Z1765,(R Z6132 u98 98),Z1765,Z1765⟩,⟨Z2662,Z7148,Z2662,Z2662⟩,⟨Z3472,Z7849,Z3472,Z3472⟩⟩,⟨⟨(R Z1011 u24 24),Z5039,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2011,(R Z6445 u85 85),Z2011,Z2011⟩,⟨Z2876,(R (R Z7414 u80 80) u85 85),Z2876,Z2876⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4180,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1392 91),Z5510,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R (R Z6780 u80 80) u85 85),Z2371,Z2371⟩,⟨Z3181,Z7559,Z3181,Z3181⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4508,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R Z1550 u86 86),Z5820,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2516 121),Z7054,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3291,(R Z7755 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z778,(R Z4680 u120 120),Z778,Z778⟩,⟨(R (R Z1865 u98 98) u108 108),Z6269,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2700,(R Z7296 u80 80),Z2700,Z2700⟩,Z3564⟩,⟨⟨(R u22 Z1044 22),(R Z5084 u120 120),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u121 Z2106 121),(R Z6550 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R Z7443 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4252,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1426 91),(R Z5616 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,Z6800,Z2406,Z2406⟩,⟨Z3202,(R (R Z7594 u85 85) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z668,Z4550,Z668,Z668⟩,⟨(R u91 Z1585 91),Z5938,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2582,(R Z7082 u85 85),Z2582,Z2582⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩,⟨⟨Z883,Z4726,Z883,Z883⟩,⟨(R u101 Z1896 101),(R Z6317 u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7331 u85 85),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3616⟩,⟨⟨(R u88 Z1180 88),Z5141,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2170,Z6582,Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R Z7463 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4098,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5188 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),Z6668,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3089,(R Z7490 u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z450 65),Z4404,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R Z5754 u36 36),Z1503,Z1503⟩,⟨Z2439,(R Z6844 u98 98),Z2439,Z2439⟩,⟨Z3257,(R Z7631 u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u6 Z691 6),Z4600,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1645,Z6022,Z1645,Z1645⟩,⟨Z2644,(R Z7128 u98 98),Z2644,Z2644⟩,⟨Z3386,Z7810,Z3386,Z3386⟩⟩,⟨⟨(R u27 Z941 27),(R Z5013 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1973 37),Z6385,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2854 u120 120),(R (R Z7398 u80 80) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1378 91),(R Z5379 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z6738 u98 98),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R Z7528 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4464,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1529,(R Z5778 u36 36),Z1529,Z1529⟩,⟨Z2455,Z6872,Z2455,Z2455⟩,⟨Z3275,(R Z7736 u98 98),Z3275,Z3275⟩⟩,⟨⟨Z747,Z4656,Z747,Z747⟩,⟨Z1799,Z6150,Z1799,Z1799⟩,⟨Z2677,Z7159,Z2677,Z2677⟩,Z3509⟩,⟨⟨Z1018,(R Z5053 u120 120),Z1018,Z1018⟩,⟨(R (R Z2035 u8 8) u38 38),Z6497,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z7419 u80 80) u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4204,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1396 27),Z5571,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2378,(R Z6785 u80 80),Z2378,Z2378⟩,⟨Z3187,Z7564,Z3187,Z3187⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4524,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1554 27),(R Z5849 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R Z7068 u80 80),Z2541,Z2541⟩,⟨Z3297,(R Z7759 u98 98),Z3297,Z3297⟩⟩,⟨⟨Z784,Z4688,Z784,Z784⟩,⟨(R Z1869 u108 108),Z6285,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2732 101),(R Z7303 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3572⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),Z5116,(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,⟨(R u44 Z2128 44),(R Z6555 u98 98),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2944 121),(R (R Z7448 u80 80) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4272,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,Z6805,Z2414,Z2414⟩,⟨Z3206,(R Z7599 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u10 Z672 10),(R Z4563 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1592 91),(R Z5972 u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u98 98),Z7087,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3339,Z7784,Z3339,Z3339⟩⟩,⟨⟨(R u22 Z901 22),Z4910,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1901 101),(R Z6326 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7353 u98 98),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3633⟩,⟨⟨(R u88 Z1184 88),(R Z5150 u36 36),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2211,Z6594,Z2211,Z2211⟩,⟨(R u121 Z2978 121),(R Z7467 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1344,(R Z5294 u120 120),Z1344,Z1344⟩,⟨(R u37 Z2291 37),Z6677,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),(R Z7497 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z475 10),Z4420,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u22 Z1508 22),(R Z5761 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2443,Z6848,Z2443,Z2443⟩,⟨Z3262,(R Z7691 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4616,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6110 u80 80),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2648,(R Z7133 u98 98),Z2648,Z2648⟩,⟨Z3417,Z7815,Z3417,Z3417⟩⟩,⟨⟨(R u91 Z973 91),(R Z5020 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1987 101),(R (R Z6410 u85 85) u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2861,(R Z7403 u80 80),Z2861,Z2861⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1382 91),Z5402,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),Z6746,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,Z7535,Z3155,Z3155⟩⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1536,(R (R Z5785 u36 36) u120 120),Z1536,Z1536⟩,⟨Z2475,Z6876,Z2475,Z2475⟩,⟨Z3279,(R Z7740 u98 98),Z3279,Z3279⟩⟩,⟨⟨Z768,Z4664,Z768,Z768⟩,⟨Z1813,Z6237,Z1813,Z1813⟩,⟨Z2687,Z7165,Z2687,Z2687⟩,Z3517⟩,⟨⟨(R u88 Z1027 88),Z5070,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u72 Z2046 72),Z6517,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u57 Z2923 57),(R (R Z7434 u80 80) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z4220,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1401 27),Z5592,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R Z6790 u80 80),Z2382,Z2382⟩,⟨Z3194,(R Z7584 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R Z640 u5 5),Z4530,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1564 27),(R Z5853 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R Z7073 u80 80),Z2560,Z2560⟩,⟨Z3306,(R Z7763 u98 98),Z3306,Z3306⟩⟩,⟨⟨Z796,Z4700,Z796,Z796⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6294 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2753,(R Z7307 u85 85),Z2753,Z2753⟩,Z3591⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),(R Z5123 u120 120),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R Z6562 u98 98),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨(R u57 Z2948 57),(R (R Z7452 u80 80) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4284,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1469,(R Z5689 u120 120),Z1469,Z1469⟩,⟨Z2418,(R Z6810 u85 85),Z2418,Z2418⟩,⟨Z3210,(R Z7606 u85 85),Z3210,Z3210⟩⟩,⟨⟨(R u10 Z678 10),(R Z4570 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨Z2600,Z7093,Z2600,Z2600⟩,⟨Z3353,Z7789,Z3353,Z3353⟩⟩,⟨⟨Z918,Z4930,Z918,Z918⟩,⟨(R u101 Z1933 101),(R Z6340 u80 80),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2815,(R Z7358 u98 98),Z2815,Z2815⟩,Z3641⟩,⟨⟨(R u88 Z1232 88),Z5158,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2220 u108 108),Z6612,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7477 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1357 u74 74),(R Z5342 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2311 101),Z6697,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7513,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z4436,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1513,(R Z5769 u36 36),Z1513,Z1513⟩,⟨(R u44 Z2447 44),Z6857,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3266,(R Z7695 u98 98),Z3266,Z3266⟩⟩,⟨⟨Z726,Z4628,Z726,Z726⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6117 u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2654,Z7139,Z2654,Z2654⟩,⟨Z3449,Z7835,Z3449,Z3449⟩⟩,⟨⟨(R u91 Z982 91),Z5029,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1997 101),(R Z6425 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2867,(R Z7409 u80 80),Z2867,Z2867⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4172,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1387 91),(R Z5408 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,Z6770,Z2361,Z2361⟩,⟨Z3173,Z7552,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z576 10),Z4496,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1545,Z5793,Z1545,Z1545⟩,⟨(R Z2485 u80 80),Z6881,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3283,(R Z7745 u98 98),Z3283,Z3283⟩⟩,⟨⟨(R Z773 u80 80),Z4672,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1850,(R Z6256 u98 98),Z1850,Z1850⟩,⟨(R Z2694 u120 120),Z7170,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3536⟩,⟨⟨Z1031,(R Z5078 u36 36),Z1031,Z1031⟩,⟨(R u121 Z2093 121),(R Z6538 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R Z7439 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4230,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1421 91),Z5606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2398,Z6795,Z2398,Z2398⟩,⟨Z3198,(R (R Z7588 u85 85) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z647,(R Z4540 u120 120),Z647,Z647⟩,⟨(R u27 Z1571 27),(R Z5870 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2571,(R Z7078 u80 80),Z2571,Z2571⟩,⟨Z3313,(R Z7767 u98 98),Z3313,Z3313⟩⟩,⟨⟨(R Z803 u8 8),(R Z4712 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1892 101),(R Z6305 u80 80),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u22 Z2771 22),Z7317,(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3603⟩,⟨⟨Z1167,Z5131,Z1167,Z1167⟩,⟨(R (R Z2166 u74 74) u108 108),Z6569,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2952 57),(R Z7458 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4296,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1494 u85 85),(R (R Z5713 u36 36) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R Z6817 u85 85),Z2429,Z2429⟩,⟨Z3234,(R Z7610 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),(R Z4578 u36 36),(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R Z1628 u24 24),Z5997,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2623,(R Z7099 u85 85),Z2623,Z2623⟩,⟨Z3373,Z7795,Z3373,Z3373⟩⟩,⟨⟨Z929,(R Z4969 u36 36),Z929,Z929⟩,⟨(R u37 Z1959 37),(R Z6349 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2830,Z7374,Z2830,Z2830⟩,Z3649⟩,⟨⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z5176,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R u44 Z2226 44),Z6621,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7481 u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5183 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z6661,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3052,(R Z7486 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4372,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨(R u44 Z2436 44),(R Z6840 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3247,(R Z7628 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z687,Z4592,Z687,Z687⟩,⟨(R u88 Z1634 88),Z6016,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2639,(R Z7118 u98 98),Z2639,Z2639⟩,⟨Z3382,Z7807,Z3382,Z3382⟩⟩,⟨⟨(R Z934 u86 86),Z5005,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1970 37),Z6369,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z7387,Z2850,Z2850⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1369 27),(R Z5376 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2322 101),Z6734,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3137 121),(R Z7525 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4452,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u22 Z1518 22),(R Z5774 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u44 Z2452 44),Z6869,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3272,Z7719,Z3272,Z3272⟩⟩,⟨⟨Z737,Z4648,Z737,Z737⟩,⟨(R Z1786 u36 36),Z6137,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,Z7149,Z2665,Z2665⟩,⟨Z3475,Z7850,Z3475,Z3475⟩⟩,⟨⟨(R Z1014 u24 24),Z5041,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6448 u85 85),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2880,(R (R Z7415 u80 80) u85 85),Z2880,Z2880⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1393 91),(R Z5544 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z6782 u80 80),Z2374,Z2374⟩,⟨Z3182,Z7561,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4512,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R Z1551 u86 86),(R Z5843 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2525 121),Z7057,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3293,(R Z7756 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z780,Z4682,Z780,Z780⟩,⟨(R (R Z1866 u98 98) u108 108),Z6270,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z7297 u80 80) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3566⟩,⟨⟨(R Z1068 u5 5),Z5085,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨Z2112,(R Z6552 u98 98),Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R Z7444 u80 80) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z4260,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1427 91),Z5633,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2407,Z6801,Z2407,Z2407⟩,⟨Z3203,(R (R Z7595 u85 85) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z669,Z4552,Z669,Z669⟩,⟨(R u91 Z1586 91),Z5946,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,Z7084,Z2585,Z2585⟩,⟨Z3321,Z7774,Z3321,Z3321⟩⟩,⟨⟨(R u22 Z894 22),Z4728,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u101 Z1897 101),(R Z6318 u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7343 u98 98),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3619⟩,⟨⟨(R u88 Z1181 88),(R Z5144 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2175 44),Z6588,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),(R Z7464 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5190,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6669,Z2276,Z2276⟩,⟨Z3096,(R (R Z7491 u85 85) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R Z455 u74 74),(R Z4408 u120 120),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1504,(R (R Z5757 u36 36) u120 120),Z1504,Z1504⟩,⟨(R u44 Z2440 44),(R Z6845 u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3258,(R Z7632 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z707,Z4604,Z707,Z707⟩,⟨(R u88 Z1647 88),Z6028,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2645,(R Z7129 u98 98),Z2645,Z2645⟩,⟨Z3390,Z7811,Z3390,Z3390⟩⟩,⟨⟨(R u27 Z945 27),(R Z5014 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1974 37),Z6390,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2855 u120 120),(R Z7400 u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1379 91),(R Z5381 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,Z6742,Z2342,Z2342⟩,⟨(R u121 Z3144 121),(R Z7529 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4468,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1530,(R (R Z5779 u36 36) u120 120),Z1530,Z1530⟩,⟨Z2463,Z6873,Z2463,Z2463⟩,⟨Z3276,(R Z7737 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z761,(R Z4658 u120 120),Z761,Z761⟩,⟨Z1800,Z6153,Z1800,Z1800⟩,⟨Z2681,Z7160,Z2681,Z2681⟩,Z3510⟩,⟨⟨Z1019,Z5062,Z1019,Z1019⟩,⟨(R (R Z2036 u8 8) u36 36),Z6509,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R Z2885 u24 24),(R (R Z7420 u80 80) u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3784⟩⟩,⟨⟨⟨Z139,Z4206,Z139,Z139⟩,⟨(R u27 Z1398 27),Z5587,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,(R Z6787 u80 80),Z2379,Z2379⟩,⟨Z3188,Z7565,Z3188,Z3188⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4526,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u27 Z1558 27),Z5850,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,(R (R Z7069 u80 80) u85 85),Z2553,Z2553⟩,⟨Z3300,(R Z7760 u98 98),Z3300,Z3300⟩⟩,⟨⟨Z787,Z4690,Z787,Z787⟩,⟨(R (R Z1870 u98 98) u108 108),Z6289,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2734 101),(R Z7304 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3574⟩,⟨⟨(R u22 Z1104 22),(R Z5117 u36 36),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u44 Z2129 44),(R Z6556 u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2945 121),(R (R Z7449 u80 80) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4274 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1446,(R Z5665 u36 36),Z1446,Z1446⟩,⟨Z2415,(R Z6807 u85 85),Z2415,Z2415⟩,⟨Z3207,(R Z7600 u85 85),Z3207,Z3207⟩⟩,⟨⟨(R u6 Z673 6),(R Z4564 u36 36),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1596 91),(R Z5977 u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),Z7089,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3341,Z7786,Z3341,Z3341⟩⟩,⟨⟨(R Z907 u2 2),Z4912,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u101 Z1902 101),(R Z6332 u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2806,(R Z7354 u98 98),Z2806,Z2806⟩,Z3635⟩,⟨⟨Z1193,(R (R Z5153 u36 36) u120 120),Z1193,Z1193⟩,⟨Z2214,Z6598,Z2214,Z2214⟩,⟨(R u121 Z2979 121),(R Z7474 u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1351,Z5297,Z1351,Z1351⟩,⟨(R u101 Z2304 101),Z6681,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3102 u108 108),(R Z7499 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u10 Z478 10),Z4424,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u22 Z1509 22),(R Z5765 u36 36),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2444,Z6850,Z2444,Z2444⟩,⟨Z3263,(R Z7692 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4620,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6112 u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R Z7134 u98 98),Z2649,Z2649⟩,⟨Z3420,Z7816,Z3420,Z3420⟩⟩,⟨⟨(R u91 Z977 91),Z5021,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1988 101),(R (R Z6412 u85 85) u98 98),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2862,(R Z7405 u80 80),Z2862,Z2862⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1383 91),Z5403,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),Z6747,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,Z7540,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z558 91),Z4484,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1538,(R Z5787 u36 36),Z1538,Z1538⟩,⟨(R Z2482 u108 108),Z6877,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3280,(R Z7742 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z770,Z4668,Z770,Z770⟩,⟨Z1814,(R Z6241 u85 85),Z1814,Z1814⟩,⟨Z2688,Z7167,Z2688,Z2688⟩,Z3519⟩,⟨⟨(R u88 Z1028 88),Z5071,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u72 Z2055 72),Z6525,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2928 57),(R Z7435 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z4224,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1402 27),(R Z5594 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2388,(R Z6791 u80 80),Z2388,Z2388⟩,⟨Z3195,(R Z7585 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R Z642 u5 5),Z4532,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),Z5854,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2562,(R Z7074 u80 80),Z2562,Z2562⟩,⟨Z3309,(R Z7764 u98 98),Z3309,Z3309⟩⟩,⟨⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1889 101),(R Z6296 u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2764,Z7309,Z2764,Z2764⟩,Z3593⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),Z5124,(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,⟨(R u10 Z2135 10),(R Z6564 u98 98),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2949 57),(R Z7453 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4288,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1470,Z5692,Z1470,Z1470⟩,⟨Z2420,(R Z6812 u85 85),Z2420,Z2420⟩,⟨Z3211,(R Z7607 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u6 Z679 6),(R Z4572 u36 36),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1622,(R Z5990 u98 98),Z1622,Z1622⟩,⟨Z2616,Z7094,Z2616,Z2616⟩,⟨Z3355,Z7790,Z3355,Z3355⟩⟩,⟨⟨Z923,Z4935,Z923,Z923⟩,⟨(R u101 Z1934 101),(R Z6341 u80 80),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2824,(R Z7360 u98 98),Z2824,Z2824⟩,Z3642⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5165,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2221 u108 108),Z6613,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7478 u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1362 27),Z5345,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2313 101),Z6700,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),Z7518,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4440,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u22 Z1514 22),(R (R Z5770 u36 36) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u44 Z2448 44),Z6859,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3268,(R Z7696 u98 98),Z3268,Z3268⟩⟩,⟨⟨Z728,Z4632,Z728,Z728⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6118 u85 85),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2656,Z7142,Z2656,Z2656⟩,⟨Z3465,Z7836,Z3465,Z3465⟩⟩,⟨⟨Z985,Z5033,Z985,Z985⟩,⟨(R u101 Z1998 101),(R Z6433 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2870,(R Z7410 u80 80),Z2870,Z2870⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4174 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1388 91),Z5409,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2367,Z6773,Z2367,Z2367⟩,⟨Z3174,Z7553,Z3174,Z3174⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4500 u120 120),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1547 u86 86),Z5797,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6882,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3284,(R Z7746 u98 98),Z3284,Z3284⟩⟩,⟨⟨(R Z774 u80 80),Z4674,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1851,Z6257,Z1851,Z1851⟩,⟨(R Z2695 u120 120),Z7172,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3539⟩,⟨⟨(R u88 Z1033 88),Z5081,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u121 Z2096 121),(R Z6540 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R Z7440 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3830⟩⟩,⟨⟨⟨Z187,(R Z4240 u120 120),Z187,Z187⟩,⟨(R u91 Z1422 91),(R Z5608 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z6796 u98 98),Z2401,Z2401⟩,⟨Z3199,(R (R Z7589 u85 85) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z650,Z4542,Z650,Z650⟩,⟨(R u27 Z1572 27),Z5874,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2574,(R Z7079 u80 80),Z2574,Z2574⟩,⟨(R Z3314 u120 120),Z7770,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4716 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1893 101),(R Z6306 u80 80),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2784,(R Z7323 u85 85),Z2784,Z2784⟩,Z3613⟩,⟨⟨(R Z1169 u24 24),(R Z5134 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6570,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2953 57),(R Z7459 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4300 u120 120),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1495 u85 85),(R Z5716 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R Z6829 u98 98),Z2430,Z2430⟩,⟨Z3239,(R Z7611 u85 85),Z3239,Z3239⟩⟩,⟨⟨(R u10 Z683 10),(R Z4580 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1629,Z6005,Z1629,Z1629⟩,⟨Z2626,(R Z7101 u85 85),Z2626,Z2626⟩,⟨Z3375,Z7803,Z3375,Z3375⟩⟩,⟨⟨(R Z930 u86 86),Z4979,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1960 37),(R Z6350 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2831,Z7375,Z2831,Z2831⟩,Z3651⟩,⟨⟨Z1254,Z5177,Z1254,Z1254⟩,⟨(R u44 Z2227 44),Z6654,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7482 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4094,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5184,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6662,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u44 Z3069 44),(R Z7487 u80 80),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4384 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1501,(R Z5749 u120 120),Z1501,Z1501⟩,⟨Z2437,(R Z6842 u98 98),Z2437,Z2437⟩,⟨Z3251,(R Z7629 u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z4596,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R u88 Z1641 88),Z6018,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2641,Z7122,Z2641,Z2641⟩,⟨Z3384,Z7808,Z3384,Z3384⟩⟩,⟨⟨(R Z935 u86 86),Z5010,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1971 37),Z6370,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2852,Z7388,Z2852,Z2852⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1371 27),(R Z5377 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2325,(R Z6735 u85 85),Z2325,Z2325⟩,⟨(R u121 Z3138 121),(R Z7526 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4456 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1523,(R (R Z5775 u36 36) u120 120),Z1523,Z1523⟩,⟨(R u44 Z2453 44),Z6870,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3273,(R Z7733 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z739,Z4650,Z739,Z739⟩,⟨(R Z1787 u36 36),Z6145,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2675,Z7150,Z2675,Z2675⟩,⟨Z3495,Z7852,Z3495,Z3495⟩⟩,⟨⟨(R Z1015 u24 24),(R Z5051 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6494 u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2881 u24 24),(R (R Z7417 u80 80) u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R Z5550 u36 36),Z1394,Z1394⟩,⟨Z2376,(R (R Z6783 u80 80) u98 98),Z2376,Z2376⟩,⟨Z3184,Z7562,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4516 u36 36),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R Z1552 u86 86),(R Z5847 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2529 121),(R Z7058 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3294,(R Z7757 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z781,Z4684,Z781,Z781⟩,⟨(R Z1867 u98 98),Z6273,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 Z2716 37),(R Z7299 u80 80),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3568⟩,⟨⟨(R u22 Z1100 22),Z5102,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2117,(R Z6553 u98 98),Z2117,Z2117⟩,⟨(R u121 Z2942 121),(R (R Z7445 u80 80) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3854⟩⟩,⟨⟨⟨Z300,Z4264,Z300,Z300⟩,⟨(R u91 Z1428 91),(R Z5634 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,Z6802,Z2409,Z2409⟩,⟨Z3204,(R (R Z7596 u85 85) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z670,(R Z4556 u36 36),Z670,Z670⟩,⟨(R u91 Z1590 91),Z5950,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2588 u98 98),(R Z7085 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3326,Z7775,Z3326,Z3326⟩⟩,⟨⟨(R u22 Z896 22),Z4732,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u101 Z1898 101),(R Z6320 u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z7347,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3620⟩,⟨⟨(R u88 Z1182 88),Z5145,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2196,Z6590,Z2196,Z2196⟩,⟨(R u121 Z2976 121),(R Z7465 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z6673,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3099 u108 108),(R Z7492 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z471 10),Z4412,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u22 Z1505 22),(R Z5758 u36 36),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u44 Z2441 44),(R Z6846 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3259,(R Z7688 u98 98),Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R Z4608 u120 120),(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨(R u88 Z1650 88),Z6106,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2646,(R Z7131 u98 98),Z2646,Z2646⟩,⟨Z3413,Z7812,Z3413,Z3413⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z5017 u36 36) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1985 101),Z6393,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2856 u120 120),(R (R Z7401 u80 80) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z4158,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R u91 Z1380 91),Z5383,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z6744,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),Z7531,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4472,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1532,(R Z5780 u36 36),Z1532,Z1532⟩,⟨Z2464,Z6874,Z2464,Z2464⟩,⟨Z3277,(R Z7738 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z764,(R Z4660 u120 120),Z764,Z764⟩,⟨Z1808,(R Z6233 u80 80),Z1808,Z1808⟩,⟨Z2682,Z7161,Z2682,Z2682⟩,Z3512⟩,⟨⟨(R u88 Z1022 88),Z5064,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6510,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7421 u80 80) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3786⟩⟩,⟨⟨⟨Z141,Z4210,Z141,Z141⟩,⟨(R u27 Z1399 27),Z5590,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R Z6788 u80 80),Z2380,Z2380⟩,⟨Z3192,(R (R Z7578 u85 85) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z621,Z4527,Z621,Z621⟩,⟨(R u27 Z1559 27),Z5851,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2554,(R Z7071 u80 80),Z2554,Z2554⟩,⟨Z3302,(R Z7761 u98 98),Z3302,Z3302⟩⟩,⟨⟨Z789,Z4692,Z789,Z789⟩,⟨(R u37 Z1879 37),Z6292,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2738 101),(R Z7305 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3575⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),Z5120,(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z6558 u98 98),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2946,(R (R Z7450 u80 80) u98 98),Z2946,Z2946⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4276 u36 36),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1447,(R Z5667 u36 36),Z1447,Z1447⟩,⟨Z2416,(R (R Z6808 u85 85) u98 98),Z2416,Z2416⟩,⟨Z3208,(R Z7603 u85 85),Z3208,Z3208⟩⟩,⟨⟨Z675,(R Z4566 u36 36),Z675,Z675⟩,⟨(R u91 Z1597 91),(R Z5978 u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u98 98),Z7091,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3351,Z7787,Z3351,Z3351⟩⟩,⟨⟨Z911,Z4914,Z911,Z911⟩,⟨(R u101 Z1903 101),(R Z6333 u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2811,(R Z7356 u98 98),Z2811,Z2811⟩,Z3637⟩,⟨⟨Z1194,(R Z5154 u36 36),Z1194,Z1194⟩,⟨(R Z2217 u108 108),Z6600,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7475 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4116,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,(R Z5309 u120 120),Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z6693,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3103 u108 108),(R Z7500 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4428,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u22 Z1511 22),(R Z5767 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2445,Z6853,Z2445,Z2445⟩,⟨Z3264,(R Z7693 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z4624,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6113,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2651,(R Z7135 u98 98),Z2651,Z2651⟩,⟨Z3441,Z7833,Z3441,Z3441⟩⟩,⟨⟨(R u91 Z979 91),Z5022,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1995 101),(R Z6417 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2864,(R Z7407 u80 80),Z2864,Z2864⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),(R Z5404 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),(R Z6764 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3160,Z7542,Z3160,Z3160⟩⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨Z1539,(R Z5788 u36 36),Z1539,Z1539⟩,⟨(R (R Z2483 u80 80) u108 108),Z6878,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3281,(R Z7743 u98 98),Z3281,Z3281⟩⟩,⟨⟨(R Z771 u80 80),Z4670,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,Z6249,Z1815,Z1815⟩,⟨Z2689,Z7168,Z2689,Z2689⟩,Z3521⟩,⟨⟨Z1029,Z5075,Z1029,Z1029⟩,⟨(R Z2058 u120 120),(R Z6534 u98 98),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u57 Z2929 57),(R Z7436 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3826⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4226,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1403 27),Z5595,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2389,(R Z6792 u80 80),Z2389,Z2389⟩,⟨Z3196,(R Z7586 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),(R Z5857 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2563,(R Z7076 u80 80),Z2563,Z2563⟩,⟨(R Z3311 u120 120),(R Z7765 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z801 u8 8),Z4708,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1890 101),(R (R Z6297 u80 80) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u22 Z2766 22),Z7314,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3594⟩,⟨⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6566 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R Z7455 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3868⟩⟩,⟨⟨⟨Z352,Z4290,Z352,Z352⟩,⟨Z1477,(R Z5708 u36 36),Z1477,Z1477⟩,⟨Z2424,(R Z6814 u85 85),Z2424,Z2424⟩,⟨Z3219,(R Z7608 u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4574 u36 36) u120 120),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1625,(R Z5992 u98 98),Z1625,Z1625⟩,⟨Z2618,(R Z7096 u85 85),Z2618,Z2618⟩,⟨Z3359,Z7792,Z3359,Z3359⟩⟩,⟨⟨Z924,Z4945,Z924,Z924⟩,⟨(R u101 Z1939 101),(R Z6342 u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2827,Z7364,Z2827,Z2827⟩,Z3644⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R Z5174 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2222,Z6616,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7479 u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1363 27),(R Z5363 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2316 101),Z6709,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3118 57),Z7520,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z4444,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u22 Z1515 22),(R Z5771 u36 36),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2449,Z6860,Z2449,Z2449⟩,⟨Z3269,Z7699,Z3269,Z3269⟩⟩,⟨⟨Z731,(R Z4636 u120 120),Z731,Z731⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6125,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2658,Z7144,Z2658,Z2658⟩,⟨Z3469,Z7839,Z3469,Z3469⟩⟩,⟨⟨Z989,Z5037,Z989,Z989⟩,⟨(R u101 Z1999 101),(R Z6438 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2871,(R (R Z7412 u80 80) u85 85),Z2871,Z2871⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1389 91),(R Z5412 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2368,Z6774,Z2368,Z2368⟩,⟨Z3179,Z7556,Z3179,Z3179⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4502,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1548 u86 86),Z5799,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6883,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3289,(R Z7747 u98 98),Z3289,Z3289⟩⟩,⟨⟨(R Z775 u80 80),Z4676,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1854,Z6258,Z1854,Z1854⟩,⟨(R Z2698 u120 120),(R Z7293 u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3540⟩,⟨⟨(R u88 Z1034 88),Z5082,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u121 Z2100 121),(R Z6546 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R Z7441 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3832⟩⟩,⟨⟨⟨Z191,Z4248,Z191,Z191⟩,⟨(R u91 Z1423 91),(R Z5610 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2403,Z6797,Z2403,Z2403⟩,⟨Z3200,(R (R Z7591 u85 85) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z665,Z4544,Z665,Z665⟩,⟨(R u91 Z1580 91),Z5918,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2578,(R Z7080 u80 80),Z2578,Z2578⟩,⟨(R Z3315 u120 120),Z7771,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4720 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1894 101),(R (R Z6310 u80 80) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2796,(R Z7324 u85 85),Z2796,Z2796⟩,Z3614⟩,⟨⟨(R Z1170 u24 24),Z5135,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6571,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2954 57),(R Z7460 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),Z4304,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1496,(R Z5734 u120 120),Z1496,Z1496⟩,⟨Z2432,Z6833,Z2432,Z2432⟩,⟨Z3240,(R Z7618 u85 85),Z3240,Z3240⟩⟩,⟨⟨(R u10 Z684 10),(R Z4584 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1630 u24 24),Z6006,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2627,(R Z7103 u85 85),Z2627,Z2627⟩,⟨Z3376,Z7804,Z3376,Z3376⟩⟩,⟨⟨(R Z931 u86 86),(R Z4981 u36 36),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1961 37),Z6357,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,Z7383,Z2845,Z2845⟩,Z3661⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5178,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2229 44),Z6657,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7483 u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5187 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6665,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3074,(R Z7488 u80 80),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z447 65),Z4398,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1502 22),Z5751,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2438,(R Z6843 u98 98),Z2438,Z2438⟩,⟨Z3252,(R Z7630 u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z4598,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R u88 Z1643 88),Z6021,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2642,Z7124,Z2642,Z2642⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩,⟨⟨Z936,(R Z5012 u36 36),Z936,Z936⟩,⟨(R u37 Z1972 37),Z6377,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2853 u120 120),Z7394,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1377 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2329,Z6737,Z2329,Z2329⟩,⟨(R u121 Z3142 121),(R Z7527 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4460,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1527,(R Z5776 u36 36),Z1527,Z1527⟩,⟨(R u44 Z2454 44),Z6871,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3274,(R Z7735 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z740,Z4652,Z740,Z740⟩,⟨(R Z1788 u36 36),Z6146,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2676,Z7158,Z2676,Z2676⟩,Z3508⟩,⟨⟨(R u88 Z1016 88),(R Z5052 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6496 u98 98),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z7418 u80 80) u85 85),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4192,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1395 27),(R Z5568 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2377,(R Z6784 u80 80),Z2377,Z2377⟩,⟨Z3186,Z7563,Z3186,Z3186⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4520,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1553,(R Z5848 u120 120),Z1553,Z1553⟩,⟨Z2537,Z7060,Z2537,Z2537⟩,⟨Z3296,(R Z7758 u98 98),Z3296,Z3296⟩⟩,⟨⟨Z783,Z4686,Z783,Z783⟩,⟨(R (R Z1868 u98 98) u108 108),Z6277,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R Z7301 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3570⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),Z5115,(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,⟨(R u44 Z2119 44),(R Z6554 u98 98),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2943 121),(R (R Z7447 u80 80) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3858⟩⟩,⟨⟨⟨Z317,Z4268,Z317,Z317⟩,⟨(R u91 Z1429 91),Z5637,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,Z6803,Z2411,Z2411⟩,⟨Z3205,(R Z7597 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z671,(R Z4560 u36 36),Z671,Z671⟩,⟨(R u91 Z1591 91),(R Z5970 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u98 98),Z7086,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3327,Z7783,Z3327,Z3327⟩⟩,⟨⟨Z898,Z4904,Z898,Z898⟩,⟨(R u101 Z1899 101),(R Z6325 u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2804 u86 86),Z7349,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3632⟩,⟨⟨(R u88 Z1183 88),(R Z5149 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2207,Z6593,Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z7466 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,(R Z5276 u36 36),Z1329,Z1329⟩,⟨(R u37 Z2285 37),Z6676,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,(R Z7493 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u10 Z472 10),Z4416,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1507,(R Z5760 u36 36),Z1507,Z1507⟩,⟨(R u44 Z2442 44),(R Z6847 u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3260,(R Z7689 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z4612,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R Z1655 u80 80),(R Z6109 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2647,(R Z7132 u98 98),Z2647,Z2647⟩,⟨Z3415,Z7814,Z3415,Z3415⟩⟩,⟨⟨(R u91 Z971 91),(R Z5018 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1986 101),(R Z6405 u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2857 u120 120),(R Z7402 u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3742⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨(R u91 Z1381 91),(R Z5399 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z6745,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),Z7533,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4476 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1533,(R (R Z5783 u36 36) u120 120),Z1533,Z1533⟩,⟨Z2469,Z6875,Z2469,Z2469⟩,⟨Z3278,(R Z7739 u98 98),Z3278,Z3278⟩⟩,⟨⟨Z765,Z4662,Z765,Z765⟩,⟨Z1812,(R Z6234 u80 80),Z1812,Z1812⟩,⟨Z2683,Z7164,Z2683,Z2683⟩,Z3515⟩,⟨⟨(R u88 Z1026 88),Z5066,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u72 Z2044 72),Z6512,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2916 57),(R (R Z7422 u80 80) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3787⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z4212,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u27 Z1400 27),Z5591,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,(R Z6789 u80 80),Z2381,Z2381⟩,⟨Z3193,(R Z7579 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R Z639 u5 5),Z4528,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1560 27),Z5852,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2557,(R (R Z7072 u80 80) u98 98),Z2557,Z2557⟩,⟨Z3303,(R Z7762 u98 98),Z3303,Z3303⟩⟩,⟨⟨Z793,(R Z4696 u120 120),Z793,Z793⟩,⟨(R u37 Z1885 37),(R Z6293 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R Z7306 u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3589⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),Z5121,(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,⟨(R u44 Z2131 44),(R Z6560 u98 98),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2947 57),(R (R Z7451 u80 80) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3862⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4280,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1455,(R Z5671 u36 36),Z1455,Z1455⟩,⟨Z2417,(R Z6809 u85 85),Z2417,Z2417⟩,⟨Z3209,(R Z7604 u85 85),Z3209,Z3209⟩⟩,⟨⟨(R u10 (R u6 Z676 6) 10),(R Z4568 u36 36),(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u91 Z1598 91),Z5985,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z7092,Z2594,Z2594⟩,⟨Z3352,Z7788,Z3352,Z3352⟩⟩,⟨⟨Z913,Z4918,Z913,Z913⟩,⟨(R u101 Z1904 101),(R Z6338 u80 80),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2813,(R Z7357 u98 98),Z2813,Z2813⟩,Z3639⟩,⟨⟨(R Z1200 u85 85),(R Z5156 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2219 u108 108),Z6609,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7476 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1356 u74 74),Z5340,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2310 101),Z6696,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,(R Z7512 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R Z4432 u36 36),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1512,(R Z5768 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2446 44),Z6854,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3265,(R Z7694 u98 98),Z3265,Z3265⟩⟩,⟨⟨Z724,Z4626,Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6114,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2652,(R Z7136 u98 98),Z2652,Z2652⟩,⟨Z3443,Z7834,Z3443,Z3443⟩⟩,⟨⟨(R u91 Z980 91),Z5026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1996 101),(R Z6418 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2865,(R Z7408 u80 80),Z2865,Z2865⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4168,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1385 91),Z5405,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,(R Z6769 u98 98),Z2358,Z2358⟩,⟨Z3172,Z7543,Z3172,Z3172⟩⟩,⟨⟨Z565,Z4490,Z565,Z565⟩,⟨Z1542,Z5789,Z1542,Z1542⟩,⟨(R (R Z2484 u80 80) u108 108),Z6880,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3282,(R Z7744 u98 98),Z3282,Z3282⟩⟩,⟨⟨(R Z772 u80 80),Z4671,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1817,(R Z6254 u98 98),Z1817,Z1817⟩,⟨Z2693,Z7169,Z2693,Z2693⟩,Z3524⟩,⟨⟨Z1030,Z5076,Z1030,Z1030⟩,⟨(R u57 Z2067 57),(R Z6536 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z7438 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4228,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u27 Z1404 27),Z5596,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2392,(R Z6793 u85 85),Z2392,Z2392⟩,⟨Z3197,(R Z7587 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z645,(R Z4538 u120 120),Z645,Z645⟩,⟨(R u27 Z1570 27),(R Z5863 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2568,(R Z7077 u80 80),Z2568,Z2568⟩,⟨(R Z3312 u120 120),(R Z7766 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4710 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 Z1891 101),(R (R Z6298 u80 80) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u22 Z2768 22),Z7316,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3595⟩,⟨⟨Z1164,(R Z5128 u36 36),Z1164,Z1164⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6568 u98 98),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R Z7457 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),Z4292,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1483,(R Z5710 u36 36),Z1483,Z1483⟩,⟨Z2427,(R Z6816 u85 85),Z2427,Z2427⟩,⟨Z3233,(R Z7609 u85 85),Z3233,Z3233⟩⟩,⟨⟨Z681,(R (R Z4576 u36 36) u120 120),Z681,Z681⟩,⟨(R Z1627 u24 24),Z5994,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2621,(R (R Z7097 u85 85) u98 98),Z2621,Z2621⟩,⟨Z3372,Z7794,Z3372,Z3372⟩⟩,⟨⟨Z925,Z4966,Z925,Z925⟩,⟨Z1958,(R Z6348 u80 80),Z1958,Z1958⟩,⟨Z2829,Z7372,Z2829,Z2829⟩,Z3645⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5175,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u44 Z2224 44),Z6618,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7480 u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4140,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1367 27),(R Z5373 u36 36),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u101 Z2317 101),Z6712,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3132 121),(R Z7522 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4446,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1516,(R Z5772 u36 36),Z1516,Z1516⟩,⟨Z2450,Z6861,Z2450,Z2450⟩,⟨Z3270,Z7701,Z3270,Z3270⟩⟩,⟨⟨Z733,Z4640,Z733,Z733⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z6130 u98 98),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2660,Z7146,Z2660,Z2660⟩,⟨Z3470,Z7846,Z3470,Z3470⟩⟩,⟨⟨Z1005,(R Z5038 u120 120),Z1005,Z1005⟩,⟨(R u101 Z2000 101),(R Z6441 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2873,(R (R (R Z7413 u80 80) u85 85) u98 98),Z2873,Z2873⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4178,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1390 91),Z5509,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2369,(R Z6779 u80 80),Z2369,Z2369⟩,⟨Z3180,Z7557,Z3180,Z3180⟩⟩,⟨⟨(R u44 Z583 44),Z4504,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1549,(R Z5819 u120 120),Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z7053 u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3290,(R Z7754 u98 98),Z3290,Z3290⟩⟩,⟨⟨Z776,(R Z4678 u120 120),Z776,Z776⟩,⟨Z1863,Z6261,Z1863,Z1863⟩,⟨(R Z2699 u120 120),(R (R Z7294 u80 80) u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3563⟩,⟨⟨Z1039,Z5083,Z1039,Z1039⟩,⟨(R u121 Z2102 121),(R Z6548 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),(R Z7442 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4250,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1424 91),(R Z5612 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,Z6798,Z2404,Z2404⟩,⟨Z3201,(R (R Z7593 u85 85) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z666,Z4548,Z666,Z666⟩,⟨(R u91 Z1584 91),Z5922,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,(R Z7081 u80 80),Z2580,Z2580⟩,⟨(R Z3316 u120 120),Z7772,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z878 u85 85),Z4724,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1895 101),(R Z6316 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2800 u120 120),(R Z7329 u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3615⟩,⟨⟨(R Z1173 u24 24),Z5137,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6578,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R Z7462 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),Z4308,(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨(R Z1498 u85 85),Z5735,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,Z6835,Z2434,Z2434⟩,⟨Z3245,(R Z7619 u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u6 Z685 6),(R Z4586 u36 36),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R Z1631 u24 24),Z6008,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2630,(R Z7104 u85 85),Z2630,Z2630⟩,⟨Z3378,Z7805,Z3378,Z3378⟩⟩,⟨⟨(R Z932 u86 86),(R Z4987 u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1962 37),(R Z6362 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2847,Z7384,Z2847,Z2847⟩,Z3663⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z5179 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2230 44),Z6658,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7484 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4084 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28547 ok28547)
