import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s29877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 7449468967) (lf 1144040762276560998) (lf 7449468967) (lf 7449468967)) (node (lf 15906480269) (lf 1008916279371497518) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 127553684439066) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918820095555379338) (lf 3441023) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2023615) (lf 1116998270368809024) (lf 2023615) (lf 2023615)) (node (lf 1549304248956272724) (lf 9127223304) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980549813) (lf 140753058660456) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073885339) (lf 954848892238331932) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399599773) (lf 8264898035527627112476) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (lf 139104127525053)) (node (node (lf 11745435815) (lf 1008913530995081268) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 8264979101420431556638) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 8117450172732132589576) (lf 128108608643271) (lf 128108608643271)) (lf 3195149))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 954848892573876252) (lf 11879702701) (lf 11879702701)) (node (lf 184724396580942) (lf 8265006138411358617658) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936173) (lf 11811815472) (lf 17248936173) (lf 17248936173))) (node (node (lf 1269907) (lf 95667176431662) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 1117015862554853472) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 135799081926668) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284712) (lf 8560172059089269456956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1279072875734867980) (lf 109964250300446) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 9298010295745849426076) (lf 900815593455075356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838173) (lf 1112519962998456388) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230)) (node (node (lf 11342766217) (lf 954870336271843392) (lf 11342766217) (lf 11342766217)) (node (lf 12027736546106338197510) (lf 8264979106917989695528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311464) (lf 103363488743436) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293467))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 434227) (lf 783720902826508332) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 108864805060676) (lf 1007667) (lf 1007667))) (node (node (lf 116560313417874) (lf 123158389719136) (lf 116560313417874) (lf 116560313417874)) (node (lf 138001528610971) (lf 8264898033328603856920) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709890978005) (lf 16577429564) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816731) (lf 8707854102468317904964) (lf 17114816731) (lf 17114816731))) (node (node (lf 10551960982613777399830) (lf 1026927928699289640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 1026930676673052700) (lf 12819325103) (lf 12819325103)) (node (lf 59930430972003) (lf 7305541231908302716936) (lf 59930430972003) (lf 59930430972003)) (lf 141304359002361)) (node (node (lf 1417261) (lf 125357748936804) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 9298275998224501112872) (lf 127556839325892) (lf 127556839325892)) (node (lf 16712016041) (lf 8117414146134136815628) (lf 16712016041) (lf 16712016041)) (lf 3178801))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548469) (lf 1135002773273673774) (lf 1548469) (lf 1548469)) (node (lf 122609976533143) (lf 1135043458961997944) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 14898937936) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910025) (lf 878307490654584856) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860061) (lf 8265096191712208519192) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 9445732873716808532038) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15369347235) (lf 1116987274916986924) (lf 15369347235) (lf 15369347235)) (node (lf 106115691421873) (lf 8486529180390187106332) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906709733) (lf 120955406614536) (lf 15906709733) (lf 15906709733)) (lf 17249018049)) (node (node (lf 130304007577741) (lf 1135024766928781398) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679499) (lf 963880282963492908) (lf 1679499) (lf 1679499)) (node (lf 68726792429613) (lf 8560280119092047478796) (lf 68726792429613) (lf 68726792429613)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 130853696299174) (lf 1144050657881211000) (lf 130853696299174) (lf 130853696299174)) (node (lf 7449747535) (lf 9150593962542034059310) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 8117360110635189665818) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 148439304486918) (lf 136348770959427) (lf 148439304486918) (lf 148439304486918)) (node (lf 9076653869361316282518) (lf 125357748519012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869907) (lf 1112485874110955528) (lf 6241869907) (lf 6241869907)) (node (lf 9298276040562678857908) (lf 7231970450385677025328) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043492070650799079562) (lf 1008913529384468508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 9297915703657241051164) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 1112496872717058108) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513899808129212)) (node (node (lf 15503581351) (lf 878307492936286266) (lf 15503581351) (lf 15503581351)) (node (lf 1459212463387459588) (lf 8486511167091189219358) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143297191) (lf 8781541966586139164680) (lf 131407143297191) (lf 131407143297191)) (lf 3326221))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 106114751783057) (lf 1035913685866692636) (lf 106114751783057) (lf 106114751783057)) (node (lf 22549364817) (lf 1035937877941076026) (lf 22549364817) (lf 22549364817)) (node (lf 17248936113) (lf 129754184122416) (lf 17248936113) (lf 17248936113))) (node (node (lf 12147957907) (lf 107214464483380) (lf 12147957907) (lf 12147957907)) (node (lf 12953526441) (lf 1144039659342381156) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 1071933685114978316) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 8117459208518689669180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914386186381) (lf 1144001176099864606) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 9150395794262824747036) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 135804450734160) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841377)) (node (node (lf 12416524425) (lf 1026927930309902400) (lf 12416524425) (lf 12416524425)) (node (lf 118210990497927) (lf 954873083440300072) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659625) (lf 120955675049996) (lf 128108608659625) (lf 128108608659625)) (lf 3490077))) (node (node (node (lf 891803995751907463) (lf 3342701) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1482931) (lf 109962706681900) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 1117009269243183188) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 127556503011396) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 136349106659448) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 9150395792063801491480) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218701) (lf 16577495108) (lf 139103322218701) (lf 139103322218701)) (node (lf 9372081034554964132026) (lf 8781695121958818873412) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122056462254230) (lf 1135014319756378152) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325167) (lf 1144024266984898588) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918533) (lf 8707493781512778776584) (lf 64328745918533) (lf 64328745918533)) (lf 17249067257)) (node (node (lf 4094009357) (lf 138551888011388) (lf 4094009357) (lf 4094009357)) (node (lf 127556839325832) (lf 7084360466799689891884) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 8560172032700990390284) (lf 1925227) (lf 1925227)) (lf 3375413))) (node (node (node (lf 900812294652502150) (lf 3539321) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516153) (lf 109963243552820) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 9150593983432754987092) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 17180917840) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393353) (lf 1008913529116033048) (lf 12416393353) (lf 12416393353)) (node (lf 35738221912093) (lf 8412724187497681911832) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 15570231400) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 1071978764487606352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15369412777) (lf 878307492130979886) (lf 15369412777) (lf 15369412777)) (node (lf 141300197695665) (lf 9298194926834138529820) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 130851011411976) (lf 15906676933) (lf 15906676933)) (lf 3227907)) (node (node (lf 130304812884109) (lf 1117015862219309152) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695883) (lf 8265105209906579554348) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 8707863078881247084556) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 26941189365801) (lf 1008889889079164952) (lf 26941189365801) (lf 26941189365801)) (node (lf 647239) (lf 8264979113515059462196) (lf 647239) (lf 647239)) (node (lf 17114718443) (lf 882790194729222170) (lf 17114718443) (lf 17114718443))) (node (node (lf 96766755176584) (lf 107212853870620) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825639449) (lf 139651399680126) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 1112511162878771208) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 8781532981377116962864) (lf 974935) (lf 974935))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 7822194192156302082076) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843297) (lf 1112516663926652988) (lf 1843297) (lf 1843297)) (lf 70927023726687)) (node (node (lf 57727112241161) (lf 1008913531397734458) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 900814494748737576) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 8781641045777941495816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 106114751766673) (lf 1008893187614048286) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 8486511182484352008250) (lf 6107619411) (lf 6107619411)) (node (lf 17248886961) (lf 108864268189756) (lf 17248886961) (lf 17248886961))) (node (node (lf 14295670931) (lf 107215269789760) (lf 14295670931) (lf 14295670931)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 10335739930) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 8560181070686570725444) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345229) (lf 878304193193394216) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 8264979100320919928860) (lf 8523341883) (lf 8523341883)) (node (lf 17181712604) (lf 1112511168515915868) (lf 17181712604) (lf 17181712604)) (lf 70927023611969)) (node (node (lf 3959808045) (lf 1135012668542779456) (lf 3959808045) (lf 3959808045)) (node (lf 7896134315035445444742) (lf 1117002670025932840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 130851279847436) (lf 136904835915977) (lf 136904835915977)) (lf 3408169))) (node (node (node (lf 1188972293469052934) (lf 3309935) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482805) (lf 1116987275252531244) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1117010368754810966) (lf 16443416773) (lf 16443416773)) (node (lf 2023635) (lf 13288210502) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 139647641542782) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026797) (lf 8486340027006813945880) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 1466448) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727732019261) (lf 1071965570347958342) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1335331) (lf 864785695783780396) (lf 1335331) (lf 1335331)) (node (lf 70922862567473) (lf 9298113862040845713436) (lf 70922862567473) (lf 70922862567473)) (node (lf 13134604255219359170628) (lf 8191047997842755108872) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304358772929)) (node (node (lf 59927477755949) (lf 963886881576763476) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 9297996777246626889772) (lf 745539) (lf 745539)) (node (lf 16040960235) (lf 8117459182130410602508) (lf 16040960235) (lf 16040960235)) (lf 3506485))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 1515687) (lf 109963646206010) (lf 1515687) (lf 1515687)) (node (lf 5839167513) (lf 9150612004428334268512) (lf 5839167513) (lf 5839167513)) (node (lf 7852564533) (lf 130856648556636) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738724379) (lf 1144021517937393688) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 8264852999531353325596) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862871) (lf 15838666860) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 1153052355081388112) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125356406538402) (lf 1008913530592428078) (lf 125356406538402) (lf 125356406538402)) (node (lf 1153027620231151792) (lf 9150341752166807830558) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731273482311) (lf 8117360100739585015816) (lf 57731273482311) (lf 57731273482311)) (lf 3514795)) (node (node (lf 4228259887) (lf 1144037459983581280) (lf 4228259887) (lf 4228259887)) (node (lf 1794187) (lf 9371954890327439704108) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 9445795892225754628108) (lf 139104127639725) (lf 139104127639725)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 1369121227842879528) (lf 810733704497758236) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14966972615) (lf 8265006135112823734324) (lf 14966972615) (lf 14966972615)) (node (lf 17114718383) (lf 9445723842328297963546) (lf 17114718383) (lf 17114718383))) (node (node (lf 11812348040) (lf 107213659177000) (lf 11812348040) (lf 11812348040)) (node (lf 8120705081) (lf 1008923973939626070) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 9396215820) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8560181059691454447664) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569869) (lf 878297595452440606) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 9150359765465805717532) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510338129) (lf 1112511166905303108) (lf 6510338129) (lf 6510338129)) (lf 141304358887647)) (node (node (lf 10920940892388331929608) (lf 1135014320964337722) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1026937276964839618) (lf 900815594260381736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 57731273498665) (lf 84671790792716) (lf 57731273498665) (lf 57731273498665)) (lf 3490073))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 12953460905) (lf 109962438246440) (lf 12953460905) (lf 12953460905)) (node (lf 14698602707) (lf 9298194943326812946490) (lf 14698602707) (lf 14698602707)) (node (lf 140753462165680) (lf 127555966140476) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14295670941) (lf 116561319952468) (lf 14295670941) (lf 14295670941)) (node (lf 94905178124558541550665754) (lf 6641539518842936737816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 12013928496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980599019) (lf 1044942872669454404) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 963877533915988008) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 9297996768450533867548) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (lf 70926620958785)) (node (node (lf 1342130966160048162) (lf 116561655914580) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128106595147973) (lf 8486511172588747358248) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241449) (lf 8117360102938608271372) (lf 15638241449) (lf 15638241449)) (lf 3162411))) (node (node (node (lf 110511187370119) (lf 3473779) (lf 110511187370119) (lf 110511187370119)) (node (lf 1387172460663054386) (lf 864786795630952494) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6376054855) (lf 1144037464077221984) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 129755660517446) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 878296495538143256) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504349) (lf 1008916277895102488) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 14765416540) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889361469) (lf 8781641079862801956934) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 11611218083) (lf 1008900880973979692) (lf 11611218083) (lf 11611218083)) (node (lf 11806492703664705601592) (lf 8486511165991677591580) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681093) (lf 103363220307976) (lf 130307497681093) (lf 130307497681093)) (lf 17249050849)) (node (node (lf 11879686285) (lf 1135023667417153620) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 9150449846254446313516) (lf 1695949) (lf 1695949)) (node (lf 16846282987) (lf 990868890010124300) (lf 16846282987) (lf 16846282987)) (lf 3424567))) (node (node (node (lf 1206988891270258692) (lf 3539325) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466535) (lf 1135009370343440442) (lf 1466535) (lf 1466535)) (node (lf 8120967253) (lf 9372081019704308629600) (lf 8120967253) (lf 8120967253)) (node (lf 16712114389) (lf 130856782774366) (lf 16712114389) (lf 16712114389))) (node (node (lf 10404369013426366930962) (lf 878304192388087836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472891) (lf 6420223628153316507676) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612375) (lf 15972884590) (lf 140202699612375) (lf 140202699612375)) (lf 141304224522429)) (node (node (lf 3154452519) (lf 1135014320159031342) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 900815593589293086) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 8117414143935113560072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 7449485359) (lf 1135032463510175844) (lf 7449485359) (lf 7449485359)) (node (lf 15906480325) (lf 8264979110216524578862) (lf 15906480325) (lf 15906480325)) (node (lf 16980484301) (lf 108861986488346) (lf 16980484301) (lf 16980484301)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 1135043454868357240) (lf 7449600047) (lf 7449600047)) (node (lf 1062970472097415308) (lf 1117002670428586030) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 129752707727386) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1368215) (lf 1135012668878323776) (lf 1368215) (lf 1368215)) (node (lf 1549291054145634328) (lf 12013600776) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 130857722298476) (lf 16443547861) (lf 16443547861))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 8412471988117571960860) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699514015) (lf 1112496871911751728) (lf 140202699514015) (lf 140202699514015)) (lf 9445872513900345131228)) (node (node (lf 11342766215) (lf 1026927929504596020) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 8486340030305348829214) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 8117459179931387346952) (lf 131407277777095) (lf 131407277777095)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3195229) (lf 1597579) (lf 1597579)) (node (lf 106114751783081) (lf 963856091828633628) (lf 106114751783081) (lf 106114751783081)) (node (lf 22549241934) (lf 9298023806540972556346) (lf 22549241934) (lf 22549241934)) (node (lf 16040960177) (lf 120958090969136) (lf 16040960177) (lf 16040960177))) (node (node (lf 1728659) (lf 107214061830190) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 1135030261064368224) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1112511163147206668) (lf 14698569883) (lf 14698569883)) (node (lf 9445854497302812360888) (lf 8707746011679214305340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361549) (lf 1008893184392585246) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808193998979228) (lf 8264925057125391384604) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010313297) (lf 108863664291910) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 12416589993) (lf 963877535526600768) (lf 12416589993) (lf 12416589993)) (node (lf 118211393167559) (lf 8486340035802906968104) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598295080) (lf 107761535320076) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3326235))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 483379) (lf 810742500590780460) (lf 483379) (lf 483379)) (node (lf 6241820741) (lf 9298167925027583557696) (lf 6241820741) (lf 6241820741)) (node (lf 111830139851395718072385586) (lf 13153992772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116560313417880) (lf 125353990381668) (lf 116560313417880) (lf 116560313417880)) (node (lf 855787295844221082) (lf 6862972505321892069400) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928845) (lf 13153894451) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114816699) (lf 8781641078763290329156) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218076311) (lf 1035935127954047016) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1035937875927810076) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 8117197971152999383048) (lf 59930162520133) (lf 59930162520133)) (lf 17249067261)) (node (node (lf 4094042157) (lf 126457260564582) (lf 4094042157) (lf 4094042157)) (node (lf 110514207752328) (lf 9372080988917983051816) (lf 110514207752328) (lf 110514207752328)) (node (lf 15638012073) (lf 8560136003903971360780) (lf 15638012073) (lf 15638012073)) (lf 3211569))) (node (node (node (lf 756688309946753158) (lf 3424633) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16443220149) (lf 1144009972528431150) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951430) (lf 1144050658216755320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 15570108496) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410057) (lf 109964250251288) (lf 3825410057) (lf 3825410057)) (node (lf 35738221977645) (lf 9150539907251877609496) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 14899142750) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 9445777909713082318918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369412771) (lf 1116999921515298860) (lf 15369412771) (lf 15369412771)) (node (lf 141300197744817) (lf 9150611967044938924060) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 122054918258696) (lf 15638241477) (lf 15638241477)) (lf 141303956119745)) (node (node (lf 12684992653) (lf 1144031966183538774) (lf 12684992653) (lf 12684992653)) (node (lf 1695939) (lf 1008916279237279788) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 8707854071681992327180) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440955)))) (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (node (lf 130854635831471) (lf 1144052853146370172) (lf 130854635831471) (lf 130854635831471)) (node (lf 663631) (lf 9298167915131978907694) (lf 663631) (lf 663631)) (node (lf 13503516619794991923246) (lf 8781442897289941483546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 148439304617990) (lf 83572548526104) (lf 148439304617990) (lf 148439304617990)) (node (lf 1515577) (lf 126457260146790) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 846775145363636232) (lf 8255152219) (lf 8255152219)) (node (lf 991351) (lf 7305793455477668479024) (lf 991351) (lf 991351))) (node (node (lf 8043618172539944263818) (lf 1035913685531148316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 6420241642551826022428) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161129118) (lf 891816092325429308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9335178535360133824700)) (node (node (lf 15503515783) (lf 109964250529850) (lf 15503515783) (lf 15503515783)) (node (lf 1459221259480481796) (lf 9150611968144450551838) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266394310) (lf 9445624753240890982408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162383))) (node (node (node (lf 873787397950750854) (lf 3514795) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12953460911) (lf 1116978479159509020) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1144024268998164538) (lf 5839167571) (lf 5839167571)) (node (lf 17248919785) (lf 130853695766576) (lf 17248919785) (lf 17248919785))) (node (node (lf 14295441555) (lf 102264246198330) (lf 14295441555) (lf 14295441555)) (node (lf 12953526425) (lf 1135043455203901560) (lf 12953526425) (lf 12953526425)) (node (lf 68725718605909) (lf 1153057303689166860) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 8707908141265799938108) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 1144021518340046878) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 7084387479601361141788) (lf 4362592287) (lf 4362592287)) (node (lf 15101313244) (lf 127555362160720) (lf 15101313244) (lf 15101313244)) (lf 70927023841345)) (node (node (lf 15637749897) (lf 1035935129564659776) (lf 15637749897) (lf 15637749897)) (node (lf 127007083520135) (lf 1008916278968844328) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016103) (lf 122055186694156) (lf 16712016103) (lf 16712016103)) (lf 3440927))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 1008900884195442732) (lf 1532083) (lf 1532083)) (node (lf 134705007206597) (lf 1135023667752697940) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 129755526299716) (lf 2007251) (lf 2007251))) (node (node (lf 5838675991) (lf 136352529252472) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 900822190256504856) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 13289021510) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 990900775847329862) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 1144021519011135528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 8412670146501176623132) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 9445363544462503018504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304358969537)) (node (node (lf 7315365933) (lf 138551888470140) (lf 7315365933) (lf 7315365933)) (node (lf 127556839309448) (lf 8264952087519248678956) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 8707745985290935238668) (lf 7449976939) (lf 7449976939)) (lf 3391797))) (node (node (node (lf 900812294652559497) (lf 3187075) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93696104730989123072213014) (lf 1008905282241953844) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 8412724221582542372950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 122060555403356) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640520) (lf 1035935126880305176) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311917) (lf 8486511163792654336024) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025195735) (lf 16577790056) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768237) (lf 1153043558988234832) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15369412781) (lf 109962840858670) (lf 15369412781) (lf 15369412781)) (node (lf 869299194305118384) (lf 9298275991627431346204) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547845) (lf 140746616209416) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 1062952877965025420) (lf 1117015865977405536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794243) (lf 9371909854331165917228) (lf 1794243) (lf 1794243)) (node (lf 1639378441399468076) (lf 9445732841830971326476) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 35737416622125) (lf 756690508969213980) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 8486340042399976734772) (lf 7449862223) (lf 7449862223)) (node (lf 17114718439) (lf 8191237158922709663770) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731932296) (lf 86871083409438) (lf 9731932296) (lf 9731932296)) (node (lf 8120639541) (lf 1008922874427998292) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 1153057303420731400) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 891809488611885104) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100905971885) (lf 8264916049926136627228) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338141) (lf 891820490371940420) (lf 6510338141) (lf 6510338141)) (lf 115457138711704186634747966)) (node (node (lf 57727649128457) (lf 1035935129162006586) (lf 57727649128457) (lf 57727649128457)) (node (lf 954875284611965122) (lf 8264916056523206393896) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9076870067985174806694) (lf 8781713103371979554824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 1144001176435408926) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 9150593969139103825978) (lf 14430150867) (lf 14430150867)) (node (lf 140753462198504) (lf 12617121852) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 12147990681) (lf 13422952587) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 6862891440528599253016) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 16577151002) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833435) (lf 8781541999571487998020) (lf 8523833435) (lf 8523833435))) (node (node (lf 14832607389) (lf 878307491728326696) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 8412553052910864777244) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 1112516666208354398) (lf 6913040483) (lf 6913040483)) (lf 70926889590881)) (node (node (lf 7181033517) (lf 1135014321366990912) (lf 7181033517) (lf 7181033517)) (node (lf 8486430125394151096454) (lf 1135017068535447592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 140746884644876) (lf 128108608430249) (lf 128108608430249)) (lf 3424553))) (node (node (node (lf 1188972293469052932) (lf 3482023) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387141674337476658) (lf 1135001673762045996) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1098999269653364932) (lf 1144031966519083094) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 120959567364166) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 139651064135806) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 9150422813661565763608) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 974928) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889558125) (lf 1153030364848586822) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 319523) (lf 878307491996762156) (lf 319523) (lf 319523)) (node (lf 70922862534705) (lf 8265105201110486532124) (lf 70922862534705) (lf 70922862534705)) (node (lf 13134604257418583777348) (lf 8559982879317617229832) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 17249050873)) (node (node (lf 59926672416781) (lf 1008922877850550356) (lf 59926672416781) (lf 59926672416781)) (node (lf 876611) (lf 900825490133614636) (lf 876611) (lf 876611)) (node (lf 15906726115) (lf 8560181039900245147660) (lf 15906726115) (lf 15906726115)) (lf 3522869))) (node (node (node (lf 147336437276676) (lf 3416479) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515671) (lf 1008908580776837178) (lf 1515671) (lf 1515671)) (node (lf 8120967255) (lf 9150621011627589025888) (lf 8120967255) (lf 8120967255)) (node (lf 7852433461) (lf 140752253354076) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738740763) (lf 756690508633669660) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557187765) (lf 9150296715071022415900) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025162911) (lf 16577822828) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 9445732885811436437596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125356406571170) (lf 1026927929101942830) (lf 125356406571170) (lf 125356406571170)) (node (lf 1153027620231119024) (lf 7895981169550786134046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029942616135) (lf 8707655911099364409352) (lf 61029942616135) (lf 61029942616135)) (lf 3547567)) (node (node (lf 401455) (lf 1144037463741677664) (lf 401455) (lf 401455)) (node (lf 1925259) (lf 8486529189186280128556) (lf 1925259) (lf 1925259)) (node (lf 16980484325) (lf 96767358402586) (lf 16980484325) (lf 16980484325)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 1369129474381430828) (lf 837755302262030364) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 103365904662576) (lf 16040714415) (lf 16040714415))) (node (node (lf 96766755176584) (lf 94567664803884) (lf 96766755176584) (lf 96766755176584)) (node (lf 3825541145) (lf 1144031962760986710) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 16577036300) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8781650074967428808752) (lf 2039929) (lf 2039929))) (node (node (lf 1279055281468424204) (lf 837756401438113822) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9298023808194401697964) (lf 9297933718055750565916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838175) (lf 1044942877702815812) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 10920940896786378440712) (lf 1144021520219095098) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 8264925063722461151272) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8191048000041778364428) (lf 66527500754985) (lf 66527500754985)) (lf 3162395))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 11879653521) (lf 1008898685172187176) (lf 11879653521) (lf 11879653521)) (node (lf 14430134419) (lf 9298276008120105762874) (lf 14430134419) (lf 14430134419)) (node (lf 140753327947952) (lf 129754989428796) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 98966516727954) (lf 117660831580246) (lf 98966516727954) (lf 98966516727954)) (node (lf 105016045559963) (lf 6862900447727854010392) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492374438441861148) (lf 11812134960) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599003) (lf 1071964470836330564) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080595991) (lf 1008898684836642856) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 9371783744745506291740) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 76974940848136) (lf 15504007331) (lf 15504007331)) (lf 14167680482238421467232)) (node (node (lf 1342130966965370924) (lf 117661167542358) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 9150593959243499175976) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 8707655913298387664908) (lf 136904835899593) (lf 136904835899593)) (lf 3195179))) (node (node (node (lf 92919001391241) (lf 3539315) (lf 92919001391241) (lf 92919001391241)) (node (lf 12685090997) (lf 109962840899630) (lf 12685090997) (lf 12685090997)) (node (lf 52232641470535) (lf 1035953272043389028) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 130855172161606) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860085) (lf 1117002668952191000) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 14764925020) (lf 1826911) (lf 1826911)) (node (lf 68727329366109) (lf 9445723866517553774662) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12148088995) (lf 1008913530458210348) (lf 12148088995) (lf 12148088995)) (node (lf 11806492703664705601584) (lf 9150593952646429409308) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15906676963) (lf 107761266884616) (lf 15906676963) (lf 15906676963)) (lf 17249050817)) (node (node (lf 15906250925) (lf 1008923977362178134) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 9298023798844391161900) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 999876089399083020) (lf 1941613) (lf 1941613)) (lf 3473719))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466519) (lf 109964048859200) (lf 1466519) (lf 1466519)) (node (lf 6510256153) (lf 630578718045208584) (lf 6510256153) (lf 6510256153)) (node (lf 16712114357) (lf 140752387571806) (lf 16712114357) (lf 16712114357))) (node (node (lf 10404369013426501148690) (lf 878307490923020316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916399665325) (lf 6862945485923151052828) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245099679) (lf 16577839214) (lf 122610245099679) (lf 122610245099679)) (lf 139104664527069)) (node (node (lf 6912548903) (lf 1144021519413788718) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 6862999530218191224862) (lf 581699) (lf 581699)) (node (lf 108203214755541699262988326) (lf 8560136001704948105224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227913)) (node (node (lf 385063) (lf 1144039662764933220) (lf 385063) (lf 385063)) (node (lf 13758931085) (lf 8486340039101441851438) (lf 13758931085) (lf 13758931085)) (node (lf 16980484269) (lf 10335420442) (lf 16980484269) (lf 16980484269)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 104465417232550) (lf 1135043458626453624) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465223) (lf 1144024268192858158) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 130852219371546) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707914) (lf 3211649) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2023591) (lf 1144019868133081152) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 9127780360) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 140753327095916) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073901723) (lf 963877533110681628) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138605) (lf 8486258964412544385052) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161194702) (lf 882808885621522483) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345131196)) (node (node (lf 15503532199) (lf 1116999922052169780) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 9150422816960100646942) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 8560181037701221892104) (lf 128108608413863) (lf 128108608413863)) (lf 3260685))) (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 97318524493969) (lf 1008892088102420508) (lf 97318524493969) (lf 97318524493969)) (node (lf 184724396580942) (lf 963880283903017018) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936169) (lf 122057602613296) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161207443) (lf 98965711314996) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1144037460319125600) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 1112516660705427468) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 8781532987974186729532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861595) (lf 1116999920575774750) (lf 12684861595) (lf 12684861595)) (node (lf 1564735) (lf 9297942725255005323292) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 135802974240838) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 11879653513) (lf 1008911878976176192) (lf 11879653513) (lf 11879653513)) (node (lf 127007486189767) (lf 9297996775047603634216) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 108861046964236) (lf 15638257893) (lf 15638257893)) (lf 3375389))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 837764098355052588) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 9371954901322555981888) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 120959433146436) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 125357412974692) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 6862999526919656341528) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218709) (lf 13154803780) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 8560289157077627813956) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592731) (lf 1116985075893731368) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 1117002669220626460) (lf 17114325179) (lf 17114325179)) (node (lf 64328745951333) (lf 8190984947447971807240) (lf 64328745951333) (lf 64328745951333)) (lf 141304359002337)) (node (node (lf 3288702989) (lf 136352864755832) (lf 3288702989) (lf 3288702989)) (node (lf 1044945627757707400) (lf 8264925065921484406828) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835670185) (lf 7305793435686459179020) (lf 136904835670185) (lf 136904835670185)) (lf 3309873))) (node (node (node (lf 900803498022609030) (lf 3449251) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443220149) (lf 837768496401563700) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951382) (lf 8265105231896812109908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 15838576720) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218440) (lf 954870333587488792) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738221977629) (lf 8265105198911463276568) (lf 35738221977629) (lf 35738221977629)) (node (lf 52232909938719) (lf 15570108467) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792889672658288700) (lf 999920069864292432) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12148121769) (lf 1135014320024813612) (lf 12148121769) (lf 12148121769)) (node (lf 106115557171377) (lf 9298185919634883772444) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 127552476479496) (lf 134706081079493) (lf 134706081079493)) (lf 17248821441)) (node (node (lf 15906349229) (lf 1026943873429831776) (lf 15906349229) (lf 15906349229)) (node (lf 1794255) (lf 1035937877001551916) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 9445723834631716569100) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3506491)))) (node (node (node (node (lf 548871) (lf 3260747) (lf 548871) (lf 548871)) (node (lf 1071961176731410598) (lf 1144052856904466556) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989319) (lf 9371954891426951331886) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 7231970438291049119770) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 148439304618014) (lf 107212585435160) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362543157) (lf 136352864796792) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 1112497968739041288) (lf 6241869851) (lf 6241869851)) (node (lf 1040503) (lf 882802289357127728) (lf 1040503) (lf 1040503))) (node (node (lf 8043618171440365453450) (lf 1035935127148740636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 6862963500321660567580) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918370892693662) (lf 1044938474622779443) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872510601273245884)) (node (node (lf 8486285992611741450374) (lf 963877535123947578) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 9150620975343705309214) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 8191345235418162102280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211535))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 11879702673) (lf 1134992877669023772) (lf 11879702673) (lf 11879702673)) (node (lf 6107603027) (lf 8265105217603160948794) (lf 6107603027) (lf 6107603027)) (node (lf 15906709681) (lf 140749300564016) (lf 15906709681) (lf 15906709681))) (node (node (lf 12147990675) (lf 107214867136570) (lf 12147990675) (lf 12147990675)) (node (lf 16711688377) (lf 1144050654458658936) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 10335182874) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849851) (lf 891820483728162884) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730843) (lf 878296496611885096) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 900822190524940316) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 135805256138832) (lf 140752589668572) (lf 140752589668572)) (lf 70927023808609)) (node (node (lf 128104984289417) (lf 1116998270033264704) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023044231) (lf 1026930677478359080) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257865) (lf 127552744914956) (lf 15638257865) (lf 15638257865)) (lf 3490079))) (node (node (node (lf 1188963496369373188) (lf 3211631) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466531) (lf 1026915282704957484) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 1144030867007455316) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 130855037943876) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 138548129915004) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 7896044216647034552344) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 16577511494) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607277) (lf 999907975236288582) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 122058542669978) (lf 878297596391964716) (lf 122058542669978) (lf 122058542669978)) (node (lf 9371810785588751483038) (lf 8486457122796149047324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418583777378) (lf 84671522357256) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 17249067233)) (node (node (lf 7315234829) (lf 139651399639166) (lf 7315234829) (lf 7315234829)) (node (lf 745551) (lf 9297969755648862617644) (lf 745551) (lf 745551)) (node (lf 893035) (lf 8781532961585907662860) (lf 893035) (lf 893035)) (lf 3424565))) (node (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 1515699) (lf 1135006071808557108) (lf 1515699) (lf 1515699)) (node (lf 6510272597) (lf 9150593984532266614870) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 127558113624156) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 9150593950447406153752) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862875) (lf 15838576691) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 1071984262045827152) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 98967590600866) (lf 109964250431534) (lf 98967590600866) (lf 98967590600866)) (node (lf 9445602264933595545776) (lf 6862945487022662680606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229124) (lf 7231916385199915925512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3318163)) (node (node (lf 1433647) (lf 1135030260728823904) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9150593961442522431532) (lf 1925315) (lf 1925315)) (node (lf 16980484331) (lf 9445777877827245113356) (lf 16980484331) (lf 16980484331)) (lf 3522881)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35737416622121) (lf 774704907478728732) (lf 35737416622121) (lf 35737416622121)) (node (lf 778319) (lf 9150422829054728552500) (lf 778319) (lf 778319)) (node (lf 16040911023) (lf 990876586591518746) (lf 16040911023) (lf 16040911023))) (node (node (lf 96766755176584) (lf 107212988088350) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362543145) (lf 1035944472192270420) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 9395658764) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 8117459201921619902512) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971869) (lf 8412490002516081475612) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051153) (lf 1112497972765573188) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634616894)) (node (node (lf 10920724719606218145800) (lf 1116994971498381370) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1026932878649893058) (lf 8412490009113151242280) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 9445795890026731372552) (lf 1908841) (lf 1908841)) (lf 3326223))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 11879686289) (lf 774711504548495400) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 9298167921729048674362) (lf 14698586323) (lf 14698586323)) (node (lf 130857723297968) (lf 120958896275516) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14295474329) (lf 13423370384) (lf 14295474329) (lf 14295474329)) (node (lf 1531963) (lf 7895909108658213191704) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 882803943590625306) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 9445624786226239815748) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730829) (lf 109964250382376) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 8486340029205837201436) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 1112518865231642718) (lf 15504023779) (lf 15504023779)) (lf 70926889590849)) (node (node (lf 7181131821) (lf 1144019867797536832) (lf 7181131821) (lf 7181131821)) (node (lf 8486466154191170060422) (lf 1144024267790204968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 7231916387398939181068) (lf 16712016101) (lf 16712016101)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 3359091) (lf 84122371432583) (lf 84122371432583)) (node (lf 11363716799950966136882) (lf 810743600102408238) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 1117015866312949856) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 122059079008326) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 878287699444989976) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 9297996766251510611992) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 2023504) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492573) (lf 8560280150977884684358) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1368227) (lf 109964250415148) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 9150548916650155622428) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 128108474425541) (lf 8707556831907562078216) (lf 128108474425541) (lf 128108474425541)) (lf 141304224751841)) (node (node (lf 59927477723149) (lf 1035944475614822484) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 8265006130714777223212) (lf 876635) (lf 876635)) (node (lf 16846266603) (lf 8781541968785162420236) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 147337511018500) (lf 3441021) (lf 147337511018500) (lf 147337511018500)) (node (lf 2023609) (lf 1026922979286351930) (lf 2023609) (lf 2023609)) (node (lf 6510272537) (lf 9298276029010826690656) (lf 6510272537) (lf 6510272537)) (node (lf 16980582645) (lf 127558247841886) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404368998033204142098) (lf 878294296783290396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187757) (lf 9371657643955939688476) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862863) (lf 15972810803) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719085)) (node (node (lf 125356406571176) (lf 1035935128356700206) (lf 125356406571176) (lf 125356406571176)) (node (lf 1153027620096901296) (lf 8264916051025648255006) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365639) (lf 8781442887394336833544) (lf 61029808365639) (lf 61029808365639)) (lf 3383707)) (node (node (lf 7449485359) (lf 1035953271707844708) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226382986) (lf 9150611975841031946284) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906676941) (lf 103364428267546) (lf 15906676941) (lf 15906676941)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3227993) (lf 1597575) (lf 1597575)) (node (lf 1369129474381414440) (lf 864776900026302492) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040845519) (lf 1144024268595511348) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 107763951239216) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10109185075051814371347) (lf 94567664214060) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8120639529) (lf 1026943870007279712) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 1112492471449255948) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 7305793462074738245692) (lf 8658034793) (lf 8658034793))) (node (node (lf 1279072873654468620) (lf 878304192522305566) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9298023808194401697948) (lf 9371720694350722990108) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329681) (lf 1112516664463523908) (lf 70925010329681) (lf 70925010329681)) (lf 140203773386943)) (node (node (lf 10920940896786848227336) (lf 109964048818240) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 56630687948871) (lf 6862999535715749363752) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 9445426597056309575692) (lf 66527500738601) (lf 66527500738601)) (lf 3195163))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 1035920282936459304) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1008916280579457088) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 130854501072956) (lf 958563) (lf 958563))) (node (node (lf 116558702772370) (lf 123154967126112) (lf 116558702772370) (lf 116558702772370)) (node (lf 138001528627387) (lf 7895918115857467949080) (lf 138001528627387) (lf 138001528627387)) (node (lf 12839492372788973043740) (lf 16577331248) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 8191345268403510935620) (lf 16980598971) (lf 16980598971))) (node (node (lf 4228112411) (lf 1008913530189774888) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 9298023790048298139676) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 6493884492663606050824) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14167680482238421270592)) (node (node (lf 1342130966965354530) (lf 123158724870211) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128106595147913) (lf 9298167911833444024360) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 7231970430594467725324) (lf 136904835899561) (lf 136904835899561)) (lf 3309867))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (node (lf 12685090997) (lf 1008901983707070510) (lf 12685090997) (lf 12685090997)) (node (lf 122609976631495) (lf 1117018065336205412) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 140750776959046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 837753102903230488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064438813) (lf 1144024266716463128) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 16577691740) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727329366077) (lf 8560289158177139441734) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369314467) (lf 1026927928967725100) (lf 15369314467) (lf 15369314467)) (node (lf 11806492703664705568816) (lf 9298167905236374257692) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15369789637) (lf 108860778528776) (lf 15369789637) (lf 15369789637)) (lf 141304224555201)) (node (node (lf 103915728511117) (lf 1035945575126450262) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 9371810775139363586092) (lf 1794253) (lf 1794253)) (node (lf 68726792478821) (lf 1152998479011381260) (lf 68726792478821) (lf 68726792478821)) (lf 3506487))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564839) (lf 1008911879311720512) (lf 1564839) (lf 1564839)) (node (lf 8120868889) (lf 630578722608611336) (lf 8120868889) (lf 8120868889)) (node (lf 16980549861) (lf 129757942218856) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008792731) (lf 109961632899100) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399665309) (lf 900812294920142876) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 17181335680) (lf 140202699612319) (lf 140202699612319)) (lf 139104664527037)) (node (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 108203214782563297027211302) (lf 8781496930589865377800) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326217)) (node (node (lf 516143) (lf 1117019164512288870) (lf 516143) (lf 516143)) (node (lf 15906611405) (lf 9150422825756193669166) (lf 15906611405) (lf 15906611405)) (node (lf 15906480301) (lf 120956614574106) (lf 15906480301) (lf 15906480301)) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 1071961176731410598) (lf 1144050654123114616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376005711) (lf 8486511175887282241582) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 7231916395095520575514) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 148437157003270) (lf 3309953) (lf 148437157003270) (lf 148437157003270)) (node (lf 2023575) (lf 123158725263456) (lf 2023575) (lf 2023575)) (node (lf 6376104027) (lf 16577003528) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 140753461313646) (lf 16443416757) (lf 16443416757))) (node (node (lf 6862900449933387776138) (lf 1008892087766876188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 9150341751067296202780) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 882808889044140092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513900345000124)) (node (node (lf 15503515811) (lf 1135014320561684532) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 8412724190796216795166) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143526599) (lf 8707754990291166740488) (lf 131407143526599) (lf 131407143526599)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 11879702697) (lf 1026906486611935260) (lf 11879702697) (lf 11879702697)) (node (lf 184724396580942) (lf 1008916280176803898) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040927409) (lf 127555160834096) (lf 16040927409) (lf 16040927409))) (node (node (lf 10537345171) (lf 98965710725172) (lf 10537345171) (lf 10537345171)) (node (lf 16711622837) (lf 1117018061578109028) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1062947927746248716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1121531563521933496) (lf 9445615774628938547260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832345243) (lf 1135014319085289502) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 6862999529118679597084) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 120958292295760) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 15637815465) (lf 1008913531800387648) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 8265006128515753967656) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 9395896332) (lf 128108608659657) (lf 128108608659657)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 864785696119324716) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 1008922878186094676) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 122058944790596) (lf 2056437) (lf 2056437))) (node (node (lf 1677910035) (lf 126456924602470) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 7896017195049270280216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 13154312260) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 9445732872617296904260) (lf 16846119099) (lf 16846119099))) (node (node (lf 104464276209814) (lf 1116999921246863400) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819226783) (lf 1135017067730141212) (lf 12819226783) (lf 12819226783)) (node (lf 59930430971973) (lf 8559919828922833928200) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002305)) (node (node (lf 7315267629) (lf 136352865214584) (lf 7315267629) (lf 7315267629)) (node (lf 1044945627757707400) (lf 6862999537914772619308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150634525732254580904) (lf 8191237151226128269324) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326257))) (node (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 2007221) (lf 864790094165835828) (lf 2007221) (lf 2007221)) (node (lf 1108003719927611542) (lf 9150548947436481200212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 15972810832) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893321) (lf 963877532842246168) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 9150548914451132366872) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 15570722920) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852565098911132447113276) (lf 1153042459476590672) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369347241) (lf 1144021519279570988) (lf 15369347241) (lf 15369347241)) (node (lf 141300197728433) (lf 9150620974244193681436) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (lf 9482770506747171569856)) (node (node (lf 15906218125) (lf 1035951072684589152) (lf 15906218125) (lf 15906218125)) (node (lf 1925327) (lf 1117002670294368300) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 8560289126291302236172) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3350935)))) (node (node (node (node (lf 286739) (lf 3293515) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 702645114417414168) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 7084387492795500675124) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 7305793443383040573466) (lf 16040943847) (lf 16040943847))) (node (node (lf 97316510998665) (lf 85771571781660) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639465) (lf 138551888052348) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 1112510063367127048) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8560172052492199690288) (lf 974951) (lf 974951))) (node (node (lf 8043618172539877081226) (lf 1116978478823964700) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 900814493943431196) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371950412022486253726) (lf 1044938475629772860) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2089087)) (node (node (lf 1384489) (lf 1008908580441292858) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 7084324435803647606824) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 8707854069482969071624) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 963857191340261406) (lf 11879686313) (lf 11879686313)) (node (lf 5704933395) (lf 9150548933142830039098) (lf 5704933395) (lf 5704933395)) (node (lf 17248919729) (lf 107764756545596) (lf 17248919729) (lf 17248919729))) (node (node (lf 14295474323) (lf 105562781081664) (lf 14295474323) (lf 14295474323)) (node (lf 12416524441) (lf 1144052853481914492) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 12013748250) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 8117459212916736180292) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861581) (lf 878297596123529256) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 7822257242551085383708) (lf 4228341791) (lf 4228341791)) (node (lf 17181712606) (lf 140754065293392) (lf 17181712606) (lf 17181712606)) (lf 70927023808577)) (node (node (lf 8560118009301034123400) (lf 1116999922857476160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8486466157489772093634) (lf 1035937876733116456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257833) (lf 129751768203276) (lf 15638257833) (lf 15638257833)) (lf 3375401))) (node (node (node (lf 1188972292462395396) (lf 3285391) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466515) (lf 1035922481959714860) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 1008923977697722454) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 140750642741316) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 138551552508028) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 8264979098121896673304) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 655411) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019293) (lf 1044943972181082182) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122058542669974) (lf 878304193461829676) (lf 122058542669974) (lf 122058542669974)) (node (lf 1581121) (lf 9150539909450900865052) (lf 1581121) (lf 1581121)) (node (lf 13134568226422340206660) (lf 8117261021547782684680) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 17249067201)) (node (node (lf 33538393350157) (lf 139651400097918) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 7084387488397454164012) (lf 876623) (lf 876623)) (node (lf 909419) (lf 891789697402585100) (lf 909419) (lf 909419)) (lf 3473717))) (node (node (node (lf 1269899) (lf 3375485) (lf 1269899) (lf 1269899)) (node (lf 1564857) (lf 864793392700719162) (lf 1564857) (lf 1564857)) (node (lf 8120885333) (lf 9150621006130030886998) (lf 8120885333) (lf 8120885333)) (node (lf 7852564565) (lf 129757136912476) (lf 7852564565) (lf 7852564565))) (node (node (lf 32437673631771) (lf 1135014318682636312) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 7895918118056491204636) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025162959) (lf 15839158380) (lf 123710025162959) (lf 123710025162959)) (node (lf 139105067180253) (lf 1153051255569743952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125355869667490) (lf 963877534318641198) (lf 125355869667490) (lf 125355869667490)) (node (lf 1153027620231151800) (lf 8264898036627138740254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455)) (lf 3326211)) (node (node (lf 3288719399) (lf 1135030264486920288) (lf 3288719399) (lf 3288719399)) (node (lf 1925339) (lf 9298167914032467279916) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8781713105571002810380) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 35737416605737) (lf 783712106733486108) (lf 35737416605737) (lf 35737416605737)) (node (lf 909391) (lf 9297996781644673400884) (lf 909391) (lf 909391)) (node (lf 17114718415) (lf 8191345245313766752282) (lf 17114718415) (lf 17114718415))) (node (node (lf 11812348044) (lf 92368641548328) (lf 11812348044) (lf 11812348044)) (node (lf 4362543129) (lf 1135023663994601556) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 12013633548) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 8191246178216592326704) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 878296495940796446) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905906333) (lf 8486276978811053899804) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 107764152664132) (lf 70925010329693) (lf 70925010329693)) (lf 115457101795695841518534718)) (node (node (lf 10920940896786848227366) (lf 1116999922454822970) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1026937276696404162) (lf 6862972514117985091624) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500755045) (lf 9445804897225986129928) (lf 66527500755045) (lf 66527500755045)) (lf 3391763))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 106114751733905) (lf 837761899331797032) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916691) (lf 9150620990736868098106) (lf 14295916691) (lf 14295916691)) (node (lf 140753462198448) (lf 122058407919676) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 14295670937) (lf 116557897359444) (lf 14295670937) (lf 14295670937)) (node (lf 4094124059) (lf 8264843990133075312664) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441861204) (lf 11811577904) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114833147) (lf 990899676335702084) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873420) (lf 954870334661230632) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 9150422815860589019164) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 1153057309863182440) (lf 15772459235) (lf 15772459235)) (lf 70926889394241)) (node (node (lf 1342104577880981538) (lf 1144021520621748288) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8486466157489704943750) (lf 8265105207707556298792) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 7305703363693911605260) (lf 15638241481) (lf 15638241481)) (lf 3522857))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (node (lf 11363716799950966136882) (lf 837765197866680366) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839151175) (lf 1135030264822464608) (lf 5839151175) (lf 5839151175)) (node (lf 2056371) (lf 127556637229126) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 878294296514854936) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504365) (lf 963880281621315608) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 14764703795) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492541) (lf 8707854103567829532742) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1859747) (lf 1008900883859898412) (lf 1859747) (lf 1859747)) (node (lf 96718788228421268288241712) (lf 9371909845535072895004) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241507) (lf 96766150443016) (lf 15638241507) (lf 15638241507)) (lf 141304224751809)) (node (node (lf 12685025453) (lf 1117009268907638868) (lf 12685025453) (lf 12685025453)) (node (lf 1486246157188972610) (lf 8486367059599694495788) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16040943843) (lf 9445624755439914237964) (lf 16040943843) (lf 16040943843)) (lf 3408183))) (node (node (node (lf 147337511141389) (lf 3473789) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564851) (lf 1116994971833925690) (lf 1564851) (lf 1564851)) (node (lf 8120885273) (lf 9372063005305799114848) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 129757271130206) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426501156891) (lf 878300893853155356) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187741) (lf 6346436651858344083484) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862815) (lf 15973376110) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 1368103) (lf 1116999921649516590) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 9371720695450234617886) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7231970428395444469768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178761)) (node (node (lf 3288719399) (lf 1117018065000661092) (lf 3288719399) (lf 3288719399)) (node (lf 14832738501) (lf 6862999539014284247086) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 107762474844186) (lf 15906676909) (lf 15906676909)) (lf 3260741)))) (node (node (node (node (lf 1204363) (lf 3277145) (lf 1204363) (lf 1204363)) (node (lf 106114751783085) (lf 109961632940060) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580942) (lf 9298167918430513791028) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960233) (lf 108863462883376) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237139) (lf 107213927612460) (lf 1237139) (lf 1237139)) (node (lf 8120639513) (lf 1035951069262037088) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 1112497969007476748) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 8117450201319434911804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1279072875734867994) (lf 878307491057238046) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 9298023808194401632412) (lf 6862972507520915324956) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510321745) (lf 1062957276212330564) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106302)) (node (node (lf 11879653543) (lf 109964250579008) (lf 11879653543) (lf 11879653543)) (node (lf 12027664488512300269574) (lf 900822191330246696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361843598311524) (lf 96766418878476) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3277083))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 7084346957107568115856) (lf 1116985076229275688) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8043744303020015894674) (lf 1144024269400817728) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 140750105870396) (lf 1007715) (lf 1007715))) (node (node (lf 116560313385106) (lf 123154966773827) (lf 116560313385106) (lf 116560313385106)) (node (lf 138001394393243) (lf 6862945483724127797272) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 12617932860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816747) (lf 8560280149878373056580) (lf 17114816747) (lf 17114816747))) (node (node (lf 6375596059) (lf 1026913083346157608) (lf 6375596059) (lf 6375596059)) (node (lf 17114341567) (lf 963880281889751068) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 6936606350433440595976) (lf 1876069) (lf 1876069)) (lf 14167680482238152835136)) (node (node (lf 1342130966965370914) (lf 123158725681248) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 7305757406889440149516) (lf 16712016073) (lf 16712016073)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515701) (lf 1116988374764159022) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 1117019164847833190) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 14764703824) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 7896161310237346398232) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 14898937907) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 8781650087062056714310) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12148121763) (lf 1035935128222482476) (lf 12148121763) (lf 12148121763)) (node (lf 11806492703664571351088) (lf 9371954881531346681884) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 130307766132933) (lf 9127460872) (lf 130307766132933) (lf 130307766132933)) (lf 17249018081)) (node (node (lf 130304812916909) (lf 1117010368419266646) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 954873083708735532) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 8191345237617185357836) (lf 68726792478765) (lf 68726792478765)) (lf 3522871))) (node (node (node (lf 774704907479523466) (lf 3408255) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564823) (lf 1026926277821235264) (lf 1564823) (lf 1564823)) (node (lf 8120967193) (lf 1112466082901360648) (lf 8120967193) (lf 8120967193)) (node (lf 16980549845) (lf 130857453863016) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194837147) (lf 109964250284060) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021045) (lf 7822176177757792567324) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579599) (lf 17181892736) (lf 140202699579599) (lf 140202699579599)) (lf 139104664395965)) (node (node (lf 11342766243) (lf 109964250480692) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 9150395795362336374814) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 7305793433487435923464) (lf 131407277777123) (lf 131407277777123)) (lf 3178765)) (node (node (lf 909359) (lf 1135033563021803622) (lf 909359) (lf 909359)) (node (lf 14832738445) (lf 8265006131814288850990) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 122056126218266) (lf 139104127590605) (lf 139104127590605)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p29877 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3403b5011849e0934015500f8a3e39aa806c6cb0bcd3bce41487c48a37146c773cee71dd7146428f8ef29dcf146c77385131dd5146e28d85250a423b927bec37f1e120a241d983b502fe0fa420c802b087611927bcc3f7089a0e4a505c17b1de9211e41488468a1b0fec04245098a1a0f942844a038c2e18441fa49e981aa1192390c695068a3df217dc6950e410b0e12582fb0586057c4dac0a1005526c615881ae90fb092c43e49ad940626b44d88727136926b6397873514151e2e026878b10d61dda0a6c9ad029a3de44f4500b80de0522804cfa31191401e03a878110da1de402650058816400e03a90018f121f9c40d84229fff1e242e687e7102320441eb4ffd84c20c727fdc379006210841c48ff98fe620527fbc0311fdb01d42108fe78f121f9c40d4fc5854e02ea43ec34305851f8619f836c8d4b1a4c35247a58fc221f43d2811e9ea31a4c7a8477b90ba1dea7d2c8c90e6622f2354c693055a16fc3544f9d8d261aa2494cfc50eca3f040378df31c5a24a41b88fa11f3a0dcc19c8893114222ac07781b1111e0c2c44d4f9d9f8a3f047ce82ad1fce23327cec7d3067e3e747d288929f8b01b404b806f1be63f1409f8e251fda1f4c19f8fa580de37cc01088ab056e03bc70d888f06160c1c44d81b111423e940b64fc580de224c0a489291f8a3fb438c88a103fe38aa7f6c3f107d2142c7f685049feb1e347f9c86d10853cae3498f2a9fe30acc7954fef80ba02427f6c06f067a03640a34feb8b823f727f4c33f0e9e0dca7f3c8c90e4e23427f2c097111d3e8619d8fa08573090c07782b89fc7090c15c4fe1812e22ba7efc06f1fab09cc1378146925301bc7ea491b864e0cb448d87d3125121ee43e887a935b05344d64fdd8d260ac43514fdb891e04fc07a4fd984fe0dca3f9c86d0fe53f160378fc49faf21141c54fd5867a0dcc13981469fa71e6c3bf4fd186f23f260188fc900e53d462e28f509f9f03647e6c43308cd3f2e1bc80751f930e247e3c7890fce1fea7e2c347040a0a0c0a34fc3900221743c74fc180da025a3f6c7ed0fde21e23e6c8650f993efe43e87e09f7b0d1c1024fbb8476025a7dcc06f00da3ede6d5813f1b313ed62dc8f8a9f6716bc7d44fb185fe3dba7d7c1151a993eb634080c09f57084c4504fa9830a163a7d3c33b1f493dee34982b11ef53e960c0822304093e6e34985bd0d453d5e121832f01de1a2c14f80c91ead3e5e0c082049f1f19f47c74f4f85520cfc11c836c93e327c47a74f21832e09ac79087ae9eaf05041358f570f5527c67cb89f08fa70d147cd47738ee61f4a12bc24104ad3e8e4668735115d1ed642987b49f430dcc7cfc27104093e7603784f702913e6e0378f9984961b0c16549f1936a1ce44f8486390ca218a7cbc72d0e5e26927cac61904113e06037824b1f013e4e35b87049f231ed442988669f1f17cc38249ed8f9621820a6c14d13da1cd44d2414d8e661ce44d84149829209fc0a64f8d846a18ea7c5c67d0be615b432987029f130adc6ff4f878d021c1a7c2c7730fd93e0e29a856c9f030ce4161483990a620e242ac6930cf60a9c35147758eea21543214f7f8a6a163a3e5c8730f953df6361872083230a3c12081911e4609623eac7750faa09aa3d9c8650f6520d643e88349ef719d435147998cae0a223b8c7710f313c1e1258f06940f092c34a86c30cb9280e5018a070e5626b2783c6c31e0d3de639b8a029eef0c140b84f75839a17342f3420b8d6e1c7a104c20904fa082a7b9c15503193dc624d81088e1b092c162864f05111c2638686470e113dbe12586bd05913db634c80d1086611927b5c24b05852b963498ae486eb1a5c0c3853b0b190dc61ba826f06e13da6341856c9ecf2f543978bf09ecb1d4419f8720907f0abc0d7408180da02021b4c36906c60a223b6c76d107d3d8e03681e70802020a7b0cf411e86211642287f590ba1fd27afc2a9035e3d7613e836c9eb70ffc09880809eb30ab43544f5790ca1f621d9c37f07653d563498f509ea701b41fd80829ea30ac43544f4f940e27a439889ac95db1a6430883f5087213e4360846504fe1c82573c6470caa114a571c1d9010516460c2859095c32b845718ae708da2bb27a6c2b30d512b9615986a695c32b7c572846f15c12b7e239847915bd3d2e0c485350b193d2633b86a09e8f0364280834b08ca19543904f4584321e0443687c28f7321ac3dc4f4386f2151c017838a8ed701d43c1876b0fea0e2a7a0c5470bc93cfe3c28f3d909e209a3dec76d0f793cee24e865c8f7721b43dd4f39807a3cde0fc808a9e6b022c787cf0f0f753cce25083f49e631b7c2f44f2f806e013a796c5cf03ea06e2795c6750d493ca615583729e4f21cc42b47fd90d61ff2792c5cd0bc93c8e13587c91e4321f43ea4f1f834a019a78ec7b910d61dfa78dc03d01153c660d580668e8b0d2c35b87449e2f0f3c0dc4f158efe3c4e435878a8f3721ac3cd4f118f3a3c3e436878c9e1b211c41487869e1712bc33586e48e8b1a5427b87450e41029e053802a9e131a5c0c282889e0f0d141654f05868a1b0c1634f0382ba00aa780c3fb07293bfe15580ea9dfb06242c94efb830a16322d9c1850b660e9c2c74255851a090417182549df303442324c6f8d1e1a446374ef7864e0ca45fe4ef58a6615e20acc15900552b2614682971591) (ReplayFast.packedGroup 6 0x42f60f990bd0f1a022a85ec7bb0b9a07cc85e87dca1e742ac1c54f3583e63cd484950f18fb22102877d0e9037143b684c8062a1d7076403f50e98f7e2042873c3fb0101439601a8f368aaf055c2ab50e3905e20da870c77f00ed437e2218388a1bb055401540f7891a03da86dc4490cb943661ea84baa1af15742b5865ca1ab07fc428860aa1a7010c1dd8066a1a315cc1d050cf8c1643364288802a19700d402650c9856a06f2863c0a1021143160168072a09b0fdc82650c380620e22860c45915d942fe2e687d8a17b004c0dc50bb806a022285cc1d3204915fe20d83b08aaf155c2bf853ca16f00d485ac1ff011542ce01a808aa163028405e509780ea000404550938b9a419e0f981baa0a706ac03450438b9607e477a808b011a139c00687d8a07b1b0c1a282c4a07707e478d502b827e3f6c00480889fe3009405d4ef58b9607e43064edf8b060eca576c03d073d2b8e01a877f1e26022a56fc08b001606e2505c3f71d4d221e0f98f1a90e707cc0454871805a425a436c61715d921ae327906690cb1014849485d880a108a42dc37920a5216620e903c90af1a3c505485380da2b8a427c47f15bd212e3478ef48af71a3c2bd45778d1e15da2bec68f0af915e6347857887130de41c4438786f20e1a1c5c37907151a7e345869e8e2b1a3438a47178d1a1c5a389c68d0e250e861bd83a084a709041294259848209621cfc37b073d20ae125903a8fdf410c2028ede8fcf107481547b78fde1eda3cbc8650f2d00563f380148f7f1f9c3df47a38fce1e8a3cac7e70f291f7643687dc8f5320ac3d4483190a620c2417c87310ad0276439809c905321cc438481f90e620ba40ec829110d203e427881e8ed321743b4480d90ba2072400c85d10011f6643587d8901721ac425464390b6190a404c8590c850f5e40683d6900f202c1eb47dd90120f5a3edc80f07ad1f6640383d684d71f7413547d78fb609aa3cbc7d904d51dbe3eb826a813b1e5c04e40158ede00523b4c76900293c6e2088f1a9f671a4c7f8450d80da1432354c7610d513ea634b8fa89f371a5c7d949e9887627a2105c69504150ac61588f9a9eff1a5c7bf4f4f8e9e3d3a7b2c6951ec93d1e34a8f469e9b1a4c7a64f498d263d227acc6931eb13d2e34b8f4a8b231a5c2c8410b80de042a083c06f020d0436037810c821f01bc08743b786fe0eda1d7c37f075d2b2614c8ac88597092c16542c984960b2238fc6950e3d04260378108887f0e0421f408580da021203fc06d00fd1a9e34986a68d471a4c35146a18d261a821c9c37d07251c8e34a87228b1f1a5c2c74efd8d2e3bf22c9c6970b25162e34b858a84ab19c412a4efb8d2e3bea2c6c6970b190ed61bf83b487630dfc1d8453d870614f21cbc37d072d16ce34c85b2810701b40414ef98d323be2231c69908c511ae34c846a88cb1a6423244698d3211a21ccc37d0731246e195891a98df1a2c6374f0186fa3c02857c44109a142b612f80baa1571fcc3bc439987ee112c2b58398a153106c1fa508589324212853c1a500c5429622c83d7073e202443687fea1470f641f284d090a320a442850a187ee0e561be83c90729427e388860c9ef30df47bc478190da1e0284ec03d06f61de43c687ff009a013c044808b073e032c1998179212d1e063c0909aa13300fc84c509b839a01d27bcc3c91ef142660208288a12f4064026829b1e41425642285e4a11f00c48475093805a423a848c37d1ef11df63f3877ca11f4004039508d8cfa1c12845c6df0975422601b90189e4f09ac3218f270fad421e15580baa10b125c32e5083801e03e23b5c0310ed5410e821840d081e3ba2840c137142941fe6d381131bf541f63de87a08fbf09ac3f787de8f3b21b43ce507b9cbe045c6fd5079804a02fa83bc1ab02e941d66d08e35022a37d2839c77920e321b43c0506f87020fd2753c37d07293a7e74f86d51d4d3c161258f04a0db269c4db872d135d209e413884f0fed385e70b8ddf022e366a70bc1130232385a5e1c6c105f52f0636f85e6977b2f045de872d17850b1e1258343058d41ae8358119022e3662835cda9022637f2834c92d12a608544a650678ca617642c7861ca0cb2a1453e872d1501418e32e903707060fd2233c6990702119a817c411205d1f1e3f387c6a0c3097c0b6505f8866197282ec53f0b451506439854110af215c3215059a0b203e282dc01b02dd1eb641587aca0b3003c0de5057800a06f282ac37d077e3de2826c37d2099414e01885470ed54146214904f8972210e411881480a7210c436881480a3014c00080509eb701b47ad4fd79e82151c7eb504d889a0e62825c37d073141260678efe9f9f1a647e750478302081a162c24b0589411681b83f49f9b1a647e650378bb2175c32e47c590521f1481b50439dbe3b442098ecc9dbf10242038edea083071c2f3503f81be02f281ec71d0a1540ee35e82c4a0730e0c32e503783e6086a81ac517097540ce3dc8840a06303a4144502f881639423c4c7e70f11208e4368822a05b1a64233502b892a1c64293850aa0530df41fd856307293dc603780a11ee1409e2928428a04b00b403a50239de62062810c6990d2a143a80fc3dd07b2407634c86950a09406e0d48068a03300b4027479f909e1e7a80bc51f1c89405602183bb0765404e102861c9e1b1b7c0ea81190bce)) (q (ReplayFast.packedGroup 6 0x313e23b847518a92b5e6278ad708fe3142942c40b01194a0e28c9281880e109a93fc40b084549f67fc8422a4f73fe41c351b38cce46ca7edc2570dd23f2e3b9887898db00c47e54c69806a013a633c0450765319601a923a95c33c447ed484f95c2213c632847508e231a2632cc6708f631b2427c47d109e11dc63245a78b4e3dfa8eac0c3017a09248ea52798b9610243ec527795be01da8ffd1ff084949d609c8506a4e720542115271891a12ea937c40724db49ac40a9266a4d7121c20387dca4d30e9c30e44d9807a0e82269c4d307ba1362933c51f0841209e1c488270971499601680352166022480c804d06660324108817910e10976074825d0175498e2e681bca4c300dc1cf525f8a3e110c210925d9ff20e2292dc03100e549664218424a34b10048d2525782f616640cd525582da05bc2da8854a4a70e9c7e682830b1d3d9635b84f11ec91aee250810a8d731ae435d83f4a4a317d42db838f0ad9493e19a8712a49b165c425524b803605ca924c1f503753b7e1de80431dbd491e1be83f707e91dae1bc876aa48b19ac25a86e4a4870c1c1b752418d5a1c4a91fc2e704ad3d8672286d51c95082e3a183490c32082a62fc72b18bb0cb41ac4c5b8c8e192c278846504fe0bea5d8c6130e452ebe501871e975b316c5d88baf0b2e2eb262dcc5d0b3a166c62d4c5d98be166462e43cf9e863d843fa83cf247b205c211523b8816108c900808aa4731adc17d5035890e40d291bc13f091e47640445235892a10741fa52338812108a918d2011e3548be91590d0a45b0f9430e522ba3ee2172914c1d90109489e291841ea44b1f6442085e682a7054c0be81b8a4471dec81f52218f6a1f3a8d4d1a9218d487e0cb854d103e1ec290ec3ef09a1486e0988084a4334804210521788a2436a90ac48d2381484e25092118246431a907c563034e412c0ec817501720212906d1fb084143fe20e90fea1931eec83885cd039a1f7403a8485000a432408650578f7641c42e681cd0fba01dc03a80f120ad481683892052417205421052098baa174c2259207888a1972902c0370efe1e0c3fe877b009a11d41cf5203908e179287dd0fb102548063ca881aa3ff1f6440951fd9026107a8fdc77d1035027604e876ea3d747ac1d051f98dee133a8bac56922e942862b490a0a3ef200440b51f580a621728f9c8471032108a8f8c02d23df21747f38074a3db12343ee51eb8b323cba8f4cf130f81406e074901aa3cf07cc78987b91e6e479600591b6a08b0dfc82251e388320eca7ebc3791fad478678991c6a3bf12840a751dd811e43aa8edc16b0185437e01790de9e6b071c2088f34a3b31e5440851cda122473482651d7835206840ac91d5813e0a22888d11101f1474e1e48f008d8b0b1436283f4a32b071c8ca51d1881e45028e7c77d009d47362b183c8a397127c24e8558a37f17340e391bea3931f7c43451c7807a104404448079002201a81fc02f207d471604291c383b202628e0c5cd0fb944fe1df913ea377048c8dd51bf8fb221042f251bd826246ee0ec850ca08b106c82251b983f202328dbc5cd038e06e28dac5cd0371457e086915f02113cde20b8f36a3670a4c34f51b183fe3c6a8d7c4d509a219fc35c865ca35b1b0c1a2871ea35704e485d51a9868604328d3c8290dc5469604791a383c2020a8d0c08f10a515662ac85650cb9467e236839ea33b0eec848519b80ba02f28ccc139218d465e06c8468a15b03a485651958b9a3d028c9c4130fb146460a88f2ca31f111c8a4518d80163cb28c5c43b205946260939187814204328c2c3f5021a1b1416251838146460622e843ea2ff07342f2517d8ac641328bdc163005545e61ee84a5094645de86b904aa1a3103c868517583b605d28b9d14907e945c600d81709e3b17340e681bd1e3a01da8b7c7190a61454e1bf9152a163049c858516d80ca01a48b5c1a5012d45a60738288a2cf011c1444f1581123c5403951658b9617928b1c3fd0df6113c26b51618ba23cce0378f32a2bf0d0c415515d8776113405e80c1019e456e15280eaa2b3452c0395157839a216a76fc41b1dbd455620081e70109454e2e890a8a27b19ec89e5151882a04fc046514f80de028405d815b0055453605d86870179452e7e3838aa29317542e9865ca26f00c40f991371e35451e22c839ea28b421432e85d507e9450e1be83f907e945062e787dca07f0e240268441207d44fe1fc855f1d4d44861fc9120a2531054894513d854e1a9289dc02502dd44e6208857303fe0e847e18f1aa0e741cc80c51378f1a44d68389133838a01d2898c1c100e944be251865ca25b20dc40f854ca0df1bec377908520de1972895c341105544a609f8088a24f3c4c85b51258ad2413256fc7870efe1ef47898adea2470fe41dd91218ad23a9a88fc8870f1a41c403b511d83c23d4a88dc77f00f144662b4904aa22f14d42c648099062202285bc417216d44562198464a22702e40ba50e5882e4392888c79f07ad443e0598174a21b118406e50f7890e43da885c1a502de05d400d80b300c544261fc85650c0619fc82551078cfe1c1a3bbc7fd0eed441630184cd2095440e0d58062a2030eec0218064a1ff1c6428242c78d8e0b1a87ec0d301ae00aa87dcf1301111e463cf8791011143e62c183aea1ef144c25c4f33883a3cca87ac6d50bcd) (ReplayFast.packedGroup 6 0xa4c9a05333865a4cca26cc41109b14b562cc92d490af166442b5095a12a0e2a90dc3ff24351d563aa8fb2a7530fec82545d781a23f322abc5d70aad27a634c89e8856319dc15853a784c205d2788c40b27492abe78880fa950b2ab45428735155d4e969d08422a747126c85453a19ff20e2a9cfc0cf029d3fee20585251ff54e760e0853f0c054e6e1c58ff924654e660d5806aa72f12ac2f152e981a2117c97453958d0a15b277dc5350b523bea9c9c0312187102c92f50afa10a135c36585ea848f158c1cb4245a18642bc92d401588160de41238245006a00bc211801510354e46047936e9ee3049c7b8538f87763a9a946c03725194b2e20292caa71b126c09684d69f8707a40414f39807a10447e18f38a71715840b742b385661a929c4c81527094e1e0189132a70b102c93353838062497a9bfc03124fe20548388ff30fe601d49bf838aa31b463479b51e590263c4c40a87bb03e6479443953818842470440a537f8bc23dd29bec0a900554dee0e9885aa6f30fd481cc38120714dde017925ea6eb079c3015373824648a29b8c20f01314dbe1fd8852a6db284423b8a98a6d719e435053698a7e45929b3c40908461e063c08814a6cb07348025363839a47c29b0c4f705f54d7e1fc904aa6bb00dc8a3535b8972101c92c511987f24462163c3bb0725041608282c6a6b307cc20584232476205400587bb236d4d5e050810ea6ab10540444f1783e63c5c43951cfa39e1fea895c43308c50c0e181912a93db4d044f691b2a6a710040425111856e173c88853518142041a86ec37f008e43728a3c40d228d3e260378f88a69f37d409f8e36a0eb41ac83a53478cc6167449fc29d0d3d230e7df87c890eb230c43a9347047624fa9a6c26102e54d1e9a38021031e05ba9a5c5c102e121d67e088c28dcb1ccc25986e5266e21d29a4c05b01754d1e46182351f814d1633682568fdb0a6433082d50d620d643f686e2a68717047aa53418cce095a99fc757055a3caa99ec4cb0a614cee0109339834a05ba99bc7cd04ad4cae037932aa66b1ac47f153338e561c563568714a663008489e8f5502e14cbe19687cb0fd20d62841c7b90f3606ec0db83d521053f4e372882910c1242e789800d011119ee2cd890a81eb123407a8fd300ed0a9e33d82a6a65b00e401d87968d4f1234970800910e50a9e15386a6a6570d047b55329801a022a88fc1c5223d4c9e1bf838125694c9646088bd00554c8e06d83a91f994c863a08f2a8fc30ab43a587e0a1a319e45724fc39f86434298fc27f08c941f624682b725c241f4924531d86160dc298dc82309754c662118815102641c478981f3212d4c5e0f192909fcf3f9c03b5315902a2172811d02304354c4e12d81a902d94c46288850aa61f086414a821aa61b3c4c985c81310b94bb69768482a26b217489a8814a613102c01a81931e5d4c1e40a92328dff1bfc32e5305893a1412981c123010147a687281f923d14c0643992899e264a2294ec41525394bfe43991e9a3d2086297ec1e301054bee1f6861ca5f3078c04252498b9e49227a2c0371e8a217297bc04300cd4bd64098f1323614bce01e90d0a44f102429186d9244e4bc642184baa5df0fb401552ed901a205a975c34305113a8e26280c09b97372c0e48ea2a5d3453422980bca5cf20143ca91b0a5cb006c1ba83b2a19f103c86792caa5c7010c1d950b58a6a162a80cc40b006a108c7a2d1fb009d3cbe21191fb20311e8678990b48eef00dc797877721a10f4e7a2807687a30f4400883d325c20adc3d087bd03794b8615b811701f14b7e130816ca5bb06840aa816ca5b7027c07380be81eb045407a52d99e7e01da96bc5670ab619722cfc69b10aa16842cf818f0a7e05d2940c51525011f7e121832f0fbd4b560bd857b8a6615ea8f5c02f102a204c40b87f30ffa1dec8f5838aa50f10242124aed88222bb2440c8810e291e7e93e928687af17340e582b707ae1f6c3cf87bd01f2003c93152d3805e0e22968c3bf1d4d2bb63fe8f13007a2bb4044845524e94b3e0a9884aa59b0ff41f785ed09ad4b2e01b83a0a15f044485752c981b21192963c5a51e954b161dc85631d4d209641287f5070d47e624a852723f14b0e1dc9120a55f00b49575167808a459a960c3fb07253f9e7f3885c884f149421352bfa0f205ca95ec07b03d54aee162810ca26341c489850a986fe42a295cc5331e4d43e620d90f8a56f0aac1b752b581a240b2959c27f04de03aa958ca2b144211bc51152af806a102c906d20d0099401e01a802d200d4ab61d091f708454aae1188370a55300940b852a785a2299a952c3f720954a8e2088aeca543102c847529f8816108294ec13f21752cfe2378b3ea537063c02852998e021bfc2b652978266030a381c4c50cfe1c0a94ac4f706961c8a949c23d012e0dc4298929187fe04d404251e3a05a478c232528f8d160a7c06487969d5702ac0154bd180c2170c1e44bcf88ca213a5e6c1cd03923aaa5e4c51908412f1e5e38bdb179a0b3c5e84bc7978e2f3c16d8bc8978f0b541738bc6a1e700bc879928d805e0132945c40b01151e2e20580350f16022a944c813084540ae3cd8f13082a40aa943c54707154566018915898a300f491d4c4f81aa00aa56dc6970d2a1872043c035010d2b6635692410dca20a443f4ad795ae313c56c847315b5))) (q (q (ReplayFast.packedGroup 6 0xe2c088853f215533c60189157031e31a2676c26103820e7c01881a702ea14fc2b0838b0fe21fec789877d19e2359c7328ced081649929bfc7f5102e49fa7d7c70107fa180a438c65108a5216e7d78d60873f07341cf937f10b6398a41dd13d0d4a19dc0b8476b839a53321cfc595039a4dfc43894cf0c0a00c41bc80750ed631b46698ccf0f0e1dfc3c485490a86104401e85cd15be1ef478987fd10220e7c1d081fd259e471c21684e5106e20ec066882f0f5a124c0a04871a6fe21c4a678edf1ca1533e9bf81cd1cce53362e5948ca99711b495154c9824a431aa46c0312919531e124824d02d9531607390eca9873dc409c91c6a9830e2c1c4853f0882075c1308133284152fe79586a50cf2135aa3bc24928ed455e018949304c24b7c29f8025071602ec3fd80df0efa432a438d15726fe21c4731529b83ae4a6aa5ec26129264b7c01281571ed20302a5dc7fd0efd52e629f93a090e34dfc6af937f039a00c42ca820f0c4e333c66988711ccd52de636847b1fed52d638790650e5e1cc455051eba3d621729e1c1d7278552cea368851103248caa58c4150fb152be42a8170a95b010c1da54aba2ce11841db54a99a1a343c0e0803124fe205440988170fe63c4c3bd838b24ca14fc99c8d7aa94f172c2f14aa78e722a9a9f1d3e324655296130949ea9471de43c69264a943102c93f92010119527e7f892dea93b44f40b8549b807a1dfc7fb8c6d0ffa467aa4cc7bb0371525e202841e90e321c4812549580863c7aa49c1d7274d52460e6902490e3105c01a877f0f063c4c3bd8089011621c4026548f85ce290aa46c417291707fc56fcadf00e95226897810ea90b01d43c3877f0f7a3c4ca4250e38d66438a92ed25d0845521e3c7880121815216a38808aa5ef0ef497b548380624012a40c1d725bd446e0c7901890e30324199820110e1420e15b81132106446a122d0710fe609127e3c031099e135422081111f8d1826346868f0c114f6e13093daa807500c7fb547f806247baa3ec4070a323fdaa3dc1131c751dde0c98776a8f30e0c0ab802aa8db1024a36547785420a22a3ac5af0c6951ce82b8814a26300c49d0885d0a7e2054898816ea8e3002c8da546f856e4922877c00f21dd51b62e5860aa8d72b9c165546984be030a8fec51f23f9519e816850ea8cb147ca079463881247f28a0d14110295186029841ea8bf1a6434a8508a8bb510c211545b8dbe045c25d542b891e4702935c4430a3e0de49418815285649aaa2cc68109a50f5e24683d6a8af0cec1b65337a66e1f8aa2ac2b5231121161c588450bd1514e1a88e68a8a3144428353e1825e09847f893e0a89f1d941b8544d88b226ea912c1d10dbe4892a25c33f0e4551269358814a88f057c015544590ba510e40a87f325a6205c3bd88130ffa10149308471251951069c28815287f1fcc86f543d805e50ee202925ea01b486ca1281c1201950e60ab853ca86f1b2c820c5cd208150d60e18f2ca86710c487154318a2a358aa17c1d10dbe50b62e585e6a8570f543f9882328530e1c2ee84b6a84f1c6c364542587fe04c426b5423804a0302a10c0c1004a05caa0fc4431b1d50762cc912ca30f048c8c3512d8a6644b42bc541ba68e219e41c8866a6d307449b45419905e20dc42b54178fe64b4aa0ac48f07ad504e387861ca8230c440b8540f891a49e2a06c453017d502e3dc91b6a8130b9c4f6540782a246d27c8cf9103355016124824d02e1500e20284071d2d50060f193fca7ff093c12480bea7fb04bc03f53fb81ce027c05e53f983520684144431f869e0c7a9fbc12502192e6e10b821317354fd6073809f01b94fce8f99194a12b10c487192cea067151c2e681c72066001484a53d9903221449ec53f1902a3fcc79253efa06e18729f6c48d022e0f5a819d195206646da9f5c441070d4f662e793d8a0c306a483053e9804a05b294bc261252d4f9e36b85e69e4b071c79252258b9648929f2c26106354f8e93c8812a7c3078c96f53118b96205442692870c1a1c3c98853df9fe61f0a9eec0a1024602f29edc0a1024a02ea9abc4a126ad4f660fa860aa7af048c9a853a387fe4e8a8c4c49b23114f56124824d02e54f4e0d1825f02e94f4608c8e5e9e7f4d5c09b40799e7e01e29e7c48d022a12ea966c3fd259a180a9e6ce3d023239c29e5c43308a54f2620484269f8f01e47e383889aa312342438d50a78f10242028e5aa78b1a5c1db514587fa45128f5c405006e47aa6bcc1c91af14a6e13092bf02ea037c94d5193890e173c8c953c383464eba9e0c24f04960432069c0d3019e02ea855c17502e6063c01280bb0182037c220805121564b4a9dfc031200546660929198a77b02840928261018144be252912ea297452c9c353bb87123fe421453b987ba4ede1f786029f631af43408fb11ee21c1a9dac15502dd4ece1e583b2a76300a40b653af84b605d21f3c3d907ce180a9d6c69901b20a2284fc31b01fa0c8a847c409211d104e209909ea74300c49d0885ca6630e2c7fc9280a5d30354974532f8e524cba91bc415246d45768ae9090a12f102c84b507d838641f207ac11501e91fb639a87ec9e6b00f479a49ed852627b2970c48d25c10f467a493308027004c1e850c188224302921c2a12485483e1fd920ea21b01148865093838e424a7e1c4011f854eae19e92b6a683) (ReplayFast.packedGroup 6 0x14fc8a54ce1805e4062665d2f52465329e919920121c9325e0e28f109917102c01a9300990717441fe923494c722ac45282cf115d298601690048caf20e43e741eb8cae07cc0f547c3902a204c8388f13212d093e91d8001200907ae1278c8b0cae07ac0e381c5194d07ae0f587c11e261f0c8388c8b212e325a0f5c657043608640c781eb14c2195c107824f0c76322c04b827904ee0814126824919fa1ce452f85b502e12986127865719de295620591e5084907ae32b820f049e322c04b827904ee08141248a55148207ac166930f0436298410c88a10c4a339c0c98c8318a22cf46654a618c6a18dc2ca872513da297c3a987490ebe29845318a5d0cda4cbc12b4cd980ae00aa65fc1e5063532e6202920a81ff03fc09b43cd879a209a127cc8b0cae325c0e28c8b192e093c65c8c8b200a325a65cc031198a2f360f28cb894b307942b09076849f093c6628cbf0cae322c64b81cf1a3e01dc8388815224a4e1466c424f9916325c32b8cbf039e093c1a88cfd18da51f42218ce1179a3362127c657041e322c13b826d06d63f84126824f1a2600ac6458c97197e296468fc24b0232044c66c9189195d296632b820f04ee09b41b58c8b04f2347c66580430136081452c4d1f9916325c88f86569a27322c64b8657197e073c107827704da0dac126824b0492254c458897d1312026c16d89b3133e180402f81709917322ca7594ef0cad342e9448886991701b46459011006653dc32b4c8b8cae083c13b826d29ea0dac9fe827906fe53f40f39371040a344c1bf824b049222b445488b111460b3c10a8c8b1a1600bc7a24d139a26347c20594ffa3ca2172a7ec24d0cae083c13c826d049205cc0b685b9035d53d6a7a9400a9f704bc28654f983263d129fec65727fa00cca7bc1f3247529660f98a58a9eb4dc432b54f394ce29bc16d8a82a9e3079c65c54ef999653b60f98c50a9d701b459e53fd80da4ff2a74c1cd005a400aa72c1dd24354ffe0478f5aa3fb07fc2e781c915bd446e0e48f1099ef076ca724cb9849a09242b481728e173c4c8fe4657a23632e432b8cef234a320c01a840b251233dc0454657a7fe195c136827b0492093c3858cd902625362385d3ff198a195ca208c828caf023c66285db0cae193432d8f5b17ea33642298cbf0e16110c36f8a96a7ff4ffc66c94e783b2486a9ffc40b03b2147c136827b1ea61434a73808f022203ac2108815104612fc22093fea9cf092c12486cb0dbe1b5465f8cfd06ce0c6a88dccb9192e446ca738cef24fe205440990711e2653a40e094e4a9d3425c67bc1ff19ed539e126824924fe20548388ff30f760694a72817129ce07040eb853f000a01dc65f85eb05c2498a88dcc97190600b488d94e7a98e07048024cf78c4633daa72c1a5298d538e1fe9152a9c33c4ca6fc813253d2cf61bf804320212cae59e82db16554786202842123c2204aa6eca7314d60b3c53e54db943628641678a1ca9b303ac05d54d783d24d4aa6ac07b012d1e6e3cd92e0a7ef003493c5367805a4d9a901c7872406413215fc0a1057e4fda78ec2b502a23c72505c56314154fae40b81110ef642228fad1f528593f2629f93ea8b23164485a8fc8a9a715a41ca54d1814204daa67c817246553360eb81a704c2527e060802525bd42260168261006e4224026818f01be527aa5dc1a70ac6524a686c1a71a1952a60ee8f52a6bb0f2489051a38802468a403c37b090e201c9ae54a3801e06faa46c0a1219151ee05b8174a1cf048c87353fd86fa4042901c53f24054596068846880a7014c8b24bf583ba4ff2255c4ab070d2fce28a8daa972b2fcc5ca859b17e9508606f8482a59b00c483887f300e60e2c1c4811125993f1e2ea871e979b12541fe85270dee3f1a37fcbcd14291bce37986fe8f33193c3cc52a1a54238ca7b3cf6717d90c661308318a53707246ac51df84c250827e4c37502dd35eea3d8e028ef31de46bd4b4da3be04320d1caff169a166c5a7419f8346067c144477984ba16541cf8779034a4a6c8ac853f29263f22a0fca130b3228a294dc1c9070a0704088948d1c751de612e859503821de47e4c39f039238ea678ce3b023239ba3bcc39f00620de4a51877922b201cc7e4853f0f0611043bd929b283d1de6130839f006204446b38cf10ef21fcca10c38b071214fc2209420a9470e7c018838502665304a5e87fb031e1df46348d66a07f44ec81f548d834a52f2966c53f08824b32855d0ab046a08cc53d50ab949208f45e94eeda976430212ec25d215652340188623200a3c44776548d8c5a42aa950ce3f0a3a38da911d3fb0182093c14450358a3a3fda03cc031023201e436c9034a40b1014902515787de135a855c25d1af53c462e7948c9af70e7c01890051cc9031e1cf8d66813b031c04e425d83920972687ce6f022a380a676c2ff018133a61de83b084bb33a412e8e391cc6069401894930a7e3c4212ec25d19d91be61cf8e3a84bb06b41cf825d1a1a399212ec1ad1a1a4a840d681c1073e00c40888cef19e6098496f92dd004a097405d80c101ce11041448ffb21860d847428e6f0df20c8a686c561292533a66748e33215635ec018840b1a1a343ca51907100e604443f9803524fe52a440b8025244542ae6748ced873e18b471d4ce9838200c41308ced1cc635946748ce50816528c83887f300e6)) (q (ReplayFast.packedGroup 6 0x137c57a4a9788da22ea386ca2d152e12c4551418382aa1c320bfc18302fd28a63588331248221fc0e391a6841b06041064a238d6a21ec0fa924e941f21748fb92a290f35254a9146e98c32081a332c44325da499a290c5210daa4f3a029c053246518068c191768b6701b4a3185d103ce14f424e849f2212197229bc49506fa0ffc0368131209a113430084d1284a149c35c908c89df07fc30544c387ba549a260cf130fb202242429274874b00f491743a384ba370a1c7c0a11a3d0e363ed91ff0fb2211c3f885e3095e0e1a06aca2b071e289c33193470d3e284c2ca8597143e28a41d1888f071a283c23b8a23074e16cc99180d528f10e361c68a2508e6288c1d385d6871b0abc0c28061035e08bc5e883cb074a0e342608375016e05ca260c891111e183c31483f5098214c21d1ca2b14424ac423e83a70b66283c32c92b4871f28ac448888f0cca28648d9859507462884958847908fa28945078a1f0986284c2cd8a290a6a0e9c95a91650b160f0421c84ef0c1e0e3c1fa44c381a20abc03080ea8747287c2ca8a191122223c1c892531452166c50986e90a6e1924a658a0f017611fc23b809f144a288c7e684c309820e8c1fa46e982ce28541c886831432199c7b485db0be628b417793410ee621e437484a908a610dca6580baa4a70e449638535142e494c7b48a230bee17cc23b8a15145a283c177934107961f3c02580610f6a284c0bc82110329532e03083ca82ff05fc01545398a7200aa332ca2b02d2284ca9b869f0cca532c5105537945616542cd8a1f1452532c448888f25620e9c7bf80d5031645eaa65c891111e02dc0588a0f22f611dc50f932314450f3622183cd24bd43661fe84950dee436426a8441299554d61bc9192a8e70e7c74e8e0d081649fc1bd9472a43b0f7c90e55339c5245546cf553189960c3c384440f83fe103a1e3c37d078d54be22893a8aa5b307c1678c42a32f13cc8cb552b856e37da412ce3b056e380a25fc443104a12fa403c40d100d192632c864908a554a6067846989ee052a1d6c9e900560eb406d8468a9af04bca6b55279ed60b1405084a52309433e2e790cea2e70df48e591728d8b12849089187028a47e43625379825e4be27e8c0991eb532e600090c297d33f448388be9197117b637785ed0df64de2a65c1111fa14e369c6927ea8c7174420e9142a0a3147c828527987f20b1a906c5591d4d414e02183bd20a5303e93c946297d700dc9064be9a9961dfa5bbc12322a90d7e2ce930086b705e4108819684d30d7c134835a96eb0bbc16f8c0e96e72dcc5f48b7509d22fc25b9cbeb16e6137c5bb4beb89c2138c5f5552585a20bac1718c16aa47010c1dd910100ce3db477d94aca9ef02647b154a78776010c03453a38e5e53da9b8c06f27451fb619387eca3a30dec8e84ef5882e3bd229ec55b0a794aee1569370a35302848d446738ce64aea8c1c49d23054fd601f93f4a3170364a5340d581aa462a668c1eb19a14276208909ca30b01bc8c24f7da2ce3df22cfc5950b3d46be1f791aea17b071c85e5521805e1ddaa8fc6bf07e954763098504836b02848d4865a81f301cc03b848d00061f740da80f8aa3707fc94554cb8ffa532aa8cc0a10246128409c8108aa2f3c5c86154e1881653829c4c07720e24e2292cd25909713c5e00080051e2d413e2128441209d54560e29002a3cb47949195513824601faa88c3bf2051543e20085690c3e0e52a86c1e7243514f60ab85870a79542e0fc923aa3f7108c8fd90caaa1348cc8938812a87f00b49b2503f8fe61dec81f520d880a4832867c57303ea433a872d0e5287e1e32a83cf4926d6412a8dcc41723714b1e30a92c6a9170734a4552e7a5ce4bca88ac69d1c7d319e6339114a94f13cc88a44ab8a8e172c1bc8ff30fe61f7425594a697c3102c3cf800124752f7e5ef8be708de2f82866d13d0175103e97990cd0ae6172c207860aaa0b3da4341865908a55046a08816eaa0718641a4871eaa030a3c96554fd8036019a322c6450c9a4fe2823c227208d08361a3820ca9ef1c9c3968c42a9eb088c1549456a9df00f46e242bf894a0afa9c6cd1310294576050915c99db33b49c654e18a3210848fb90c0a6b71454243935a8c034ea4286860109ad52160e981f329091aee79f86baa92b1064a0cc04307663bec03348118f46204244ec89d0fb150261bf837d078222d29fec40924cd47e609492f8a1b30ff48fc453b830e14ec2c745e980ee1e1c3c288471e7a43642f44ced826602846769188a6e31d842da86a2a6ab03441d380eb2316163c02c932f830e00aa3b1c7630d494c0639a9408a597095c910819aa5770a4412c522b8b6a3d22438c68f0a66506232dc0a1215a01bc322864d15ce426432d80b701ce0a249fc815502e200ac34190388cb70284573914d27b6114c21a92ba8c8b1914438464d8cb61934229520b8a362a64550846f1525452e3938a82a1ff52d4552453d8ba614f27e7c49521fe3f3c3f350c986fa0fdc91a4809a9c23cda22bc4571011425e8b8806889eb13d427683f4a0ef15a40b75059822a01ca82bc03526a91efe33c86a48f471e8c3df90589a2f07ac68b5011a4564b2a7f0c3df07ba0cfc19c86c89e5b0eeca4a4d1fa0e2102c0e6909b00ee001c08890c89a2741c484d800720ad33f60028f2c99df07248024ce78062) (ReplayFast.packedGroup 6 0x2414237846d12221d8c4844a3d9b36328c15b8369147a37aa37fca770dfe142210fc21f031928d61d182a501d601745154875810208c4042458d820602a40598b42833329040cc818310ea2a542c648758332060c43a4199822208cc11e807f02060e8c2db863127564d4483a904d0c5a02dc95b833f0332134c85186810e0a195424c850b1df22e946d08a7103962dcc6d541998c620444119823d00fe040c0d383a30b6e4eac9a89075209a18b42d6822b03060a9428880eb25ee012c54c819904ba35eca39876b822637da0ccca99041e368453881cb146a1dac554842902f2066440a87af1fe620d4a168a4f10ae2932538cd7b1b5d295e0af937c9483044408180a9168528de0d889608747040c05983a3047a0d3c50f90ab05ba29c251aca5705ba29023b5ca3505ba28da37fca7728ee1a64a2f8d33194a07245b943a3968e02a40818233016608f48758239030602dc12483a30c6218b4313856327564d446d08e3b1c661bfc97b94728dff38ec3b5802d073e3a941f4c4170b96522a1d1d0eb1b860e8c88c909107d21bfa5a3c233047a08e40c1816f02aa53f45a392b328ed2d1e3498b468ed735f469f876b1aed2d1e34b85c71a210e8e1d18ea09687068c9a84b3f87be455a580cb11165e0b7c5a84aa985e20b845224a99a0fe38ca54acf5b0462486a518caa5153213a45184a5fa95a0ec420d837490eb36b470081131c7119660d88b0e8bd317a474f8e3a8bd31b6436b8ec08b1b38e470081171cd9134615b81c91619060e2ca82a70305130e5a38b2d05be2c3a1f4c50d098641d20c1c23d03050f9686e858c83470cf458a41838472040c05b8a5f10ea1a1405990eb07d2060c1f293ab26a217a4268869d0346193e8358e3e89a3134c7c786530932494426845098a122bbc71b41a3834611e45ac859b160117a634282a50b2a14d495b827d0b1a163c31185e887cb060c43a81630d0a08e42ca82a50c5e0f9429a8b570bd32d942b643e581660fa405b875b09a61d3c3178363030643ac15280a90456297c11c864f020603ac02c83e51ee641d40a3947703461a64a2f8aef08f217a2261c4c322f204320c1c3e90166040c115823314be08e405b8a950e1e2aa432c87250eb6060a554c59510ea14d45548f1f22b52a5643a80b3054a040c1198a5f0472165454a853515523c7c0754aa98d2e062ca3b858f00864aca54aca910e9e196654a8aa90cb22cce57e859b16852aa6614859b173d2a565c8859b17c9196616e911487d321d434280b3054a040c1158a5f047202dc1f4865914eb016407546598eca4adc13e859501d6010c7bf8a75205a195432c84391f1e14c484884d70bea15b253ac765046629d45548a950b362ea2554c46f184a1a7471f82dd17bd29d659f81a28c67135c29845a7887e1b2432e43e98eca4adc19f827d27560a9405480b30b2a02dc0758f1f0a6214bc24a83e907820dfc20c917b0a1e0f841f983a709ae17cc5a943e9854a02a405b837d22322d948bd86330b4e0fa41f9861c90eb040c1198a5f0472193c2ca80b7054a092443a905b227602cc133816f28f243ac014815514ee2aa453a8765256e4eac59986f9254a14c2599cf1f256529d654e8a750e5a2ccc23c8b4a966708cc5998e3f05ba2932599c3690eb6134c2614a778d2a0cfca3b4a5f8456040c53b823314be294258ac3e5028d297e0d88a5e961301641d580488c9f193c0d2915a8c9f14fc2ca82a516122cec3278b65162a14ec5994b15816608cc58a4b65877603aa58ac0b70a7e2c2459d864f27524a94081904b07ba44ec0868b1496a708ac19f836316a52cee02e8efe8c9f08cc29f913b20b62c2459d8595016e0a94124816f28f200a432782670eca4adc19f93ab0df308ac3b292b70a6214bc1e08281210a460c20c91450a1e18cc9aa93ee8c9f14fc0b7815516122cec081864f27564adc140833f067602cc29f905b227651e40b780b7054a092487581070df22c54a2c8b648df300a42ca837526aa188c28486f9174a2e645b98bb30a8e36ba5d9ce4b1757072c6de4ba58a121de46bd8e47039a2dca37cc50915de38dc5cc87791d8e1be47094b999b8e151c6f44b658b2a2c54851921d210a13441fe8b538c3a18ca58ad075283d1be615b8a3c8c9f040c05b824906d21a5c059862f0eb643ac26984c3162a193c64e86f91a112c2611e8b5295f71c9c5df4af796ca2bec58482df15ed2d962848e1716e60bc416e8ba496a72a342ce8a38969b2bf42ce8b44967714fc0108b33846605ba58acb190b2e2c5a51fcb670b322c1a51ecb31166e1cb459d464f8c9e0b7c1788afb0b3a2cda327c64f05ba2c242ce8b6a8c9f30e42cc8ba487cb2d34083433596ca2ccc16f8b1482070ce4152824901660f94162864f02064264824419f896a12cc5494183833e2a2c2cd8b451806318c6248c5517ce318425983350c0e19ac0c1419f947e28f45cc8bab15fa2ecc5da8b9117520cd430384b10cc2060e1788ad882072d4c7c082a506720b143cc836b01660f947b5810321ba0924327819f256e060c0c68b57846618c431490b502dd2d4e152833904560daa57ac46f117517a62618e37194634c469a81d50dbe17a2261cc9b19ba046466043e586720f948638f6a87cb0f941f584c295df2bbc57a8b5309d22d7a57ac4e309c22d5a577caf115de)))) (q (q (q (ReplayFast.packedGroup 6 0xccc06487d48acb15948b946598a46390a27cc4f91785183e5508aa30e4e2a922d3ce25145e388a2c6c1c7039a36d21c9ca1714e2285219ac1630d0a09248bd8393066a14d636490388a1306c450d44e3867608ac1b944d389ee14b2268c33f05f5130e19f874b06e512be3608f3a87e700bc1d4c40b23f50e4e1f992ee866b0fc41f5802a85e306849da42b9a0b6019a024c26100910a963998a2a833f0f841f9860283070f6c1f6860282bf0f9c20193b70a1501260c182a5009209f41b5410388f2232a02bc32f0571015627183370e29012602a8595054e015432c80b30152067c0c1805700920f841ed810322f6057a081c19f015202cc02a818300ae040c02c8b0905e1040e1528103033e02a405980550dfe060c02b833502d629d457e84c316422c3c1088e1a80af165441f805700c2056c1b4c8fd11fe00aa024c0550cb202cc0cf81830092057e1788fef1461016602c8a3f16c5016602c8b030b2e2c1202cc59b0b3a2d82024c58d0cb202cc37f80b70306513c26980550b2a02a40cf8369067a0a0453b810302d6057c1c984af09a2016402483a90a12293457b859b166a2da416f8b1689a3058c05b8762895f243c33d88f287570f8c97d43938d0a09247bf8535222e0dfc1d583a70c1e45ec1f885a682bf1a140c180550b2a02cc0cf80b7072628cc7c1911701d718841b84055854a015434080eb0eae1a92075c18300aa057c32c80b3033e03ac04b80b7144a11e4510415f8eba0dc2075c19f0166060c5ad80eb0e4a0dc2075c19f016601540c180eb0eb638b2075c15f01d6070c58c40eb816e03ac3ad92aa82bf1d6c71f40eb8e1a288202ac2a5095e1964059819f06d20a0453b8183020602dc0af80eb00aa3f943b1405580aa016450f44af8b1a1964059819f066a29dc0c1810310de2904a2780b7160228f426986f9149e12bc6dc84d11c11293e59c81b1163529060818335033e1964059818314ee21bc0e180b70206067c32c80b3030629dc19a886f1602295c5268479289e2c4a511c05b01d521be05b8e1b14ae293c58d8b11163a2c345858b190d621c9c71f8a2310de3c2c5204a4f9c362a545278370952b386c0e38e3a949f18ac5274a718422284a52bc76106e1293e0e28dc2949b2cdc5b582df163129063b28b12947b2c7c59282df16151966059865883370a740bc819a946b0a741ad46598cb2060c05b83710eb6513c26946598cb202cc8aa875b0e111c3623c8a2a8cb302cc8ad8335033e196450b805d164119660cf80b322b602a432c808107b602cc3868a1e8cb329dc0cf8369050202cc8ad8103146a01b402e8055147a4df40af8658947b01b405b80290ec528d651a807f00ba2cb251ac0b700da057c3b1805514351be659886f916b928ce5998b449463289c515859d14251c36036805900ba1c340154a2f8a2a3882480c5950b1e2eb2178cb4d1681067e0c1944f02220da419e8183020602dc1b89351033e41d43ad84d2833f040c1b4833d02224d4453b80b700da1bfc0cf837f22b6010c9be890100ba0bc2258ce6f1c76045c70142f18222134c258815f010a100c71a907b05e2241e28c900e85e32f8c1788c568963241c25884b518ad241e62384b318952406088870d82be01fa0cfc1110dfe040c1b4833d050229dc386819f00da02a419e8281016e0924042807f07b60f742018fe100aa45949be843f04ce21d60ab865c833f044405b84d300da4d440af876300aa01640cf8081150e100c8b28e350746403c83d476384ce02a4124937d28f20fac1f693270b4d1c36088806d03061c341ed80990092295c03f470d8222026404045b19c5e16c472246ff83061d6c1b845b1822e37da270c51514a9067e088819f0e19100e1ec83dd0a150e8e51883a31466137c51743a389c2138c54d4369854a060c1b543358306087e19d820483330724841418387460a9453a836907462cec2c680a9066a087c1ee83db07c20f6405981990306040c05b824926fa099c875815f02aa29dc35481a30806142c26983fd0eb61c1432a8ef915de142437f8a3c8807100c31685b086d302a41b483a3054a29d2264c51b14490da61d18b3b01660cd40cc8103016e1324349836889930e8c1528b65043e0f741d183e107b600ac1ec82a507be450c07583bf0a7605545a99476866b1d9410f83db07c20a941d18a75015245ec08180b301d6018459d858d0332060c2988a95209a0ff426482330b624bdc3b18da1066a285451685e11b5d1d8e12e8e4b0dfe51cc71946ff8392285237cc2df162516c6724825d1b590da62d8823304560da458981b116450da651584790df1087e0cc80b3043e44f437f836914691bfe1d18b3b0166066405b8a208df308f45104369833202cc1b483a308f23bfc02e8a248b632cbc59b847916610da610f913d27560a9405b81990166099c3b180a9074609240758a75256e01740308281067e223ca3c917b20961be429892f70c5a421426b87050caa40b4958421f8eca087c15280b7033202cc1338763074603ac02c81030152068c1b18875030609242d8937d02be05541b486990c621bfa2d8c90108f2241a10fc3a3054a03ac0308059043e02dc0cc80b30eca290210fc2490d260a9c2dd83690b62055410f93b494830a94133876304922d3c4878b5b26fa11b40aa8b550d320da23b1c903264e) (ReplayFast.packedGroup 6 0x1e4c42885cf03fe105c47e860a8f2f04e43b4d30d238d1c2e35880568b6704fc94e848f155d168e570929c8b4316240e18e3a8b1307040e28daf1cca1624a7d8e4a8b13102c0f993171cde162465c928a8b134c5c3858e6e8afb028c0998261088e0302273c72f0e722d7a06ac7cb10c20352240c3ef22c6463a1e7d2cd10290eb629390d8813b00cc04e8df3038a071c0e18d991602380a10cc06d075907be0c991e8823b07cc8194033806637ea08dc0470b120eca03ac51f24b100ce2738e01013a37cc6598caf0066366408d8e0326f637dc08e8df910ba20548388ff300ee044403a83f707321134826853f0aba42ba08ec033023a02746f984e71c02366408d8e0326f637dc8ce8074823700cc6cc811b1bf2047489194831bed04766cc84e71c0202746f993091a99046e04e8df3006636648f8885d28fe353440a8df720e2446403b844d15dd00ce0198d4d023637dc08e91230ed237e208ece03013a4d646f9411b89ce380404e8df30816108c40a8ff302364654701411b813a37cc205842310263c4c40a87bb2a1a37f478b925e8067102c04e8df309ce38040c98071195a32c421188151032205c4118ef30ef6086410e80510652037c07180e103de1e5c3d383cf1bee00cc240811b1bfe4f8428c8df50b4237f408e844d02622bfa1e7c4e71c0200bc86183cf1bfa5434701411b996232b404e8df309ce38040c98423102e1dec02880e301c220647798219043a0ca40f787970f4e20544118071006637fc28c857d1bfa120487b85a10235120604e8df30326205c3bd805108fa11c424045a1890e43dc17684b68afb41340b3921a8067139c700809d1be6064c21188190eda204c3fe88170ef601441fd880b1bf232c465680e301c23bcc10c821d065207bc3cb87eb102a3fcc20c803309021a742be83591bfa0b3429b41ef813a07bc6f9457d865202746f98cb3195e1fac1ac81f50d4a38142d98e02890302746f98193102e203440c876d0b4614fc9d4904d088237f428f8480806737e42738e01013a37cc0c988170ef6014407080e310323bcc10c821d06521db46568cb108aa168423b856f02fa168c1db87d70a6600cc41c857c9017012c1cd9261072a1fd623b905c8f573d14919818f102a05bc3dd919089cf139c6fc8dfb0ed31014944809d110e37ca273cdfb09ce06ac97b83bd008601a404e80970ed2380c2b081e7221e45523b4c4e71dbe381404e8df308124792273cd4d013a37cc6458dfa89bb07e44208849108e139c40587c710323bd410d8731250d00ce04e8df3006623ca256c51f1fd9027604e8e030ed237dc6fd84dd1b32102c93f8815102641c47f981cd213617347ba80770bca001c29f87d9209a12b46fe409d8ed237dc6fd87ab01391da626e8d990ef21da46fa84dd1b3200c46778dfa8ed337ec26e8af70e021da23d5c6231002533c702409d813a353489f86232246380470292f31bf11da626e8d990ef2076c6fd8623259a4c1c70244dd813a3534047885307fe37f49b78df71bf6469470191dd022207640d294011bea1b7c28f84bf0a7e416c0ba80b3214d02766fd8a9b1b3202746fb83fb2452076426e8e050c46380c3b4921b1bf91da62058423102a3fcc352812f1be91a962e681cb17811376a848dfa885f3c4ca8d409d9606380c6fd802f153636646568cb1006a102c3cf809d25161e343c787bb0fe61dec1c58c690a7e1a940c781d9280e05ba04ec02f1bf62c0c701840b0f3e380454d8d99195a32c426e853f03b2069c0b7815103fa07ec656802f081632c401a837924fa4b4c91e877b0ed231a4865842f0536027226ec40b006a00bc1bc838b21e61fc43fd87f51e261df440b808918d24a7c19980c902f20a6c3cb87ab0282173426e94b096072c0c0ff86231c092c0e6328dfa9603535c6fa4a9b9bf600b48028dfb00e232cc65781c116023814919881520e2431454d8b031c0607246fa8701259a37dc2b4911924123eba581cdfb16024d9c7024b01839a188c7014afda1be449c3f84a9b9b322a6c0e68d0e9537366457b8dfd195e2a6a57bcd990062430c6fe4aef95ee20545774af79b3201d4687907502221fcc13081e515ee37dc2b4912102e605d40308ff095ef00c48ef40759b32074c5778815102641c43dd8f131e2e01d2577d3851bf92b8e0e28cfd22652aa61fc935f2306159254dc1c1095201c46fb8cb320ea0fe488c856908a211249a6914902ae180c54cc6f10cb908fe179823e952b07347144a798c4214c22d0c05108ee168253ac24106563c8c5274a71855a1a8a536c33f1785295e1fe8c831f8e13d2527c66d247d293633c82b282ff05fc034487d862a3e1a07ec0fd10f9036e06d8c4e948310cc8f14a3f8386492251ed15507fe15a488c9209099a4dd20d6c1ad25ed28ce2638452946313142294a2f8b2a097247ec02f216e1e343c787f30ef623f41c54a2183d6348a487cae3204923f62cc8c6891e707e420b92fe8d671c9c3948c0889cf10242e588411016182442487c71e2607e477a8f37011a086c987832d27ee139c99686b3110121be2e68f0c84d31fa413447639e4a3fd443947158e6a38fa386cf0f25151bfe0f98f2527be086237cca6d059e29e2364c5010696036417d865508d51a9601780350816108c91d83a92032204c0bc829b1e260d6c04487af0cf7)) (q (ReplayFast.packedGroup 6 0x73c7164539870614e24c6c415090e42f246fc3b921f11d0635b86750e821c1246ec4cd220d1f7e15482391fd11f4639386ad24891dc62ce8a348dcb0c243ad82a10456515a35fc1e30a19190633b856c8c7f388c2c4c51f1c4115e60e38d9e8a07162471444ff839a399227ec9790e6a25da27cd061004a42b2233c1cd1b410d6e0e28da085cb033c1a584f702961c848c4852c84d30344067850e84470cec1118372849719b412b922106b502ae63180ab183a31642338c5908f202dc62640ab98c6316461f873905ca199c14c80ab04ae1f2c13440ab98c630fc62c82e50cce0a6412b87cb0fd2083c61f82e50e720a641ac832506520c9c6028c2b04963e7c05542e585ca2d2423f847915ba02d4626446788fe2b72055c9cf139a11e423f8473189a2b7462985d70d32034421980ab22ce0a2499791e285b3033c511429f8cee4aea0f4d00100ed06263d293348283470498a40e581de050203ecf23268900ce11e833f0e9e3ca455b830b16460a7c03681e900fa18dc019850309da29b2019c74f047a2adc14f81e903820cfc591830b01ca062403e863b0c6e1864309860500da0dcc15682a9051609cc79482cd09fa16dc23384f914da128426d80990b2a012c16c857909fe00cc31f8b8a8af311fc2398ab500662af216cc57905b219043ef8bb7158211dc5dd464198e22ba423b8c6a85b32e1c16c8b6e806703bc019463f96e20b645c6457998e62b1c57544f9867e08f43a78f290a05119e30884f9140642a423344fd847a1d3c31b806d067e0dcc1548f2909fa13e4501801d00d2026227ec74f047a0cfc1b982ad1e522b5a14fc23d012d062655b830b05ea1d3c19f823d06e609cc7ef8189162a2abc01384fd053e280a281caf1140513fe5b38b0716c62bcc59482918ce24b2a0c4c33f047a1d3c7948ab706162c8c38f8af10311039614880e5067e08f43a7837304e63ca455b82f509fe053c11e833f0e9e03941488f29156e0bd427b871b0312264423f88de89ff0bec27b850109fe2b3c2398acc89ff11dc23f8c2c85230cfc11e874f01ca0dcc1568f29156e0bd4569829105f613dc2808c3308ea30ba148cab7067e08f43a780e506e60ab417a899704e6062438d814e83131afc360833f047a1d3c1b98fdf2896140c55c40e5956e0c3417a82cd047a0cfc3a78b23031213fc2bc8c15170a30ec120829101924d143e487d10ee20394025864117fa18fc61b86130c6e07a404a4641847a3e5231fc68f11b915e611e82ad1fd113fe3a78ab705ea08f419f8f2903122b4c3548aca83130cfc3a7823d1e52062438f86132a060bec55b830d06160bd41668b2306e60a2c154857909fe2c847e086e508ee263227fc68b0c7e2e745bd8b27182e2fdc6098c11019219840bc83330b3613fc399864123921a7a31fc66704821a2c12b87c90c7e2e8c5b68b9711bb05f433d463f8cce095c3e482410d1618fc5c18bfb02f219ea31fc66704ae1f24120868b0d362ac40bd867b08fe2fe22bcc6130c0a2b1446f8ab315aa23745618ad1157e05e42cd86e5159e13fc399863f2366219c2bc46e58c2213d414fc07d012d062655b82f5047a0cfc3a78b2303120a4c14f8ac483132adc17a823d067e1d3c0c48fc10dca237c298852f14ae1c6c31b46e588ee14c429784f10e36263452b863689ff11fc57c8ad083132adc17a830b061a13fc11e833f0e9e2c8c0c486e5184e170c0f2863a8dcb0b3459286ab08fe2b1456a86670dc913fe4c7847f11b9062635f86c10ca61a2c55b830d05ea0b3411e833f0e9e2c8c27f8b2d186230445c08acf1576090433381770312095c5fc867b0f912cb635f86c10ca611fc5688ad515761ccc0c48e2d03e62b0a27fc6ab0d362adc186830b05ea0b3411e833f0e9e2c8c55884ff15f22c9623f8ab295f311fc55f8ac515aa166c333873309663f4c34f44ff8d7e1b043458ab7061a0bd4166823d067e1d3c5918c11174226445678c35048205ec9a284770f9230b433d8bf90c32512c31b84ff0bfa0fd255bc74f25552ad655a8473156d2bce0bd817d15f12bc601380ba958f2e245dc8c07164a2d6255dc6131762164c1bf841915730fd42fe863695632e145c0847f15751f7e0bd868f10ae20f43ef80c9019a2b1c42b88370f9619c412c42d990ae20dc3e582d915722dfc23f8b7c85b319c412b82d915e22bcc23f8ab0964b05e47ab4b2385420c141b64b2189e2134258fc5b707812c761fc920c963714ec2c78383005518f6223844f20c5154e0e981f3290a1734002800103723c3c439454f8a9e18f42a9448189022cfa58cd2cd262921d637886fd223215a4224887516012c5e5518aa10e6a29f2589cf4926d64a921d7c6990d2e0eba588c1c125992c3e63b8c790e6a3112586c58728712c2e8428445206e491a2ffc27304de053a2f7c5ef0bfe0fd2584c3f7089a33b2582c05b017d2c0e57f81e503052c060f2934c8deb19fc22946eb8dd61bd481c4aff8de21bf481c4af78802048c98188fd01312bbe09481dd0a192b8613e826f035d13ee27d92c88f5b05f4303884a82830cbc7f181410f5a1f92557c33d029d2a6e0bc8215032d23f60f0935291e7102c8619267000243ea1c6c3790719202e25081088f4f148c71a406b834a53f403580b302d91c362e5840b039a07fc56f800500021c348da460ba16e) (ReplayFast.packedGroup 6 0x2d143978b430b1e1b941d586388dcb00a437281728b1f0e0c1bf86970b1e2bfc1388f5c968b0e0c1bf8a011f52252a5a1c38306fe26ac7d4893293bb17cc66881d307060dfc4fa86970b16163c3098aff04e209f44fd836d0e5e26a24eac37f0b2a0e0c11388eb13aa27742c5861303a60df41e08b3a93bb0df41bf89fd0b3a27d458f89c293ab23ac11385950346074c4ea89fd15e627fc4a1872705523fa450049d587060dfc2c5838306fe3ea4309894712921c9c4a548eb8b2a0e0c1bf88eb0b1e09c47ce48eb8b2a00a447585fb0be63dec0b748eb8b2a089c0e989ff11d628043958f59135523ae11389ff0b2a0fb41ed88eb13560a7c3018033118d23ae0e9838106fe1cdc4f38f4d26d623ac4ea847113ba0cd62788462844f16540e9802919a20cd45a18b4f030605cc7bd8681044e25745a285970e5e27ec59cc6950d6e40e24aec9af0b2e26a2113c335169e2d0c2ca81831ef6257401481730ade068c1848b4d044e2ce25a7cb43066a15bc2ca81a303a617ec0f28b450b2e27e439a8639169a26a25a2cb43066a16545a287111682232a527c28d149d2d36a7a8f4f075525764b1859712b92d2e1f683e316931f7c15484e30c392d169a18b43866a16541be837f168616641e089c0968716541be837f078224d219ac59503460cd431c4b3380ba02fa575c59b138d0cd62b385f70ade2ccc5988b350be6074c1c18381066a0eac5038aeb164a0be42cd8b2f8362265a575d3b103460a847f44335966617dc9d88b310be6068c0e9861915d60a84a2b82f306692bae592859b140a2cbc5044335804600740138aeb06692cce2f981d305622ccc5a1859516821f7c46c4b338ace2ccc15885f30bee15bc1c18381168a0eac503889f11462d1e0d888ac968b074c30c88d3119e1c9c4654b438b2a074c59d8b4186fa0dfc02f83c4967f233c465873511612cee4e389cb0e4e273a599c595034618e2578c37d06fe34542b98d2085f313f44b44227838608861be837f1d2215cc74541a38c5a089c2f98af105f2089c2f985f706fe18b41c186230b16068c0e9837d166208845928b3b1d420b7c5998b3f12a61cd44b24b3f87060e045a0899913660b8c3978987167e28325a0c38307020bbc175872712fa26244db8b3f8d0a281a599cb3312c52cee59a8b390b362cca592cb2512912cce50282eb135d08862fb837f0706162c11e91a304422cd459c81c916652ce61be837f1d3a15cc752422186fa088475042f986fe18b41c186230b160be2598c02924a9089e1bf862d0706188c2c581a3044e2cc417cc37d06fe0f044e1422786fa00a4750822705f22cde11a816e85f30df48d182219b9207241be82f9113e0884451422787b60df4117823b044e020c6e482f903922532598c3ed07b62cc40ed8602966318b42fd837d00520dfc99c816f078a3dec388c9c10b2e271a17cc1ff1d91068e31681d306fa2cc468e81a30c4634820d1c37d06fe345434a8693050e1a5c1f583e3004e15cc4fe8a010e4e1cbc38889ff1356346417c830f03464082579caf313fd2cce1be837f1b8a2ccc6e64b3592c6257c2cd892c966753bc89c4b3183be0fb41ed862d19a22bfc301802915e24b7a597c72b135d2c964998735128d2bce4fe873513552bc60e9837d06fe0694158823915870f1446cc99f138e1cd44e54659805a4094838909c878f196472241d386fa393c0e98e8515860f1c46c8af315e218b4716809b038a227a561c8d915e2074c6f883c715e600a4316809b116a170c2db816e878f236457883c71a9637b459891eb1bb90f1e01883c71c5a3a045928ac30c752c9659881cf23de39a2561c8d919a200c40e98b3115e6339c0c18ac315fe53e469743c7878e09741bf88d903a62cc41c18b250c46162c4e185731de247ac6cb4b259dde47ac6ca43c786fe23641e341d386fa393c592839f15e236cc71681d315e623645788b2e96630dfc72e4b2f8136227a46cc37f11b23972590c4110aa523667348b2516422bcc2028b2f1c5a07144aa889f296e017446c4b2f96422c9412e8779007a48bc3118e8684470aa41114b2d938e2cae23989ba9653238c23f89c6964f0e041bf88cb08fe11cc44692b511752c965788db2821f0fac0874b2186fa393a579c1c115e639a2583c68102e12bce578837d06fe36cc72e947f1c9d2bc67348af11c5a2bcc8d2837f1cba35ac01a86231d0e18b49178e8085bf0b7c16882d512c90b7e4a982df1365253e583894f05de2662583c2d705b6259257cc0b311512bce742837d1c9e0dfc72e840515e238b41ed8af303fe3a1c21188150fe6189c74088531e86023c6b54af386fe314472e4af186fe53b472e4aeb87da0f8c574c69705020a1434a901295bb0f6c041830b01012b5ea0d885695ab05e433d87af032d2b4e5f4925a95a30714a3f4acf805a44d2566c5b711692b2e1be837f078622d2563c37f06fa0f02562c9bb264e238a561cc9316063652560c9d313ae2afe1c0837f08fe11cc47292b513a12af633e856c8207040c9924abb88e223b255cc8fb13120b844d9456587f2159255bc08f2a252ad61398fd89567010c6744ab183fe4a12557cb2b059e0b9c59c430180de126ca71410f804e0424180810e94af0ac492a4a35a07648049194a238eae29c24e6c49f25ad26460f98e90931f11f454641cf9c7e))) (q (q (ReplayFast.packedGroup 6 0x1d5446a84c512060fac1ed838106fe52fc139902d08e224123f0c1d307d60f6c013891309ae1cd44888a4d21991c0e14d8ad4898700a433e8b06878f1c0c0604305834e4ec2041c7e103a60f6c2618305010608f41b882cd11b60214948830f060e2534138826f05160aa41e382070c3214c441943c78a6216540e9837d078e256c49e89711302092c4f7494d847a2ad40e983eb07020f8c1bf8fe906e620cc19e94670a59236e1828083047a2ad41b884c30fc2008c0e983eb07020f8c1bf830d006620cc31b88db06e60cf4a33852e91b70c34019823d07da0f8c138826f040a18742d68b3a8b8f03bc04e43058046130c2e3837103a6236c98e8305061a025c57f48db92d2025c44f45c786fa08cc11e822b0472227c45188db27620bcc5a344c38fc200a42e084c304664952261c5c701060ab427187e10b8216ac2da802306fa392c014837109860eac2c689311eee25322e3c2ad09c61f842d585bf06fa08f426183ab0b8d020e1ed8add010608cc1b8496986fa089a43bc67f01811f86011837d1c961f844b48add10ee0c2c5a9830b060e08e49d84877804625a40148b31046608e443b816e9663008c1be8e4b1eb21f844b48add03a62cc45a9c58d113d2cc6182830d15ff009c46588cf0e4e234c4eec0bb05563fa24bdc4f70e4125a61be837107b61f8411980830046236c44f458b87060dfc2c548db9b9607345d547e1847a1f8243bc38306fa00a42b6826302d91f86011863a86db0c8419c8372844f163472541a3854202ea011c22706fa39240d1861f04120db43f0861f0046068c0e9837d126225e44bb87270e6625ec4b8833f289613c44b78373055620ee23b88da906720cc41d89f30e4e27ba41dc72d0e662832419ca0514121ca44f545c7926225b21b6c36d031e17ec2e347e180460ab41b6818f005220ea2a7c5bf1169066e419877304b1060e2df899e8047066c0f2819b0306008c1b6818f044e068c0e9837d12a608444b48cd10a9e347457f89b3166226bc39389dd136d153e0c785c683370db40c7819b0a9e171e014938a8a9f008c0c1819b12a6089c1be81c31d41066e01185fb10ee079c1b682270346176c0e9816b1352153c41987b716a625a42e389af0336012c3f045c790ee21542d585c696a7089c2ed802310ee05ac4d4854f105a20d41b681a3168626ac42b86050c72171e011887702d626a41b682270bb6153c4d588330f6e063c1be837f227a26bc2e3829d24ae012c1e14b4387060dfc30a8efc90ef0db40c780290bee05c2127ce33056e38420cec0ef1c19060e1be81a3044e3a3c1f6819d07b621dc746861f030607049ba8db51262093a43bc19d06da17ec0c7802902dd06761be81a3044e15847474023844e068c0e9837d069e008c43b8e8f167e0672581c5bb139506761be837f034621dc745802307da0f6c0c181c11d1a4dd46da91f106da063c014817106fa21dc0d18023044e2c0c74482950bb606743d8913d103e2d0c2a789f89687074c39a82d516a240f44cb4b0386fa340c6808b02967f16dc2da88d890ef074c1be835110ee38bc664856106fa3314581494b9296283439889ee92971cdc39589f290ef074c1b6821500460d3c0d188771296277417c49679686281439c89ee92973d3442a936b11af009c05f487783a60db410b8023004e252c5a8885526d61b967a680be8047089c0d181d306fa008c68e8d1b1d1e2bfc1a88ea080470db40d181d306fa008c37282490d0221dc46b90390d6e1af44b382171d120b444cb872f1335259e4a585fb12c5252e3978b3f12cd235e68183511a1121de124834f031e0df41898aff05020a14681861f042e081c83446e586da063c014856102e10db643b836d004719d434983ed07b60e0c1be838100460f8c0138f2b227a3ecc136906f28190db643b88d70416074c372836d1296251c2e189c692971cbc4a585c3139d0db61b686e5126628c62e1899e925f19fc518487786da1b940e98877125d2d46504872b140924be1b686e503a62c942df893491af068c37288d7125e0df430f8930967f1cd439785fb141926460e98b430e6a1cac94a8a089273074c4d989af0e4e1ccc4db9295134d24de2e188d8926307fc4c848f587d6009c095810891af1b940d581a307b6235c0f38099010523ae71783511c39235e0d585c3012a22d243bc5c30b8223623f0c095167d152e39a88ca86db1b940d181d30a960aa43f0887706da0cfc2e185c1167521de372854b0fc207942dc81828fc3152c15481a300521f841b68309061a17cc0b947e183460a0413b8aff06e1152e014854b0bf617cc0b746e780c60f0a2a5c6e50346074c4a4861f0a96251c3938733129624f419f872309e224e47f482ab08ee235a2a5c6e50346187c4a482270bb60fb41ed837d0b5616d415689430c06250429986690a9620c443b86e706da515c3f088eb125e252c3038e908dcf0ab4166830b05ea23d449886b10dce12d43df8936969f0ac45984b4d88de26825a2c733134d2d0e39a873713d5277630c863893ab11bc4d148eb867607cc49746e5844e163e1be8e48844f165411388eb13aa17ec2f9858f070600a41bf89fd1f5205ba2c7c9d50be617ec66882270b2a068c1f683db070600a401183e313ba16742c786950d6e41bc57f8f8702e5162e309858a8b1f17cc2fd8cd103a6) (ReplayFast.packedGroup 6 0x3c1c2de819b026a0444041831d0b1916f609a811103a6066c4b384cb0a960994130858d826a04440e9819b12ce132c2a5837d033a4a5431388ea833b0df42c68735132e0674492458d86fa26640ce892684cb0e0c1c08f0504ca281a2a5c3eb004e04344bd810889972d4439a872f1419066e0cd824f899608be01182df026a020c0e982490d022ce4013811107d60434365837d045e26dc4c4872d1c96098408883db06fa0dfc2a5808503b2093c2c68e0f1c0e1014a3090408b1b0df41bb837f01e254ac74e8e89080a173487890408a970df42a5876b1b45152e1be8e2e845f09243408b3906fa1cbc117899a899704d4088808303a6009c1bf80c1017619fc2eb84c3098a132c18284fd8d2a1adc66890388997268c23989a6898704d4189c111004e030417fc67f06fa0e04229419d85a606720cdc1350222020c0e98027135e06540cd8251898a030409a8083135e008c12882df8d021af417f870484a30df44cb822f85a60984717419b86fa0e0437a80230e1204d408883db06fa392c0cd8313010a258ca66858c8337044401380c0832b044401383050d2a1adc66890390cfe3eb209ac08303a60e0c1be838104a2066c09a85c505be065411784cb060a1a5435b8cd10de640e426181a711d508be0148937167e05c20cac2df0b8a04d40cd82510106008c0e9838306fa08bc2b686470cfa152c4c28a0516a20a34527858b2a061f3c57984fd0f6a0654592816712c606c44cb903d068a04b4165419582fa0df41bf821515360654575804b0789152e011837d03a6171411783830ada19f409a82510e6a236c7c688ce845f0b7c014817102e6008c117863a85bf171409a819b04a2020c01181d306fa00a42de8e4b0bd62c942a582df0e6a1b5c5a8858b15e60c44a0889f70b323a82188c38306fa4e5216fc1d30b8a008c128819b026a16f42f5837d05be0c442f488ce8a9717ac0e981350b8a008c128819b0b7a0df401485dd0d0a098c0b785e9119e0df40e981350b8a17ac2ee826300521a140b785e90a9517ae011837d03a61714128819b026a16f4725816902ca236c39a89f70bc2258a2eec59500460df40e985c5010609440cd81350b7a392c1c18381164a0a542ee816b0b4a0b7c57987350dae05ec5a88963140e085c4cb8197064e1eca2eec37d00520074a08816f016617a488185dc8bd308d447545dd86fa0dfc1e188d88b8b008c0149343293a16d61c1837d0cee16d42b645bd83a6132c18a86811f260c1618289f30e5e27aa182c7390e622822113c9c103070df41bf85bf078104d61288029026a060ca0882cd010626a4011837d1c96089c4be8671060a26bc2de8f54844f0c5418889b30bc2254a0c1c083026a26a40cd82510046074c1be837706fe060c4d986691c961b5c36685e10bba3a746828d0712a6089c4d78733134e131c4d0830502ca24cc2ce8ea10b8a26ac2d6899e8b8b14cc2a8882d1c661dd4202842d23fd0c164d4838300520dfc4be817126823e6c3e789ab1062165c2998550844f060c09a819b07d60f6c0148227099e19e489e8feb02e1089e04181350336094401384c7044e2154372422780521714a4e4183826a066c1288083099613344d389a1010600a40c18479135e3deca5741838106060c23c89ae826b066c12880830046074c1c1837d026a089c265867d0e0a269c2b686b7136e1cb42da89ae844f020c01181d3167e26cc1be8e4b0dae0e0c750856d0cee1a744d7413584a2020c01181d3026a0c5c0eb8b3f0c7504d6128819b025a020c01181d307060df44a98135044e098c59f856c844f26cc0e98029063605b415889af0e4e3c1c4db4135826a0e0c1be9299062a0c14113419b84a2020c011837d0052066c2f489b30e120c5418b85eb02d917162e2899e8bd3074c011837d0bd21b2c04180290c821d045188b3f28211d060e9802306fa1b2c0418e4b0daa26bc39389b71d7e162c4d5859b164a23dc31d464186fa074c01185e9070616f432081d300460df42f48029268650422dec0290b6a1704a08419b86fa074c0118f6103350cd61c0837f0669066e128802306fa00a40cd8709062a0c5c2de85eb9f6a05ca2dec19b04a2008c384831700520c540b6419b8b7a0944041802303a60df472588db03361d040e0837d005223ac0f194110a7e17ac424878900ee368a0cdca0505320e0c1bf816502ce3e6c4c389f915e6199c2cb85330336154246dc1d3140a1cbc506802306fa020c725896505be236c27e821311ee089c0e581b11d1226640948f0691ef0df41bf81a7034a2b0a46dc3490c32411a16fc96503a628143978a0d0532020c011838306fa00a41c0894902de05b410b86850ada281c2ca85a513322bcc19382df02f6065c3d9c7b30fd60d523a0c235119d16f62de874091ab19e4229474180460e0c1be87410cee2c0c2b64741805244f40b88f51139516f6128802300521c2433a8315062e05cc1c1837d0ada16f49d842518e822444128913d11ed0946013825101761d0448880291e9a0acc33b934a8e831d0404188fb03a61ce429889088e83020c47d81d307d60e0c1be8381004e1f843a089110e721cbc48489150d2a1d1435b8cd102121bcc81c8f050d0223e447b82cf1c5d1d0604188fb0fc2008c0e9838307021a4c46a89090e62245466886f30e81235604188fb0fc2)) (q (ReplayFast.packedGroup 6 0x9f4138823d06e5031607886a91396065411380f10d52074c39480c5031326fc0c489b8818b074c39480f1055a1a341c0837f137e3d642ca85ab0b82270c49a817b227a25fc120828f033a26ec8169327232e031447189210ce60cdc791419d851e05ec0e98729137e19a4356842b033a1dcc3db8257032e0b34107944e833b14cc346883d0c861eb4120824312da25fc4c5822b05e6515a078c07d0306267a03ec1d300fa1c3c39584cb0306272a03ec34f03a601f4506819d140a07dc4fc80f10b2a165c2c58af281e301f450681d3033a0d3c502829903ee27e446c837d06fe03c430c824f05f220f43db83c10b862a6c59240f180fa28340e9819d12ce0d3c502829903ee27e446c833513c20df41bf91ad133211dc23783c3078223bc4ec804b0b5a170c05b8af3164a03c44c3424f8c0a186430982f915e605f442541f783a60d3c0ce81f711b108be2d2858a83ef0df41bf8b1e833b01f40ce89cb0b762b1a0c4c027149a1efc0c48fc4833b01f40ce85bf1395067603e885513963d440148170833716fc9b540f18b3205ec167829080fb074c39b80f100fa066c0fb894b2a06191c7f5819c83ef066c078807d045e06540c18b43139e0cd4a8186470d561b0c1598feb126a26e44e088e31376262c4e1829502f619ac06586910856090c19392b8833b07dc0ce89e5032b06545a741f78b7e26fa0cec53f005252ba0cdc0f100fa4d0c078807d033607045a782eb030606742ca85ab03ee25cc4a08295049644f44c141f78cd217840fb422f86fa0e0433c81890fc2114a0fbc93512da270c109829502f214cc90f419d81e2066c0e0807d169e060c42a89c105d6273c49a896d12fe162c14a824b0b32270a0cdc0f100fa060c47f80f100fa060c4aa8177116906562fb85b483130df41c084c711a904861c1837f13863e6c49a407d83a61cd41a7891112ce132c03e8925024206244cb86c30e420d14a8184f10e3e0be44ef8613019a2bcc0be84cb0e6a40f417e8985051a29d20c4c1d30e6a074c0ca8189119608b41044189869e06220cac4cb069e18640c4c2f9119605dc0d8896282ef08d4a6a4135826a184c30c8af302fa0be209ac17703a60e0c1bf859315e605f40bd82f9164a0d24823412183a60e0c1bf868f0d222bcc4ef86130b2613c413e872280fb074c2658967069e0d2c4c884f71762186457982f902fa0d2c27b81d30e6a25ec4cb82d50486264430c8ef706fe1b245d88c6f13be01f417281d30e6a2aec4eb407d816a02e44768ac9130a032c03e40f183a61cd41a7802702220bb409089670996152c09a80bb229a02f41328997064e0624492834b09ee2ec4078418986fa0e0407781890952114a09ac11103a604844b384cb0a960d3c176873506fe04d4492819b065602dc2eb8985032a277c120828d268a265c34880cd0f921f2c36187d50fd2540c1aa81f705f1066e1768111004e03044eb8265096a265c19380ef0311048608880270242293489e80c08243044401390cc81e32bcc078868f0222074c4b384cb0a960d3c22082ed0e6a008c1c183810952113c503899704860c9c0ca80b711da0a5c0c480ef124a26448c5861913be0be4065817d04d61ea409081b118d906561768111004e261405d828d268a1f247df870b124a04d61a5952881e31a3c0e984cb12ce0d3c39a837d0702114c573868718b6540c4c289df05f209041469345065205f43e487d5019a24941a59360810711c44dd40238106008c09a8111004e030452680ba810744f4011c1350106008c0e9837d01e2066c11782df049e06545028e4b033a0c444fb85e112c63e34465419d92ce265c169802702220fac086837d06fe0c740ce8e9d232e13dc4ef84591c6d065616f81350336093c4cb822f004e04441f5810d03a60df40ca8745124a03bc65a8b3904a21a04189424f849e0b7c0e98735045e03c4041837d06fe162c57983770b2e27e458f88d886ef03c42c742df845e04d4088819b01e2020c01181d307060df41bf89af13121a2c12182df13662ae4725858b0cc21b3436a873315e6269c2de891f12720d2c36484f70c0a18644d182fb05f2191c0be856d13522574299884b1d623b1441b845b105d0b7e041824f135d08be04181d305be26bc4db8727136608bc261808305be08bc4d781d3136e1c9c4d98305026a04440138ea2845f074c04182df135e26dc393822f13650b7e0e98135033603c41be84cb05be1cbc4cd82d319a20ddc1ce869d1d410e761c1837d07021bcc94c86971a3a27ec2cb8a0086ef08bc26142df83a6132c0418305026a0b7c12882610625094609a8111004e094216fc1350222008c01382510e11066e09a81110106008c0e9802703360c141bb82df09950dde0e9808303360c1409a81110046009c4d789b70e4e26cc16fc6bd05be0f1a182c30520d9066e04181d307060e04503819b06ee259c4d78b4513650dde09a81110046009c16f8876833704d4088854b1e0d03c609a81110106074c0cd858d135e26cc3938733136e269c2a58f07026a0444041858d03a6066c4d989af0e66269c39389b70a96008c1be8e4b0daa1b3436b837f131216f448f89390d92184c4d189ab0b8a0df41bb837f1c1a3a7471980f1073a4e022e2c1350222020c0cd8ffc8b7b262407787a500ad163609a811103a6066c4b384cb0a96) (ReplayFast.packedGroup 6 0x18c993847311750bce135801d1596018c993805700ce0df41bf8765163e0f042ca82f31162015c467829d04d6007456580631176231417e835f15f2224217ec2ed0e4a198434f886110521d3446987d108ee22e444689ed016e22a2110c37d04423a3a17cc9470b2e250217ac37d07021a1c22942f384d62262172c677003a019c03185bb15c90b861398283035d095e560825708fa11ec4f5425791d2095c476429385c2239c14988e485c30b84149847513a50b864ed847b13a10b7e3b0874f05b30364157c2d9055e276c23f89de85b323a4476847311cd03661f5838107c60dfc231902d01b2142a159c38106fe036423542af88ee11d44f5429388e211b4474426b84d65022145c607249d09a6014801d004e09a2135c5c3116909a6593932480fb01f401989b2818b00cc0628a0c84cb36a436f8da0826b09ec09a425788f22afa127c1c328dd092e1168f94848753c451e4241847a3fba117c695095d089e2009374844b010c52f420d85d62dd20cac7650329081e018838a80ab1ca402a41f7855e0b620d1c225041906763ae9530831b19d4511414b887213ea08dc41b023500ce3658032826b09cca55412d8eca4a4a08fc3df235d043e2938fce80af233c019c05703a604d4019810f047a047a087c029021e015c0e98135006620cc3ef8fe9054205b208fc029003a009c46587332649043e02b81d3026a00cc419833f004e08cc98e8b2313b900ce02b80330556138c08f837f17a20074014837d078216b40c683c300ba14bc1c092b519a203144698695067e13dc9fa82888067031402b812d0066047c0d1819d06e204e498e82f5021e24542e3899a806704b409c811f00ae052c1b881f7263a00cc17a810f115a171c44841f780ae047c0cec37d003a0dfc1e183c12526440a0a5c7df06fa00741bf81f6825b047c02b837d003a0dfc0a5819d0fbe04b40fbc23d0dcd04b62a58371040e4c7417b812d09a6089a0cec13500ae031450488f11256068c19e837303ee17fa0a5c13500ae03140ce8a0911e224ac19e81a3156a052c0fbc4f308ee278a0d1c23d11a5067608f805706fa00741bf87df034607dc19f819d156a081c98e8469044f245c48c81b11239068e02b811f004e089c0d18fe8844f1f7c1be801d06fe07de11e8063078a22543139294823f04d402b81d3023e1f7c59d411f826a015c08f81f7126a08bc4e389c3053a2bac45a823d00663fa41b8820712aa0a84166896d049625fa103cfe904e20cfc37441f7826a2cec0e9411f818a273c09a805707060dfc08f8271120207dc00e8057023e0aac0348099116907de02b82a1051608cc11e822b06ca40f444c889f114622a44a7824a826b015c06282ad0306273c08fcfe901e308f445a405781e2074c03e89af0e66269c02b852e81df04fc04e405780fa074c4d78733134e015c4be8293048203144db84f109ee268c48f811f13121ac416d80ef08ee238208fc0cd00fa26bc34581d3018a26dc1c183810d86281c8d695030c0a184c17c8af3066605f43eb8839249a11bc4d48683134103be03e80c5136e074c4d78733134e13c44d184f701de02d45a640ef80fa247c4d7805712fa0a4c336825711f5015e062807d136e074c1c18381227a26bc39989a701de047c503813509ee015a09ac07d018a26dc89e89af03a61ccc4d380ef0a9604d40a4891e826b0e041c180c500fa26dc08f8a07227a26bc0e98733134e03bc09c8056823f01f489e89af03a61ccc4d380ef07d60f6c343863281df01f406289b7017226844d7833513a9015e03e891f13121ac447d8ab900ae03bc3f187e50f9a1ea408f84b5134204d447080b712fa0a4c9a24135865e090c062807d136e074c09a928e833b0cfc7cc40c580fa074c38780c51066067439389af03ee074c3938265040e0ce4013837106e60bdc843420783a61c9c4c286ad0d1a0fac1c1802706fe265c198826506e2081c1858911021a089c4a382a91f362d2c271837313fa25dc19e8607124a03bc0f98e0a844f2ad416d866d051e093c4bb8179044e0dcc19e892504af4cdc02b4227848209bc15588ed268a1f2433d82270fa9093e14782db04820cec5a184e313fa0aac0bd88ed268a1f247df87d500ae089e065892513be13cc0a5420783a61c9c4cb8265156a261416d83310cda0904356868d07020dfc127897706762d0c27189fd04e20a2c15482ab044e081c4a388ed0f9218140bd887b0e2e1f5426d80cb08d6277a127c1d30e4e2cbc4b142278516095a0fbc0c500fa074c0ce8727135e1c3c6688029044e0c1c921837103ee08cc11c868502dd089e150824f03a61c9c4cb891104ca0dcc55a833d0092249447680c9044d099611e88ca849f0a8419c82f306dd089e356838106fe0b8407284db09d2118c4ef419d83a60314387883300fa26cc502819d044e2764127825188fa23ba127c3eb07c60124134852e844f01f44d98227047a233a113c70f19a201f44d9819d0d0e07dc150837283ef0fb41f58281067214d20cec0c503a61c3c0ce81f70b862cea0fbc1d3018a1c3c0fb419d818a074c387819d03ef2b1c59d419d9292031450289870cce0a4c03e89b303a61c3c1be837f0b2a06744fc8b3b0b5a27fc1e185330096495c3d787b1106a207c3d688570a9a25e430285db045618da0cec0c503a61c3c2db8b3a832b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c4c044813911ea03bc1bf8f171d2e3c5c8d88e9a81b3015c041803300fa18c41f583db0e9a13540988096818b068c2db801c80670364019801d018a0a2c16f40d9810603c450280d9055a1d843df40f1810603144f7838106fe06544f092b501e10656062808308e627ba078c47f11dd0316041801d06fa0dfc02b83c10786012c02f859500ae08f43b281950b5a16dc55a8371006603144ff89f914ee0b344a4817b01e2261a06cc0d90416020c114824b04a200ca114c28b00390366105808300ae009c3a5803301b208a4118897912ca095c89e80c105ee06c44cc40d98e960ab419f80d88497092c5024257867e0ab43a5836e84a31d4412b420b8416020c3b280c4849709444ec4237a5ea4e12105c01d00ae09a412b80830ec203120e9c9ab05a6264a05ec05f046e06ba041c05706fa009c1bf801d041602f4041824b03a60c142df819b078a2154599424b803a0df41bf824b078509ae135859d0b3227f2148c67d0525092e00e80bd00ae01743a9824a8107020c02b830f0eb60a3a081c05706fa0dfc1e286310131020e00e802702060a2c14886930176020c376913c852302f400e828b0497082c16c4103803a015c1be837f049602f4105810284730abc02b40bd804e0a4400e828b047202f2157c5c316810a4e1c1837d05250a463ac933c851f08f41b8427b80ae0c5c95e422b803a009c14580ba841700741be837f041608ac13d826d1f9a0a2c990864d098a0aba145c05704d30df41bf824a8417007402b837d06fe082c125c05d0785082e34a86b70106235a0d1cac7003906763368a4f1f961b8a0c4d07b1c6504b618893b082431d9416f40f1851e0a4206cc37300f9020e1c1838104d101561258056803b334406c8083003a01543a4831d00f901560418055137d00764cf89bf139e007402ac9c7165226fc1bf84791372175c595401d8e62074c014801d004e1d4c4e5805505da0b9c1b4897f0166238c05c847b1371015639881d30ea6272c02a88831f0a21fc41486ad1e1626e462f8295052e24d447185c121a10156999805509b6137c49082b31375036604180d901e2048419f87471e5233441958b388243036404189bf139e1d6c0e9872d267e271a06cc9cb00661d3c4e58033010626fc06c87611659020e04189350242082c4e3812d0e4a1d943ac874d133e272c4e786ad034616e40c4828b033a25b2096c083126a082c4e38cd103a600cc4e5812d133e1cbc4e78b390cfe0b92105c75f2685062601987250cc20e0c1be838110fe20a40c489b90d06114c7b484a90bb61b820cec32d0d5a00cc392805707020dfc999819d0e25068e19686ad053200cc392869b00ae0e041bf89c10e220ca442f883510f61eb4999871312da067626d860508c6068c4dd84e9124104b63ac838306fe3e6c02b823b06e214c45a587010c6d020e02b8083138e0bcc107819d05fe272c3ac81d30416267c1b8830d0259082e3978215139e082c4b642ff8106271c4e0838106fe00cc39287650e9a4d1c4cf89cf10be085441a887b12da4ccc5a184db1386118ca2692d4833b06744e580330eca267c10a821712da25545a189c302d6166c980897e85e7020c4e3829d0052007401382f3033a272c01987650e9a267c4e782ff06d20b941be83810d0628ca17fc32d0d5a00cc392866107060df417683570fd61fa443188290d3e1f4437185951372176c7b4419d80ae33441ed87590cfa17cc0e98b39139e1cbc4cf823d033a025c97c837085e7020c4e389c105e60bfc11c89ca85ff0a74014801d004e00cc39287650e9a4d1c4cf89cf10d20d7c1968f8512fe0d5c05c82ed06d10bce04189c705cb26e40c4c46f08fa2b12041c51107020dfc3af81890066272c3aa8f2b11c609cc816808280af0bcc02b82e51169015e185805685cb0df41bf83c1003a0f0c881932705c90a4e2f985b70ad909a612486810cb9040e06c82ff0525015e08181d300ae1d4c13442e591962bd445c410382060c9c45882e511810c9e02b8675064e2302195c67f0cea095a194c6630b2e1a7a193c1031162015c39884fd11a50b9639c88ca846709d4140836a8207015c3ad805719a2040c33f8b3911a60b9411988c0863b19d459c430b80ae08e61be8381125d08ce02b837d070224bc081c103117108ae33f8b38820700a400e8027020608ac99280570d6e1a541c1838119a2197433a8b268457015c0818f6511760bcc23788ca8207234c02b838306fa040c33e85f3159a15b2081c10305ca230417988cb04720df41bf88c5116a167411588a304661eb418588c6846708ac45182f3119608e44628057107a1edc3b8889f04660c34a27422b82060bcc465822b06763ca423e888c85e7060c45a42e583a6015c39688cb0a9e0632081c05700520074013875d0eae040a11cc89905ca015c11c875b116a170c31c42e59132015c1c1837f19a23e6c17982e516710bce7d383aa85cb015c340867d00523d3c186817284d727dc2cd89f480af233c02b826b003a2b2c031806700964c9c18e82f30ebe1d8417285bf054e2b9432f8329152e24f44f28981134e05ec2cc8326865309ac00e8acb00c6019c17985bf21a222e2193c2e72a010bce17988ca863b09ac00e8acb00ce231c189c37d06fe0c2e2d683c085fb0df41bf862b07810bce179826b159600a4013801d264a) (ReplayFast.packedGroup 6 0x95e0d1822b04ae09a4135861f044109ae01b827b005a09aa13dc40504f60714256427b806e09ae6d8851f1011095e0d1822b04d2095c0d1822b04d2068c128943b226a368a134cda9159e388a12bcd9f27263872128c02d005e368a124d5151b4508ae124822b0096543a124c22b0346187c1248251000600bc8aa885d29ae048c40a8e2f013a1e7497042518c3e0924128943b1c390946a7c943b1c91092672291eb1cd908ae12484010346012ca698251080a079c2af93a9088208ac28642519ce2388c0f391550ad2446489090cf1cda170c8894249834600dc124825104ae00bc726922f1c91095ea1d8e4d1c3a1ddc72442519c8a39c473695211c4509260d1824904a2000c0178e4d1c3a4554a6b81231c5e41f404e425183ce068c12882571c9a38742b087aa84af068ca1d824884a30924200943b1c9a3874919881503864744717848d04710926202945d1c89090608c908a845708ac93342298c96129a0d1c1a31c8208a46d28241073e3964311804b034609241e282411c8208a46d2839f1cb2076c01793c71cb6497c9198e5324ba024c40a92cd0dee0ea437d86a1131d092e580817725bd092612081a31c8208a45178da4848308a46d281a31c8200bc70f81c5200908a60d18e410452076401790c32436394a114c04b29ee08a211ec0350816204c40b8f130ef6022c0448c690e06432a114ce5926b2387a0d1c1a31c3e08a46d281c5204a41c440a93091cae45f49c28e52847347e404e42298346387c11c804b047a08e472c83fb0ac645f48258e530882147c214881510463fcc11486bf0d4a38c211ece5907f60e54817853f27e2108a11ccccd0096090c88c91551ca61104a878e5b246608ae40a88230453044428f84b90246123404e422180964d720d1c04b0346483c20583fb245204c49bc83951ca638c42b48e590417108c40a8ff30d49068e0258da50346396c0c581d387f215a43168394834700b431193651cb1062e3868e58830f0724718418582de05d40ab86870cb9060e00e89b482ef06142d48f7e825b143405c93a88243174c8a18648820701bc252904481e310e421d915307c90366341905e81af04c490d806d09360312067c843096d031600e80a1230e04248d4814f019e035c16180ba81071cac3978aaa80f70adc04e4057803a061c0c5802a80ab00745e1951f05f500a620292ac804f0dec24390a480470b9c0ce401d8046060c00e402381b20074189802706fa015c041837f0052257c11a80231d163a342028423018a204a011c08301e227fc00e802706fa015c01183eb07b60dfc02a876513ce01ec48684d509663abc75b90111b02017416f407b804e008c3b280570052257c00e807b04820b7a02ac08301e200a400e8239128626ac10a897500aa020c4d589ff13fa007411c8943053a009c011872506fa0dfc500832d02060bb41ac87eb163e218c9a389f48207015c4af823529aa2432078c057010600a44af823513fa007411c8943053a009c011872505221d0c3ad89f514024d1c4348f8501e209ec48640f193560cb401380230e4a31741ae81d3042a0c0c4ba4029803a08e401481c101e205ba062c7fd09b1020e04181770242040c00e802700461c941be837f018a068c4b18965025a05a433085b7125a0f140bd829d127e012c7c841a3818a05dc013802306fa1884317862b0bee3b241108eb9004e0fb41be9233102a41c43dd822715c637220bbc1210492009c011837d01060314375862b1a39048611581110206009c011805706fa0dfc090807b010603143158eb91d623f9c6e44121803a08e49d84083804e0df40418e4a818b05dc081856f003a08e42fb8b34810700741be837f163e0df400e837f0786009c01181a30c4a08f40bb837d06fe020c74582290416204c78980c48107068c01380230c4a020c1bf802706fa048410588131e2640ec7204121804e0df47214083803a015c02e81a3004e008c312823906fa3aec10588131e26092c090808284970df41bf80271e363aca0d1c23d003a08e40bb85db020615bc013837d06fe3ac474781a31d7218d481786050846020c918423d803a08e402b8029166d08c6789903a810705dc1188083128d08c601380230e4a08c44d48ad7126508c60be802700461c9410a829912820ca4433884a8453009c011837d1d7218c4746420b804e0df41bf92330846101475941a3804e008c3a78057047a0d3c2ed83ed06fa0f8c1bf8eb10c6a3ae4747861d080a07b48118422832b072c70d41038206070400e8029047205ba0bbc56f003a09ac11c82f8825b009c01183ed07b60df43018d170c4218ac3758af11a39040e0e080d901e3007411c85b70259036600e802705fa008a062c02706fa24c478d4083842a26ba03ec93128d900ce202949723ee0e82013c1a3004e16fc00e402786fa0dfc00e83c1004e015c00e8239018a00a40bb816e804f0364041803300fa015c00e80272336040a06cc01d0472031401480d905ea05c206cc01d06fe0a2c041803300fa18c4312838101b21d9c28884c70a4e118c3f780f10416065401e82291da1082e1148ee8832b082c40287950329082e1bf820b045308240ff8977107625ba105d0c11da1065604581ff1ccd03c602b8083006601f431884410c4a0dfc3f783db012e02140e084212776205440980010f76)) (q (ReplayFast.packedGroup 6 0x7b481e922c85cb387c20282e50c7e1082172ce2b25ea387a16cc2d926b2102c6858e5885bf4d6472c42d996ee09a214ece5b053a38c2161c81510261eec789918c853b48cc40a88130f763c4c79b800b28690a4e44382919e26204c9c24269813a0a4c14e82911c3e0dec7148e2304d2386a148c29d013a0b0c24682911c62396414bc1170dbe102c14b42c3855a0a7604e829d1c46386c2468117055e188471642b3a056204a14ec09d056653b414e8e30856753b472942af8db2148c978929e852302742468405007a07c485e81f3110e20941488e3a855b4d64737429d8816108c40a88130f3a3c4c35342978846205428f931a85274f1c04e829329da396c7188e5303eb173c0fa81c320fa123400990ee85274f1c70f8e2b1c460dec2e791b1091a4762148c78d0f3a1eec970800f801e06da135c3a51c4d03de3c880f684d310149f64257880a082a128c6c7059108e600993ec8443110c28f8826834710f496b417ba9c2391a065c1dd29f502165f98da880a346c47414037806e068c042817b019601440258f7880a3217440a881720e21dec028822110ca47c40888119038242242334221880a217440a8ff306f647043528485091a368404e879729910146a488da8806f02140bd80cb0346012c01b90a11b5e47c443284050846072471d81c127d500de04280510346217440b877b006e188c6d7886523e2044467881c1211100de042817b0196068c01b804b044248bc9ae8e828443217440b877b10263c4c808868f080a36b4672802d24ca47ba10ece6d245e39c2042c051019607641fd8085044204c410e422183460dec20280510196088442e881507f607640428123242a027210ec1a3043a0884202885d10261ff49308455102a00dc1bd87690b9a470409c848509ca39ac20e84c122de143a110c0cb00a2087431181d907f602140d18221026239ba110c85d102a208c0ec80850c523a14291811126f2048c71d809d0db249c210ec1a300a205ec06581d907f6021410e8221006e10141bd885d102a3fcc11c922f04a214fc2e682570bca39c40e593171c79095e7f986a5238238f42468aef013909460bd80cb0096474a11cc85d10260dec73f8131024639b4a07809c844300dc73e922f1d0508760bd8221019505ee028862700a205ec0d18ccb0b2a083c6d88cf519f218b432c81cd1d0505ee065920f00a1032e0d18405019605ec6d1886523e204440e081c91c5e42243bd923c82f70874065825100a2068c107817b23d60e7c6d6421d819609440d1821d1b4608e47259205213508e63168050843b51140d140cb8196539c02840cb819608740d14231a4be39c2115c6290a610876a228e451c9621744098f13102a3fcc202837b0d4a47048e38e2f03771214246813929920272065c05103c2486c065417b880a4e9492e885d23d640447a285330cde205c0bd877b243e0a6c94640cb80a2068c01b862d019647ac91781538c463932065ce6d287a3922028c0510196367c0a98e2926c6068a065c1bb019507462e681cb0bc906ee0258fd080a3068c56780cb02a606ec20281d110ba206440988170eda1ff43bd926122fa36b40c980510fea41320e8c0cb0346054c0dd81d1262e00dc025885d245e20547f9821d22fa38e49b491d2843b45f473e41d18346032c0a981bb10ba205c3bd81d10326014406f921b089a04c48ed904c83a3032c98b81a3080a217440987fd24c220543dd8ff320221a3c0a9837b043a339473e8e3903a217348208f25238219a436885332129087606581a302a645f40dd41f1838e16820ddc1bb006e10140f894451c96331c661885d0b964c5c808922f102a204c71785751fe61ff40e885e524c247d433486d108ae15420f8c1f123d6064c725885d262e53e440a88191c5e00147f987bb1de6071c820926305aa08720f8c40506f651147258cc719862174808881510263fcc3dd87fd038e17348208f2523824b3c93086af0cd214cca1941538196068c0a981f1224a38720f8d50d1b3e00b401b840510ba3d148f78865274a205440b818f0382044429f903e82a7054c06581a3224a06ee128885d226a510c6d14153aa1a032e0d1822b0376032c6cf826b1c45032e202837b0472217480888151032204c40b868f20e23fcc3dd8ef30ffa1dec85c9261192a36a412b8005046215e42e6826920823c948db81532382087402886db0d9e14cc0f88489052e032c793425790ba205483890b91b523254202881320220dec7a2823104d108e62028daf0b4239bc01684ac8377068c11581bb07f6095c7118e29080a0dec42e88151fe64704352848d0472386a12bc25703450a2e8c3809c84f7205440987bb1e263c5a134d1c109123fcc8e090411e4a122c134425790ba204c7898037080a21ca0ddc257080a06ec9bb8e1c8377095c0dd827b005e4d64725427b8c0a10141bd8f4510ba404440a8ff30fe6437c6618e4b23824104792848b091209a636d88708377095c1bd885d102a20644098ff30f763bcc134802f037509a642e88151fe6095c7a2818f2886405c7258e4d17d650bc06f93e11c5d06ee7258e4d0b96503ca1781c703ea06ec820809d1c5e086c15a86cb03c604a418f4257880a39bca7f8e228457068c115826904ae367c135c02d080a18fc93392051fda205c86281c10ef6044408c90891c35) (ReplayFast.packedGroup 6 0x3361fb81db223215a422292090c061bbc0c24029834a10141bd8c99192a36b413d803d0c4636bc42e87690b9a31445078029102a206409c87dd066607ec22a80cd0ae2207424284e5086236ac20e85070a1e144438787191b6614c434e83f716261cec39f86cd0da620bc3b7830b052a251213dcdb1074a36b20e9c1ab006600dc69d81d3080a0dec3118d6710ba07340f488150222344ca46809c80a306ac313815303a60efc13d805114160ab41aec4050a3e0d661ae842080a30efc89f8a0b1cde0a4402842ad8e1a39c213dc03304f5074e01b80331a7635a40e9826b8e1a359a0e9c1ab03a6054a0d5c153080a00cc156826b012e53b40d583591c520d7e93f835d849220521acce2707f2538471286211c5a149434e950711922a841968a78835753b401b8d570066025c0d5815284d70ab40a9803704d60d64590826ba9da09aa1acc70d1c5509ae6ab8e291c5644fc135401d803a511a1abc01d0bdd0d5600e90fc82ff00740bf40db803a036a10cc01d04310d2600e8cd8868b00743624337803a4df219ac01d2a4d0cc600e9160865f007427a432d803a320a195c01d22f50ca600e8eaa864f007435c431f803a48d218ec01d175d0c5e00e9184862700748eb4311803a3cca186c01d229d0c2e00e8a02860b00744364303803a3c0a176c01d07e9029e00e80a682b300740ac402b803a00aa0d5c3bf0ac606ac1769399072e02dc8b842ed877e3c6216fc1e510ea180a0decbe700be29420a9c40502a606f4157d3150493344c1c7809c837b054c019817b04f606f43148db2837b054c0198da3006e34ec0bd81bd04f6189c6d685cd034a075c2a3885d102a3fcc3f9826125be178c1c380250daa110406081331b5106f6019840502a6368c0bd8da104f6072c2e686290c4e36cc6d68fd71e82001442088470f7220640de841f0492148c6d4427b999636c2124c2b5056e462404e417ba6b2367a0a9c2af0492054c3bc8e4a82a709240bd827b05be054a172d12901390b7e1d28d0d1c9109ee157824902f609ec0d294b9292509ee31182ec84930abc0bd8405049238a4725850329364e1a124c037006605ec1578303080a09ec38082df1c3a092470e81c503d204440f282610c4213e41b6832285bf2c640e0947e84f7101416f8e1d038a217413d9002849310147268249000248bc1728e488607355c5688d5a85cb098452c417b80660b947258e2f02f6054c1d2862d1c9105ee00e8da31c3a0c0c726911f0ed604640378e45190605ea181ce1d1b460bfe91982fd902a0bee83887bb15c50b9615782e50ef2188c17d825d15a604442ca81db0b2206942ca8031080a4e8492e91310a7e1104a1182a707822eb217dc037253651fa176c0371ad20e9412e42e5806244d470d81c928fd0b7e0188405037754540dd8e22855f00cc6d78033055a18b46d6803d245e188c6d842ad806653b46cf429d849e28fca2a809c8527110c1c341bba726367a0a0d075210103ee29d861c801f07cc007403381f63d6c07d803326de03ec0198bf501f606ec01981410816076472991a31cb238c4720837927da0a4a0a0c0fb00662fd40dd803305da03ec0dd8033053a0ab4157809d091a0dec2058140855f0bb48d18e3b013a12c424682af0c523a12156d1a319b6335c7228e35055a39ba14ec0fb037600cc14e8bf501f6468c72c8e530816082c718429d97ea468c14e82df1c5e392c1728e4c85bf0b7c176c1d9156d0b7e8d1829d06f6102c04e82df28ca4fb471e42df813a123425882d98886414214ecccb1ce10a4e55b809c837703ec01b8d5d1ac206ec7a98293234607746b382f31ab10a4e1498d56837735840dd8d691ab653b46ab8bf51ab20b7c16c8d66837728d46ab81bb23460bb46b340fb81f6539c14e42f9a122189c1e4429d806e03ec0478d5d1ac20a740ddc1dd037653ec6ad41bb999635a4a6b8d670b9a102c3138d650a8e1da40dd838c85eb524c7e494cc853b03ec04780371ac2356414e8d6705e7102c10542ed9ab20b968d88ff50d490b7e6ac8c81190a0ab214ec0fb011e00dc6b082d9053a35a216ccaf711fa0274088848d055e18846b5429d81f6023c01b8d5d007a48bc3168d6481f700cc98b80fb1c3e00cc70d829d1c3a0b7c7148405039617346658e2b10ba205416c8ff327ce38b216fccbd04850a7607d8e1b1c3e00cc14e8e2901f6387c65d8cb705590b661bd88151026470478987fd238e4a8c09c84e50fce3892156cccb0b9a072c01e840506f6217491d8815102607ec7f991c10ffa17942f38f4109b24a8c2a1854910961b44a19429d803a176c03680712a660444095809d199638ac6418e2520564c2a07dc033262e03ea134d487110d03ee01994ed053a38c416f801d038607cc0368c831caa09a4007c2b7091e04fc8a8878d0f3a1eec00780fa853b53b414e413d8386173c0fc824f0f7a1ee43dd87930fb61f0442691b91e6e4544249821b261e183409e932d06a22202134c0d70139095e1a88bd4806700cc12b8e1f29ae38a47118269013a1734202837b10ba49b44098e251e2612848cc91c684d3535c7148e23080a0dec24691c1102a18fca4b42578066535c16f8293055900ce16c8e231c3609a40198e2904ae387a019c01d0802387c01e82e50ba245842d391e1292e00cc09c88130ade3c4c78d93d72422))) (q (q (ReplayFast.packedGroup 6 0x372263d07509fa131c27444fd81a60a24263d0ad0136131a265c51b099511b66ec846d1bb50426897810889f74f2c06e44f7804205b227ac1171b3913c686e84e98512459c97483b127ea0f2a1a7c3cb076108361a78bc7041a306c16b8c2289cb4f2c2bf42ef89ca0bbc60f82e318850bbe17782eb183113965e58bef05ce2f5226fd07925b640c21a7c34f2a4a2f1a269cdab22b2391a266c0a1036a0302265ca6b14960bbc16b8aa3105629ca263c3cb143d130e9d691670afd003e0e1800e89831bf430144b98e4e28a225bc6fd0cb912d60f084b28453188411444b382464d4a257cb11204912b689791528917290c52282cf148d12261e588b2887f125432e845d0afe10fc22283ca890300b4861447f8a020eda23cc09b0a5a28ea004c0091e2911de2508403207a1aea23ac1c5019911ce018840b29064e749d2446f88fa2a4a03ac117091a110c03a4221822e0882234d2831dc10e6e28d88bc84431234221851f04420e6c25c446783ca4eba1efc3271f0d09a637884a6837b188c134861f2a1a06f2134c26908cd0e6e41080030f350dbe01e846884d30dbc1af839b04d239821cdc46f08e601c404b835f0736390c087c5d107fa0c7c88c8569021e0f5423183de88e70dbc23783fd00e20d7c1cd85d1070a187c1e0809711660c7c9c38eed1cc111be30f81bc88db145c6ee4469a90e44a222bd059013903de09f80f6837b188c0de836f86be388219dc3f90ba24424301862108ad092e29d824a837b06f41b7833a837b06f419d846706be34a469383f9007a1044439911f0f1e20048a38ee5066238540898468837b0cec0de846d06de119a236c35f1a5634b488f811908d10fb604c8fc2837b0cec1cd836d06be119c1f6833b22420e6c1e48467223215a41af8bcd03ca18849b581c505be0c5c697869d03790cee19d8467226e11b21f6c3ed1c6511b61af8e4287072b847cb433b8c42083ca6b835f1c66118c1c14307860e0cec96e82048707070c1c1446ba9ae441a0c1c06f030511a616f8e3288cf0d7c6d34229864e08a4383445b8c4201b40f3845b17aa107429644639c66514c7104369817e53441b4445b97b62f4c5238f8b0bf20c9c7c3805f02e911665e9805f148d115e193870688a700bc8e7838a889f1c346ba443b80de10ea21ec62d214110ee0508cd103ae098415f94790aba492a07cc79d20e2045407c44318de6197414482bd064110ae0eb94bc87c7075c1f1442783924e2215fc2bf242e4ef216fd11908a211248a483f90ad20b7a202c603038207a21fac5290a360e721f7ca3b042e29f21f6c119223d0fae0e293be87cb037c22090b087c74b7c0998261284507462a381d087bf0dc445743db8e0204cc0f2826106420c8c19c82ca87ab07947d743c78db615142f143c387324a94a1c92068757151c221927a874b1234a2d43598baa0d6202bc05716350e765e88f5126da2a821c7c41d0a1e0fbc30e438d8a7e0e5a1c1c8870f8a1e4a1aec3d506b90e06243851525e24a02119d31707fe455488c856903ce090c26384cd220a1a4c34a82330ba21d9c8be863885670acc940437f878a28e21bec1311eb60dde1ff91c486df0e6c1b6c3fb22aa3d8c0f38569224244641ca805f2225030e097940104c2016c061436b8a8e0e1c1b2cff306c90da6a3491d486cb17349cb91c08527151c149435f873600a21aec51f088650a214ac41d052900de2b1904b0aae1074a978449006e40dc1acc49f05d90cce1088bfe862f07949d342f58d2a0284a44903d140e4ef421a94c8855f14fc14942ad825e0922153c06d024602848c390ad23520ad484c926302a200aa14ac49f0bb20bb2143d379277a0f740da427ba3520a22124c1a705e908de04c90e6843b04bc35f41d3850e0a040a390208367539429b41ab883a125480e83ff00da0c7c2ec81310c7a4872040c08f0101062e2f88480830f0a1c140814728bd06160918153814246a418b4037a75254bc86d40339e760bb2014c029006e396401480331b4a0166205835e806f054c31180330052369472d818b006e00a46ae8e5b030a16540198da502a6102c66681eb03b6164402c8e5300a239040189233200620549668701030d016601b80291aba054c0d281850b2a00cc6d2840b270639048ba91190ad20a9c05c826100b204647184185805200dc6ae8e57030a06ac82a8e40835700a40198da502a61de40a980291cae00dc6ae80331b4a44fc12e8e40830b00a40c28e591ca6147c01480331b4a102c1ac41858052394c01b8d5d1cae00cc6d2913f272639020a9c029081600cc6d28e1f038a4c62066c1f30f8501460d280cc805301440d58153080a00cc0e98029055e054c0d5803300a2074c01481a5030a08740d9885c846b072403b41b38c4606cca708e77092a10744098f130ffa2bb478d91c72546149c09c84551d0a2c4c287869d0c22432446487d3046a28dc4ca41b3880a0abc73794e1270a39dc40987fd254611547898f1b083a00f4202837b0c5214c457684c1094206cc68781e8843b061420281eb074a33ec10e80cd055e3a0a10ec3a51ce24e1440987fd09b215bc10e835d1d0508768ba91190ad20a9c13080b9279a01620c2c40529c239d40c286231cfa0d7473682490f1a20548e3842702721f9c7404185807a33ac0f58e7f046e0874066870d1cf9) (ReplayFast.packedGroup 6 0x102c20241099c6638fc29280d48203127ca1340fd8836184c23f40d38a96052a04fca8f151a1c9c54840198c46006402180d3013e04dc059818302b60b6a04fc09f19a2006420d804301fe1884069885504ce188c29e80fd0212025c83a830d0a62059451281410c7e070c1ad40fd8836010c07f885504ce0d0c1a3810d20ea03f40b280971436285c0d8814081fb106c02180ff06860d1c04b8252813f334400c841b008603fc069825f0c46027c09b80b30306056c04b90ec81ab2c3c9d18c750e56310204fc41b0032010c07f862101a6215412f826722463344311853d0ba2035407e9075012e0c3444793f9013e13c207fc699278903f62e88cd12246035483a825f012e051c44794c502b60d5206ac25f00de028486e80470512196c9fd40d38032010c311862106e2334429e841b0ba2011c069827f04de03f404b85311f3a035409b806f014203fc0ac819d207a0404854850b0bf2146c19a82ef1c7d067609b85311e7e4d5c25284a32772119446e920a81ff01bc0218cd10a7a05d403185fd0bf602d48a98689225d0356298837101fe41d45138a19143a2894515828d0ce2096439c80d481ff14c41b880a126a2042440580bb018240f433f8f6d066a0e8c73d40fd81a6188c31083710ba20d2c1a180fd026e03fc03781452152025c29685fd0bf205d40a7c54b1eaa052e19a8e3e81fb034c1a1834b0ba2188c02380190c420dc4668853d01fa41d40a580971eaa14c45158a1d09ce140a0a5c343069609bc02186210836176c0ba81710a623e742fe85fb004a00848a980bb02960ec402e8335033903f61a1834b06e202840868145018219e404b852d0a36537416740d38ba2188c02380190086448c310837119a213a4088813700de02840c190dd09be02d406983110a5a03f40ac93f909f62b9c33f82c527723cfa07ec441224605d4573851b038217ec16282d50aa1034e66880190ba2188c02384e9026e01bc05090dd0086060c26f8441022218841b880fd01fe42a42fe817503524fe4261814300be0b5a023c41b15d100663108cd10c4614f420d85d101360064133825f10aa034c00b8047035e416c57485fd22ce454c8978251026e094c1a3830c81a7188400c885504ce188c04d837119a214f4069828115c2053c1868137015a02e403782f5291200741608fb10cba460c171430d86e2042483a8a1d144e284c515859d1c4e38e41a88e80829f188c0698ae10502188400c885504ce026c1b88cd10a7a17441a58343068e094c09b80ff015a01bc0a290a9003a14b42fc814e84a70dc40869075143a289c5098a2b142e167410a8e26821b0284897810c81a7006412f86230136334429e80d305c2056c0b281af030605041428181026e051c83a8a17061a1422069c6210032215412f82670c46026c1b88cd10a7a106c2e880d315d2094c09b80ad016601bc17a90dd29120074144882b221a0b8e298814f8a360cd40a78e2c84a7026c1b8830d26a241d450e8a1b08c6027415b825281a7188442a825f0c46334420d85d101a604dc07f80ad00de450c86e93ad069d034e04d862106e2334429e841b0ba22ba406982e31ed6051c83a809f143a286c447801d05a20502171c25f04ce026c1b8806f014244bc86e801d22be04341028289207a050c29683351c5a0e4c0a78eeb27a211b20a7c52d013611e453e82171495034e6688e331c7e1e9c06990750a622892069ce331c7e1e9c12f826706e201bc050912f21ba0434144903d028614b487f40198c46026c3108371083617440698ae1029e006400b924b008e2ba42fe883f1362454c1b480bb026e14c419884a50202015428d82e3059f43fc71f414f8c46034c570809b0c42334429e841b0ba2053c57482cf022204dc03780a102b2437441f836908820c4429684cb06490cd6a5a8a84864b14b404d8e332542153c52543118a6211dc18842cf81360dc4186935120ea287450c8a1b08c60b3c129430d858a3dac323810981420422129ce1b1ab238e49848da0829f188c06982e115c2026c31083710ba2053c0a3806f01420c4486e81590bf220fc102830d0a6203f42a585451c3638fc3d3810594fa29741098a4a81a7188c04d862106e217440ba81710bfa17ec012802102aa454c0698325020a04dc08080ed0622152c29692a11c3638fc53e8a7314d62a8c1a9825311864cd2082c26f04fe1402069d1530c46026c3108cd10a7a106c2e88ae901a614c408283cb2232114490b912f052a04dc83a84c8820b14c4311809b06e2106c2e89121020a04dc08083110a960c4e2a68e32820b0cd49a884c681a7041407f80d316290b8e28d88dd05a90b5e189848b05ae153c71942d785c60b5c95342e394ca0b8c537454f9c3638dc9ad854e8917122c2a8431383820c4c531855085b7025c03142d585aa54b461a42d585aa0b9c16d8c2085ab304416a8c188aaf188c04b45519c6638dc203935b03d237022a7c1c51b81153671b8e3f0a3a2a1a2a5d4f30df20b541738a648a8b38cc2318a4714ce0b5c537453785120f2c08d4535830600ac83a888e89d3448c28b81a10352488c322804309d1145ea028171004a055405d90ad22d1067650c8a1b145a287455786b10339140ea6d8e3e8a0306bc0b8802529b113f6311809489eb13f427a8de489fb04640898e1889d3027c97480e701a6)) (q (ReplayFast.packedGroup 6 0x17d43108567008e29c4296841b008603fc8918623156a0dcc98982ab0042454c05f92d7087210d442740bf8caa2b9c5e74047803207942fa86210a5a006c0218047034a05a40ae82b101e2053405f801f00da025c99288af11921ce4773414d8de20af418d40f18c4214b428d85f303ca1884158815d034205a40d2831b0e4206bc4d6806d134a255c7168fbb040a3eaa023c5f30032079400d85f50c420534311851b0a5a011c9f2841b0032079431185f50c42454c00d83051e92531c296804301fe14f42e88341057a187496b80f1086a535c04b920a829b17cc0a6425b857a4b5a12cc1e50ba2531c15290a900424b7a0d7d1530d8e02fa0a6c53d0ace0b4c13081ae808f255c4d2893b029a011a0d7c1e502da0c6c01082cb0d8e454a0c3c6fd1531006e310801a808f085c716401b8a62188c00d801903ca14f42e8825b030e180c66886fd0de203f4023865c81fb106c22e849d0a0e42a4282801701f9061e00c825b0c42188c00d83ed035e061c04a825906e60a0419e82a510b109662f9833103ca106c2e8827505523f54152850b2152186416841878036096c198801903ca188431181af01360b540c385f30ad2174415290a904b2053444d88af04fa21647168fbd1f550b562e8827504e209bc04a85f304f20a9624e89cc84f342a40a6889b115e08147d58e2c84b7188c00d801907ba17d4310825b04e60dcc19e885884e70aa4233425b8bea006431181af0036407c1fc83dd03ca17e412d825915c20c5a12dc41b04e609bc12d924b2766184c201909f028d096620d916704b2141c07e850484b3118429b405d90aa3d540ba404594fe2a9c54e401b8c4214a400c94d70c46011400c81e500ba188420d85d1035e006c30186f1061213441528174803717cc00c81e500ba188402285670ad2188c0d7841b0ba209e400d915314da098412c82a58552028a13cc623012a00640f2805d0c4201142b38a71059a181417b839b22a629b428d824d954a2a845258a731546183c3308a291c59006e00f8261003506067d288cc808b1884294805d0c46093400c81e50ba206043018cd10de201142e890a900422c020c0c5f30032535c00c81e500ba188c126818104f218842b4853f012a0984191831b02221b1c3908149094e10e41d184d284f300640f2805d0c42188c71685d1215200840368095115e226c96f83831f55093600c81e50a7a17440379153008e128c25281af225e4b5c26041af83ca09341368279035e4b7a0c0c6230032079402e86210ba20a943018cd10dfa1bc40c082d522a601162538651087210d488c83cb00890b6e83294b521fe1ce455640458afe492c022905b04b62b847be42d5804227c40b78ae124710a962f985690c460064a6b809b079608a65478a870e6e29ea0a6c02114ae05320c0c8551fba05d20b1c5230a3a07146ef4109854a28b2075c2f514a1028e57082e1035e3c240c0861c80bb0fe41ee801903ca1744130805d19a2188c2fa85f9062e4d3402382e115c20554144883f05524afca35831a80bb106c09294c923520f2c9e083af0bfe0b6a00cc53d0836174400c806d08023d8c0f3915301d6010ca7580ff00ba188424e829525ae197411382670cfe0b8c02d92be80bb00640758f6329d6010c200806d22a6079c8aa841b096609440a4822900ba1884182922b051e14b4051805f05ba146c084832b05dd028e20d804301fe4b8c08d901b0c2a0d348b4806280bb106c02180ff22a60c9c05f92d702c6028c21c805d0afd08a6200806d0ba208a411341a38c320b52075c01901b73d8c060c623013102fe20d804301fe2cf401581a322a5018e20d804301fe01a42bf815d01b64fe200cc0190c4603aa00cc0c10086006405f816902c6155c03180b3015214d205fc0c10032159c29e82e90bea0b4c09b40a38086159c2b480a3017e10d49e583570762008402f816c85d3106c060804301fe00642b386230a7a334431085f70bea17cc19a84f90d4641d404b888f060a0c42169c41b008603fc0378b3d06690306311862106e20302168c89b1252225c10888a084b34fa400d40c18c4617440238019018217d466885670a7a0b4a060c0190be6188431184fd01821a4c34a80831c5a324c6978d37261232aa060c4fd003217cc2fa85f70c4233442b386230a7a0cd412c801f0146454c96b86c105a2215406042d1a7d20ac418842598a7a00642b385f519a20cd427e85f30bee18842b486230036215412c82d1061a40f404184f484b317cc3108e3f201217cc3108e3f010605a42fa85f719a2159c29e9153045e14a412c40c1a0ea0c345168a1d0e2a28aa00dc0c1079602ec08d883f02da006c27240dd88be037216ec0ad27d10b4e19a813685a30b4416982e905ba29ba169ca4505a6291a168ca1b142a0b4450e433580de12b2192c0611df20892188c08306210c16021841b0c260c141db43119c7e052c523948f14a50c3650e8a2d05d6285217aca470e6a294a12cce1b1c7e4a841f7825885c717ec2fc83df02e90b6e08d84c285af10a471942d5987a084c60042cf8a4614746ef94831d790b060be912c81072a14041914b15010a3646488b708fa222a12ccbef17da1cd45ea425398161acc606419d977a2bec5dd415b8086106c3098f47076d056620d845d093a0edc309850e829738b40e18e3e821b) (ReplayFast.packedGroup 6 0x44c30180c1014a184c30c861715122a3c02a866902ca034a02ac3c5151222cc534867100aa2b8406940a5818206f400c801f2142188c1e294f707fa174408986030382052c04f80c1003e21547ac801921420f14052414b9da6375c75a947d1dc1044e2b3855b0032007c85083c507fa188c0de85db012a22cc0828695210a0c2a082c095020221545388022803f00641e4801e8203027c7698dd71b163b8c9848e2c803f007c02340fd9afe3ac40c98e8a81bb0a8c05140d59c6636fc71b947d1d39026e7698edb1bae3b8404d8e3e81a72a241bf8a5b02f2507454540a58bb6008e5478a69152229ec356872b0045007e31185d1003e089c04a409b8232101c0f440659166027c030ca6d0615016e62c8c570e4e315200fc62329ee188c00c8569078a0254023401b90aa29c400f801a808f14b428d8a8680370c6c00d401f90aa29c4106401b9c6636fc7548e371d3a00c499840198c3e334400c8047065a006c02d841b0dde1bec00f8495008603fc29e865d088e460202dccd10c420064023832d0c4601b404b88cd0036448c2e8805b07a222bc46487350cc20a64716806108c6052c6d994831c9d018625485db059a07941ea8fdb1136229410b8169112d011e66886230032011c03086f70e020dc2030c0470c46188402dc41b0036010c07f80190a7a17443028371059a07941ea93170ace48ac84294e3004224a404b9313119a232444d83731fd2198419c88d1097222aa023c62300320c04023805b00da0354310805b07e201b402386230032025c052405b808e188c20d801b008603fc00c830107fa14f42e8906f2152188418283fd0932010c07f849725ae180c1288227210a025c297805b02ca053a02dc52f0932010c07f849725ae089c04b825100b6099c069405b8932010c07f849725ae21547ce936b02e209c413784de808f188c20d801b008603fc00c8301095214f42e88605059a07941ea8701262e18842b3922b210a538c0a48097115e226c46488cd12363e8c3308e2d15b23eac30c88d08037334402d801900360cb40368623012a106c196801701fe17443108061008d016e310801900360cb4311806d012a016c1cc848880b7188c04d801900360cb4036809519a2019420d801701fe008400f83010a7a174421f81011ed62b84350848900b641da04dc01900360cb4311806d012a17441ea85690911019620d801900360cb400b80ff003e14f437d86ef087d006e66886210032006c311841b0ba20dc498b809b00c2011c13a84e315b5011e2e8862306e20f542b381e50e0214f4842804729c6138c1684061956a2b841548f091691006e66886210c46006418083fd0a7a106c2e8806100360194837806d01ab402c04b8f6f112622ac04e934f027e3e22032c0190602018400d86230a7a17440328227013602948428251073214bc1e5831304ce152a052c30129c6402c46688af112602747dc934f02260b9c44788a510aa02cc05c828c80cb0c0400d853d0ace4214a71806d2016025c44988cd115e4d3c17382eb114a05ac44d40618c46006429e85d107aa1c0498b85690ace026c03090850912538a030c6930d2a020c67f405b83ce0064180801b0a7a421402d94e31e0a4cac04a89ad1142225c45782151c59016e0f380190a7a176c84286a129c6025446488ab115e1fb42fd88cc80370a0400d40478a7a09b4150908509ee538a00dc41b0ba20a1456d86230409006629e841b0032079400d804301fe011c31093d500b614c40308273062e06941b9833f067a05340af8159096d0186310853103ca4f5420d804301fe14f4030871d029a019432e845d260901960f282630dfa0c6c1a1815e80c318842988317035207949ea82f10836010c07f853d0512118409a83b100c2019437e86f10cba127405280dd02b61412032d3b92a39016e00c80470c42006c0f2852d0a36016c1398065062e0694111837314ba0ce452581b114e501962e88019008e016c032801b22d60c5a032d155061e089a02dc019008e188428d852d00360574032827f02c6016c55080d500c24db4232843301f9035600c80470c42146c296801b02c62a1c02dc1a50086017c02d857f020a10e406a85f922a601b48b6410583ca4f5420d804301fe14f40c380d58ba2089c04b406582ba006402386210a3614b400d81e527aa0bc420d804301fe14f42e885db0c0a058c0d293f9035e01941d883b700c2035437e86f10cba029406e900b020a17e485441058946052206ac0d50c2a041471640658086034403283a7040a2a7c5508a9d14ba05f42cb8663225906be0f293d50836010c07f93f9034a174402f857f08be025c036840123f2089c134915282c70064023831682bb00640f280470c4201720a6c5d10de20af408040fd954211bc50840d58c26035205fc163038a11b2023c41b0036010c07f80190bea1884023853104b206940b481a9034202fc1b98277067e0cf4152850a817f0794310841b008603fc2e88cd1054a42a403680970be603f418d825b04f1011e00d85670032079431082cd08361744302852d008e29c428d80bf034a06a40ae822306e60ce419f861d0be605340d081a900863d8c10c80bd076102fe00c81e50c42146c2b3804714e214b41668605017e0d8419c833f0be6535c0a6c097049903c60778e46817f00640f2801b298e)))) (q (q (q (ReplayFast.packedGroup 6 0x70c9504045837a0064510801700363dec00f85d1008a188c88c9121009242843778701098a017c05f808305b61a5430983c28093011400d801900910156890801907910126890911926ba017c89583f4808b06f400c8a21002e17ec0de8019003e01143118a21002e1c0400d8f7b00aa02fc0a580d500921444033404987fa174431181bd0032288400b870101aa0124032809b06a21a5430b861312a250e4837404984ae0122022c1bd0032288400b85fb008901e602f805a808b188c0de80191442005c00d8055008a02fc0a580d500f2019e024835108b101161308529003206f451080170036007c0b9853b1ef618147dd851b1cba292c53e804514d62a7c55082550a66165c32b857680b7315461e872f015501567bd818f078a2b8404a9239151a29ec548872f1da63ad46708d8a8037007c00c801b209a0db40de80191442005c2fd801b20ee008400f817510aa188c02d833b017e015430b85290a363d9a00dc1bd0032288400b85fb00363d8c31180992436019a04dc35117b21cb45ee4067803e06f400c8a21002e17ec0ba801b22aa1b2c03683150222188c296851b05c6186c030806708b62e4c10a8bc480cf2e6c1998ba680c33a4c74b83811d29008e1e28be317ce1ce45e9401b803e06f400c8a21002e17ec0ba88550c4605bc29d805b017e052c06a8023172a01841a8801a80c32f5c2cc8b8e80b7007c18b40239d9e3b747588dd3081640d200fc1bd003228842f980168037019402440178c42005c2e880230c46006c30181e506e1006e0118623002e006c20e80190ba217dc033801f1f42025c04d82d080470fe400c83c10032006c20e8017004617d42fe8623080217441b880970572092c5a44023802e006c00c81bd0ba23d641e480610c46008c11380951166016c197810080c317d420080190792005c7ac81bd0bb618143118095151a2a2408086630c32184c52d81131515016e8908a8f150e2a3439980c0804700642b483c500b5005e31086230ba2005c1138023003600640de80a500c2017c04f83310c0607941e08f5501f5027e030801907f20f02030c1bd0032174400b82270c46008c00d912101ba030404b8061019a027c197822881bb06f400c85d1002e089c31183fd012e037472e40a5837a00642e88017044e188c00d80a507f24464198860326d6079404b80fb81f600a408740fb8a6203ec09b907502122c5a07dced31bae193c08640d381624aa2052c0d30ba2188c00d8017004606f400c82272242018405280c1019a0cb404b80dd8a6208a2066c9c9133a1cd44e240a58046005c2e882270c4617f404b82b8802f00642b483c10ad2006c00c81bd0ba2188c2fa85f700ce030400f8017056205a44d687d301f5019e20e8019037a174403682ed199a0a9200bc5f50c46008c00f8017012e019a00fc5690036107400c81bd0ba20bb400f82a480af00a4728402380320f2400c81bd0ba24484066862300b6089c04a8a7b151e008c52481e50bfa0304052873706a2015a011c01b00322a3c53d8623083a06f42e885db01ba008c30c8a5b0426387a06ec85501ba2a3430c873514b6084c71640cda242006400d841d037a174402d82270c4602541bf8a7b151e22cc06685fd01820bb4114872b09da2a42066ca8902ea292442a8217151a167474c405b8032006c0de85db0ab6159c31185f501323d8c082822f11660c2a00dc6210036543402d40659d26147474b405b80b6079431181bd00320704041837100c9020e7698dd71c5a07cc3e1846880cb006c2e8862300b617dc2ab80652232112c58980830d2a185c309943920122c2a032c3fd0ba206f400c81e50382029406a8351078229ea030c85507823d547a6909680b7006c1fe81bd0032188c2e886030ad2030402d80970ba2180c14f856900320f04032405b8ba206f400c862300360ff430185690182159c2ad80971e92020c34a908520120c2a00fcc9f1a2a11cc692401b803e188c00c81bd0ba2006c03684011ec645540f382270a5a146c72e80cd053e0dc41838e1f00c2094c02d819d04222fbc5f8872717d9016e02f805a819b006c28d85d1044e15a429680191e920f0462b8c3d0e6a315200dc01b03ca07043118019037a155c06683f9223244840cd85290a3601540c0860f00c22c5a066c14b00f203540248351019a1b641b88a82819b3b2c75794831ba1015e7198dbf019a0b5a024ce931b6e500c745401b8036174430183f907ce007c3118019037a155c02487210c26015c1b88b49062d044e2cb82c080af03ec42a852d0a362c5c72e4049837a00641f382f1033e044c02b80eb10aa0122089c1bd003214b428d8e5d14fa2a943958aa281f7083465f8e9d1c6636fc05f948280f30b3c9508dcf1d9a3ab403c8eca81d717440b98fa701f5015e2e8913b20b6015c10f861c817f044c70d81c51b7d006e2fb801a809314b428d860f1cb9006e2ab801f0c46053434a801b14da0cfc02485f5040a0c2c3ef82d080930a0c13881a125ba0124876401b837a006429f85690ace1c8400d85d10bea030405280eb017e14b458b414d837a00642ab85690ba217d47a480c10782027a089c1c3039236da069c019078103067698dd708e63ad2052ce931b6e11cc745409b82ee2d2202acdd7039e026a00fc623003217442ed8605003e0ff485083c529ee) (ReplayFast.packedGroup 6 0x46411a877f1e26173c0ff81c915be0004945404f82ca013a067c4a903be2aa407a8441090a472c9dc86cb019e48ca07ac3f906b22aa4090921681db492c07f40db83c20fec036841906b22aa4228844922921564301862f220d0306224918281571674797404f809e0042044c1d50181013e06d84a9012602ac2058035011236c4016851f270a4abc7f68815102e037c0e090710ef643140278111279a063ca524089806a102c25480171b5e00b428f9385255e3fb440a8813102e037c0e090711e261dec862845721660224027811119e202840f68139031e02ec11f81068157036c20580ab1b6233ec016851f270a3fb440a81d520e238f421d84568157036c04980ab01da189c6d640ed9936326401a840b18ca108c40a88131fe63c4c2e6820b03fa02241e38da10876098404e813b23da001c45381912031036e0368cd101ee123406d802901da3a0c67d81e126a6044482882b3088239e49d4918301e903b6014848d01da0fec03684a9002e33cc06584b10566414473b8441052a180206dc0f7091a334406d80cb052e38f206dc51f270a20544098823074a102c01a8f13011200a424680ed07f601b4065934f198248a414a811124b2036c220918321ad019e1dc8f010aaa4b041fd806d11be019c14a804681ef46ec04e40f189420612008cd5b02ca356c078815d0022393407b802902d6189c2ed81d9094201b40508123218e461c8d490dd02860b1432386530f3215b49e9416b83b2176c094807f0c4e128486393db03ee10aa07bc40b01ee02740b48e2e81ef189c2ed9401025e08ec2154011802203c672680171c95004600880f11c8e173428a84a91c5e07640e5852b270a2564a2440f1825247e41ee8108802312a47238407013a00442d8803501ee54ac7174011813a07742e68e470a2a052407884a9006a48dc00889230b4616cc2968111056a0d9c18c4169839608e20b3c1cb081608e20b2c291216d058e2e6917e82bb368c6ad815d02bf5424726415d8816356c00b94e91c95049613081e5277a04940ae865b0c9244bc15d86fd0641030e130812f0186527a0aec261099900960f1812f04c250049a68175004a4d22084c1092991056e09181b482b3128435d40cd8776010c80a94ad148203320a7c5af0b7240541ec938e829b0f3c919414b86be3aba07ac4190ac900263e192328007045407a8003001105062e4906680c31b7c1bd848d23da1f643ff882100c104de1af8dd4826b0bf421440fd83f2105c2e781c505f62b7c3c680fc8227146470e8e2306f2101c94f881501ae50ac04e40dd83fe2f82041d283102a41c42e680dd21350196880804307763b7c03283d901060ec2087c6970769026e04d8814821b035c0778088821346a49cf93da820b0dbc02b41018ec62104005940a81fb000479b40af86be371204ac043015e02d404a40fb8a1a476c9d440eb8a2a39ba06ec00724dd036e82793a88107506404140d9a2ba3dc206ac5151ac100ae02184370866089401540cd87b20b1a060c11925b2090205fcf6d012902f61fd938f1ea6059c86940ab805a1e049c240a59616028e81b8b0c813f11d493f409b8016526204ac303294d020e7b6839680f3430c000950a80cf0ee42c1841b18ce237a032d2d11dbe007c1634061874a467c25e405f81324bf202ec3f9271e007c93c405b839238f200bc61f002d014667b805080ab3d2402e4049979a0b7a023c69901b1011620c8134808310249884033838e1bfa011ccd10bd90086020817e803f0e4443c401b80de0d1200cc51f0799005e31081bd0032288400b801b003e3d8c8aa830f051d007e00f856900464134311841d07f215a400d81bd0032288400b85fb00424d7417880448047007c2b4904d037a006400f86230ad2446400d8a21002e17ec9ae82f10a52146c89583710bf644842b48273061205d405e839c803f06f400c8a21002e007c380801b0c460dc200fc01b037a00645108017003e107431180230be600cc0d085fb008b011418487df01d501162fd94f51e9e21ac7c380ea806717cc2fd85f90041008e0de80190c46007c20e8a21002e006c0c685d1078a025454688b30be62a240118a3905523d7c1708ae101461bf43788f090bf20c74a1c822e803f007c00c83c1008d007e7dd801f037a006451080170036188c2fd817506120dc2011c0fd0b3a3b3c6c28dd309023b5200dc01b0046100420e806d037a0064510801706b20cb4235801f03ce455443e8173004a05d47b18b0501b6008e011801b07f24484311801f037a0064510801700664284380832d017e17ec010805f113500ce0119121037a00645108017003e006c31183f9083a0cc42fd8021008a017c2e88ae910ea00ca022c055004700641e081bd0032288400b801f0036188c2fd85f900423dec2e8804514f62a340118e5c808b06f400c8a21002e007c00d86230bf617e47dd8020806702fc0a04021883a17440ba816f0d022ba4010815706b200ca011c8b30e721cbc543832f1521006e00c801b008a3d8c011912100be543a011c04503ce486c02291550222188c0de80191442005c00d86cb00c2012401180450a363d8c00d805f037a006451080170d96455408880490c46018429681e71ef601e40d18be2804714b40f38f7b07da2b8491c802280933b4c77083811db5008e1e2802300b6)) (q (ReplayFast.packedGroup 6 0x7fc25a8d6703961b7ca1680b110823fcc6b18f130942106404681390081006600680191ac1032600b80ce803300346ac8005001a34ec0188018814b00346b0800d019200141bc80a5002e356404e8d6708160f5a052c005001a0de46b48d59013a102c24681ff0b9e43a405240cf8ef234ea064cd6101f23562058d42d2a6a2102055cd57001b02ac00680991eb6003400280b10816367c54a93be818b04c40c5921a8163005c00680f68157003400294411c4501fe0368123260601fc1ee80c48033046400c40558b3e2eb200ac379228248ca006c00d03b2003490d80b0801b02c40028015001a1de42059289217604e402a8f710159015600b95091cf100560588005001a09743bc83ad01264dfc017838b14c2070401a840b0b2a0e141e5805501562a32006c015001a36c400b8dae802b00141cf802f08161e7c6d68005005e102c3cf803501920e7c2118ce107e6005491d881302f20a6c789819721761ebc33d86271951032600285cb081248cc40c88510c12204c789802f0f3e00d467083f3002a48ec85d80c90536080c1008f20816302c40678005002e39bc205802f0f3e335c66d823d204e18a473940cf800a510408340b1a8820012052c5cf091a045c15b94a32221014e08891df20e90036002840903fe00d40459219006a00bc3c5808b08f6505c3c64005800a014c6b680b100da00346b883f719123344205835f1ade0e6498b8233258a386c6b981cb0b9a108c40a8ff30bca14fc9d484450c6a106c05240b1800a014c69e8d6d191200346b88cd108160d7c6b780cf002e35cc21188151fe603d403780b0819f00140298d3d1ada00346b880cf224a35ca067c053000a113a029c053000a3872058c3990b9a0fdc826853f0aba179484281cb208a15f470d4053800a02c47e88005001a388a002c0051ab6001400680d90242033c17c835f191a090c6c480531b0d033e006800501b20484067801702960d7c6a0904d0a7e49fc40a8ff302c5033e006800501b20484067843d0295033e067835f0e1a35020a5c35f1b0d04861af8d8281b3001400680d9237a358206cc005001a0364090404f8b9e013a09fc13f091e14642059283181e242c409413b83fe172c205923324762054409800b0f763c4c9fb81bf01e6023206cc0d9224a359a096c1ff294103662058d3b025a049c06c412da4fe03d440a41219a86102c09080171b1e04b40508d1f24e504b66a1840b271a353a090c1211b1e36446a1927f191e07fc3e180491af104866c8870d1a8500160068121025a0014a738e44800b00148de80171cdd00168de862707f6032c8dd92290222027471a840b03960adc09d8423000a20543dd926282770adc0e5840b0b9a335c66d8e6d18ca108c80c83a903fa07ec40a881b053603847f987a30ede179c2f2849109261b742a0412d8242003409d812d29ce052a096d1cd0259014e826921b0a7e0704029413b8242003409d94e702b904ee8de813b07f6102c483841f10263c4c7359373015904ee20c81b3020d02a614a80a8824302c409080171c9650fc0af40b1824200340af80b1239a0d7c00b943f1dad02c6668816b012650fc00b841b0276072471d817501624abc22680df252d05d600b8cf3092a0fdc226904d018204cc26b855d0de504ee0168cf30816401c7f68511016211ec22680c1092a22dc09d417383f607f4790416b802e50fc7374165a406426a0afc121001a368c6d491cd19a236a40af840b0846204c78990bb02723dc47db415f818242441fb841b092a102c632842303da204c78990bb027240841cc80a3206e1c6c934850e824304840af415daa123b0a09dc3f722ee0c9c267412d86be542476c4121801a04840839509224a3a0a090d43f2a1236c2087c699021d041ea848e7081f700b48fe40ed81fe4212058c5191ced02b60779056801b00346ab80ed001a3872054c0c1014745dc86b84510146485a00ec01d015a02a405880fa803b0074195812c81f3045c04e40ed801a048407c8099020e005c71483fb08164bf40764121801a03da076c4a91c3618fc0764107846e03e607b8d9f002e50fc71440f7aa1238aa06dc1ed282500360068028802704542468012819f0d7c6c4404f83fe104a008c10729bd0036027800d0021004e2e781c9056e004c408400d801a036c06740f182d2027206dc0cb0816147c6b48017237603c2067c00d01b6033c0498d3b1ace12a420580f710b617340e68077013a1dfc0eb848d113903de643843a81eb344c04e4007800e03e206dc0cf1ab234ec4378d66819f005c6b4400d801a032c006840919a2033c06d851f01e3359c6ac80ed884a205441180ec81b7003466880cf01b610641fd80f081b746eca1884090952109440a882301b612c46ac80ed874a027206dd4311aa212ec6b386df1ab1033e25480cf190e036a067c8fd02222bdc6a88d59244e03da006c00d04d603d4067841903be0124130856901d9033e07a80cf1aa2147c2048121084a001c8a04121884a20548388456819f10249fe8813020e324421d400d99a203d40678d49024234e4246851f250e303c409800d085d048607a8c7f0875033e1fc8c7f08124b0c6a3851f270a205440981210832033c037862f1a72352ca8385cf0d3a22248f641219a8a041e78981ff2652464a07bc62f1ad503d669d8d590812) (ReplayFast.packedGroup 6 0x10c1dd857f01761684205851f150e07a429584eb09e633c4a648d0e80cb001400880291dbe005c20d90150b0e010c1dd810f0afe00740f58daf00ca01b41fd8f01258212a42b58047088200ac14a81031cee4d6c9bc84b081770044003801d002e38a200ec01d000a00a4008841b202a161c02183bb021e102c0f582bf013a4e340028029003a08748ce80d5000e29546cf401d800a001c01480430776043c0f580110afe0074038916d01a2025c86993f9039a3b7c205919d08462054838807720ea02540c184a109460c9204ac111235241d200ec0050052004420d90150b0e010c1dd857f03d602f403683fb1e024b040238295012a27a47b6801d017502f6032851f0952001c04b800500520eec54380bd0a621d641328a8e80cb0014003802900860eec008857f00ca27a4063809700da3c0405f92c0818f467405e8da881074d647124065800a00a402183bb021e07ac008919d1b52007e03683fb0151001e00280290776007c0218011021e102c0418065002e031c3148e850a46109440a843b20e202740038456818f004400b8065003e020c2548e3b19e2109a041c01100ca005c01480831cdd019602c801f8022005c00280c7003e01946d740c990020e82032c40b0022019400280c7003e03540148425102e203440a8043077615fc0d294a701be115406480eb090611041c6836481d708ac4de40c9800a031c00f80651b51031e00293910022005c6d7800527223684002806527220bcc6d4406580ca0012041d19d000901968ce802880bb4b742184011805200148ce8010803f023ca5440118052007c04180710022017404b806481070014891801100ba020c07c8dae80bb020c02e8e6f00ba004404180c71c523a0c28f8134818f032402ec005018e004404b805c8193001406380d5083240542b78011010637bc6dd840901e9004600280830022448c7374011800a020c0648011003f448c0024011803e102c0418e7701d6004200fc01f000a020c064d1231d05007e064801f081200140419123020e07040eb85cf03fe33c493b401f800a0eec02184190762117480a801f010607ac08781011bc50326002801f0106448c08381c103ae032467893888193106406a80c8820344fc1fc8b1d1d4e0d647a581ff12d503262048005202a15bc212881910a2173c27740838192176c041806501f2025a032c0650009020e0418e710106001400f870d1b51020e06481010106001400f8db082031c3400280c90776007c7968bf30a5607fc1168c00803f0eec0478f01003e4b02064c1011ce204040648e2b0212040408381c103ae4f349c44109800a031c6d881018e1a0402083c0050776010c20c80c7034a45b4083856325ca05b405b833707c20b1a083c3bb28f60e5a080c4090b96001420c90150ade031c06a928721aa2062064c0c9041e176c0028101012e019603286348203032410785db01f300141dd92c11e02010c31a814f0b4a01a47b694ac8107020c73c40f5a7b24a1a06ac51f1b51032600280c70832405410785db012e51d486940c78776010c20c901500da3c049608efb00d202d419481610a1903069418819102621447899042816307cc0808f2480bf0fec02f40ab849e38d2006c2b70f4500160068107000902961619232814703041ee849f0145006604e824f29ae38ba006c0c9018e00641af800d26b2361a006c0a501560064058840b018e00340648d930846205440993170f763c4c71d81f3038621cc00581b9036e172415b93711aa902ae05280190816031c06483eb1a9102969ac8019803202ac05894e5014902c60638d61020e03d420580c701f203542108815003202c41bc91c1090a3544094810881f3102c28f8421102a042c07c41178fe60de41b5410b8816147c21088150fe6006405882ad0155041e9ac80f481f31fcc41180f50162102c063837911e60d74149813923da484c6a940f5818e03246b340b181624d6406380c91a924e4c6c740db875610a206cd26b1bc1033e36b83510bce086c39e85c901b50036006935901b1003600680d9041e3f44067400d819200346c7807901b3006406780ab03ba486c06c8019019e03d409480f783fe172c1bc923327c648ec40a8813090a002c3dd8f13037e2ac415a8139021503d606c800d01ea04ec6a740f581b248cc40a87f310260064055800d019e10241bc940f095604bc1248d5281b303240068d6681ab0354a188d8c819f003406480a5019e352463e8c7b007707e45f0835f08120de4919950b27c652cc40c8001007621449d2925d1dea15242a1857b085a438a067cc970149032606794d70191033e00c820f29ee032600b80c71ad2031c69d82ff01490036653800c818f322c00640a5803202ac0068005014a02c469d80c71a761c040ef8d63080e4b3440a8bc88163001400680ab014a024c69d852b120e0e1412e8a870b2a0f2a052c0190156003400280a5019e34ec38081df002e4b3440a92331ad102960068005015600640678017014a1284a64813911e604b46c840a59ac2027424682d910b634ea046d1f31e81010624d812702a50066055801929ce0104055800d01920012020c005001a356469d911b1ad100660068d61001a00140208019002e359c9358d62803300140528019242604e4479404180320294055800d000a35a46ac80290816))) (q (q (ReplayFast.packedGroup 6 0x2600781db003200040188071081648cc84788150fe6002402993830002006400781eb000e001466e8125223638d2004c005034a003c0ed8019000200c49cd853f02de055c205925d0882423c0889233102a00a402181eb07fa00240a686fb0dee14bc12290a301d9002601480050086106407f8495001e0ff40ed8019000200c49cd814d0a7e4cec011400183fe006400380011c3a07140044001a466206442880070002391c00d804f1c9d00064098f131032214440a87bb20e2006420584db0b9e07fc55887c3011618340e4800b000200e40df80730d6a039200cc01d005600ec04b8019001e455408881e705b21234259809c8033102c28f8425102a1eec0038e1d001e079c2598018807700ac00e800f000e3d8c6cf80791b4500ae00e80050816003c00391a51b46430c93380010f42204a00ec40b001e007401580970076388c2118b77102a535c04e87bb015500ee007950d012d00ae00780071ec6368c6d48015802a48ca00ec00f000e00148d2801b1b4636a46d993c9002b205440987bb1e26102c2e781ff002a2ac4045813900163dc40df80f30139006e317800f807600ac007801d0b42520a007c01d1b5e001401d8029003a16840078edf014a3a0a007c03b003a1684205802b0846205440987bb1e26011c71d801b001e545c737400f9cee035c007809c808f001c002931703c60094a8280c2803700ec0148419003a00ac2058423102a1eec71d801b1cde01d447995190139006e03685a107fe125400d82ed104a050201dc02b00761de401d800500c6011c02c4063800a00ec015801d1c7601648ee91a107fe39bc09182210139016600e8dae808f023c5fa403b803a38a2015c01d000e392a00ec059005600740328047007600140148edf1ce2138473c403b881603040038e4719c6337c01d404780ca0074031802b00fa4c5c00280291dbe38f473c81c7001e07cc52a8047013a1444420943700d501f6031931700ca007403f807c80d70ffc035407f8816030203ec1c707fe102c0038e4719c6337c71b837909ba295409e90410a2201f2032c01d00ca0014031802b000e00a47128e1d1dbe0de471585cb24de044a03ec6cb013a01ae24d80ba80cb00ac0318005011e06b40144063803a026c0158dab000a00a476f8db10b960de49378da9027e027409380f680570074015806300fe0194035806526b2389a035c07d00d501fe032808280fb101c3cf84230002204c789810c80cb019403e8005011e021203ece75080e00148ee8111011e0de403f807c810b2fd471c407da82a0272032c005011e46841ff8065080e01f45fa8907083e205408b8e3480fb00148d083ff080e241c20f88151fe60742032c005011e019400291a107fe023c03f8e6b02ce0272032cbf51c6d018e015840b00c64fcc6d640639b3e00ac00e840b00c6021420f88150fe6019406c802b0fe6151c1c384431b5101966f382931bbd018e00e840b1b56146420f88151fe636b400281a50056001c03281d11b4100ae9ac801d000e026c70e802b000a001c04789070a5622fc8ee81d90222292c722806324de177c1c04063800e391a015c0071c3a4ffc002401d80560074031807d000a00a402184191dbe0ef455983b308aa15bc05380af0a3e0232057c0af1ce1029e00280291c461624205844324ce205c829880d284101f605f851f14aa001428f800706be3a2c02184191dbe0ef41d98e910ade4a1c40c885100f9018e0158063003a01ae9ac8e230b12036c7134063817a00ae00e802b018e001404781d923ba03440598005011e214c1ec91dd022207640d2806d000e01ac1e08043214e037c5fa8ab705ba029c88590dd0a7e147c2218387097e1fdc36a880f1c7e018c3148455222e0eda059c005011e47740ec80d1000a023c0598bf51c6901ae0ec91dd011e01aa063c02b003a001404780c723ba0764068c06b0b6e442a063c0b3000a023c5fa80071c5d02ce00281d9156e029e002808f000e07648ee82cd00d60f0402190a710a60f6407f81a500da334488580b305ba029c05a853925ba137c2b68abd0c8e0b241068363067a0cfc2988402817f001c722408d800a00a420c8ab320a6102c22a80df0cc9018e22184828057007406a8005034a026c015929f102a1fcc03182af2925018e1798da0805736a400ec01d0056018c98b9359081602f403683ff063e172470d800500523b7c0e5808d1c4d02f69ac80071c39018e0bd802b800a4ffc00e809b000a00a476f8005034a001c6d6840b0b9a108c40a80651fe636840e58f40803b007403193591c564d640159317032902ee09584d4815f07e4a5940639b62007420485cb013648cc40c88510c12367c64a803a803b018ca728db100c6075c00281eb003a010c20c80ff015e0ef455992e308ba11842c285810de602ec144813304c20d8419140bb8b4a4f0a057c0af00c5007600e80af246604cc7fc8248815f00140d2800700cb04cc2154063800a4ffc6d8806500c6001420c83bd25c615bc0ff94b280c7026c03180dd1b85026e0038da280cb00149ff813706be36fc031c1cb0055011e78987b928e24a2a015c1ff0b9648cc04d923a803b001c0574011883640542c38043077615fc76f806d07f63c04960804700560a547b6931f00c5001e00e8005000e004400b802900ca01c404b919d1cde) (ReplayFast.packedGroup 6 0x125414a832d19a2011c01d81ab0c7a149c914921b0382001c0f9900d10924c5c3e380010435003e0048f5b0262003c0258376801f003c00480d7013a006401c80110209003e007804b06fa0022007c00f0012006401c801d1dbe015c01e90c1100a1e5406b82e4801f003c0048017005600ec01c8f430fe23c4c06b80ac801f002400c8017005600ec9ff811d000d0026002805b002e0024027800f005a00ec03285cd02c900260048018801f013c0048031083a125402081d3003602440128019002e00ac01d8007005a4e1c0e290070f0e1dfc3c18c6d01be211c779881d0ffa1dec220847b08e231a494b92a3031e018c02b8583008a003c06780288037006c01f804e8083013c004801b007e00640158007038a31b41f29006807f0974015401b809e165400d4031804a16540278017005600ec01c825d082a154c0034025809e006e00b802b003a006c01d4009804a4154004804f004a005c01d8031007200fc0038b21233a015a01fc017007610741fb849500ca007404e919d00ae18a4208802916261a74689878d0ffe22148e38f1b2546136409c81ed08aa15bc1c794510e1e1cec36b806303ae2584185403180120274012919d020900260128031083a0022018c0250072467402b90c1100a1e54a614025809e005c015803b004a007476f805704ba2c8400340258076013c00dc77926f6001a00ad3db0042039c34b8015019a2c8400d4021814201bc15f826127b615740ab834902e1003e29387e71476051c1a3833d14ba085453e400987ee0022005cf0d00c500265848040800b001401080090016003c03c8006801f4494011400b804200240058005007e00640078022804300c4010800b082e006401294d700c607d45bb809c804b011c6688417007607c4024802b06f2014404e848d02d246fc031853f00490146254812300a20a1c0314051a85e489442084850f720a9a024c03b082e0fec024809d02d24de4031404987f600ec09191e7108250bc97c80628063008407e804e804300140034013a42612840a281430142048c0ad90ad099a4f74144909902aa0cda007c60520aa18d2005c00b001e01c457e8008801f0014009800f0016367c01080851c45008657e800a801f003c009c00b082e07e4872807f0011003e0058379000a105c71485cb001e01c404d8008801f002c0028e29005e0fa46cf400b801600d40258005082e0264004804f000e00ac7a981c103de007481483b900ae3d8c02f90e70076172c030400b800a105c0408006800b003c0028013011a00aa002c0050026003c015801d0042343488d8062800b0084007801319a2105c00c8047005606941bc80310092010c2e781ff000a008c22183890ff21fc43de87d9091a0274045818300c605440e481b8800b07fc01881a503b63344005911b000a018a005c04701ce03a4005809d0332018c099857d07b60984323865300b90126009802b001e076c2ca860500ae0f042c8857325e61ffc40187f30eda081c29f862f00a900fe01580651e2100860098073001d004e009800f082e011c010803b009203ec0314021802601f40074013801e334420b8019008e069403580510046020c03a94bb0ac6091c03192d101a6004c1f083dd013a008405b80b52352145a010c069212e008401f825f017209ea041c051004601ac01d85cb001e0694302801d0106015ca5380e71e1a033403183752901020e035840f007501ae89f9123003a4b9c02b4051808e4154028919d003a00ec2078056801f01ac0048083006a105c007802a80d701ac02781e1223a143488c80b9047645d2035c03b0b9601ac0278083082e002401583790137437c3f88f130fb21214246809d23564842035c03b009e0fec20b80090196018c914812301e1018603184a9013a01ac0304083809e002420b8019234a023c8ee803b02462fd4041809c810b42dc88d878d1c361c04042408d8c160972045c04902490046a758010808b09fc0224085a0e212ba013c40d004d003e00790de810705a4031408183f201fe0e2890e80fb00b41f44079992e00aa03ac3bf00e71de4015400b83063dc48c4815525d50026011800b009e01cca738fd129ce01e400381f90c0a002401c80d7029201d2004c13119a2011c1ff806d0c0a10640048ab325c6031422e8581023e149c31b4079877a3f42039c073009d01d6077820916f101ce02b94e7000e40ec3c687bb262e0a7403140018002118a035c0010311019600084fe80c70004719405b8002399a02cc001199d014e0008cd2809f00046d340478002335201dc0011cc900e60008e60805700047214029800239a2011c0011cbd00760008e628037000469240198002357a00ac0011941003e3d087f08017000472f80011b4e398c7ad921b2386000490d813107fe020471081f91e72015c8ce8e4303ce40cc732400988321254176400780023882002c13329490006000809f0011000600780170002001c715800900620004205800f002e08c400480310002003c00b80051cf24a0ca3e88150fe6530402d4005800a069400480010816003c00b83ad1d0e14947fd8ff7088207241f18e3c800f001c007801700023932004c009001e079c00380170002102c726921b29ae12cc7388e3d00ea0272004c001001e005c6d84001803200040188071081600240dd80150001)) (q (ReplayFast.packedGroup 4 0x334491480cb0246018c04e81690822105402b801f0071002600b803b0b9a00740018001004600ac14985470ff21fec423877d0012023c00c8035005e114c026818f01be4f8403181cb1e61002600e80170076008c01582930ff61734875811117ea048c031809d0396123400640038002008c00b803b009e000c00c800b0012001c85c8787108e013c00381c5002e00ec2e690f50c4a00a2005c003003200d402780170076007400480072172064c83940098006006402780010046002400b803b008e019481285cd0f0a3cf47868063087618a404e85210051000e0018001004600240278007038a025c00b803b19a22c842e681f300ae3c348698063002a063c04e811507a5000e00080230012000c02780170076011c66880650b9a003c02b837b0822002c04e848d022a42fc870400b8042002a007c41d0776010c1d884610236005c0278065004600ec0238cd10146406c144800f013a045403b87851e7a14843148028801f00840c1814502b2025478e40038002008c027852b0072144c20a84870006024c45f8019002e00ec7ff94908007000401180090072121c20a8513009e005c01d804719a202240318021013a03bc03280028013005c01d802b0886013c1cf8c6d038a001a000c00500b60024098806d07fe003c18f85c9083a) (q (ReplayFast.packedGroup 3 0xbc01a801700761734004859500b2014c10781d9034e31a402680df01c2038c9f0806303961b7c422853f02de05440b981b8801700040118017007600240018edf00ae104401e800b011e001c79a90bd056a1214246828a8017000401180091dbe015c01e80170076173401380390822000c036804719a2500400980608013000c00583fb002e00ec00e8009000e01b40008023008e33440068019006a064c4c68033007214fc0548394801b005c004800703e207cc005803b003a000c0088057082200f444380b125fe1e3c2cc80c88017005c01d801d0012001c08e802a8013002400183fb0002008c00b803b008e) (ReplayFast.packedGroup 2 0xa016c004800300da000401180170076011c66885cd000e0fec03380572a22006440380370071001e01580010046002c00c90df0fe23c4c3fc87bd006a000c00b803b001a001c04c81f321262634043803902725004909807b00c50036001802b0002008c005801921be1fec3be87f90f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29877 : (runProg 6 (evenMask 217) (s29877,get4 s29877 0) p29877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108 h120
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s29877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1167 7),Z4708,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1941 101),(R Z5544 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,(R (R Z7303 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z295 u66 66),Z3883,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1389 91),(R Z4856 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5969 u16 16) u80 80),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2979 121),(R (R Z7485 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z654,Z4154,Z654,Z654⟩,⟨Z1534,Z5081,Z1534,Z1534⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,Z3204⟩,⟨⟨(R u91 Z967 91),Z4444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5251,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2623,Z6842,Z2623,Z2623⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1231 120),(R Z4759 u8 8),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5656,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2887 120),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3994 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1421 91),(R Z4886 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z6072 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3099 u108 108),Z7693,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4216 u36 36),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1551,(R Z5105 u36 36),Z1551,Z1551⟩,⟨(R u44 Z2447 44),Z6564,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩,⟨⟨(R u82 Z1018 82),Z4520,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1788 u36 36),Z5356,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6935 u16 16) u80 80),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4799 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z5735,Z2117,Z2117⟩,⟨(R u57 Z2925 57),(R (R Z7444 u16 16) u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4024 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1489,Z4945,Z1489,Z1489⟩,⟨Z2356,(R (R Z6308 u16 16) u80 80),Z2356,Z2356⟩,⟨(R u121 Z3143 121),Z7756,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4292,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),(R Z5151 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2542,Z6722,Z2542,Z2542⟩,Z3291⟩,⟨⟨Z1095,(R Z4568 u36 36),Z1095,Z1095⟩,⟨(R (R Z1865 u104 104) u108 108),Z5415,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u120 Z2691 120),Z6986,(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3545⟩⟩,⟨⟨⟨Z187,Z3859,Z187,Z187⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4824 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2214,(R Z5786 u36 36),Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4080,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1510,Z5022,Z1510,Z1510⟩,⟨Z2389,(R (R Z6330 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3179,Z7790,Z3179,Z3179⟩⟩,⟨⟨(R u82 Z916 82),Z4358,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1634,Z5178,Z1634,Z1634⟩,⟨(R u82 Z2580 82),(R (R Z6787 u16 16) u80 80),(R u82 Z2580 82),(R u82 Z2580 82)⟩,(R u120 Z3308 120)⟩,⟨⟨Z1137,Z4644,Z1137,Z1137⟩,⟨(R u101 Z1893 101),(R Z5465 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2771,Z7023,Z2771,Z2771⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1197 u71 71) u85 85),Z4728,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1961 37),Z5569,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),Z7337,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3963,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2281 37),Z5984,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2998,Z7633,Z2998,Z2998⟩⟩,⟨⟨Z666,Z4164,Z666,Z666⟩,⟨Z1539,Z5086,Z1539,Z1539⟩,⟨Z2431,Z6496,Z2431,Z2431⟩,Z3208⟩,⟨⟨(R u91 Z980 91),Z4472,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5293,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2639,Z6854,Z2639,Z2639⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R Z4763 u8 8),Z1235,Z1235⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5667 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2894 120),(R (R Z7431 u16 16) u80 80),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4000 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1425 91),(R Z4893 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z6095,Z2329,Z2329⟩,⟨(R Z3103 u108 108),Z7699,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z705,Z4250,Z705,Z705⟩,⟨(R u27 Z1558 27),Z5124,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6608 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3267⟩,⟨⟨(R u82 Z1029 82),Z4532,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1800,(R Z5373 u36 36),Z1800,Z1800⟩,⟨Z2677,(R (R Z6940 u16 16) u80 80),Z2677,Z2677⟩,Z3456⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3817,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4803 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2152 74),(R Z5758 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),(R (R Z7449 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4038 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),Z4988,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2369,(R (R Z6312 u16 16) u80 80),Z2369,Z2369⟩,⟨Z3155,Z7764,Z3155,Z3155⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4308,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R Z5156 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2558,Z6728,Z2558,Z2558⟩,(R u120 Z3295 120)⟩,⟨⟨(R u21 Z1103 21),(R Z4582 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5432,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,Z6997,Z2700,Z2700⟩,Z3563⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3864,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u27 Z1363 27),(R (R Z4828 u8 8) u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),Z5799,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4096,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1514,Z5036,Z1514,Z1514⟩,⟨Z2401,(R (R Z6335 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3184,(R Z7810 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u82 Z924 82),Z4380,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1650,Z5185,Z1650,Z1650⟩,⟨(R u82 Z2586 82),(R (R Z6791 u16 16) u80 80),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3321⟩,⟨⟨Z1141,Z4662,Z1141,Z1141⟩,⟨(R u101 Z1897 101),Z5481,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),Z7028,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1202,(R Z4744 u8 8),Z1202,Z1202⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5591,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u120 Z2834 120),(R Z7354 u104 104),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),(R Z3980 u8 8),(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1397 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),Z6012,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7650,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z671,Z4180,Z671,Z671⟩,⟨Z1543,Z5093,Z1543,Z1543⟩,⟨Z2435,Z6520,Z2435,Z2435⟩,Z3219⟩,⟨⟨Z999,Z4488,Z999,Z999⟩,⟨Z1752,(R Z5317 u36 36),Z1752,Z1752⟩,⟨Z2645,Z6872,Z2645,Z2645⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1241,(R Z4777 u8 8),Z1241,Z1241⟩,⟨(R u57 Z2076 57),Z5688,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2903 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4008 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1429 91),Z4904,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,(R (R Z6235 u16 16) u80 80),Z2342,Z2342⟩,⟨(R u57 Z3112 57),Z7737,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z715 74),Z4268,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1566 27),Z5131,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6656,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3274⟩,⟨⟨(R u21 Z1044 21),Z4546,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1813,(R Z5379 u36 36),Z1813,Z1813⟩,⟨Z2681,(R (R Z6944 u16 16) u80 80),Z2681,Z2681⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3824,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1307,(R Z4810 u8 8),Z1307,Z1307⟩,⟨(R u74 Z2163 74),(R Z5765 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2937 121),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4046 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1502,Z4997,Z1502,Z1502⟩,⟨Z2377,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2377,Z2377⟩,⟨Z3167,(R Z7774 u104 104),Z3167,Z3167⟩⟩,⟨⟨Z830,Z4326,Z830,Z830⟩,⟨Z1621,Z5163,Z1621,Z1621⟩,⟨(R Z2565 u18 18),Z6774,(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3300⟩,⟨⟨Z1110,Z4592,Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z5452,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2729 101),Z7003,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3569⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u91 Z1380 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2227 44),Z5840,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2955 57),(R (R Z7477 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,⟨Z1520,Z5066,Z1520,Z1520⟩,⟨Z2414,(R (R Z6339 u16 16) u80 80),Z2414,Z2414⟩,⟨Z3193,(R Z7817 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4396,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1656 u80 80),Z5205,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2597,Z6823,Z2597,Z2597⟩,Z3337⟩,⟨⟨(R u21 Z1150 21),Z4670,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1902 101),Z5493,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,Z7035,Z2788,Z2788⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4755 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1995 101),Z5601,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2841 120),Z7387,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),(R Z3988 u8 8),(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1401 27),(R Z4876 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),(R (R Z6043 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7656,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z691,Z4200,Z691,Z691⟩,⟨Z1547,Z5099,Z1547,Z1547⟩,⟨(R u44 Z2440 44),Z6552,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3245⟩,⟨⟨(R Z1012 u18 18),Z4508,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R Z1763 u66 66),(R Z5330 u36 36),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2651,(R (R Z6917 u16 16) u80 80),Z2651,Z2651⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1245 120),(R (R Z4789 u8 8) u36 36),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u121 Z2102 121),Z5700,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7440 u16 16) u80 80),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4016 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1470,Z4924,Z1470,Z1470⟩,⟨(R Z2351 u38 38),(R (R Z6302 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3136 121),(R Z7744 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z724,Z4284,Z724,Z724⟩,⟨(R u91 Z1580 91),Z5136,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),Z6715,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3283⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4556 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1847,Z5398,Z1847,Z1847⟩,⟨(R u120 Z2686 120),Z6976,(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3517⟩⟩,⟨⟨⟨Z176,Z3839,Z176,Z176⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4815 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2175 44),(R Z5773 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4064,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1506,(R Z5014 u36 36),Z1506,Z1506⟩,⟨Z2381,(R (R Z6326 u16 16) u80 80),Z2381,Z2381⟩,⟨Z3174,Z7785,Z3174,Z3174⟩⟩,⟨⟨(R u82 Z910 82),Z4343,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1629 u16 16),Z5173,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2573,(R (R Z6782 u16 16) u80 80),Z2573,Z2573⟩,(R u120 Z3304 120)⟩,⟨⟨(R u82 Z1133 82),Z4616,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1889 101),Z5461,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2740 101),(R Z7010 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3879,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1384 91),(R Z4847 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2235 44),Z5852,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2975 121),(R (R Z7481 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4144,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1530,Z5074,Z1530,Z1530⟩,⟨Z2420,(R (R Z6343 u16 16) u80 80),Z2420,Z2420⟩,Z3200⟩,⟨⟨(R u27 Z941 27),Z4416,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5225 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,Z6833,Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u7 Z1158 7),Z4688,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1937 101),Z5525,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u120 Z2793 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1168 7),Z4722,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R Z1957 u104 104),(R Z5548 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2804,(R (R Z7304 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R Z296 u66 66),Z3886,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u91 Z1390 91),(R Z4857 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5970 u16 16) u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),(R (R Z7486 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨Z1535,Z5082,Z1535,Z1535⟩,⟨Z2428,Z6456,Z2428,Z2428⟩,Z3205⟩,⟨⟨(R u91 Z970 91),Z4448,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5253,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,Z6850,Z2626,Z2626⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3743,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1232,(R Z4760 u8 8),Z1232,Z1232⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5661,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2889 120),(R (R Z7428 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3996 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1422 91),(R Z4887 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6084,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3100,Z7694,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z702 74),Z4227,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1552,Z5108,Z1552,Z1552⟩,⟨Z2449,(R Z6570 u104 104),Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u82 Z1026 82),Z4524,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1796,Z5358,Z1796,Z1796⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6936 u16 16) u80 80),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2128 44),Z5736,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2929 57),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4026 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R Z1494 u85 85),Z4967,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2366,(R (R Z6309 u16 16) u80 80),Z2366,Z2366⟩,⟨(R u121 Z3144 121),Z7757,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z763,Z4296,Z763,Z763⟩,⟨(R u91 Z1591 91),(R Z5152 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,Z6725,Z2547,Z2547⟩,(R u120 Z3292 120)⟩,⟨⟨(R u21 Z1097 21),(R Z4572 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5417,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 Z2692 120),Z6988,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3546⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3860,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1351 82),(R Z4825 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2217 u108 108),(R Z5787 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4084 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1511,Z5026,Z1511,Z1511⟩,⟨Z2392,(R (R Z6331 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3180,Z7793,Z3180,Z3180⟩⟩,⟨⟨(R u82 Z918 82),Z4360,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1641,Z5180,Z1641,Z1641⟩,⟨(R u82 Z2583 82),(R (R Z6788 u16 16) u80 80),(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3309⟩,⟨⟨(R u82 Z1138 82),Z4648,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1894 101),(R Z5466 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7024,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z4730,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5570,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R Z2829 u56 56),Z7341,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z3974 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1394,(R (R Z4863 u8 8) u36 36),Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z5986,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7643,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z668,Z4170,Z668,Z668⟩,⟨Z1540,Z5088,Z1540,Z1540⟩,⟨Z2432,Z6498,Z2432,Z2432⟩,Z3209⟩,⟨⟨(R u91 Z982 91),(R Z4476 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5300,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2641,Z6855,Z2641,Z2641⟩,Z3382⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3763,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u120 Z1236 120),(R Z4765 u8 8),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u57 Z2067 57),(R Z5671 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2896 120),(R (R Z7432 u16 16) u80 80),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4002 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1426 91),(R Z4901 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2335,Z6100,Z2335,Z2335⟩,⟨Z3105,Z7727,Z3105,Z3105⟩⟩,⟨⟨Z706,Z4252,Z706,Z706⟩,⟨(R u27 Z1559 27),Z5127,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6614 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3268⟩,⟨⟨(R u82 Z1031 82),Z4536,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1801,(R Z5375 u36 36),Z1801,Z1801⟩,⟨(R u120 Z2678 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3463⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4806 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2160,(R Z5759 u36 36),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z7450 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4040 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1499 u85 85),(R Z4992 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,(R (R Z6314 u16 16) u80 80),Z2371,Z2371⟩,⟨Z3158,(R Z7770 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),Z4312,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),Z5159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2562,Z6730,Z2562,Z2562⟩,Z3297⟩,⟨⟨(R u21 Z1104 21),(R Z4584 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5436,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 Z2703 37),Z6998,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3866,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u27 Z1377 27),(R Z4831 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z5817,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R (R Z7474 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4104,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1515,Z5037,Z1515,Z1515⟩,⟨Z2409,(R (R Z6336 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3186,(R Z7811 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u82 Z927 82),(R Z4382 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1653 u80 80),Z5190,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u82 Z2587 82),(R (R Z6792 u16 16) u80 80),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3322⟩,⟨⟨(R Z1145 u85 85),Z4664,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1898 101),Z5487,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7030,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1203,(R Z4752 u8 8),Z1203,Z1203⟩,⟨(R u37 Z1972 37),Z5593,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2837 120),Z7357,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z3982 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1398 27),(R Z4869 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),Z6028,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7652 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,Z4184,Z679,Z679⟩,⟨Z1544,Z5095,Z1544,Z1544⟩,⟨(R u44 Z2436 44),Z6534,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3233⟩,⟨⟨Z1008,Z4496,Z1008,Z1008⟩,⟨(R Z1760 u66 66),Z5320,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2646,Z6881,Z2646,Z2646⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨(R u120 Z1242 120),(R Z4783 u8 8),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u121 Z2093 121),Z5690,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4010 u8 8) u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1430 91),Z4909,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,(R (R Z6236 u16 16) u80 80),Z2345,Z2345⟩,⟨(R u57 Z3117 57),Z7739,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4272,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1570 27),Z5132,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z6676,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩,⟨⟨(R u21 Z1046 21),Z4548,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1814,(R Z5380 u36 36),Z1814,Z1814⟩,⟨Z2683,(R (R Z6945 u16 16) u80 80),Z2683,Z2683⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3830,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z4811 u8 8),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R Z2164 u108 108),(R Z5767 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7455 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4048 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1503,Z4999,Z1503,Z1503⟩,⟨Z2378,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2378,Z2378⟩,⟨Z3169,(R Z7775 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4328,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1624,Z5165,Z1624,Z1624⟩,⟨(R Z2567 u18 18),Z6775,(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u120 Z3301 120)⟩,⟨⟨Z1111,Z4596,Z1111,Z1111⟩,⟨(R u37 Z1883 37),(R Z5454 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2732 101),Z7005,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3875,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R Z4842 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2229 44),Z5844,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2956 57),(R (R Z7478 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,⟨Z1527,Z5070,Z1527,Z1527⟩,⟨Z2415,(R (R Z6340 u16 16) u80 80),Z2415,Z2415⟩,⟨Z3194,Z7836,Z3194,Z3194⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4400,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1657 u80 80),Z5214,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2600,Z6826,Z2600,Z2600⟩,Z3339⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),Z4672,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1903 101),Z5494,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2790 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4756 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1996 101),Z5606,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2842 120),(R (R Z7423 u16 16) u80 80),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z3990 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1402 27),(R Z4882 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),(R (R Z6044 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7680,Z3052,Z3052⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4206,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1548,Z5100,Z1548,Z1548⟩,⟨(R u44 Z2441 44),Z6554,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨(R Z1013 u18 18),Z4512,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1765,Z5333,Z1765,Z1765⟩,⟨Z2656,Z6927,Z2656,Z2656⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1246 120),(R Z4792 u8 8),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u121 Z2106 121),Z5705,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7441 u16 16) u80 80),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z4020 u8 8),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1476,Z4925,Z1476,Z1476⟩,⟨(R Z2353 u38 38),(R (R Z6303 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7746 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u7 Z735 7),Z4286,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u91 Z1584 91),Z5137,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2529 121),(R (R Z6716 u16 16) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z4560 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1848,Z5400,Z1848,Z1848⟩,⟨Z2687,Z6979,Z2687,Z2687⟩,Z3519⟩⟩,⟨⟨⟨Z184,Z3841,Z184,Z184⟩,⟨(R u82 Z1344 82),(R (R Z4816 u8 8) u36 36),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2181,(R Z5774 u36 36),Z2181,Z2181⟩,⟨(R u121 Z2944 121),(R (R Z7459 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4068,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1507,(R Z5018 u36 36),Z1507,Z1507⟩,⟨Z2382,(R (R Z6327 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3175,Z7786,Z3175,Z3175⟩⟩,⟨⟨(R u82 Z911 82),Z4344,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1630 u16 16),Z5175,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u82 Z2574 82),(R (R Z6783 u16 16) u80 80),(R u82 Z2574 82),(R u82 Z2574 82)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u82 Z1134 82),Z4624,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1890 101),Z5462,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R Z7011 u104 104),Z2753,Z2753⟩,Z3577⟩⟩,⟨⟨⟨Z287,Z3880,Z287,Z287⟩,⟨(R u91 Z1385 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2236 44),Z5953,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2976 121),(R (R Z7482 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4148,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1531,Z5076,Z1531,Z1531⟩,⟨Z2421,(R (R Z6344 u16 16) u80 80),Z2421,Z2421⟩,Z3201⟩,⟨⟨(R u27 Z945 27),Z4420,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5235,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2618,Z6835,Z2618,Z2618⟩,Z3353⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z4692,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1938 101),Z5527,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2794 120),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4724,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1959 37),(R Z5550 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,(R (R Z7305 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z298 u66 66),Z3888,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u91 Z1391 91),(R Z4858 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,(R (R Z5971 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u121 Z2981 121),(R (R Z7487 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,Z4160,Z660,Z660⟩,⟨Z1537,Z5083,Z1537,Z1537⟩,⟨Z2429,Z6493,Z2429,Z2429⟩,Z3206⟩,⟨⟨(R u91 Z971 91),Z4460,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨Z2630,Z6852,Z2630,Z2630⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1233,(R Z4761 u8 8),Z1233,Z1233⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5664 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2890 120),(R (R Z7429 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3998 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1423 91),(R Z4888 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z6088,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3101 u108 108),Z7695,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z703 74),Z4244,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1553,Z5113,Z1553,Z1553⟩,⟨(R u44 Z2452 44),(R Z6572 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3264⟩,⟨⟨(R u82 Z1027 82),Z4526,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1797,Z5361,Z1797,Z1797⟩,⟨(R u120 Z2674 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4801 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z5737,Z2148,Z2148⟩,⟨(R u121 Z2930 121),(R (R Z7447 u16 16) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z512,(R Z4028 u8 8),Z512,Z512⟩,⟨(R Z1495 u85 85),Z4979,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2367,(R (R Z6310 u16 16) u80 80),Z2367,Z2367⟩,⟨(R u121 Z3149 121),Z7759,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z766,Z4302,Z766,Z766⟩,⟨(R u91 Z1592 91),(R Z5154 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2552,Z6726,Z2552,Z2552⟩,Z3293⟩,⟨⟨(R u21 Z1098 21),(R Z4578 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1867 u104 104),Z5424,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2693,Z6992,Z2693,Z2693⟩,Z3550⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3861,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u74 Z1352 74),(R Z4826 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2219 u108 108),Z5789,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4088,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1512,Z5029,Z1512,Z1512⟩,⟨Z2395,(R (R Z6333 u16 16) u80 80),Z2395,Z2395⟩,⟨Z3181,(R Z7803 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u82 Z920 82),Z4364,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1643,Z5181,Z1643,Z1643⟩,⟨Z2584,(R (R Z6789 u16 16) u80 80),Z2584,Z2584⟩,(R u120 Z3310 120)⟩,⟨⟨(R u82 Z1139 82),Z4652,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1895 101),(R Z5468 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7026,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1199 u71 71),Z4732,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1969 37),Z5571,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),Z7343,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z3976 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1395 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z5996,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z669,Z4172,Z669,Z669⟩,⟨Z1541,Z5090,Z1541,Z1541⟩,⟨Z2433,Z6517,Z2433,Z2433⟩,Z3210⟩,⟨⟨Z985,Z4484,Z985,Z985⟩,⟨Z1749,Z5304,Z1749,Z1749⟩,⟨Z2642,Z6869,Z2642,Z2642⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1237 120),(R Z4766 u8 8),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u57 Z2070 57),Z5680,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2898 120),(R (R Z7433 u16 16) u80 80),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4004 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1427 91),(R Z4902 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,(R (R Z6233 u16 16) u80 80),Z2339,Z2339⟩,⟨(R u57 Z3106 57),(R Z7733 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z707,Z4256,Z707,Z707⟩,⟨(R u27 Z1560 27),(R Z5128 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6616 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3270⟩,⟨⟨Z1034,Z4542,Z1034,Z1034⟩,⟨Z1811,(R Z5376 u36 36),Z1811,Z1811⟩,⟨(R u120 Z2679 120),(R (R Z6942 u16 16) u80 80),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3820,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4807 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2161 74),(R Z5760 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2934 121),(R (R Z7451 u16 16) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4042 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,Z4994,Z1500,Z1500⟩,⟨Z2374,(R (R Z6316 u16 16) u80 80),Z2374,Z2374⟩,⟨Z3160,(R Z7771 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4316,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1603,Z5160,Z1603,Z1603⟩,⟨(R Z2563 u18 18),(R (R Z6764 u16 16) u80 80),(R Z2563 u18 18),(R Z2563 u18 18)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u21 Z1105 21),(R Z4586 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1879 37),Z5441,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6999,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1378 91),(R Z4836 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2224 44),Z5820,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R (R Z7475 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,⟨Z1516,Z5039,Z1516,Z1516⟩,⟨Z2411,(R (R Z6337 u16 16) u80 80),Z2411,Z2411⟩,⟨Z3187,(R Z7813 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z4384 u36 36),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1654,Z5196,Z1654,Z1654⟩,⟨Z2588,Z6819,Z2588,Z2588⟩,Z3326⟩,⟨⟨Z1148,Z4666,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z5491,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2781 120),Z7033,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1206,(R Z4753 u8 8),Z1206,Z1206⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5595,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u120 Z2839 120),(R Z7371 u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z3984 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1399 27),(R Z4871 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),(R (R Z6041 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7654,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨Z1545,Z5096,Z1545,Z1545⟩,⟨Z2437,Z6536,Z2437,Z2437⟩,Z3234⟩,⟨⟨(R Z1010 u18 18),Z4502,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1761 u66 66),Z5321,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2647,Z6882,Z2647,Z2647⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1243 120),(R Z4784 u8 8),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u121 Z2096 121),Z5691,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7438 u16 16) u80 80),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4012 u8 8) u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1447,Z4913,Z1447,Z1447⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨(R u57 Z3118 57),Z7740,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z717,(R Z4276 u36 36),Z717,Z717⟩,⟨(R u27 Z1571 27),Z5133,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z6680,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3277⟩,⟨⟨(R u21 Z1051 21),Z4550,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1815,(R Z5381 u36 36),Z1815,Z1815⟩,⟨(R u120 Z2684 120),Z6972,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3512⟩⟩,⟨⟨⟨Z172,Z3833,Z172,Z172⟩,⟨(R Z1329 u18 18),(R Z4813 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2170,(R Z5771 u36 36),Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4052,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,Z5000,Z1504,Z1504⟩,⟨Z2379,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2379,Z2379⟩,⟨Z3172,Z7783,Z3172,Z3172⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4332 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1627 u16 16),Z5169,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2570,Z6776,Z2570,Z2570⟩,Z3302⟩,⟨⟨Z1115,Z4604,Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z5457,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2734 101),Z7007,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3876,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),(R Z4843 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2230 44),Z5850,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2973 121),(R (R Z7479 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4128,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1528,Z5072,Z1528,Z1528⟩,⟨Z2416,(R (R Z6341 u16 16) u80 80),Z2416,Z2416⟩,Z3195⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4404,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1658 u80 80),Z5215,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2606,Z6827,Z2606,Z2606⟩,Z3341⟩,⟨⟨(R u21 Z1152 21),Z4676,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1904 101),Z5496,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2791 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3727,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4757 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R Z5616 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R (R Z7424 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R Z429 u10 10),(R Z3991 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1403 27),(R Z4883 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6060,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z7688,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4208,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1549,Z5101,Z1549,Z1549⟩,⟨Z2443,Z6556,Z2443,Z2443⟩,Z3257⟩,⟨⟨(R Z1015 u18 18),(R Z4514 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1782,Z5340,Z1782,Z1782⟩,⟨Z2662,Z6931,Z2662,Z2662⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1247 120),(R Z4794 u8 8),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u121 Z2109 121),(R Z5710 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2916 57),(R (R Z7442 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4022 u8 8),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1477,Z4929,Z1477,Z1477⟩,⟨(R Z2354 u38 38),(R (R Z6304 u16 16) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),Z7754,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u7 Z738 7),Z4288,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1585 91),Z5146,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6719,Z2537,Z2537⟩,(R Z3288 u56 56)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4563 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1854,Z5401,Z1854,Z1854⟩,⟨Z2688,Z6982,Z2688,Z2688⟩,Z3524⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,⟨(R u74 Z1345 74),(R Z4819 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2207,(R Z5776 u36 36),Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R Z7460 u16 16) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,Z4074,Z560,Z560⟩,⟨Z1508,(R Z5020 u36 36),Z1508,Z1508⟩,⟨Z2386,(R (R Z6328 u16 16) u80 80),Z2386,Z2386⟩,⟨Z3176,Z7787,Z3176,Z3176⟩⟩,⟨⟨(R u82 Z913 82),Z4348,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1631 u16 16),Z5176,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u82 Z2577 82),(R (R Z6784 u16 16) u80 80),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3306⟩,⟨⟨Z1135,Z4632,Z1135,Z1135⟩,⟨(R u101 Z1891 101),Z5463,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2758,(R Z7015 u104 104),Z2758,Z2758⟩,Z3578⟩⟩,⟨⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u91 Z1387 91),(R Z4852 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2239 44),Z5955,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2977 121),(R (R Z7483 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z647,(R Z4150 u36 36),Z647,Z647⟩,⟨Z1532,(R Z5078 u36 36),Z1532,Z1532⟩,⟨Z2424,(R (R Z6346 u16 16) u80 80),Z2424,Z2424⟩,Z3202⟩,⟨⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5240,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2620,Z6837,Z2620,Z2620⟩,Z3359⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z4700,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1939 101),Z5529,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2795 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1196 u85 85),Z4726,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1960 37),Z5567,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,Z7333,Z2824,Z2824⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3891,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1392 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2278 37),(R (R Z5972 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),(R (R Z7488 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z665,Z4162,Z665,Z665⟩,⟨Z1538,Z5085,Z1538,Z1538⟩,⟨Z2430,Z6495,Z2430,Z2430⟩,Z3207⟩,⟨⟨(R u91 Z977 91),Z4464,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5292,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2632,Z6853,Z2632,Z2632⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1234 120),(R Z4762 u8 8),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5665 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2892 120),(R (R Z7430 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u74 Z486 74),(R Z3999 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1424 91),(R Z4891 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z6090,Z2325,Z2325⟩,⟨(R Z3102 u108 108),Z7696,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z704 74),Z4248,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1554 27),Z5115,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z6606 u104 104),Z2464,Z2464⟩,Z3265⟩,⟨⟨(R u82 Z1028 82),Z4528,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1799,Z5366,Z1799,Z1799⟩,⟨Z2676,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2676,Z2676⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2150 74),(R Z5754 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2931 121),(R (R Z7448 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4032 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1496,Z4983,Z1496,Z1496⟩,⟨Z2368,(R (R Z6311 u16 16) u80 80),Z2368,Z2368⟩,⟨(R u121 Z3150 121),Z7762,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4304,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1596 91),(R Z5155 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2553,Z6727,Z2553,Z2553⟩,Z3294⟩,⟨⟨(R u21 Z1099 21),(R Z4580 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1868 u108 108),Z5431,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2697,Z6996,Z2697,Z2697⟩,Z3551⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3862,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4827 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2220 u108 108),Z5793,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4092,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1513,Z5033,Z1513,Z1513⟩,⟨Z2398,(R (R Z6334 u16 16) u80 80),Z2398,Z2398⟩,⟨Z3183,(R Z7807 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u82 Z922 82),Z4368,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1647,Z5184,Z1647,Z1647⟩,⟨(R u82 Z2585 82),(R (R Z6790 u16 16) u80 80),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3313⟩,⟨⟨(R u82 Z1140 82),Z4656,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1896 101),(R Z5470 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7027,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1201,(R Z4733 u8 8),Z1201,Z1201⟩,⟨(R u37 Z1970 37),Z5587,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2833 120),Z7353,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z391,(R Z3978 u8 8),Z391,Z391⟩,⟨(R u27 Z1396 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z6008,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7648,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z670,Z4178,Z670,Z670⟩,⟨Z1542,(R Z5092 u36 36),Z1542,Z1542⟩,⟨Z2434,Z6519,Z2434,Z2434⟩,Z3211⟩,⟨⟨Z989,Z4486,Z989,Z989⟩,⟨Z1750,Z5316,Z1750,Z1750⟩,⟨Z2644,Z6871,Z2644,Z2644⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1240 120),(R Z4776 u8 8),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u57 Z2074 57),Z5684,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u120 Z2900 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4006 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1428 91),(R Z4903 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,(R (R Z6234 u16 16) u80 80),Z2341,Z2341⟩,⟨(R u57 Z3111 57),Z7735,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4260,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1565 27),Z5129,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6628 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3271⟩,⟨⟨Z1040,Z4544,Z1040,Z1040⟩,⟨Z1812,(R Z5377 u36 36),Z1812,Z1812⟩,⟨(R u120 Z2680 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3823,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4808 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2162 74),(R Z5761 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2935 121),(R (R Z7452 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4044 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,Z4995,Z1501,Z1501⟩,⟨Z2376,(R (R (R Z6317 u16 16) u80 80) u104 104),Z2376,Z2376⟩,⟨Z3166,(R Z7772 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4324,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1606,Z5162,Z1606,Z1606⟩,⟨(R Z2564 u18 18),Z6773,(R Z2564 u18 18),(R Z2564 u18 18)⟩,(R u120 Z3299 120)⟩,⟨⟨Z1109,(R Z4588 u36 36),Z1109,Z1109⟩,⟨(R u37 Z1880 37),Z5443,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7001 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3873,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1379 91),(R Z4838 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2226 44),Z5829,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2954 57),(R (R Z7476 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,⟨Z1518,Z5065,Z1518,Z1518⟩,⟨Z2413,(R (R Z6338 u16 16) u80 80),Z2413,Z2413⟩,⟨Z3192,(R Z7816 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4392,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1655 u80 80),Z5201,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2594,Z6820,Z2594,Z2594⟩,Z3327⟩,⟨⟨(R u21 Z1149 21),Z4668,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1901 101),Z5492,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7034,Z2784,Z2784⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1212,(R Z4754 u8 8),Z1212,Z1212⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5596,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u120 Z2840 120),Z7383,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z3986 u8 8),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1400 27),(R Z4874 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),(R (R Z6042 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7655,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,Z4196,Z681,Z681⟩,⟨Z1546,Z5097,Z1546,Z1546⟩,⟨Z2438,(R Z6538 u104 104),Z2438,Z2438⟩,Z3237⟩,⟨⟨(R Z1011 u18 18),Z4504,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1762 u66 66),Z5328,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2649,Z6883,Z2649,Z2649⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1244,(R Z4787 u8 8),Z1244,Z1244⟩,⟨(R u121 Z2100 121),Z5699,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7439 u16 16) u80 80),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4014 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1455 21),Z4914,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2350 u38 38),(R (R Z6301 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3132 121),(R Z7742 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4280,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1572 27),Z5135,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),Z6700,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3280⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4552,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1817,Z5390,Z1817,Z1817⟩,⟨(R u120 Z2685 120),Z6973,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3515⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,⟨(R Z1330 u10 10),(R Z4814 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2172 44),(R Z5772 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2941 121),(R (R Z7457 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4060,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1505,(R Z5013 u36 36),Z1505,Z1505⟩,⟨Z2380,(R (R Z6325 u16 16) u80 80),Z2380,Z2380⟩,⟨Z3173,Z7784,Z3173,Z3173⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4342,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1628,Z5171,Z1628,Z1628⟩,⟨(R u82 Z2571 82),(R (R Z6781 u16 16) u80 80),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3303⟩,⟨⟨(R u82 Z1132 82),Z4612,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5459,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2738 101),Z7008,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3877,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R Z4846 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2233 44),Z5851,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),(R (R Z7480 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4140,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1529,Z5073,Z1529,Z1529⟩,⟨Z2418,(R (R Z6342 u16 16) u80 80),Z2418,Z2418⟩,Z3198⟩,⟨⟨Z936,Z4412,Z936,Z936⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨Z2615,Z6829,Z2615,Z2615⟩,Z3351⟩,⟨⟨(R u7 Z1154 7),Z4684,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1936 101),Z5509,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u120 Z2792 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3729,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1229,(R (R Z4758 u8 8) u36 36),Z1229,Z1229⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5636,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2886 120),(R (R Z7425 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3992 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1404 27),(R Z4884 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),Z6068,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z7691,Z3074,Z3074⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4212,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1550,Z5103,Z1550,Z1550⟩,⟨(R u44 Z2446 44),Z6558,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3259⟩,⟨⟨(R u82 Z1016 82),(R Z4516 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1787 u36 36),(R Z5353 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6934 u16 16) u80 80),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1248,(R Z4796 u8 8),Z1248,Z1248⟩,⟨Z2112,(R Z5716 u36 36),Z2112,Z2112⟩,⟨(R u57 Z2923 57),(R (R Z7443 u16 16) u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4023 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1483,Z4940,Z1483,Z1483⟩,⟨(R Z2355 u38 38),(R (R Z6306 u16 16) u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3142 121),Z7755,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4290,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1586 91),(R Z5149 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6720,Z2541,Z2541⟩,(R Z3289 u56 56)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4564 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1860,Z5402,Z1860,Z1860⟩,⟨(R u120 Z2690 120),Z6983,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4823 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2211,(R Z5780 u36 36),Z2211,Z2211⟩,⟨Z2946,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨Z1509,Z5021,Z1509,Z1509⟩,⟨Z2388,(R (R Z6329 u16 16) u80 80),Z2388,Z2388⟩,⟨Z3178,Z7789,Z3178,Z3178⟩⟩,⟨⟨(R u82 Z914 82),Z4352,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1632 u16 16),Z5177,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2579,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2579,Z2579⟩,(R u120 Z3307 120)⟩,⟨⟨Z1136,Z4640,Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R Z5464 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,Z7022,Z2762,Z2762⟩,Z3579⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3882,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1388 91),(R Z4853 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2242 44),Z5956,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2978 121),(R (R Z7484 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z648,(R Z4152 u36 36),Z648,Z648⟩,⟨Z1533,Z5079,Z1533,Z1533⟩,⟨Z2425,(R (R Z6348 u16 16) u80 80),Z2425,Z2425⟩,Z3203⟩,⟨⟨(R u91 Z964 91),(R Z4432 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5244,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2621,Z6839,Z2621,Z2621⟩,Z3372⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z4704,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1940 101),Z5535,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2796,(R (R Z7302 u16 16) u80 80),Z2796,Z2796⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29877 ok29877)
