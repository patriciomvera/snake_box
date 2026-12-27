import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s41377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 1153043558988234766) (lf 57349)) (node (lf 3288670217) (lf 1116999921649516590) (lf 8781713156148537688168) (lf 3288670217)) (node (lf 9445602264933595480224) (lf 1135039057962696732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132506789159081) (lf 98417028759584) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 3227975) (lf 792721499911225376) (lf 43433863667727)) (node (lf 35737416605737) (lf 131956697751652) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 1008923975550156840) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762365821102) (lf 135805256138820) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 102815008792731) (lf 3473785) (lf 891809488611885104) (lf 102815008792731)) (node (lf 8120639541) (lf 954868683783176256) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 1008911882130030650) (lf 16846119067) (lf 16846119067)) (node (lf 8658034793) (lf 7305631303900850290696) (lf 8658034793) (lf 8658034793))) (node (node (lf 18144022470681) (lf 123158389817372) (lf 1044943972181000260) (lf 18144022470681)) (node (lf 139101174472885) (lf 900806797361922076) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 98415417606152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985967) (lf 999883785980035086) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 106663500726406) (lf 3293473) (lf 792718201376342042) (lf 106663500726406)) (node (lf 1044936280432255112) (lf 1026927929907249210) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12027736550504854511682) (lf 1008908581716049950) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 135801497845808) (lf 16040943843) (lf 16040943843))) (node (node (lf 10403111059) (lf 3195219) (lf 9445579730438756728864) (lf 10403111059)) (node (lf 106114751766673) (lf 1026904287588679704) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1080959579623637036) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 120958292295760) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10805813403) (lf 3277185) (lf 9445723854422925869104) (lf 10805813403)) (node (lf 16711622809) (lf 1135023663994601556) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 1008923977160769600) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599019) (lf 9445525674049088651272) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454623) (lf 131954482855966) (lf 1062971565098647620) (lf 123708011454623)) (node (lf 4362592287) (lf 900814493943431196) (lf 4362592287) (lf 4362592287)) (node (lf 134155989721314) (lf 999897532694511624) (lf 134155989721314) (lf 134155989721314)) (node (lf 70926889590849) (lf 846773490995822606) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 8781496940485470027802) (lf 13356032135)) (node (lf 7315365933) (lf 1144021520621748288) (lf 7315365933) (lf 7315365933)) (node (lf 127556839325832) (lf 1135030262003892254) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823917) (lf 1153019922709741616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 3342687) (lf 999887084515360800) (lf 5838675991)) (node (lf 1482931) (lf 963857191340261406) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 131954818514988) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1112518865097424988) (lf 1859763) (lf 1859763))) (node (node (lf 14832607389) (lf 125357412974692) (lf 1071960072789721148) (lf 14832607389)) (node (lf 68723839311931) (lf 1144050654458658936) (lf 68723839311931) (lf 68723839311931)) (node (lf 12913288357382577635406) (lf 16107962568) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 114852675792889672658419804) (lf 891787498379329544) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1368227) (lf 963877533915988008) (lf 8707854103567829532742) (lf 1368227)) (node (lf 17114325167) (lf 8412553052910864777244) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 12013142030) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686305) (lf 1062952873400696846) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 756688309946753158) (lf 3326269) (lf 999883785980477466) (lf 756688309946753158)) (node (lf 61026184060943) (lf 1144030866671910996) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 1008908582387138600) (lf 1925339) (lf 1925339)) (node (lf 13503516619794991923246) (lf 108856349327411) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330428900450345598984) (lf 3309933) (lf 9445795903220870905888) (lf 10330428900450345598984)) (node (lf 1515687) (lf 1135001673762045996) (lf 1515687) (lf 1515687)) (node (lf 6241869907) (lf 1144024268192858158) (lf 6241869907) (lf 6241869907)) (node (lf 16980549861) (lf 1071931485486956552) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 123158389784600) (lf 8560280145480326545468) (lf 86441664369572614550798358)) (node (lf 68723570745373) (lf 7822230218754297856024) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918370892693662) (lf 1117015867252473942) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 8560289124092278980616) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6912598055) (lf 954870334929666092) (lf 1153043558988234832) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 1026930676673052700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835916005) (lf 98416626008090) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 1071965570347876366) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 1153051255569743886) (lf 155655)) (node (lf 57727649128457) (lf 109964250480692) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 8412471989217083588638) (lf 565315) (lf 565315)) (node (lf 9150666052579047833768) (lf 1062947929088426016) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593105864873598986) (lf 3162443) (lf 8191147090228696973344) (lf 9961593105864873598986)) (node (lf 1369129474381414440) (lf 131956831969382) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 22549241934) (lf 1117015864165466152) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 135805524607044) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 981886983952629915) (lf 3375485) (lf 8781541988576371720240) (lf 981886983952629915)) (node (lf 3825541145) (lf 1116998270368809024) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605853) (lf 1035951072080609338) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284712) (lf 8560009900915381501960) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10625612834976808796184) (lf 131954482839580) (lf 120952453726276) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 1080950782456741916) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930430971973) (lf 806241099449761800) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 1153006175592333326) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3309861) (lf 8191147086930162090010) (lf 1105927)) (node (lf 15772000419) (lf 1135014320964337722) (lf 15772000419) (lf 15772000419)) (node (lf 127008023060679) (lf 963880282023968798) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056427) (lf 999895880608145456) (lf 2056427) (lf 2056427))) (node (node (lf 12147990681) (lf 3539291) (lf 999887084515262496) (lf 12147990681)) (node (lf 132504104607913) (lf 774704907478728732) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704933445) (lf 1008905284120641580) (lf 5704933445) (lf 5704933445)) (node (lf 2023669) (lf 129749620490291) (lf 2023669) (lf 2023669))) (node (node (lf 14832345243) (lf 107212585435160) (lf 9445732861622180626480) (lf 14832345243)) (node (lf 94905178124558541550665754) (lf 16107962512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 1135030264285593664) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816731) (lf 8191201120230085984264) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938193) (lf 878296496611885096) (lf 1153049056546455620) (lf 123705863938193)) (node (lf 8523341883) (lf 9371720694350722990108) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 1112518859460280328) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002361) (lf 990888681219162126) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1188963496369373188) (lf 3424567) (lf 990876586591420442) (lf 1188963496369373188)) (node (lf 1548461) (lf 125357748936804) (lf 1548461) (lf 1548461)) (node (lf 647179) (lf 900814494748737576) (lf 647179) (lf 647179)) (node (lf 139104127590573) (lf 103366106054716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3539301) (lf 1153009474127659040) (lf 10268893331)) (node (lf 1482805) (lf 810740301567524904) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1035951071141085228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 1071984266676387944) (lf 8389599349) (lf 8389599349))) (node (node (lf 18144022454287) (lf 16107724944) (lf 8191246184813662093372) (lf 18144022454287)) (node (lf 33539064438813) (lf 900805697581842456) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195679) (lf 1035953272043389028) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 8707754990291166740488) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3557138473) (lf 131952670171176) (lf 8781650087062056714310) (lf 3557138473)) (node (lf 35738356162593) (lf 900825489059872796) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 135805256138766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250817) (lf 5369266190) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 900812294652559497) (lf 3440961) (lf 1153006175592775706) (lf 900812294652559497)) (node (lf 11142328850567662002214) (lf 131955758227542) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1941709) (lf 900825489865179176) (lf 1941709) (lf 1941709)) (node (lf 140203907735787) (lf 5369266227) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805780617) (lf 3309935) (lf 8117414165925346115632) (lf 10805780617)) (node (lf 1466535) (lf 864790094165835828) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 7084387492795500675124) (lf 8255168603) (lf 8255168603)) (node (lf 16443547829) (lf 6936669400828223897608) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 1116999920173121560) (lf 8560289152679581302844) (lf 122606352326811)) (node (lf 106115557187765) (lf 1008911879848329240) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345490593) (lf 1117019166458445926) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131228) (lf 8781695088973470040072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503532199) (lf 1035935128222482476) (lf 1153051255569743952) (lf 15503532199)) (node (lf 141300197744817) (lf 1144024266984898588) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404873) (lf 990890334647713818) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211529) (lf 127550328799246) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 7305631313796454940698) (lf 548883)) (node (lf 101716705222793) (lf 1035935128759353396) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 8412490003615593103390) (lf 1630403) (lf 1630403)) (node (lf 7315742819) (lf 96761587064880) (lf 7315742819) (lf 7315742819))) (node (node (lf 11879587985) (lf 3293515) (lf 846764695439769632) (lf 11879587985)) (node (lf 97318524493969) (lf 136355549569144) (lf 97318524493969) (lf 97318524493969)) (node (lf 2752593) (lf 9298194933431208296488) (lf 2752593) (lf 2752593)) (node (lf 141303419363505) (lf 135802974240838) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537319477275) (lf 3539325) (lf 1044931877553176624) (lf 33537319477275)) (node (lf 12416622761) (lf 125357748519012) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846287716380) (lf 9298194943326812946490) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058410315186360) (lf 792708305771692040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1297071879269629976) (lf 878294296917508126) (lf 130849266335812) (lf 1297071879269629976)) (node (lf 7084401006900703232156) (lf 7084306414808068325404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7852630117) (lf 98415418048520) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106302) (lf 891800691847462926) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 9445525683944693301274) (lf 4764803079)) (node (lf 128654538801314) (lf 963877535526600768) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486430125394151096454) (lf 1117002669354844190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399517284) (lf 1044933531652653104) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 98966516727954) (lf 3277149) (lf 1153009474127560736) (lf 98966516727954)) (node (lf 8855301943827497320616) (lf 123155772473372) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327672045637) (lf 1080966176693501996) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007219) (lf 130853897093200) (lf 2007219) (lf 2007219))) (node (node (lf 1319069) (lf 107214061830190) (lf 9445795912016963928112) (lf 1319069)) (node (lf 138001394393243) (lf 131956697333860) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 9298276011418640646208) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2072701) (lf 891787497708224520) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454617) (lf 837761893560287243) (lf 990900775847329862) (lf 123708011454617)) (node (lf 12953575611) (lf 900818891990007836) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 135800423710734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 1071953475719790606) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 84122371432583) (lf 3391803) (lf 1071941381092048922) (lf 84122371432583)) (node (lf 130304812916909) (lf 138551888470140) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679555) (lf 1008901985317273640) (lf 1679555) (lf 1679555)) (node (lf 9298240007368015970476) (lf 103366106153020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429642899) (lf 3457383) (lf 8781641058972081029152) (lf 14429642899)) (node (lf 1098981675520925874) (lf 123156577779752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120885333) (lf 1080989266438029356) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 720650709317566472) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121423) (lf 878287699444989976) (lf 9445624781828193304636) (lf 34636831121423)) (node (lf 35738221977629) (lf 7895918115857467949080) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612375) (lf 1117019164847833190) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180221) (lf 1044909887320621064) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10773132750418941853700) (lf 1116999921246863400) (lf 999920069864292432) (lf 10773132750418941853700)) (node (lf 35738221944865) (lf 8412580074508629049372) (lf 35738221944865) (lf 35738221944865)) (node (lf 66527500755045) (lf 140749501890574) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 129749620391950) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13758603409) (lf 3178821) (lf 8781641055673546145818) (lf 13758603409)) (node (lf 131404458762415) (lf 125359359549540) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747535) (lf 9371810772940340330536) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 120954265763908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 828750302635278472) (lf 3424627) (lf 891809487940780080) (lf 828750302635278472)) (node (lf 2023615) (lf 1116991673299042356) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 8412580087702768582708) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 8117261021547782684680) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592731) (lf 878294296783290396) (lf 8707908141265799938108) (lf 122608365592731)) (node (lf 103916399665325) (lf 1008922874964770840) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214564941984) (lf 1144052858850623612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9335178535360133824700) (lf 9445804897225986129928) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503581351) (lf 1116999921515298860) (lf 8781650099156684619868) (lf 15503581351)) (node (lf 141300197728417) (lf 1035951070067343388) (lf 141300197728417) (lf 141300197728417)) (node (lf 136905372803301) (lf 846764694902824992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 999920069864292366) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3178785) (lf 8560009910810986151962) (lf 1597575)) (node (lf 1044936280432255142) (lf 1144021519816441908) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1459212463387459588) (lf 900815593589293086) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040960235) (lf 891811144321777712) (lf 16040960235) (lf 16040960235))) (node (node (lf 10109185075051814371347) (lf 3244369) (lf 8191201133424225517600) (lf 10109185075051814371347)) (node (lf 132503030849681) (lf 1144050657881211000) (lf 132503030849681) (lf 132503030849681)) (node (lf 102157552558725185994768402) (lf 9298275998224501112872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419314353) (lf 1112516664597741638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1279055281669775386) (lf 3441023) (lf 8191345257408394657840) (lf 1279055281669775386)) (node (lf 12953526425) (lf 138551888052348) (lf 12953526425) (lf 12953526425)) (node (lf 123709890977949) (lf 1026930679088971840) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 8191147077034557440008) (lf 8389615675) (lf 8389615675))) (node (node (lf 106113677910169) (lf 109964250300446) (lf 1062970465587003460) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 6420241642551826022428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 98415418146824) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 1044923081459761166) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 8117414153830718210074) (lf 10134560903)) (node (lf 1417261) (lf 1035935129564659776) (lf 1417261) (lf 1417261)) (node (lf 15570903238) (lf 1008923974879068190) (lf 15570903238) (lf 15570903238)) (node (lf 1639378441399468076) (lf 1062946277069520944) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 116560313417880) (lf 3211615) (lf 8707755003485306273824) (lf 116560313417880)) (node (lf 434227) (lf 1134992877669023772) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1080969475228434476) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 999920075568562268) (lf 2056419) (lf 2056419))) (node (node (lf 14832378013) (lf 13423370384) (lf 990895278289092668) (lf 14832378013)) (node (lf 1548349) (lf 1117019161089736806) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1026938376207237206) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889492541) (lf 1044909887320522760) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624773784) (lf 864783491928686632) (lf 1071965570347958342) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 7084387479601361141788) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 12013043726) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358772929) (lf 103359462211598) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 92919001391241) (lf 3522875) (lf 8560181047596826542106) (lf 92919001391241)) (node (lf 26941189316623) (lf 1035944475614822484) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 9150395800859894513704) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 1112510066856788028) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 8707908125872637149216) (lf 7895918115861830975622)) (node (lf 516119) (lf 864785696119324716) (lf 516119) (lf 516119)) (node (lf 189124053745748) (lf 1008911881324724270) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980582645) (lf 74772159512584) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636696870927) (lf 878307490654584856) (lf 1062952873400860732) (lf 34636696870927)) (node (lf 68723839311901) (lf 8486276976612030644248) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 1144050658216755320) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719037) (lf 8191345235418162102280) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10773348927599370633220) (lf 878300894926897196) (lf 1153042459476590672) (lf 10773348927599370633220)) (node (lf 70922862534705) (lf 9298023790048298139676) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621361843598311524) (lf 806241100657721370) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482761497348356702400) (lf 990900775847247886) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13691486352) (lf 3293509) (lf 8707908122574102265882) (lf 13691486352)) (node (lf 1450033) (lf 136354475827320) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 131954818482216) (lf 5302181903) (lf 5302181903)) (node (lf 140203773255855) (lf 135804584968260) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85232590831888008332066826) (lf 3375481) (lf 1044931877553078320) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 109963646206010) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 1135030263480287284) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 9445426594857286320136) (lf 2089207) (lf 2089207))) (node (node (lf 999903581619609754) (lf 878307490923020316) (lf 9445804925813288452156) (lf 999903581619609754)) (node (lf 139100906021037) (lf 1080989265095852056) (lf 139100906021037) (lf 139100906021037)) (node (lf 7181492323) (lf 9371981942711529554020) (lf 7181492323) (lf 7181492323)) (node (lf 115457138711704186634747998) (lf 84666958954510) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3288670247) (lf 109964250431534) (lf 9445795936206219739228) (lf 3288670247)) (node (lf 141300197630113) (lf 8486529180390187106332) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 87968916733984) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260687) (lf 1153042459476590606) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 1062977062656868366) (lf 155653)) (node (lf 7046832169) (lf 1135014320159031342) (lf 9445795942803289505896) (lf 7046832169)) (node (lf 9445602264933327044768) (lf 9298275991627431346204) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835670185) (lf 135800424103968) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 3260743) (lf 7305703374689027883040) (lf 9961448981879698046982)) (node (lf 11215908654132681343016) (lf 1117018065000661092) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 1026943871617892392) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 129749620391987) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102815008776339) (lf 3539321) (lf 8117459201921619902512) (lf 102815008776339)) (node (lf 4362543145) (lf 123158188392512) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 8412580091001303466042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 720650712538939400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 35736342749213) (lf 1026927927893983260) (lf 1062958370958917700) (lf 35736342749213)) (node (lf 106115557073053) (lf 7822131141761518780444) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 806229004821676040) (lf 1876069) (lf 1876069)) (node (lf 141304358985951) (lf 1044919782924828686) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 73733) (lf 3326241) (lf 7305703371390492999706) (lf 73733)) (node (lf 11745468579) (lf 1035935129162006586) (lf 11745468579) (lf 11745468579)) (node (lf 12027664488512300269574) (lf 900825489194090526) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 990888681219186736) (lf 16846282987) (lf 16846282987))) (node (node (lf 14161240211) (lf 3211609) (lf 891800691847757856) (lf 14161240211)) (node (lf 132504104607917) (lf 131951597060120) (lf 132504104607917) (lf 132504104607917)) (node (lf 8043744303020015894674) (lf 6862999537914772619308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586608) (lf 122057803939920) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 121506840682651) (lf 3309953) (lf 8560289146082511536176) (lf 121506840682651)) (node (lf 1531963) (lf 123159664787542) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 9298122889031309770816) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599003) (lf 846751501300236296) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677893785) (lf 1116999920575774750) (lf 1071978764487606340) (lf 106113677893785)) (node (lf 8523358271) (lf 1008900885000323100) (lf 8523358271) (lf 8523358271)) (node (lf 134156258156770) (lf 1044933528968298504) (lf 134156258156770) (lf 134156258156770)) (node (lf 1729453183866994808) (lf 96761587040270) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 891803995751907463) (lf 3522869) (lf 9445579727140221845530) (lf 891803995751907463)) (node (lf 12685025453) (lf 116561655914580) (lf 12685025453) (lf 12685025453)) (node (lf 15570903176) (lf 1144037461258649630) (lf 15570903176) (lf 15570903176)) (node (lf 139104396091597) (lf 1153018270221000752) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080563219) (lf 3514795) (lf 1044923081460154400) (lf 2080563219)) (node (lf 1532083) (lf 123155906691102) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1144024268058640428) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1071977669606621276) (lf 1728691) (lf 1728691))) (node (node (lf 14832607389) (lf 126456924602470) (lf 1153024867290349628) (lf 14832607389)) (node (lf 33539064504365) (lf 1144052853481914492) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913148743045081579550) (lf 136354475868280) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 114852675792889672658419772) (lf 8117459179931387346952) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1859747) (lf 123158389915688) (lf 8781641079862801956934) (lf 1859747)) (node (lf 17114325151) (lf 9150422815860589019164) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 16576544782) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224686273) (lf 1071960072789655566) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 900803498022609030) (lf 3350935) (lf 1044919782925271066) (lf 900803498022609030)) (node (lf 61026049777679) (lf 123159665205334) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053962173398220994) (lf 9150422822457658785832) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538449985582) (lf 108863664209988) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 3342701) (lf 9445804910420125663264) (lf 10805780631)) (node (lf 1515671) (lf 123156980432942) (lf 1515671) (lf 1515671)) (node (lf 8255152219) (lf 1035951071275302958) (lf 8255152219) (lf 8255152219)) (node (lf 16980549845) (lf 1152996279987585032) (lf 16980549845) (lf 16980549845))) (node (node (lf 86441664369572614550765582) (lf 1026927927625547800) (lf 8707854098070271393852) (lf 86441664369572614550765582)) (node (lf 95509714830349899919687724) (lf 9297969744653746339864) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371950412022486253726) (lf 9150621006130030886998) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527037) (lf 8707863076682223829000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11342766243) (lf 963877534184423468) (lf 1062977062656868432) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 131954818383900) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108608659657) (lf 891811142845382682) (lf 128108608659657) (lf 128108608659657)) (node (lf 3547567) (lf 1153030364848504846) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3293467) (lf 6493974574551758274586) (lf 286727)) (node (lf 57728185999369) (lf 954870335466537012) (lf 57728185999369) (lf 57728185999369)) (node (lf 581699) (lf 7084324430306089467934) (lf 581699) (lf 581699)) (node (lf 9150666052578913616040) (lf 1071944679626792992) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 81605370723245044522893318) (lf 3195211) (lf 8707655924293503942688) (lf 81605370723245044522893318)) (node (lf 106114751783085) (lf 1117019164512288870) (lf 106114751783085) (lf 106114751783085)) (node (lf 22549241934) (lf 1135030262674980904) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107185) (lf 130853897093188) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983818403986) (lf 3391869) (lf 9445624775231123537968) (lf 981886983818403986)) (node (lf 8120639529) (lf 1135012668878323776) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1117015865373425722) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 8707583853505326350344) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1297054836638056472) (lf 1116999920441557020) (lf 122052099571780) (lf 1297054836638056472)) (node (lf 139100905971885) (lf 9150296715071022415900) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315726437) (lf 1112485874110955528) (lf 7315726437) (lf 7315726437)) (node (lf 140204578824415) (lf 792721498568917006) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 8560081968405024210970) (lf 1006706695)) (node (lf 15772115117) (lf 1144021520219095098) (lf 15772115117) (lf 15772115117)) (node (lf 127008023044231) (lf 123158725378078) (lf 127008023044231) (lf 127008023044231)) (node (lf 1941613) (lf 999897535378866224) (lf 1941613) (lf 1941613))) (node (node (lf 14295474329) (lf 3178845) (lf 1044923081460056096) (lf 14295474329)) (node (lf 132503030800529) (lf 783712106733486108) (lf 132503030800529) (lf 132503030800529)) (node (lf 51132995625029) (lf 1080962878158569516) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 129754385449040) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 107212853870620) (lf 8707908134668730171440) (lf 12684861595)) (node (lf 11585104751532957909018) (lf 136354475409528) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811344076) (lf 1144037463540351040) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 8707709954294892953608) (lf 17114816699) (lf 17114816699))) (node (node (lf 123708011454621) (lf 810740295393411083) (lf 1071986461069115460) (lf 123708011454621)) (node (lf 4228243487) (lf 7084333436405832597532) (lf 4228243487) (lf 4228243487)) (node (lf 57731273252903) (lf 1071955126732570632) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304359002353) (lf 999895880608120846) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1188972292462395396) (lf 3473719) (lf 999883785980379162) (lf 1188972292462395396)) (node (lf 15906349229) (lf 126457260564582) (lf 15906349229) (lf 15906349229)) (node (lf 876635) (lf 1008900885805629480) (lf 876635) (lf 876635)) (node (lf 9298240007368016167116) (lf 135802303053884) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671562903) (lf 3359079) (lf 8191345248612301635616) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 837761899331797032) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108003719927611542) (lf 131956429127724) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 1071986465699643500) (lf 8121131109) (lf 8121131109))) (node (node (lf 34636831121435) (lf 136352529252472) (lf 8560181066288524214332) (lf 34636831121435)) (node (lf 68723570860077) (lf 1008892088638734360) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 131956697792612) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 9445624753240890982408) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6778363945) (lf 131954482937896) (lf 9445732873716808532038) (lf 6778363945)) (node (lf 70922862583857) (lf 7822284264148849655836) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076843046387410583718) (lf 129754385448974) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956119745) (lf 120952453627918) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 122891) (lf 3473729) (lf 8191345245313766752282) (lf 122891)) (node (lf 12819243183) (lf 1117010368419266646) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1008911880922071080) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 12013142084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416458905) (lf 3342703) (lf 8191201142220318539824) (lf 12416458905)) (node (lf 1466519) (lf 954862086713409588) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 1008908583192444980) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 693629113969360904) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326807) (lf 1135014318682636312) (lf 8707863105269526151228) (lf 122606352326807)) (node (lf 106115557187757) (lf 9298023787849274884120) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474209) (lf 139654084690046) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 9445777875628221857800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745419427) (lf 131952938418187) (lf 1153052355081388112) (lf 11745419427)) (node (lf 141300197744801) (lf 1008922875233206300) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789404841) (lf 999897533902471194) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227913) (lf 129749620490254) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 720660608143589402) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 131954483036212) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728707) (lf 8486276979910565527582) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 98418102403120) (lf 8255283307) (lf 8255283307))) (node (node (lf 97317584773257) (lf 3342667) (lf 7305757417884556427296) (lf 97317584773257)) (node (lf 132503030849705) (lf 138554572824700) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167571) (lf 9371981909726180720680) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 990900781685899334) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51129505521691) (lf 3359103) (lf 1062946276331094064) (lf 51129505521691)) (node (lf 12416622745) (lf 126457260146790) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 954873085050912832) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 7305703361494888349704) (lf 2056315) (lf 2056315))) (node (node (lf 1297071879269613592) (lf 878296495940796446) (lf 140746078945348) (lf 1297071879269613592)) (node (lf 9298023808194401697964) (lf 900812294920142876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7315693637) (lf 74774777200648) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099733975230) (lf 87966299193358) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 846761396904886298) (lf 1543626759)) (node (lf 128655344124076) (lf 123158187761728) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486466154191170060422) (lf 1135017067864358942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1639370194860933164) (lf 1112516663121346608) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 116558702772370) (lf 3293533) (lf 891800692518862880) (lf 116558702772370)) (node (lf 8855234388183685070992) (lf 1026906486611935260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804051) (lf 900825490133614636) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 135805658841168) (lf 2023651) (lf 2023651))) (node (node (lf 12684894365) (lf 107214464483380) (lf 9445804919216218685488) (lf 12684894365)) (node (lf 12819325083) (lf 1117018061578109028) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 123159531028564) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889607277) (lf 74772159954952) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454609) (lf 837761894164414504) (lf 999907975236288582) (lf 123708011454609)) (node (lf 12953575599) (lf 1008905283046899740) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 98418102239246) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358969537) (lf 1153018270220419086) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110510650499207) (lf 3440955) (lf 1153006175592677402) (lf 110510650499207)) (node (lf 15906250925) (lf 139651400097918) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 6862999535715749363752) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 103362079621180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546503) (lf 3506535) (lf 8560289137286418513952) (lf 10671546503)) (node (lf 516153) (lf 1026913083681701928) (lf 516153) (lf 516153)) (node (lf 5839167513) (lf 9150611975841031946284) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 792708304429236232) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165839) (lf 878294296514854936) (lf 990895278289190972) (lf 52229017165839)) (node (lf 68723839311925) (lf 1008893188150378520) (lf 68723839311925) (lf 68723839311925)) (node (lf 122610245099679) (lf 1144040762612105318) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067049149) (lf 1062924286098538504) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773348927599370633250) (lf 1135014319756378152) (lf 1044956066809086032) (lf 10773348927599370633250)) (node (lf 70922862567473) (lf 8486367050803601473564) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273498665) (lf 720660606197432346) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171569856) (lf 130849266237454) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13758734481) (lf 3195205) (lf 8560289133987883630618) (lf 13758734481)) (node (lf 16040452263) (lf 126458871177318) (lf 16040452263) (lf 16040452263)) (node (lf 5436465167) (lf 963880282695057448) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 135804450734148) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 3506547) (lf 96762392510512) (lf 1269787)) (node (lf 1368215) (lf 1135006071808557108) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 954873084245606452) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 8191047997842755108872) (lf 974951) (lf 974951))) (node (node (lf 855771900802187414) (lf 774704902311346204) (lf 9445777904215524180028) (lf 855771900802187414)) (node (lf 103916399665309) (lf 1008923974476415000) (lf 103916399665309) (lf 103916399665309)) (node (lf 140752589668512) (lf 1080990369707769956) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445872510601273245884) (lf 720660604922314766) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503515783) (lf 1135014320024813612) (lf 8707908158857985982556) (lf 15503515783)) (node (lf 106115288670369) (lf 131956428996636) (lf 106115288670369) (lf 106115288670369)) (node (lf 132506789388489) (lf 846775146974248992) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162383) (lf 1044956066809085966) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335443) (lf 3211553) (lf 8707583863400931000346) (lf 1335443)) (node (lf 1044931881915957384) (lf 878307492936286266) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1459221259480481796) (lf 1008901984646184990) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726115) (lf 96762392371248) (lf 15906726115) (lf 15906726115))) (node (node (lf 1237139) (lf 3260753) (lf 8560136014899087638560) (lf 1237139)) (node (lf 106114751766697) (lf 1144052856904466556) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 9372062974519473537064) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 1062958375723958342) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10478164998020239958042) (lf 3473791) (lf 8560280138883256778800) (lf 10478164998020239958042)) (node (lf 16711688377) (lf 139651399680126) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766869) (lf 1117002671636545600) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833435) (lf 8560081958509419560968) (lf 8523833435) (lf 8523833435))) (node (node (lf 123705863954585) (lf 963877533244899358) (lf 1071977664975962180) (lf 123705863954585)) (node (lf 1564735) (lf 6641602571436743295004) (lf 1564735) (lf 1564735)) (node (lf 1099008067021611234) (lf 74774777298952) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841401) (lf 1062937480237678606) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 8191201130125690634266) (lf 11208302727)) (node (lf 4094042157) (lf 131954483134528) (lf 4094042157) (lf 4094042157)) (node (lf 13490503816) (lf 1035951070201561118) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091627) (lf 1071955129416925232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1237015) (lf 3244383) (lf 8781541979780278698016) (lf 1237015)) (node (lf 483379) (lf 1144000076923781148) (lf 483379) (lf 483379)) (node (lf 6376054867) (lf 9298023798844391161900) (lf 6376054867) (lf 6376054867)) (node (lf 2056403) (lf 1112516666074136668) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 116561319952468) (lf 999902477678051388) (lf 121508719763613)) (node (lf 35738222026805) (lf 136355549151352) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909938719) (lf 1117010368754810966) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889361469) (lf 1062924286098440200) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8265006124671624773776) (lf 878307491728326696) (lf 1153030364848586822) (lf 8265006124671624773776)) (node (lf 12819325087) (lf 900822190524940316) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 7986511886) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751857) (lf 990895278289027086) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 110511187435657) (lf 3195197) (lf 8707755000186771390490) (lf 110511187435657)) (node (lf 61026184060967) (lf 131955624009812) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925327) (lf 9297969753449839362088) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 1062952873400696883) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 3195245) (lf 8781695102167609573408) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 123156846215212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 189121772027928) (lf 954873083842953262) (lf 189121772027928) (lf 189121772027928)) (node (lf 16712114405) (lf 990866690986328072) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 109964250251288) (lf 1071960072789819452) (lf 52228882915343)) (node (lf 33538661785629) (lf 1080958478769815576) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 1144052857240010876) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653533) (lf 8707854069482969071624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 878304193461829676) (lf 1044957166320730192) (lf 1368103)) (node (lf 70922862469153) (lf 9371810766343270563868) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621353597059760168) (lf 792718204798894106) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3162371) (lf 999907975236206606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13691617424) (lf 3342661) (lf 8781695098869074690074) (lf 13691617424)) (node (lf 26941189365801) (lf 138553499082876) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 1117002670025932840) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 127550328700979) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590957989897477251082) (lf 3408249) (lf 1062946276330995760) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 123157785739322) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 1080989266974900276) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 6493974564656153624584) (lf 2023655) (lf 2023655))) (node (node (lf 999903581619609750) (lf 109964250284060) (lf 108857020432452) (lf 999903581619609750)) (node (lf 139100906021021) (lf 6346391615862070296604) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504023779) (lf 1117024664285020260) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186634747966) (lf 891797393312530446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2751782921) (lf 123158389964846) (lf 8707908159957497610334) (lf 2751782921)) (node (lf 7121298999747529801888) (lf 1080989265364287516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474212521) (lf 135800424005664) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293455) (lf 1044957166320730126) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 1071984262045827086) (lf 286725)) (node (lf 3825541129) (lf 878304193998700596) (lf 9445804952201567518828) (lf 3825541129)) (node (lf 9445602263833815416992) (lf 6346436652957855711262) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9150666052579048063144) (lf 990879885126164512) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593097067773902854) (lf 3293511) (lf 792721500716531744) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 1135032463510175844) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040845519) (lf 1035951070872649768) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 129754385449028) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 837756402579759250) (lf 3187075) (lf 8191246178216592326704) (lf 837756402579759250)) (node (lf 4362543129) (lf 1026926277821235264) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 131954818629690) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 8117288043145546956808) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 35736342749209) (lf 1035935127148740636) (lf 1071965570347876420) (lf 35736342749209)) (node (lf 139101174472877) (lf 1008893188418813980) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520133) (lf 806232303356608520) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887647) (lf 1062934181702746126) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 792718202181648410) (lf 4630585349)) (node (lf 12550791341) (lf 131954483085370) (lf 12550791341) (lf 12550791341)) (node (lf 12027736546106338197510) (lf 1008911880250982430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1958123) (lf 990890336124108848) (lf 1958123) (lf 1958123))) (node (node (lf 12147957907) (lf 3227993) (lf 87966299488288) (lf 12147957907)) (node (lf 132503030833297) (lf 711654512695427100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 7084360466799689891884) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 127555362160720) (lf 1007715) (lf 1007715))) (node (node (lf 1286299) (lf 13423370251) (lf 8707863098672456384560) (lf 1286299)) (node (lf 11584834534455804051482) (lf 131955757809750) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218701) (lf 131956429291584) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 846751502105542664) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863938201) (lf 1135014319085289502) (lf 1062977062656868420) (lf 123705863938201)) (node (lf 4228341807) (lf 8412490002516081475612) (lf 4228341807) (lf 4228341807)) (node (lf 134156258181349) (lf 1112516660436992008) (lf 134156258181349) (lf 134156258181349)) (node (lf 1729453183866994752) (lf 891809487940616206) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 1122313) (lf 3359031) (lf 891797393312874522) (lf 1122313)) (node (lf 1450157) (lf 117661167542358) (lf 1450157) (lf 1450157)) (node (lf 745551) (lf 1080989265498505246) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 1153057306105086000) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563207) (lf 3375461) (lf 1062937480238071840) (lf 2080563207)) (node (lf 1466531) (lf 1026907586123563038) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1008922876306948140) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 1153042462899437660) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 16107307019) (lf 891816085681651772) (lf 1302559)) (node (lf 33539064504349) (lf 5829873772398985314328) (lf 33539064504349) (lf 33539064504349)) (node (lf 12913288357382577569822) (lf 138553499123836) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 114852675792889672658288700) (lf 8191246156226359771144) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3020234787) (lf 1026927928699289640) (lf 9445723866517553774662) (lf 3020234787)) (node (lf 1581121) (lf 9297996768450533867548) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 122057803939854) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224555201) (lf 1153024867290284046) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 900812294115631238) (lf 3375425) (lf 1062934181703188506) (lf 900812294115631238)) (node (lf 61027123585039) (lf 1026938375871692886) (lf 61027123585039) (lf 61027123585039)) (node (lf 15906611405) (lf 9297996775047603634216) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 108859637678148) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893321) (lf 3162479) (lf 846773491532791856) (lf 10268893321)) (node (lf 2023609) (lf 131953073455150) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 131956429144110) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 5903651732698609958920) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615255) (lf 1035935126880305176) (lf 8781641074365243818044) (lf 88521357615255)) (node (lf 95509714830349899919622172) (lf 7084387477402337886232) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 131956697989220) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 8781650052977196253192) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745435815) (lf 123158389948460) (lf 1153049056546455632) (lf 11745435815)) (node (lf 141300197744829) (lf 1117002669220626460) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108608659625) (lf 1112497969947000858) (lf 128108608659625) (lf 128108608659625)) (node (lf 3383707) (lf 120952453726222) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3326235) (lf 6936696432321592819738) (lf 548871)) (node (lf 97318121824393) (lf 123158390014004) (lf 97318121824393) (lf 97318121824393)) (node (lf 680003) (lf 900814494077648926) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1071944680231256096) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 3244363) (lf 8781442900588476366880) (lf 10805715081)) (node (lf 97318524526737) (lf 1135033563021803622) (lf 97318524526737) (lf 97318524526737)) (node (lf 22549241934) (lf 1080989266169593896) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363561) (lf 135805658841156) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 981886983952621714) (lf 3416479) (lf 990888681219424304) (lf 981886983952621714)) (node (lf 8120639513) (lf 1144019868133081152) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846287716436) (lf 1135030263882940474) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1153058410315284664) (lf 8781370829800298774536) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625612834976808796184) (lf 1135014318951071772) (lf 127550328799300) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 6641584557038233780252) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258181) (lf 846775145363636232) (lf 7047258181) (lf 7047258181)) (node (lf 140203773386943) (lf 846764694902669326) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1543577607) (lf 3440943) (lf 8707655920994969059354) (lf 1543577607)) (node (lf 12550791331) (lf 109964250579008) (lf 12550791331) (lf 12550791331)) (node (lf 8486466157489772093634) (lf 1026930676807270430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68726792478821) (lf 999895882286219312) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14295670937) (lf 3195229) (lf 1062937480237973536) (lf 14295670937)) (node (lf 132504104607889) (lf 864776900026302492) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241820741) (lf 7084387488397454164012) (lf 6241820741) (lf 6241820741)) (node (lf 2007267) (lf 129750358917200) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 107212988088350) (lf 8781695110963702595632) (lf 14832345243)) (node (lf 12819341499) (lf 138553498665084) (lf 12819341499) (lf 12819341499)) (node (lf 8265136760400524181660) (lf 1080989267780206656) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16846119099) (lf 8781496930589865377800) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677861009) (lf 810740296400142376) (lf 1153051255569743940) (lf 106113677861009)) (node (lf 8523341871) (lf 900815593455075356) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 98416625664014) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002337) (lf 1044931877552914446) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1188972293469052934) (lf 3522871) (lf 1044919782925172762) (lf 1188972293469052934)) (node (lf 1941677) (lf 16107765955) (lf 1941677) (lf 1941677)) (node (lf 12175328519692063621130) (lf 8412490009113151242280) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 9298240007368016167084) (lf 891816092325429308) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429659287) (lf 3408231) (lf 8560280130087163756576) (lf 14429659287)) (node (lf 12685090997) (lf 864783497096069160) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553853078) (lf 1135030262943416364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 1112519965682810988) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165851) (lf 138551552508028) (lf 8707755018878469062716) (lf 52229017165851)) (node (lf 68723570860061) (lf 9297861658262689251352) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 1117018065336205412) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 990866690986868744) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6778429481) (lf 1116985074618007563) (lf 8707908146763358076998) (lf 6778429481)) (node (lf 35738222010417) (lf 7896071240443822080028) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870067985174806694) (lf 130853897093134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 122052099473422) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 221195) (lf 3522881) (lf 8560280126788628873242) (lf 221195)) (node (lf 16040468655) (lf 1135024766928781398) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 9150449844055423057960) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7986610244) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416393353) (lf 3482023) (lf 8707709976285125509168) (lf 12416393353)) (node (lf 1564839) (lf 123157383086132) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 900825490670485556) (lf 8255135771) (lf 8255135771)) (node (lf 9298276040562678857908) (lf 7305604282303086018568) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365609119) (lf 1144021517937393688) (lf 8781650081564498575420) (lf 122608365609119)) (node (lf 106115557187741) (lf 123158725328920) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668572) (lf 1135043460572610680) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 8781713103371979554824) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503515811) (lf 131952938606636) (lf 8560289170271767347292) (lf 15503515811)) (node (lf 106115557105825) (lf 1008923974744850460) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 1062947928685772826) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260681) (lf 130849266335758) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 8117288053041151606810) (lf 1204359)) (node (lf 128105521160329) (lf 1116999922052169780) (lf 128105521160329) (lf 128105521160329)) (node (lf 1859779) (lf 1080958479172468766) (lf 1859779) (lf 1859779)) (node (lf 7449960547) (lf 96765009756208) (lf 7449960547) (lf 7449960547))) (node (node (lf 96767761850504) (lf 3178833) (lf 846764696245076000) (lf 96767761850504)) (node (lf 106114751783057) (lf 139654084452478) (lf 106114751783057) (lf 106114751783057)) (node (lf 5704933395) (lf 1117024660258488360) (lf 5704933395) (lf 5704933395)) (node (lf 132507057856689) (lf 1112510067527876678) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51131384569883) (lf 3383707) (lf 1071953475720052784) (lf 51131384569883)) (node (lf 16711622837) (lf 16107765904) (lf 16711622837) (lf 16711622837)) (node (lf 1567320846287667228) (lf 963880284305670208) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 8523849851) (lf 792708306576998408) (lf 8523849851) (lf 8523849851))) (node (node (lf 123705863954589) (lf 878300893987373086) (lf 999920069864292420) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 9150341751067296202780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598678076773038304280644) (lf 135798813392904) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881518900173848766) (lf 990879885126008846) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617368583) (lf 3260721) (lf 7305757414586021543962) (lf 2617368583)) (node (lf 128655344107682) (lf 123158390112320) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486466157489704943750) (lf 1144024267119116318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399517228) (lf 1062946276330856496) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 116560313385106) (lf 3342685) (lf 8117459193125526880288) (lf 116560313385106)) (node (lf 8855301943827497287824) (lf 131951865495580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443482325) (lf 1008911881190506540) (lf 16443482325) (lf 16443482325)) (node (lf 2023635) (lf 140749501890640) (lf 2023635) (lf 2023635))) (node (node (lf 14832378013) (lf 107214867136570) (lf 891816085010546748) (lf 14832378013)) (node (lf 16845856923) (lf 1135032460087623780) (lf 16845856923) (lf 16845856923)) (node (lf 9298167940976408625308) (lf 1144030867007455316) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 68727732019293) (lf 990866690986770440) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7084274890716363292816) (lf 878304193193394216) (lf 1044943972181082182) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 8412526031313100505116) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563297027211302) (lf 103366105989134) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358904033) (lf 103358656905230) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 92919001325703) (lf 3473723) (lf 891797393983979546) (lf 92919001325703)) (node (lf 15906349229) (lf 123159530987604) (lf 15906349229) (lf 15906349229)) (node (lf 1925325) (lf 7084360464600666636328) (lf 1925325) (lf 1925325)) (node (lf 9298240007367613317292) (lf 135802303152188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429708439) (lf 3539303) (lf 8707863089876363362336) (lf 14429708439)) (node (lf 466967) (lf 131952670801960) (lf 466967) (lf 466967)) (node (lf 8120885273) (lf 1135039059036438572) (lf 8120885273) (lf 8120885273)) (node (lf 7852564565) (lf 846751500762988552) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044242358287) (lf 878296495538143256) (lf 999902477678149692) (lf 17044242358287)) (node (lf 35738221912093) (lf 9150296712871999160344) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579599) (lf 136355549610104) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719085) (lf 1071931485487497224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10773348923201055637508) (lf 1144021519011135528) (lf 1062970465587003472) (lf 10773348923201055637508)) (node (lf 70922862567457) (lf 1080969474154692636) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 720660610760835098) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 140746078846990) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13758734493) (lf 3227973) (lf 8707863086577828479002) (lf 13758734493)) (node (lf 16040583343) (lf 16107962435) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1026930677478359080) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 122052099473459) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 32437673631771) (lf 3539315) (lf 990888681219326000) (lf 32437673631771)) (node (lf 2023575) (lf 1144013271063314484) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 1144024268595511348) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 8707556831907562078216) (lf 974935) (lf 974935))) (node (node (lf 999887088878043286) (lf 878300893853155356) (lf 8781713131959281877052) (lf 999887088878043286)) (node (lf 139100906021045) (lf 1035951069798907928) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 9150621013826612281444) (lf 140752589652128) (lf 140752589652128)) (node (lf 2089087) (lf 792718200033984526) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1144021519279570988) (lf 8781695135152958406748) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 1117015863360159772) (lf 141300197695665) (lf 141300197695665)) (node (lf 132506789388457) (lf 87965494042656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211535) (lf 1062970465587003406) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597587) (lf 3244321) (lf 8781370839695903424538) (lf 1597587)) (node (lf 1044936279962468488) (lf 109964250529850) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953940565910645915652) (lf 900818892124225566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 98418102501424) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 3293521) (lf 8707709967489032486944) (lf 1269907)) (node (lf 97318390276241) (lf 810731505474502680) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 9372080988917983051816) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 1153030368271532102) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072875734892573) (lf 3539327) (lf 8707854091473201627184) (lf 1279072875734892573)) (node (lf 12416524441) (lf 123159530569812) (lf 12416524441) (lf 12416524441)) (node (lf 121510733455517) (lf 1144024269400817728) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 8707655911099364409352) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910161) (lf 123158389833758) (lf 1153042459476590660) (lf 106113677910161)) (node (lf 4362592315) (lf 6862963500321660567580) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 990890333439754248) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841345) (lf 1071944679626637326) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 8560136011600552755226) (lf 13355786375)) (node (lf 7315267629) (lf 1116999922857476160) (lf 7315267629) (lf 7315267629)) (node (lf 127556839325832) (lf 131956429013022) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 1112519961656279088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910035) (lf 3277151) (lf 9445624766435030515744) (lf 1677910035)) (node (lf 417827) (lf 810734804009386014) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 123158725492780) (lf 5839151175) (lf 5839151175)) (node (lf 2056371) (lf 1062970470351863900) (lf 2056371) (lf 2056371))) (node (node (lf 1548445) (lf 117660831580246) (lf 1044938474622844988) (lf 1548445)) (node (lf 35738222026797) (lf 138554572406908) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451359) (lf 1144031966519083094) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727329366109) (lf 1071931485487398920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8265006124671490523280) (lf 109964250382376) (lf 8191345269503022563398) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 7896044218846057807900) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 16576446478) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 999902477677985806) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110512261177481) (lf 3277117) (lf 8781541976481743814682) (lf 110512261177481)) (node (lf 34637904994319) (lf 1117009268907638868) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794243) (lf 9371756729744811786280) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 1062952878165819452) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910025) (lf 3244397) (lf 9445777888822361391136) (lf 1677910025)) (node (lf 1515699) (lf 1026915282704957484) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 963880283097710638) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 999873890375286792) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 954870333587488792) (lf 1153024867290447932) (lf 52228882882575)) (node (lf 68723570810925) (lf 7084360455804573614104) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 1008923978502946900) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653501) (lf 8781641045777941495816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3154452519) (lf 878307491996762156) (lf 1062971565098647632) (lf 3154452519)) (node (lf 96716463925156082222497824) (lf 963880281889751068) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1621361843598295080) (lf 846775146571595802) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3195139) (lf 1044943972181000206) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112161730035856) (lf 3162439) (lf 8781713113267584204826) (lf 112161730035856)) (node (lf 35737416622125) (lf 139653010710654) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 1144024267790204968) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017710) (lf 127555362160708) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590957988797898440714) (lf 3424633) (lf 1071953475719954480) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 131953878761530) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 9298276004821570879540) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 6936696422425988169736) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459926) (lf 954870333855924252) (lf 990900775847247940) (lf 999903581552459926)) (node (lf 106115557138605) (lf 6862900449926877265948) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789603) (lf 1135039062794535012) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634616894) (lf 84667764260878) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 1035935128356700206) (lf 8781713150650979549278) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 9150611967044938924060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803273) (lf 891800691847618592) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326223) (lf 1062971565098647566) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3195163) (lf 1071986461069115406) (lf 90119)) (node (lf 7046766601) (lf 878307492533633076) (lf 7046766601) (lf 7046766601)) (node (lf 1597507) (lf 1008898686111252510) (lf 1597507) (lf 1597507)) (node (lf 9150634525732254580904) (lf 990890335050367008) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593105863866925062) (lf 3342663) (lf 8117360113933724549152) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 1144039662764933220) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 22549241934) (lf 131956429094952) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107241) (lf 129750358917188) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 981871590655615122) (lf 3219847) (lf 8707755012281399296048) (lf 981871590655615122)) (node (lf 8120705081) (lf 131954281414720) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 1144024268998164538) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 8191075019440519381000) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 35736342732825) (lf 131951864864796) (lf 1153030364848504900) (lf 35736342732825)) (node (lf 139101174472861) (lf 8412426952121298173980) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693667) (lf 792708304630841352) (lf 7315693667) (lf 7315693667)) (node (lf 141304358887615) (lf 1071941381091704846) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 565253) (lf 3227941) (lf 8117360110635189665818) (lf 565253)) (node (lf 12550774947) (lf 1116999922454822970) (lf 12550774947) (lf 12550774947)) (node (lf 98531217821735768159698950) (lf 8412580075608140677150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925347) (lf 990888683031461936) (lf 1925347) (lf 1925347))) (node (node (lf 14295441555) (lf 3490139) (lf 990879885126303776) (lf 14295441555)) (node (lf 106114751733905) (lf 756690508969213980) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241820755) (lf 900818893063749676) (lf 6241820755) (lf 6241820755)) (node (lf 111830139851395718072385586) (lf 135805256138832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684861595) (lf 16107724811) (lf 8781650074967428808752) (lf 12684861595)) (node (lf 11585104751533025091634) (lf 125359359131748) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103322218653) (lf 1117015865776078912) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816747) (lf 8117414143935113560072) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677893777) (lf 1144021518340046878) (lf 1071984262045827140) (lf 106113677893777)) (node (lf 4228341791) (lf 1080958479038251036) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1062947927477813256) (lf 1892455) (lf 1892455)) (node (lf 1729453183732744256) (lf 96762392346638) (lf 1729453183732744256) (lf 1729453183732744256)))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 84667764604954) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 15034024131) (lf 15906250925) (lf 15906250925)) (node (lf 876623) (lf 7084324435803647606824) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 103358656905267) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 3457381) (lf 1071944679627030560) (lf 5838725143)) (node (lf 1466515) (lf 131951999713310) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 1026943871886327852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 1112518865902731368) (lf 2007157) (lf 2007157))) (node (node (lf 18144022454295) (lf 16107307075) (lf 8117459208518689669180) (lf 18144022454295)) (node (lf 68723570860085) (lf 7084252369413516525592) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 139653010751614) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852565098911132447113276) (lf 8560181037701221892104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6778331171) (lf 1035935127954047016) (lf 8707863110767084290118) (lf 6778331171)) (node (lf 35738356260913) (lf 9371783744745506291740) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394310) (lf 127555362160654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956250849) (lf 108856349327374) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 900812294652502150) (lf 3408193) (lf 1071941381092147226) (lf 900812294652502150)) (node (lf 11142112670088899641358) (lf 1035945575126450262) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1810637) (lf 9371783751342576058408) (lf 1810637) (lf 1810637)) (node (lf 132507192090855) (lf 135802974158916) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88520954929289) (lf 3285391) (lf 846773492338098224) (lf 88520954929289)) (node (lf 1564851) (lf 837768496401563700) (lf 1564851) (lf 1564851)) (node (lf 6376087635) (lf 1080989266572247086) (lf 6376087635) (lf 6376087635)) (node (lf 16443547861) (lf 6493947543058389352456) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 131954482806808) (lf 9445723861019995635772) (lf 105014166282395)) (node (lf 95509714830349899516968988) (lf 1008908581313396760) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025212065) (lf 131956832206950) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104127525053) (lf 8707908112678497615880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11342766215) (lf 1026927928967725100) (lf 1071986461069115472) (lf 11342766215)) (node (lf 106115691323553) (lf 1135017067730141212) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803303) (lf 98416626106394) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 122052099571726) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 720660607338283034) (lf 286739)) (node (lf 128104447402121) (lf 1026927929504596020) (lf 128104447402121) (lf 128104447402121)) (node (lf 811075) (lf 1008900885134540830) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 846775148047990832) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456905) (lf 3260747) (lf 9445525687243228184608) (lf 11879456905)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 22549241934) (lf 1080990365681238056) (lf 22549241934) (lf 22549241934)) (node (lf 132507192074417) (lf 108863664291910) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286173) (lf 3473789) (lf 999895880608383024) (lf 1286173)) (node (lf 12953526453) (lf 15034024080) (lf 12953526453) (lf 12953526453)) (node (lf 1567303803656110108) (lf 8486529196882861523002) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1121531563521933496) (lf 9445453616455050592264) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1297071879269629980) (lf 1144021518205829148) (lf 129749620490308) (lf 1297071879269629980)) (node (lf 139100905906333) (lf 6862945485923151052828) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918533) (lf 74771354509320) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106334) (lf 87965493886990) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 8781442897289941483546) (lf 2617319431)) (node (lf 102266259734690) (lf 954870336271843392) (lf 102266259734690) (lf 102266259734690)) (node (lf 7896134315035445444742) (lf 131954818400286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 1112511165563125808) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295670941) (lf 3244381) (lf 1071944679626932256) (lf 14295670941)) (node (lf 7084346957107568115856) (lf 109961632940060) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7852499029) (lf 1008908582655574060) (lf 7852499029) (lf 7852499029)) (node (lf 2007251) (lf 135805524607056) (lf 2007251) (lf 2007251))) (node (node (lf 121508719730843) (lf 107213659177000) (lf 9445777897618454413360) (lf 121508719730843)) (node (lf 12685107355) (lf 139653010292862) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 1135039060378615872) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9372081034554964132026) (lf 9445579717244617195528) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863905425) (lf 878300894658461736) (lf 1153052355081388100) (lf 123705863905425)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798918) (lf 98417028366350) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002305) (lf 1062946276330831886) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1188972293469052932) (lf 3359035) (lf 1062934181703090202) (lf 1188972293469052932)) (node (lf 12685025453) (lf 136352865214584) (lf 12685025453) (lf 12685025453)) (node (lf 1695949) (lf 1080958479843557416) (lf 1695949) (lf 1695949)) (node (lf 8855504637150434525356) (lf 103359462211635) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671546515) (lf 3424615) (lf 8707854082677108604960) (lf 10671546515)) (node (lf 16443220149) (lf 109962438246440) (lf 16443220149) (lf 16443220149)) (node (lf 9076798001593970114710) (lf 8486529189186280128556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 1153052358504087662) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022421519) (lf 139651064135806) (lf 8781541995173441486908) (lf 18144022421519)) (node (lf 35738221977645) (lf 7822131139562495524888) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 1144039663100477540) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 999873890375827464) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6778429485) (lf 1116985074618228776) (lf 9445795924111591833670) (lf 6778429485)) (node (lf 35738222010401) (lf 1008911880116764700) (lf 35738222010401) (lf 35738222010401)) (node (lf 1908841) (lf 135805658841102) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700960) (lf 127550328700942) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11611119761) (lf 3547567) (lf 8707854079378573721626) (lf 11611119761)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376005711) (lf 9298023796645367906344) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 16576544836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715631349897) (lf 3391859) (lf 9445579739234849751088) (lf 101715631349897)) (node (lf 1564823) (lf 131953476108340) (lf 1564823) (lf 1564823)) (node (lf 104576584825608357357961242) (lf 1008911881727377460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 991351) (lf 693629114774667272) (lf 991351) (lf 991351))) (node (node (lf 122606218076311) (lf 878288799225069596) (lf 9445732868219250393148) (lf 122606218076311)) (node (lf 139101174472891) (lf 1144024266716463128) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709958095008) (lf 1144050659827368056) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445872513899808129212) (lf 9445795890026731372552) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745419399) (lf 131954482970668) (lf 8707863122861712195676) (lf 11745419399)) (node (lf 141300197728433) (lf 9298122869240100470812) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608430249) (lf 806241101060374560) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293449) (lf 140746078945294) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8191075029336124031002) (lf 1335431)) (node (lf 828759099802173576) (lf 1135014320561684532) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1459221260487139394) (lf 9297933719155262193694) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255299691) (lf 135801497747504) (lf 8255299691) (lf 8255299691))) (node (node (lf 1204243) (lf 3211601) (lf 8117414157129253093408) (lf 1204243)) (node (lf 132504104607919) (lf 1135043458626453624) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 1135039058768003112) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 1044943977214443590) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51131384602653) (lf 3408255) (lf 1153018270220681264) (lf 51131384602653)) (node (lf 12953526441) (lf 136352864796792) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218715) (lf 123158725656640) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 8117360100739585015816) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521357598865) (lf 878307491057238046) (lf 1044956066809086020) (lf 88521357598865)) (node (lf 9298023808194401632412) (lf 9297915703657241051164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 130307766132963) (lf 74772159815688) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 999887084514967566) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 846761397710192666) (lf 4764852231)) (node (lf 128655344124066) (lf 1026927930309902400) (lf 128655344124066) (lf 128655344124066)) (node (lf 128106595147913) (lf 1008922875367424030) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590572) (lf 1062947930162167856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 116560313417874) (lf 3162463) (lf 8191246169420499304480) (lf 116560313417874)) (node (lf 8855301943827363070096) (lf 1116978479159509020) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134155184283858) (lf 8486367059599694495788) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023603) (lf 140754065293392) (lf 2023603) (lf 2023603))) (node (node (lf 12684894365) (lf 107215269789760) (lf 103359462277180) (lf 12684894365)) (node (lf 9224227824150620029082) (lf 1144039659342381156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 123159665246294) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 999873890375729160) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8264866511433774596240) (lf 864783491727163403) (lf 1062958370958999622) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 9150395794262824747036) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 4563820558) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 891816085010481166) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110511187370119) (lf 3506491) (lf 8191246166121964421146) (lf 110511187370119)) (node (lf 1433647) (lf 1026937276360065108) (lf 1433647) (lf 1433647)) (node (lf 1695939) (lf 1008905283852206120) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 990895284127760444) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 3309929) (lf 8781650066171335786528) (lf 14429642887)) (node (lf 516135) (lf 1116985076229275688) (lf 516135) (lf 516135)) (node (lf 8120868889) (lf 9150422825756193669166) (lf 8120868889) (lf 8120868889)) (node (lf 7852564533) (lf 74771354206216) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915351) (lf 878300893584719896) (lf 1044938474622943292) (lf 52228882915351)) (node (lf 68723839311917) (lf 8412471985918548705304) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 139654084493438) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 1152996279988125704) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10773348927599370584068) (lf 878297596391964716) (lf 1071977664975962192) (lf 10773348927599370584068)) (node (lf 35737953509409) (lf 9150449837458353291292) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500738601) (lf 792718200235491354) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770504547611443392) (lf 108857020432398) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11544002704) (lf 3260741) (lf 8781650062872800903194) (lf 11544002704)) (node (lf 1071961176731410598) (lf 16107962563) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731143) (lf 1035937876733116456) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 122057803939908) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50029859659795) (lf 3252619) (lf 999895880608284720) (lf 50029859659795)) (node (lf 9076653869361316282518) (lf 864793392700719162) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 131956429193268) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 8781343808202534502408) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140627843104918) (lf 878304192388087836) (lf 9445795918614033694780) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 1117015863091724312) (lf 103916399599773) (lf 103916399599773)) (node (lf 6913040483) (lf 9298194966416557129828) (lf 6913040483) (lf 6913040483)) (node (lf 70927023726687) (lf 846761396367736846) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1384489) (lf 878307492130979886) (lf 8781713149551467921500) (lf 1384489)) (node (lf 141300197695649) (lf 1135030261869674524) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 98417028661280) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244303) (lf 1071977664975962126) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 9445453626350655242266) (lf 1597603)) (node (lf 8560118009301034123400) (lf 123158390063162) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 8412526032412612132894) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 96765009854512) (lf 1941739) (lf 1941739))) (node (node (lf 1728659) (lf 3342673) (lf 8781496943784004911136) (lf 1728659)) (node (lf 132503030833321) (lf 123155504037912) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 1008901985585709100) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837104) (lf 1153057307581481030) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805813403) (lf 3211649) (lf 8781641067768174051376) (lf 10805813403)) (node (lf 16711622825) (lf 131955623592020) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766813) (lf 1008922877649125440) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 8781442887394336833544) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954577) (lf 1026927928028200990) (lf 1044957166320730180) (lf 123705863954577)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 129757943210210) (lf 1112510063367127048) (lf 129757943210210) (lf 129757943210210)) (node (lf 70927023808577) (lf 1153009474127265806) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8707709964190497603610) (lf 13355901063)) (node (lf 59927477755949) (lf 1135014321366990912) (lf 59927477755949) (lf 59927477755949)) (node (lf 127556839325832) (lf 1117015863494377502) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091621) (lf 1153018270220443696) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3318163) (lf 990879885126402080) (lf 2080579607)) (node (lf 417811) (lf 864777999537930270) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 1026930677746794540) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 1062970466325332060) (lf 1859795) (lf 1859795))) (node (node (lf 1810589) (lf 15033983120) (lf 1062952873400762428) (lf 1810589)) (node (lf 35738222026781) (lf 1135043455203901560) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364418591) (lf 125359359590500) (lf 69825364418591) (lf 69825364418591)) (node (lf 68726792364093) (lf 1152996279988027400) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 954870334661230632) (lf 8560280150977884684358) (lf 1335331)) (node (lf 12819226783) (lf 1008908581581832220) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 135802974158862) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751809) (lf 1044938474622779406) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 110512261243017) (lf 3309885) (lf 990876586591518746) (lf 110512261243017)) (node (lf 61027123601455) (lf 1135023667417153620) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925315) (lf 7084387486198430908456) (lf 1925315) (lf 1925315)) (node (lf 13503584176538450182222) (lf 1071960077420576828) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2214797321) (lf 3260781) (lf 8781713116566119088160) (lf 2214797321)) (node (lf 1564857) (lf 131952939237420) (lf 1564857) (lf 1564857)) (node (lf 6376104027) (lf 1117002670428586030) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 1062924286097997832) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 963877532842246168) (lf 8191345264005464424508) (lf 52231030431759)) (node (lf 68723570810909) (lf 900818891721572376) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 1117015867118256212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224522429) (lf 9445723832432693313544) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6912548903) (lf 109964250415148) (lf 1071978764487606352) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 123158725361692) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789404901) (lf 84666959159322) (lf 132506789404901) (lf 132506789404901)) (node (lf 3318163) (lf 1062958370958917646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13691617436) (lf 3211591) (lf 9445795899922336022554) (lf 13691617436)) (node (lf 35737416622121) (lf 1035953271707844708) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 1008922876038512680) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 127551335628868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85232590957989897410068490) (lf 3449251) (lf 1153018270220582960) (lf 85232590957989897410068490)) (node (lf 3825639449) (lf 1135009370343440442) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 900825491073138746) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 720650711733633032) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 963877533110681628) (lf 999907975236206660) (lf 1318945)) (node (lf 106115557138589) (lf 7084261378811794538524) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 1117024664419237990) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 990876586591076366) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3825606697) (lf 131954482987054) (lf 9445795937305731367006) (lf 3825606697)) (node (lf 9445602264933595545760) (lf 9298185919634883772444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803241) (lf 891800695136108576) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391763) (lf 1071978764487606286) (lf 3391763) (lf 3391763)))))))
set_option maxRecDepth 524288 in
private def p41377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d431288db11be241c473881b106621740c4828906ca036c0fb8323046e080400b80611e814d8e1e88447050e20cc48388db26c54dfe2789346a6bb4cd49ae9364a6fb006c058535d87a2111c8db8fd70c6a11fc46d88df2372241c4738625103620cc42e828706ca0d9c12b808106460b241198237031201bc00d935ca6f7049404e80b0a6f3037c0c95377920e4dca9b7c12126de01e242dc90710b54dd6632833b18b54dce46d8634a6e30c641fd536f88a6041a9a5d34b0c694db6074806286c70f4408b8111021e111c8db936f23624db431a809d09ee051446d88df0216241c4738323103621741b1536fa166044482a536da0aa4cdc8d8536b8406162c0ea5369847e46da9b3c4fd02194d9699a90b2a6c718d48db5361894a02cc06d8048a6bf0274085832306c70d8c0c882c926bb036c058535b87b6063a9a8c78509e2119c09f85650a5a4d442ac535991ce207a9abc90711594d56100804aa6a7189434053518966132a99fc625046e007c2315335a67e4cd29a7c1150a214d3631a81172697237c9a4d2510a214d1e3128462a68b13c42af534189e21e149a0534389e24d062b2855ea67f08ec11e914ca67b159c233813909e2157c29685310f164cee371876aa673045c2885337813a1dca99ac447266a18d446d8907264d4cd62398fdea667189411b5331813a4cbe27e8106997732ec0378b0aa65b1244995c28926534c1c44e5327912e1242992c6fd0df2158a991c453089e4c8637e86f90ab14c7e17486c10b914c7622a844f0b761a3c33f531b81660dfc05a480991ce202298cc6910d014c5e3c2855e8e9b1d343ac86c4a62b1154227868d0b7619ea41bc8bf106e080414253138c6a4c4647088b2a61f0fac1fb82f6a61b0b1c1628020a61708040e853098fb219cc3e95307917e20da982c46900fd4c0e10a80ed00cd491e2329246a603077c90348e1917e23822b0c31d01e115762b084590ab94bfe338866908c54bf606884c8908b1be41de88448f271be43c952fb86f21c943b552f980924bde3f989050fcd4bd617182df02f94bce2b385309127224c22652f190e6225a977c31501614bb61db83fca4c71bdc93147eb91ee1faa388c6f7063617f438852af8dee1c42489d2af12254bae3fa92e9920e236a917c6f7245d4a4694882caa5cf0c8491752db8bfe4b6a972c3b70f6e100a194c2bb01ea0ca2971c2bb06514b8617182df02e54b7e43292dd922a244a96dc6f7063e1c2a96cc4eb02b603e296bc2ef08054b560d58400a5a7069c20052d18fea21ce4838872a4c7180c93152cf81aa4b3624d84caa5970bcc0b952c9910223dc3fb52c7916e241444a486d90da21bc488483f91fe20fa427c915109d4b1616f8218a58717ac95f52c18aee165295fc1e90b954af62cb86c482f305e4165528f8dee4a3a95dc15b233d4a3e18f928ea5731bdc2fc870aa56f1bdc94752b585760e9c07a86ef061a02fc42152b3876a100a958c3c10cfd499e18b83b705520ff2421c16105b6499c40a47e38fc6210a165c2b905954abe48a88f8a55b488c16552ab8c8a1dba954c86911fb23fc47e52a78dc21db2952c5f30d454a8e38f876aa54319143b54179907a23ea0bac17505de05e294fc2a50d454a76483881aa5371b943b652998fc621b2468c8ed11a14a5e37b86db25260b8438552958dee1b7c18a870aa52715ec2e5529190ce20f6486883c908b1cac3c947e58fca211416d48cb922a232a947c6d90e15200e43283dc8fc31f84401528d85861be439586c485a30b04168528ba1f61cdc87a5289874a4a1e38c832785760c9a942c71f0f211dce27b81068edf1dcc355876ea5072e4462a834518bd4a06183830118a949fe37087710d72167293ec6e30ee148861cf83e318ff0b6c91088648b4b1bdc63f459f8df607b42bf85c8880b167c35685a48803101416f8400a4f702740835279827201e293bc6e70b3549d6098807887eb03c40b682f687d30fd41f482f6a4e749542c488d790f2176c3efc7df11ad49c6929925524df237443ac8f710e949b617683fca4d7119c09f8078a4d30c6c38848a390e6241c451526791fe2122218c4110861499637b9263863e1c42930c6ab0d7612da417c8ed105d088618e80cd01e1086e10d82e10441497e18f870e96e32dc45bb4c8186421c4263fc3210e1d2dce6448c8109a231fa5b8cb7309a22dc292ec1f10af6172292dc6db0e11496606a85570786132435d8792a4af09b433f525588121624012841aa4a71624319525191ce22c2927c4090b26106a926c4090b26009c20d524b80464926103804aa48f187c2315245849a193a921c0e90161075e01384090836075c920c879105322fc414523f89f21b1291ec03724770984043523989fa118a91bc1e3043148d60139233840248c6018804aa45f1b64386408780d6021a916c027040616340ea522b863a0862914c3190805489e48688ee90fb241443e5225920e1fa2911c2db1076488648a8844a43f00dc043521587861c7c90a521d920a1fca90dc0e705ed48664828804a42f23dc41342d98b1618ca16ac2d505b20f8290ac6f90a9e1eb43c95213877a1cac19b5211863206b4078520f8df219dc6bfc1f10b9932566bf85d3192948360f485c8a41703342644d638de61bd46b14cd7873a0e7c66b5209807e10d2903c5770b61) (ReplayFast.packedGroup 6 0x1c2637b87088f2b1be43ca470d8dee1c322e5c6fb0b9535fe37d8d7e8b9b1bec2e645c78df6171a906c6fb2419172637d85c888671044219442f882210ba2c0c4150b01482e37e920a898f1bf426344cf8dfa133a264c6fd0991133637e84cca63f1adc98f4d638dde358a9ecd3c321cd22f647388bca7af006c113810aa7ab1c042ee53d390e61fa29e8c48308c54eb627a93aca79f12fc22684231116241c43f48e9917e23a29e6c7770cc54f2e2c58638a77f03a49df53c98e4a08d29e2c03927894f1e04687f2a78b00ec17b53bfa77e02ca9e1c0910fe517662d485d8905b0b6c42488ff105a09a29e0c48509e2159c2ad53bf802a01823f8c8630fe14ef60918772a777084c03453b98c4a09b411853b78e7e14429dac0310319489e16d86a7244e211a9d9c3fb061e4ec618c80b0a75f0c4405853ad89e61b128dcd1b908ea11dc8ef484da71a19ea10ac21505ed207e16d886f1099201e48388068fdb1fb440f53aba756045408b9012a75742fc088905ea703189c9c0529d832622b694e88ac9cb349ec8324e579cae396417b53a987b61cdc58553a78826118a9d1d1390e6e450a9d0c23724270b0c90948b19162239c43b539f8e521e4a9b9c73f0c694d46298852d0e4a1b8c9cf491f876a247c0bd433785860eec19b5331876a0fec171817691b7111c22288daa617080c0ea4dc385860cda48fc2e307f5132e37e84ca904f1b149c6841508c5201629889070e624dca224c3d1050d063606f804881030204236818d08f23ee20c6c18d010211dc23c847508da11ac6e18fe71fda3fac48f816902d63df4224810f022a3f949a884670ace13c429685310dc612cc3b584cb0f161562224c46d08f211d47f381691efa051411f8449088e11149988fe50e7e18d446c88dd11be241447b88e7100a209c45880f90a26025c0078003094a04c405b80b3059203a49858ed8a66311b423c84751fce11dc7f6816b1b8611ac9a8926b1fde06741e993a2923f020423b847908da3fb423a8fe7031a11ac48f810f267a3f9408a93311ef9247e040847908da3fac11f84771fda11d47f3818d08d6111c222891f267b4d0499e48cf91fe233a9afc625046520e64318838831b02042368479031a3ee29a6ca2d08c523be47786a6831b020423c846d031a3faa42eccbb17b106360c6808108f211b42238445047e21747f2873f26994d2e092809d016d0a0e030825703ee0a0a48fcfe511b71cfc9a5485da752020240bc8c3102d06369d093a70ae6020423c846d1fd602049d093a704f210049d483d109e211dc23c846d08d6111c11f8fed1fde1ce431a88db11be241c473881b123e21743d393ad028a15340c6810f02224d7c7be418da75a05140c693ab179b13545e653ada75a043c08893371ef94eb623393ab12f24d1a9d5c4670a4e28fc9a353a988f211b47c953a781024e8423c847508da15947f353a5896a12cc9c653a1810211e423a846d04f24e8420084671fce3e4c27883d12746043c08885310a5a3df4371809d0ed61c9408553a388ea11b423c8fe709e211dc7f6846708d6189409f897908c54e86040847708f211d4236846b1b863f9c7f684f10f0a4d042ac80d526a14e7e259939da7121b123f6c8e70fd90206040914508e63eda9cdc50f27334d5c44b404f91b6241c44b404d809e0004026539785de0fea967c6fd259d4e4e37e80d509952d765ae834716c94e2620a862708c536fe0e18020810302043988dbf236e4e2439c9393236611f47eb5395900a241440c5393a376159423384f127154e1e00b822e9b7f02042398dbf270d4e469948490a5e713c49794dbf88e611bc6df8fdaa71f04b499b5369913e208e43188229b7f119c238847301021cc423584f11fbe36fc7f0873926d14b3637e92cca71b188c31086c4a71704fc2985389a36e1cfc8d853879fbe1cfc7ec538587a2063a9c1c30f07f54da67f1856526821e1429592cf0ab146e699a91b908f646ca99ac47108de4722912c5930c65020699a9145266a4da40404363a44a236a040c363266a111c8db8fd70c6a11f446f91b311ce22c404087f324ea46c4222845322f649e482a8115095a144a93cc169182f048493d47f388ce49e2040c447266a46dc31a88df11ce22c446d890710661fa446c8905100a3f5c23e91b308fe46e41b1846b011a3d0460b87f323621894040905502d2048427e8107003a118a040c02b0892111408a8513094a0804142808101f2025c00180470262036c059536589fa04223f9cc17266a3f5c1b1808d1e8200ac22391b70c6a236c483883311b224143f9847d236611fc8dc846b0272159c27885310a5a1b8c9c191bb0ed60f4c311828704ae4d929c1c6e31fae11f48d984f10ace11fc8dc8e8f1d2211ac224874b0f0a4d042ac814502da05a424d8083066e1b1412b86212703070c11b4c17a66a3f5c1b1808d1e8200ac22391b70c6a236c483883311b2241440287f308fa46cc23f91b908d6114c22a846700e646c49c0931723761dbc1e98c1701020a1a98bc569262d4e067eb847d23661124222814502d2020c82a8257022a03ec19182328f1b1e342af536589e214c429684630dc6007c3b58725046d4d763c2868086c74cd49b4935d26ca4cd41b15363882a1b129aed33526d24cd49ae936526c6095c7eb847f01020f4422391b72372)) (q (ReplayFast.packedGroup 6 0x137c2875431883250be43e8870a85b163420d542b8396106aa13c87d084950861dc8dc29107150c45e8882a7fb1b8c3b64e5390fa1f9a141d1590506111c2358e5322a650840468f251f7211fc23c847d22b645148aa93fd226e49c48ab85bb28522374a03915d0ad24fd40ce9426a853009443a93eca7fb508404893fca84f501c31a915d0e621e1434687d4a8433ee409891371ca6454c141844722b211fc23c847d22b645148aa941921ce08f4013859300f25084a12d40724a645748ab93158f0a4c52a11c6332843237443a841aa7eb1a34477878527e5394e141846b1ca2395423381391ca64fd48ad926b033e3ee423c847d228a455420884f125e614b423186e30c464e343b5849b283f1e142ac4e5385063ee423f847d22b6394c8aa428385063ee29f8c0270b264fc2a0ec72d066d501617b8837819e034c01042838506051441b808d1e4a0244873940325b120de141883722b205140989137280a3c9403b8239048a439c0138593083621e4a0e8829001600a401b81d5245a45140fb9157086e0192a0ec283028a5046438940fa43a0212a02d13722b24b642c987f510e6507a404c8090ff2021241bc283028a45648a993c702723c940159137004a164c9358091032e021487387f5047a0804412887303b2107416484a501710a0e7dc941108aa114c227913722b2501441b8e511caa04c4a0c90e724f640dca0e823900e6009c2c99421243a503c79280e9036a06dc1e284ad083a21e44709307283645741fb87b907d61f349e282830d01503e2c9802b010a056c8aa88ef281e45743f492e92835508643893f0a83b5014098941921ce44dc8ac8077011a3c94a0e88730b26507e01293f0a83b00ac3f4940ea8371cdc31c541981224feaa0bc01500c550467dc94111e4a50560469274a82709149dc5411805644dc0129159280a04c403c809121ce164ca0787e910e64fc2a07c201004a012a216c5bb085948e62429238a81b021c3fd940ba60e0a12a04c257010d501e39b8634a80b454c9e38f25106e3ee40158e5322aa04e4a02808502b623faa02d26b0122439c9e38f251f72500e01594018fee1fac9aac02326a94ffe9e9841aa6830c4c168533d897e1f9c43e84229ca7121499e4837906e3ee2436c8ab0a1d20de8ad934121ce4ffc41b886c98ff4f14030483784c2023479293f7106e1fea436d3ff22b64d048ac886d02fe31fc81b8e4f813a4dba63fd1370812456c873826100d6183c7278e5309ca212c42387f51066236431a873718fd4ffe8ad934127fb456411e90e6a7f7091403b5341a2b2183c436809127f201ac098913708124fec9a088d8a7f748948ac53f984724f66098807690db45640bf9153278e3c949ec826127ee1fd43fd92e9047a183c31a86330d9e21b29fbc02b24754fd623f8fb8a7e7118433d53f1895a10729f7c6850aba169c25c8426a7db12b420c53eb89ca03ea9f4c3f90d220ad248ec85912394f9e31a93e5889614428dcc11f23714f8e27e88ee98ff02240438285050e00d401983a1060631fc1f053e18f0a1f52008d21909ca004407c53df8ffe24629eec6eb05a14f6e90c84e501fa00460088846a6a316a42125341908e13742729335a4f640da98bc0e900c14c0631292fd890616ec33f52d98056021295ac483085d481e015804890db23a49838287050a198c1d183030f3a1c541f0886d0e8946e604e80b2924716f40fa4921806e245625f8422921b098490f490b82b623b4483c0090109241630782610cc523fe99b9036842316ec218420d841a084417b48f7806e108a47ac2c326a10fd606583f491e711b424548f183024ad2477c485262d1e36242878c91db01b496c48e78de64c02472c6f3240d16ce37985b28b5f1bcc2d745b58de616d22d8c6f30b6110662048418883b102420e44178812105a20dc40908350cae15d832a864b0aec19247038dde1c0a3bec6f10ef91dfe378877e8ef31bc43bc477b8de21dea213c40b084d03fe03680fe81fb01b407e40fb80da03ea210c40b084110962058424918717446aa40f980da03e2044c06b0111020e0358082811701ac045408580d60212211c40b084522368dc846d266921be242934090b321bc42c481190de2042431c8ff11191ffe47f87fe90c3218c430480d90c620323fec8630ff9126648384989097241c4254013920e004a412c9071049222e461888a901f230c40748c791da231a45fc90d11dd02664868098916f24344854851921a2142409c915102522a645f892290bf22fc42f48a791ce2482452c8f71149220647b8880908f241442347db920a1f6a450c90511c9224648288b68d4f23d4353488f91e61a9a446c8f10d4d13be45484ee9117229c277449991421262226c88f08992226446844c9097222c226484991221132423c88908990b6e42582da8fff212416d47dd908e0b6a04cc7ff0131004e3ee80128fb71f6c009521f88f201ac90f52e78dee4b9a388c7c90e214afe37d92bea5871bec96152b989424bf2942c6f925094a5e18f92b88bc3178494b52938df64a4a933c7b724cd4a061859280a4b31be492c4c818dee320292dc6f724b549a637b9268a4bf1bdc92f525d8df6497221ac411086910b6208842ca4131044904478f8df21e3a3cbc6f90f2d1e4637c87908947104c251470f8dee1c3a385c6f70e15) (q (ReplayFast.packedGroup 6 0x527e2569429a99e22c420c54258fe2012a9f8d501246945562bd86c48c5313ec314484991c22122405d1550fea21cc405846922b244dc23393f122a54e96013859308394556405845305064e9481b8125013a49ec08583bb11fe202c8aa8fb911ea4e9481b812508a602749c6914508a200f4010927b02de50948aa808f21ce202c0398453013a0494085927b077611a48ac91371ca239540e181c105ee164c11e80ed174a51ec2d1542588a64f5c03b538d806e4e329d2c80b08ce454c2728fb911ea4e9489b538d88f202128aad1371f720a0c84a8f25004a00aca539154a6c300949b08418a49344dc012846922b24c748ab925510f61fc4924522d8b8a1a128aacfb90506425479288f525b211e48a2847f22b600ac0418257088e525c8aa880b08d2456489b846722a648b48ab931d21ce50a411e88dd284948b67dc88f525b21114405913708d24564233915324aa21dc92894ce91eb0a0c84a8149245a40da405cfb9226e50d447a9153101640dc9c692530fea4d5c092807f293e112ca67549f90e64ba411c840900d6212c1269159004e164c31b850708394e3623f847908fa456c8a291550822521a929d22d024a01e404790e7013a394472a8089010a0984014803722b64514241862528d2104491c802108c6070c27f86c528f6016c905842ea45b04941419095028a054c93d84fd22a923d6a1a8fb9226e202c81b812500f2023c873807f013a0a0c27b877302160eec929922d0ff24d6447a88ff82f60b8c065947491eb23fc72a9505297a451424088f4a4a7202c81b809d024a13dc08588ff00f2023c873807f04723954223846b08fe11e423e88f522b645148aa94bd29ea4ba440d522d89ee049404e9335005200dc8a2841129ed202e929915509d6202c8a9938d0506425492991551016454ca4b8009095a5302405c283212a0524929915509d611f440587f50ff2201c43988bd11da000c004949f0a86134c20c480ba4d6023c873813f00fe08e4141909524a64554a4b947d001600a4004803704c252b48a2915b101620a491694caa4a7494c8a984e5050642540a493a5895a533c45588af243221d407c800308314e363fa9377a6ae533a929c283212a05247288e5509e249ac04790e724a611ac23f847922b645142088463274a4dda929d26b011e439c09f807f047213c414190950292394472a9505228a104401e848108c618349bb84b50966186c9c6915922b60984a6d80890b4e1fd421892e9086e494c8ab53778c1a04fc03f823909e214b429994bd0e6218f440d937722b1541609f84f1006e02143fa87f910e64d64a5e852d094a540e0138418a97b0a0c84a8565297950d67dc8f2500560a0c84a9137004a540c8a984ad286a0632a81cfb91e4a00ac1419095226e009409f926b00fe0254129818d22b254063f494ff8b2621cc20d48c182a611f401b84bf0a862304a7ec7fd292d53ee1308088a9f3041c0378230a9ef4f5c01054f1a9e21062a7ac03d28c2456492994caa47711fc91d54f388ce04b403c54f1916250caa5ed4bd031d53be1808702a9db50b4920922ca9d714c429686e30e421b121dec72b077a1e42a53d4a70fed53a60a292d8a9cf0eec08554d9a9b201faa72c8b70e85538e04794e184a601eaa6fd433292e53763fe88b48c5318a423154db829211fc044866111d21feaa6cc2450129535e0a492d8a9ab091403f54d3811e5346122807aa99f12b428754cd8b265252a65d157086e0842a64c4bf0a85531e02d80b2a98b035426648a381b6019a26dc4191146136a10ac20f0429530e34b8650a9831394a56886da43221b2923c4f1248d52fe23d8846a97b0f6c8ae54bb8966186aa5cc4d3031552de13f8c4aa96b05142b154b3825252c604e810aa67b11d499e54af813e128e26084a290b3216435354ad829a52ae27580f8a6a311dc9a854a989ca052407c9395a72a062aa53c7eb031952962728149101203e2a51c0ed278952862c58ba4a8c31044a30549f82a6525ca4ec18b29374d643fc54998fce4874a4bc47d02a60212a4ac60f0c65524e2328761292312d4299548f8c3248e247fc283212a05140a488fea91b081c918548b862603c2a32c0df240d4cd6141909528ca02140a281492669521e31292388423120c108548588d25212141c283026211a4a43807ea913023403c5487849a0a0aa42c24d00fd520e97b804aa90311a4048825300f951fe2df84328b03070c2c054638dbe518a9ddc093277551f623e815b011151ee05886eb016551e63928336a8ef0c44168461b8c3a186c362546b88ca51aaa3ac0b127ba02caa39c1c30b4151c63ad8650a8df109412b85a70cfd51b644088aea8171fec130940aa8d7193c329875b0d4151a628083350215519e123864e808f4fdc97b8046a8cb13c427b9155206e514e23e9452a8c70c5438654618c324f42a2fc4252592487aa2ed4350091516e0e882c90171516630f82470461515e232864b28ab1d849d3c74f275a4e9c362545382b60212a28c469011a513e126807aa89b0834030544b88ca51263ad864aa88f00ac02554458e62192aa21c7d90fae1c7c3cb5441877a1cac3cb52bd8b324af2a1fc44f08b6193aa1ec49b099150ee30c868b0c9d50e634a85a0a7ef11fc9fb54378c321a1c3275435a7a6106290dc4e501f903be077921aa867) (ReplayFast.packedGroup 6 0x222ad2c58b18e92dc62e58c7681af2dc429784b501ad568e8c5815b1f91123e237848eab434bc424554efa5e2105a763c46108a61a2432540d796e2114c06b8689049a551a74cc6cd29dd38ce2398fa49a0b118422c8be38df61be433d40d783721184229845917c6341406b868d0f6e1a14139948907f20fdc1f88459043e110ca3a8405002a0b1c04d8431261e31dc74c8da51c663a049f88ec6ab3f008ca23559d88a601faacdc4730915378e015954a81af06e45f18d0516e2118422c867f04e6035c3e786f903720fc41f583f708b24f1c6f18435002a51d26f1cde31bd7117417580432619378e17b809b28e936fe14380811ac34c1c5ab40d79a0a1f3c37c84f309e2117495c84c905d6035c6aecdbf2759341623084590f661f2433d4be396e206e427b84f507e255641fb84f309e21bec6aa8d3b17c6131c2dd870e97c706e41fb8b7109ee13d41f895590df6355469d8d5d0cde13c468293ad0e1e16ec5f18deb1bc6357e25f8d369abb17b43874d058df6355469d85b70e1d2f8e6828be301ea30ba6aad33327020b149d64d3b8cee19bc3e74b718372118422c851b0eae1efc3d787c30cf6566c5b88d3b1ac2134c6af4d3b89ae13546ae4d39a78e10ea639cc791a96175c6aa443f8b9e10fc10f8d3b1a72175c639559b8df613cc27884c905d64eb42e084c6ab33183c2388846a6331e1498c5511aa221232acbc89b091956560a2855aab27241c07c5591811a018aac7c4df08de212aac6c4e50226533aac5c085000255c2ac4c037084914d613086608a5f14bc2298534a9b70984a6d558786660cd43c85585a4a21452ac1c89110e15606077944caaff0934abec61f046955ee458851290c3218445a43f381d20f9c1f683f328ea4f1404d944caaf311a403c42cd81da0b34058544d81265132abbc45508a60cbc085801b046955d63168510aae712b428644b18062108a0acc025081213940368897112a2264439884b243a1fac20c86110c260214024804b096212ac45f815502b20c240ee87dcaae312b4ab7c48925e21062ab6c09d065e042aab5d3990919538e23494e28e471aac38646558c06497a326c64d08aa19520f5c021261a07ac17b47218e421c8c2315569832e05eaab3c3ad0ef555962e888e4aac710dc01e8210aac3119c09c852caabf1f5c3ea86d924bd557638f87ad0ed1556e38e92e2aab30ec46e155578da2142c3a255558e2a1deaaa9d0a70e6e42b2942c7ab078219cc942555187460f826a8c6ab0d5e152c26482ef0f25353633587949a930e841f04c7ba5fe1e42080c101066d190e32185250edd31de6a48c7b18ee174463a4d499a9a175c2ea8d489a9b35442e98d4caa9f495493888752a9b111c44c848aaa9711ccaa4c48b2a26021aaa3c6190ca1551638f8792aa0f01ac0ad84eb2a0e0212aa1c09100f95506278848508c554fe238848aaa7b23cca89921eaa7754dc9a855398fbe2212a9bd03711e554d630687310ca154ce296853509ba1cc4a98c84711b218d2a97c7eb26c1539ea73927aaa5b1184296552b8aca507aa94c2fb244d549e09f807eaa4b544c244552389fa5486092927aa76b1fac9da551fa1ce1222a8ec4f70215507e242941ea81f503c3f3444d889a4944286551b8dee1812a8cc8970911545ea078894aa2b0524a7fc47329fe1222a89c7fd113d54464238894aa1f024493a54ff912a487496c543582920212924c895090d455e011948d22a723cc873c7f1113d4256009809981321f72405c80b084940de44088989e4b121c9cc85149cab18cc728c04f11e52d5e44e848a91eb1394425480b8ba648c2141ce551ca20a0c84a880b021e492479288f5082200f45ab844f08a6119c8a98113206e49ec04e94690042042c0e081c30666439c21780d505ee05ec07684c1226f51ec36250e796ae11a48ac92491e4a23d44058283212a119c8a98113206e02740878453007a104401093d700ee023c873823d037e44dc21b94cb22ad493e142808922b748744184b57a4923c94405810f00fe09348ac8079011e439c11c88f5007a2d5c89b8593004e493c43c88e10fbe53348ad8483042210c48ab85a70406176a5abd2491e4a202c087807f049a456403c808f21ce08e447a8283212a10dc02d805d226e455c2028593004e080c5ab924f030e504643c9335a60e0a22968c5650a61494e2df82f6a28b120421848f591ea45127dcc4fd02f523d64058283212a3ee401b847911ea4b448a98113206e44dc013925308d24564a08924ea4a7009c9248f251016043c03f9253049a1fd4a7f9158a5a33ee423c80371016043c233807f049a4cd48ac87f510e6493489b52499f7250d489b802508d245642c9841b10f61fc4438921d25a2202c0878283212a119c8a98453022640dc93d81450056020c96c804b04ae11fc100915b2492439a9f6c02527d94b46405810f05064254a1a846722a6114c089903724f605142349159226e45142c992d11f7154363fa950b90e61062a84c6190d0150d60229434aa0f1ff444952d1804a11e496c92d10835541637482d0905300942c98201083621e443d88290fe20754a80c00b00954fc601293f0a9ef1cc432954f1895a53c2a60c23d298153d62b78c0ea9db12b428788af10ea540aa27c469289d532e01394eca983183c42494cca97b49040ea54a7804a)))) (q (q (ReplayFast.packedGroup 6 0x149428b87310dc62db45d78d3b07aa0a0a69dc7650eae06bc39886d90dc21b8c3b086e50b86149c292851716da158469c86af175e2f2468d8d1309a23454905854d24f6456408890649a730c641ff4d19819a132a2b0c2ef05be03c2064c1af0e621b643b287570dc21b8c3b086e50b86149c292851716da158406480b6975f06bc85690c5035e2ebc78542218bde1584110920899b701345d8c7eb113212425d7c1af01b6124444c87eb25f200ac7cd4b6d835e016402d8b6d175e4274047908b08021a7c35183d30c0e199c336934c975f182c63990d896db016c02c81af01b62ebc5d88b6d05052ed63058c7322e12ec61418111269641925d7c1af01b62ebc1ea805b00b2023c2008c691a3207346764baf811e01fc8768fc104720f6c239848d113a227c9838823050e064413081450292054c8ba903f22d6521c00e877296db0f540c9881b10b62e4c4358bb517a232940e48ba490d7072c0e683668b871b943b086e30dc21d5c3b291770b8621ac66d8527175e3dbc935805b035e43845b68be1176207345c94baf90d61d843ab8d39175e47a269cc02523592ebe06d8cdd20112e465d78bd1039a2e4266ec02b08e6547c0244cdb90d61d943b087570dca1b8c66d8f6f01b633748709561201247a427884f7005611cc8ff907f02b64b643fb87eb25f246b266ec0db22ee2db4233813f269614b405b907f09e2025c8ff94ad029a4e5266dc86b0eca1d843ab91770dca1b8c07490e124d6016c09f808f16da44c420083d1179132b62129037091521ae37286e310d5329615084008b871b9437185c310d5328e25c8b9d88f223da5cdc261050921ae09f80b88b871d843ab85c310d52dce0ad92d896db04449a5907e90d7036c7b7886b0fd622648f4959b201121ae0fb804c8b870164935407d88ce04e403e45bd8a421b8c3b445b78a9e0f0c3ca451f8a3e16342c990028a3f3f442c58fce8a3b0ab420085750a37119c0a1807e8883132c8a284c8887f1bbc18680bf0ffd10b602f860108810f8e1aa835b069233a206bc0d707c62e6c19d8b9e87c7035c19f8345194903ae015940f0095035e5ce8ca306a232b2067c2c3058256d2053c51d0eae1d7c06793410a3a147ca0c93c70eae1d7c28d875b085a029c06780db09e613c422c817f01c603ac935920b016e06b40cb80150036035c12b82732b72085c37d86b31a0a10d42d1868d1a7231dc6d28e811b9234ec75340d789ea13dc27887990cae035c99985bd275a370c2e185b70af617041cd821708860f8c5b6843f19be336c37a8b7318560774181827f018e361c91043e38886085c66d8cdd19be2dcc0ee820b04120f8c134882f10d5337e68d8d190bae31a266ecb73185608047d6902b02b6448a66dccdb19be134466e4d5d804a4ffc97c4d3b804a357228ec0cf08a614740d692748a3b033c05395ab0a3a13dc27a80ad1b02490498484b51a7536061f88249073135567ee815b20b116f627b846108b235549098684885b1ac4161842d0b0634ec12b80cf01b613dc2788d811b8a39ac6e08ea31bce009401585bc9b8b3714239802b010e1fdc3f592f92b7937166dc8dc52b630094ad7c46f28bb568420d52f9804a01226d0c2490505360635882c31a76095c06784f709e203a46d08d811b32360c763c46f02b65494044442d8d620b0c69d826d019e10b417482dd01d2085a6f5c473010d3576239802b25f2021a216c0cf01d211742168029261910b606782c30d6234ec13695b104ae13c427b82eb05ce05f421695ba8b7b012497b947c885b036cade95bf28ba129409c827585820b1c05b40a7819e036c27984f709e2118422e84590dee0c84ad78d5d026a03a4071870f24161a346f5852f094a029c01080290b7a010c2dd842d0cfe19542fb825704da09d4adc8ec702fa56ecade95bf28bb008ca2e55bfaa963602aded54b1b7156ee7558d991cd637047518de71c3a08040ad8593181116f623084590b7a09cc33f4deb8d1a1bdc23084590f521a0433d82732b7216ec6f555b984e609d417b55b782761d7c29755b582760fc43af8394ab67080c646554f9b9637046c0954f1b7156c63ad8ec6ab5f1d5c36e95ab826a14ba067c135019d50767e891a1209e242e90c921d08fa242a920d2132ab21f4a91bc58908353d1e34495469abf106c92081d89abb0b140e193ac9a77035c6aa4b6d88823d846af8f468b6f118422c868d0b6e19fa111c5c10869035e230845901a71bec37c8684819f13dc06b80cf01a63574a0e40d3819e13c427b80d725ea118411a801b1aba51d2067c0d309e213dc06b92f50446033c3ab852f1a761b740de93090fb20a74999868d246d088e22e822281a7035c27b84f108ba2db406982238776089c41b817c81a72db406b80cf0eae56bc29740cf89ee13c422e95ab02fa0bd406980cf1aaa088c01055af81ae146c69d84f709e2116436e87d30fb21e1c346866b02fa03549e392092b5d34ee229819d00f12db606b84f709e2118422c8d5d283a08d41198017058a070c13a817d05ea03549d687570a5e1b7469d920926120674030843b16d9357627b84f108ba0fc43af8399072e14bc16086eb077605f417a80d3019e3572ad7c43d16d956b601580829a6f1c54aaa8745116e245a5b6cd3716da13546a155ab85e20efc6aa55a984fe077491055a788e6) (q (ReplayFast.packedGroup 6 0x413aa54c27d031d5236018923111e551fe3e181bca81f008c9e8c201246d2b5e2e88ad6a66f00f40325159897210d2105c03726a101f603e90ad041644fc99b918f22b2049409f904f233213942488897113e4d5c40388230a223f440a491450682063a03ec13100f94e6622a8234a72b11c439d9221890e2aa69cc851080fb024499b807d24422a9c9a68ab303960914554420b8416463a9a6c5f30809082e127813d04154cde0879159a31e0914105c077012212448568fd108e6082a58bd337209d109622f802084173f4444a921d04150fe6094927a855f00cc0a7808483fb503c024407da31e48840fe91a50d1e1a642488895243a3f4403e947f1fa2463c8d584710417023c79d802b25b2525c0a2820a80fb124444a921d235611c41fc8f3b005602140a2807d215a525c105c1492342413c04e84fd22b2041a03ec02b010e095c8d6824500fa0abc8cc83ed041644fa1fcc491112a21f490e806907f203a485643f9a35611c403291ab002a00a401e8085010e525c8c1814502924684212904f0cba13f408695871635082e28283390e761dbc58c41fda31e124444a887d03fa3cec2e79221011e01940348acf005200f47e8918308e64d4421291ab0baa1a446408b1683fb463c9108fd108e600ac2488895243a02140fe915928fe4d320fecfd10056463c2398491112a487404288990fd64e5405f80db028a021c1d585cf244209e47438e8327a242b4a3f8acf036a07f410583f905b61a6c417865704d151fe04890aca8df027460b84ff0ee64ffea3d84b701654f460c2818117920ab455753b7821e04fc0988125233242b4a54904ea72b081c026534d840e2b3a984c0170b3e10c2956c0232919497601e8430a48315ec2e35221853e0aac03b9221026242b291bc4730056122c918d0e7009545660a49158a443463c14f8293055641647e8848d112e201c03b807b08aa119c8cc810f04660c8c8a29159824a413a8a2c4e5029203ea82cc4731fa1394e01892311ca64d42756c3f1026606f2754c137049e01da041c149031e206c40c8807243a022404184451d4f002407c4165814205940834e5b8492396609b80769b93045c9c24dc58136039405a4d8783be15dc2d94d8182a603aa0a8c15125b1202e0128897112a2264439887d0fd6202c20d4d3b865e08ca47bc47911ed347e06f8cdc9a3724643be4d15ab4248da689c037243a21f4a37808699ff0f441444cf7924200dca7e888699d300c425f88830845337e272811301f1336e08b84df276d30de027863297eb009420c48f790fa487401b88f7010a12e4aca4beb806210925edc419116214325e9c5df24b92ec606f8cda975f22bc28bc875082d10ae020947e81c71b7c18a82d081af145c21540c981ae03242e186e50ec21b8c3b286d90d5e04d45d79561012213c405c80e3035a44fc87d84c917b52ebe06b813501ae1b8c37280b9032e06b407180e90192170c3b087650db21abcab0934b012213c42648bb1175e3d8c77a815b1dbd2ec606d86e30db22ebc5e98bb11f823ebc5edc3d31a4e347c2688d2097630094015815b00922ec48ee4bd3a0ca3e145e5c491005622643f592f8975f30dc61f84d118712e460a4907486b700bc3f240d7827e035a177c01b01690886012946481af03242e186e50ec21b8c3ab87650172036c233852d09e213dc06b82ef213a45ac81f814d172208840c893591136123c1414221a13a10ac0478f2b04420a0a177c6e50d562e44177835b19de3294aac8ca9069233aa1adc3d507a60d548458cf7054a32a2177c6ab06a20d141ad8baf1a02370c68b82ef05be016c0784baf994a5564657451787aa145a5c8c6e30db21abc5fa8beb241613445f640d7a27e42b48d0904f01ae0f540a68bcf170a0ed469c4b6da6b2565a40ec2950461032637286e30a4e032405c451787a6422a215d09d07b643b21f1c41127a108860c18fc1028f00ac23992d925ee4be2064c5170a4a149c2e186e50ec21b8c37087570eca1b6439881af16da2ebc064913f07aa051c89f856101ae34e45e441478b861b643b287570dc21d8437285270a4a145c39886e316da06bc5d780c9227e0f542b085730876110c69c848104422e4406bc1112696413a064c6d90eca1d5c37087610dca170c29385250a2e1b1c39886e316da06bc5d780db0d5603242b085730876110c69c841109020884215881d1aa20334214854d01e2181493d82f91b862f2c248889d1132227c45487eb10461e940c881930de20ebc06b8e5b1e5640fc97c80f5028e00bc9568ce881af145c29285270dca1d843ab83e301ae0a949a3869e979745647568ea920ca4a0c0888bcb17a22f6c5bf8bb917a612a41d781470e3a077c5dac577244d20765da91591ea6009466f881d0fd606340158fea99bf06440c98145022239625dac4810e62124444e889f1152208c3d281910eea52d2215c3d5050608467958025092222643f5818d00563f02064c6af0db21d943ab86e10ec21b942e185270a4a145c39886e316da06bc5d780db0d5603242b08d391a762ed45e4821119da0d1467f934b1b85084606d8f2b1a36337c68984d122e2345430586071a3210ac6c082110d3d2ed61ed83d51e5643b45da8d81804a0a942488897113221cc3f5841b009a07340e58ca69a771b643b287570dc21d8437285c30a4e) (ReplayFast.packedGroup 6 0x459c208861f290a5504087890b22dd4966141847321de57ec797862b0912225490e8085011200dc12b826122a245e4ab184830c4a1a8c217868124b230baafad5f5161e49ac2ba55f3824a57cab18c01f046158be2408462ac5b09140478076ac5711bcb14c4892c4f225cb12c8732499588e2569432ac430294010561f8056525ab0ec4df0a21586e231936388264d8aa4cc02b29320632b0cc209284a4952b0bc467027e027427b934b016614ccb0ac6e52681584e0129570a6c300a49b0560d824a02749b054f78a221834a7b55fbac26583482195fb21420484af955fbac260a0ca8f8fc5005657eab09c2832c2311cc7e2560dac1a583eafa90a0ac1b583444a921d29ae3f12b06c48b0505582e011960984025232b03c6dd0e11581696487e6ac0718943479256ac03102c26f8475108d57fe33f867d0786188cafec54f0f2557ee011818ca4f313f493c55f988de55aa5d8cbb1050557de30f8230ab6b081cada55f5826257ceaf98fc4a97b52f420d55f3850652148bb84730916225c439924d228557c611c8230abdf027408655ed88fa0212a12d42510f552fe24d84c6923b137ca5f468387521c74193891d0ef519f6341845b0cf9245604e81048cf311d448a46758cea19e423147458e321d12af5c6cb0bae57a61858702abcf213c94355e58da60b2a932c5ff24c9578e18795e18dca0b42aeec7bf063648baaeac5270ae9570641f82caab771c64971549187821e52a26c79d0efb1c543be416d82d605b4a26541d8ebe14c29c4c71d0ef90c5636f83149d073a0c07c5351806600d43ff52ed8aca05d218ac3150e1d4b2623c8d12a0b30e2c2994e83888a021272cc87511112c5e20884131a3124fe49f802093271ea491748ef86361ecc97647898f1205b42af40c9a5924d4204bc383080101f67e8918f20b2025c74195bb1e7601f49e38467215a23bc27b812d019205140a987732342007405080a3090a21bc97f86a30ac6558c26540c9a31e416404b84672b763cec477812d00fe01e427b93c7215a3f4472c8e8300fa43ec7428e89132644fc1e893b704ae18949eb823706660cd4a0e8b17090a55049c484130d8a0324a48541d9fa239648c790591d0656ec79d807d21f6208440c9307243a33fc0428203006e4694ab19182962f42b40c78191162e036c04e947505c605ea4c9d18f20b2025c23388ef025a5652477d18f20b2025c47795ab227d23be47795bb1e76463c82c8097278e42b47e8904f0292119c72c8e8300fa43ec088862513265504a0e88192709264e4b7892d00de264a477d5bb1e76463c82c8097278e42b47e8904f0292119c72c8e8300fa43ec0ba848509e223bc9db82570c4a4d1c99f801d003e0eec118817304920b8c065813f28e94ede0449365a2b60a1a477c4f108ce0f6c1e891ad227e1d7c2b281430a61040e9948286812f46648c78e832b763cec03e8103209e01b427288ef235a1a8cab1848d2306225420588470c1a3f448c795bb1e763a0cab19183091a225443e889d1152025c856808d00fa43ec49093652b12468412b85a7090a396c342913f0eea0f4c756c73b0f4923be8c78e830912225404b90ad02622244346904f09ca56ec79d808d2912113c47780e9276e15a45588ead022a44fa9dbc1452b763cec03e91a10a8612e425f9183007a10d403092f50b8a0862477c453209e56ec79d808d11de507408a93b68207466404b90ad2b763cec090948908a6040c93d53b79cb644fa081d5bb1e763a0c04b90ad1fa20484a44845308a2023403b918f028a05a48d0848f112a4874044808504ae00a49eb802102064cca04bd18f1d0601f487d8489112e225444f9357100e48744118097209e4edc6e4913f1fa2022412b86252b814ede0a2918f0912225c9ab8807113e208c04b904f1fa2054c8a2d5232341025e03e90fb09ca044c28784a5012e05247e840978226372466f818b227e025c06d813d016539667e882391d06463cadd8f3b00fa43ec23993b704ae18941198323047644fc28d8e591a764664856904f0912044c44b880722894ede8c784731ac208e4add8f3b276e42b4a5ac08d27b14ede8c7847304724edc2448895243a04f4044807f028a052422994b4a76f01f487d95d9227d39660468e58a6cb463c2398e832b763cecab191831d0f549490f4e83a31e56ec79d807d21f63a147448e871d0646ac34e869f08e21e64aea803d086e3f441308489113a225498388e9243a48ec0448009006600d40a295dd234212042178431098a169c2df85eb0cca19841d786170efa24643ff82f905ee019c03280db011a42b40a493b7209e0ccc9b255df850a0c0c14355dd80fa43ec2388261011256ec79d815328fa42b482795dd050a07dc0468064abbb56ec79d8239011a576e0908076abb308ec22455d7825a01faaead18f2356460c7e88471006e01f487d8261010e574e90e95d1912a23ca031c0630c020182ae7d3f72b9b4874ae5c8952a7d572644b953e8ecb1d943625483a9064fdaae3d53f235555b6093956c86b700b41ad55c58a6214b423187650ea612cc9b155c3824a01e2ae0c2491a7556f611d8cfea817502c9fb4b7388fa2dcaaddcfd100fa43eca07918eab6b008c91b537f88224dfaad5c14308ce5656124807ea9fb117c342537987a24de258bd13f215a044458b54b5a4f6))) (q (ReplayFast.packedGroup 6 0x18242bd85a2ae9f120c2dd9602ae9b1cdc288574b8de21bcc32f412f89ee04bc29854cda99a58e2ba4c5210729516e005945aa6c300549b04c7980be2aba30bc20118f113a630b84e9108d5d1e37085a2ae6711c4b9946618b4e1982ba2c30f05ed5d0e2c694bcae830b0c1629332ae7f3414992573b895a5ceab9ed57b24995ceeabd93ecae735b1c8865737826202c2b9ace5b050519de33986770c095cce3078660ae634c4431c572f894a2fd2ae5d6c92b955c9e2439727112d5cb623796b0aa0712b4a81572b891e40dc33c5729809e121ab93c8732a055c962028b309ecb11c47b2571d847e5c729a7c73f269d58260129608ae47079410c5721809e18e2b8fc3b307f95c7639f8638ae3759ec8125719ab560a0ab8bc41b2e2b49bc31b571387a64322b88c145271d4a7666d811725395c3eb3d906488ef183c23b8846ae1b183c23b884aaa0300949268593047a080443d94bd0fe25402b74c3d12dd1529e08984e5294d5c2e3e68400ae1312fc5225707898e2912a98c23f0e7e54c2430c3b70f290d9e4308366ae0b58ac78c570388e258a2b80c2570cf95616ac28876adff05342758544adfb171421a56fb895a592ab7cc8f322a311b444b8895113221cc43e87eb22a22fd2b7bc491112e5bd643993ecaddf13c4b7756f3827a5652b78c44318e959662379658addf15942964cff847e33fab76c68d0ae95bae11c952689b7037c26d56e98222064ab64c06d2d914b4627892d0adcf16ec21a56e5847e5b8e39f96e18c1e18d2b6fc23f0e7e4f9e08b93e6adbb105c316850ca9630494a5856dbabd65b664688900adaf15342b951518962134c8a856d580da596ab69c8bf119a239ab68c025276b23cc9da8898ad9f0924b5556cd8eea1a12b65c0032432337ab64c4e52b315b1e30796b6ad8b12fc53456c389aa29a2b60c895091d5afe43c88e10c71136e25684daa607164c98156bd81420082b5dc59315015ae622396b7804e164c11e9422ad6b11b42379104ad670b1c16080b4ad63009cab856af89165ab69948284ad5704f403b409b81ca026c05956a991e64bc69789638a44f1c5c91356a7824e042ab52c4bf2cf959663079658ad470a0413e8c50ad43032c17b4449847e1122b4fc0271a295a76926969b88da568206cc0e501360362b4cc14d2d1d228e0fb88a2ad2f111c2435695804e1634b24d64908355a4eb138490aa9b49340138593047a21d4aa69422a607183ca115253886e4c0c9298430ad2315bc6a0568f82224e129b9c23f26e55a262729688ad1b164c4a0561787b659e4a0d55318c1e54c282cd34b024a119c27b952720b2585ab45d6790c715a26089850eabaf119caeb54c188125302b43c06d09ca1224b42d59911295a0e244801111295a0609684f70a6559fe4708636acfb05342758542acf359e4144531399b61cfc989567b849204acabb807eacf34ba44195677813a04940595675825a13dc084565980da5962af7c4fd2bdd59ce2c9823d0c6559c61da83faacdf049448a4c37986e123ab36c11719b622b49c2563388ce58caa59c4f7296559ae208843d127159a622984610ca1599e24d84b6accb139426f8ef2a8cf187ca33566388e211b485d56618df610d2b2fc43900c958d62279634acbb00c4405565b88de59662758846acaf139426f9060acab13ac0a680faaca70b1c161810aaca3160ca2e564f866a4d8ab26c4f72ad9508611a94210461592e20c9649a5e21242b23c4610ca5591644b848eac87113c22d8652ac831aac35c85a0aa371beca8d563f914222529e6c47b279958f637085a0a5634bc424744c3888e4ac2068c0d1098552f601394bca8df047ca3755a9860656a2a83c47d2a0d529608994a4a7b701b49ed401180da0042674c47519d133de23c8cf69b0311f46c053f5890a4fd2b1dc02503191e262b48788924311e449040a78ad6029aab4c3bf2ad158e6013942cabc7008ca164499881a1262877c24b21dd428623490a0a89b0e8ca264ea981223aa2ac4c4792b114e261d493889b0f174c6c342238906088aadbc56b2b6d190e3e08642aab70ea4aad53e382d24f8a473c5d311cd549e23395268c4f0e04af145818c4e1602b1bc0cd25994ae637e92b8a52f1b6c94b563588b619425a1d2f12b352d0601e936c961b2d0458687a1168558ce27b83e2ac23032c0bd560f89021044923412389ee048c29855fb87b60a1aafac3b304ed57ce20d94cda5e254fa97cc61f0ca14b1e26f8542a563137c32d9259891e4b1c2a2523d894a45ca261c0cd09864ffa90dc26d1a7545de2399570a2e703a48dc516f857e0aec90d41bba56219ea0b3c16707ce06ea8b3c5670a5945763de92e6a2a300c497c4beb88da2faa8a1c23d299943be30f832d0465428612a807a819300dc23c80c92479410e190870c9f8b160ca1d4f2fa2ba58447978fc524d6459a7e2c489112e583c9ab91432be656348214f2fa2de57cc82195fb1e5e023485082831f8a11cc0a4915121de45da8a8c4732bf63cbc2458895243a0214000803722a210dc8a18d1522e545beaf990432bf63cbcafa808f011a42841418fc508e605248b7917724b245e624480292a2d45beafa8fc5050611cc877c48908d257cc82195fb1e5e02348508fc502920a0c239808f21de225c44a8807243a02140448009006e098466f915122f2) (q (ReplayFast.packedGroup 6 0x49ac45d8e07096e37cc3b884ad0e7e2c82578c2452a4d2bae25296b29583382455ec2c50586091cabe4a9d84ae4cca4cdc7310a21265623294608d6f15bc58745258a4a10449868def0d6e38ac0148db30ebf2af4a4b45259c321adc3af85251b1215bc36182eb099e38647158def05ce0b0ca598dd902ee053425f8c291582266c57545258d6e38ac6f782c30a4a3894a598dd9029a13ac6744525808a1adc71585251bde0b04247889726ae201cbe98e0f022e5874a198347094a59549a58dd88d6f37bc35b8d891b660b0ca7f8145029259bc6ec46b78d6e38644abc411007a4c3235bc46d0d6e38946f78db30912227c16182c70ffa2034483938d1bb205149b346b78ebe0b9c16e8565080639044ab85250ebe37bc16194b31bb21adc70783d50222265409f8bd9068e2ee235bc2e905ce0b7435b82c305820504ba4979c932b0ba417382dd0d6e0b0429385212f39255e16e875f0aca390417384030a4a37bc1758d8901e2037c4ab97d31c1d255e16182c107aa2d745b28b6b068a149c5a345258a4a025454e4525932a390417382dd08061d7c160852512ae265417382dd080637bc1608ced17660b1416082c7004236cc0288b5f17660b14163802108e600a40c28aef810a2af690e8a0b912a566a4abc2e705ba26542018def0582282c575805b0822281c4ab8e19030a11b42448895243a4e346d94a0b932a390417382dd08061d7c160852595d20b0449986bd0d620b9c16e870d0ae615d457884f10f421e7c5798af515de149463d4995932a025455e499594162af44ca8b611c5637bc17382eb058236cc0bd815318392ece1608a0896c3016cb594995941638ac55e875f1bde0b9c17582c1094a2ecc7128b611bb205dc0a6899515d630725d9cdef1952043c0898bb31bb132a67158def05ce0b1417582c1058e36cc0bd815329be2654014802097670b9c17582c3058e05ec0824b618a4632ba505cabd0ebe15947128def0d620b7436182eb0582384c25b84ad19e6282c5758d8901e2037c5b04aeb80a64c3255ec75f0d621b0c1608abd1c4a384c25b84ad15d52a766f782dd05d60b046c480f101be2a7255ec2c30aca52cc7158def05ce0bac1608dd902ee053455e475f8ebe1af435882e705ba2ecc1fd8e0f24d632a4a27877097671d7c36086b1027a55e471b85a31c26164c593475f97661d7cbae57d385ba0bac16082c7027a5f4607880b0af9f0954982575d8d621b0c09e8cf9896e09d23afcbb305ce0b740a18467195e33e427885310ebe100c124975c99f337646f782e705ba0b1417582c1058e38ac0bb814d133a02c4010805101e132be27b965299530b0c1608ca9195e343419d8cf8995f0b0c160834106a633aa654c2c3058233bc68083471a512ece70782e705ba0fec16182c1176633bc680834506862f3c0378cb497670b0c1608bb319d60d441a78bbf00de32ba5d9c2c106760cfc19e8ca900de2ecabe6c0b3062602dab41c1132d055f2e003800d2b315a9e12093128663027419896a6a7bf045c9ef57c990e24932728ce512dc15f1eb64889489df207c2774e558c1e39529dac02327695f1622c8532ac8b563cb2257c38b160904be0c04f2929538623494e090d71cc44354e538046394abdfc09d2d4d5ef627281132e99394e1038e52a7bf1cfc28a43cf879e4f7aacbc543117a565abddc69728cd5ee600888aaaf5b0004a9d57678b16333ab1ec9d9039a279a625cca9189607346635303819a133245dc24f2d55220625f814d2cfa13ac08888b91176201c44097ad01f14ac601393029d9b1054228845f0ca258f43274cd3a56258e2667cccf189a17546694ecb8e9e1d8431e961a9a773b2c76682f68ecb34eca3a42ef8b421ba437382ee8ea71d4c3b246b38dee1bec35486b32ecd5ede1218230813f12cc04f80b2af6b3ee408557b3871202d2bd8c47f03f9241e0a4890719bd5ebe5a19638994f31240e68ca69fff3ffcab18fdaaf5b002433c57ab83d607bc17b57a9a7925082bd3c3d50326135c3d357a581c602d2bd1c6952f215e8636c876caf3f091c328579d813602dc16382f6a2cf13c409a91669dbb123c76e579b829a3df2bccc4610a655e5e2388ffe82a3535c0a88098af2b070411b5793813a047c05857918b06519a89bc1c3019644dabc7c437085d5e368bb90ce831b1fc40c6578b8e921b12bc4c51106461cc41cb46b58d6a12dabc3c695287d5e160a9938caf075dc4027c04f2a7d5c062d39700af030edc340427190ea4932137c26f04e1495e312925684e309c417b577f8d1e09b4159577d8486557abbdd22f0e1a1b74299574585825d12bbcc7eb2c755dde1369332aeeb1e149a9c26d26a55dce1b680b087df1a641f7555faada118469d43ef87de0ac292fc2c3058a08da3cbd4432abe497c3558796aee31ce4b70576fae6623a4bb6c89d2a7d5c5e2c99716aed711f442357698e6e5b82bb3c5a30c0d5d9601e8432aec70dd411a45818b721602b5fd6bf083536966d28da305ed5d86307863083fb00ac0fe575f89be1432b4bd6970c655a16b42953eaebb0b041618390aeb7112c28657598e725d52babc73916795d562c996bf249946e625291b88faf1bdc37c87d6a4e3183c9385753886e4db25a0c43716814e069c086c4aea322044905337886e4cdaa85c8970c131294a85457b8c16) (ReplayFast.packedGroup 6 0x4c6601b8785090a494e340867b04ae169ca2f5171a1da0a0c7948fc0a2db1e14a0f848527e545ae12b9300a2bf11ccb97513b8b1a164c8b850eb88fa01ac90e8847001a525a84cd41728e940ee01e925288ef102c23b4cdf99be000ca324fbd890a4c62689c171066657ba287d56b0a1d2ec67de82831a2644ec5d8970322d52ec61268bb1207645ac234930500f6023484c915f1a260a0c2388489112e2254403921d120e5f8a81dd15f22da42641418d1308e22ec42448897112a201c90e8907207652d404790eb247653ecbe5814509ba5482a5ac12500ed45b6a5a8bb0a2bf549c8af5169912e55fc44a4d13a2da44ec1418d132a3e45aa8a4c4732c51344e1418fbd08e644ec5d892f122d2558c8a480270d0e566c14184730c32225c44a88731a26106c2c1824d287d4bc6978848aafdb093432957eb883622c428857e7902a0582794c02527a12ec61418bb12fce426404890eb1e52503c7de57e991321facacfc2012b3d5f9e1418fbd2fca3ca25d8cf29176244ec7de828308e60094233957122bd5f8e092903aa85700943f588752856511a5d8cbb121d65384bf157e58046347abf1d16b22760a0ca8fd24d10ea226424584731f7948d6a8f923497633ca410092751e522ec484c48498c1e2124a4a57e1847a0752befc67b03764e7a5e9d3f72dea1fd23b9c3db1e5d10be23f94fa814319bc5e9403f807e028421780d50ee55f76012846d2ae15f6e2a6943ca437090c90d57d98e6e1cfc79757d7a8c602c2beac4e502b6220abe9c87d17395f461c1979d86da08d2bbcd02121ee056c7d157778ce60f043c84cc5895a33121dcc3b904695dd61df8276aebb1e6c6945749851e0c5cb8f572385265c8aba0c12529095cdebbc87f686631404198572f891240dc49056dfaa0a192ab69c12129115ace0128d1ead1b1214342867f0f0a1a8ab29c1452a4558be27e84112c5d57ee12a851aabdb043ca4255a182625212abfc807243a241aabec13d00f14ef60b493bcaa6f1214bba53e18ad24f828aac4f909f6118424287850d123d1c327867b0eaa4552a6fc411087224e20c6d3ed004a00ac0c6887aa94b122444b935725d25b7a9f2c57526d31004581457f83da15fc2e5536782924e3231bd3e50c6d220e23e84bf11062e72994c2cb0236203c42052cf8f9217c4385517986361b6c3e5870c9f731bcc2bb96d29d7358d434046b58d521ad2361c6c30d6212da585c79b1615202e018846d1016122a437c4f1283e4b3c437471d8e3a0c9a74dc4650eb63d1a73bc1310129398e0158149294a000c0fe4e5d805657b271bc6dd0e1938ae2928e6a9c1f54dc5f54e0987621cba703d26b19f304c435886c319f137ce242935c9bdf036c16082c72e6d09d65af82749bb34c1cbb64dcb8c321194aa042758a4a0b0416382751bb2369a13ac2751b95367616182c1049e367213ac4732b4214947428bf5094a04c413a4ded8402511a6f4c02b2a9137862928ddd85820b1c6ecc0e92e6d36761f683909b1b187c92f4d8584ae5d0202ac0550041340e99495fa99e34da40c74bb384063a5a081c10309152d7611c8acc95eb1114a144aeb84962b3616282c32af92b26509833b144914965af8ac912ae149413c8acd1bee3a14731846d1b7234ec5ae80370492021472487fb260e112416282c304ae09849998e8a959b1494566954d1b952b3636086b10a4a2b244ab8acd0b4609e417382dd058a0b0c69d823904920fec575954d1cba2ecc99982572a792bae16182c11d3639342c983d119e2340c57a8b04959b1494aa68e0895970f4449b4ac9959209245654ac995922b2e29282791a752b262928d9d15d609e417382dd07f60ba410b8239049a361410082c305822b24565833b15993616724954d1cb92bae13c82e705ba0fec17482170d821ac41608d851b1a08ec1e88ad915d62bdc58286490b4536b61a88c529b3b149413c80949b0704ac5b04d3b85d20b9c16282c3045e08d4312827699e70824a464ced96d206045e74af785860b04574cae915ee0d1c5854bb385d20b9c16e82eb1a76372c1308bb2995f08046d54c4784c2552a614d15b08912ece1e88dbe96bf0b14161957e95eb0d140378bd0959b0b0c1608c47250601bc5664aeb959a07345744ac1849a08d2292c52515822ecc5758dcb0922225c439924d1b712bae36086b11852282c575808f12ae2bd40148037261a3a6c2d1968d1cc52bd6239921d010a051457a8ded2b36225c439924d1bc12bd616182c7021a114ca694aeb9416487460e8c2908e62bac6ce802b15ea4b62575cc2916be04946148b5f1bda0b74175959b112e4d5c09e8ddd01e22bac9ef4b5f96c2360c5af8de0995304945b04c7b88ce534a614cc1d18512d965b28a0a98530b9c17580f302e6052423982c5058e30a4047892d22f20082614c14908e654546ce811309ca2d9440c88ab0316143c06d8aea983b0b7417582c1058e04fc93580b1011e03c25dcc2c505865dda5d9cabd0a492d9690e9219120d2d8617382eb05860b1c0828fb92ca52bd6a4b814515e92d7e0128dad2b36337444b80db10e65cbcb594b5d85860b1c0a2814902a637849b38e7695eb0b0c1638de926ce3ae2560c52515822bd416e82eb05820b1c5ae8e07027e5f425aecdaf1bee2bd46c28b21804a45da57ac08f1bee18ac35e86b10d86))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c11b552f803e0064a9781f5052e323aa97c1f12a33117c6bdc01f046d32562eb89ca991f323c64a8d7aa9cb0ec418982d10d56556405294e52a320feaa72c3b106260b4435486ab2ab202a4a7292792c5a03c2a96c50b14a95396ba281c1014a5394a8cc1ad03324dbaa72c0a906260b0407893c52c4205ec22e927aa95f07ccb10542f822e507e120873f1c7d4ebe2858b1c92471c94aac41e783ea248c2e2965e83c7079c0f1503783ca5dd2415c851105519e6b11946d0cf123b64799037173921b6272886d11d94dfe074946ea13301a4a0b93af21314d860a9934989be220a929c02715e943a6312968c9f433e8414190e524a6517c874525b88e6546281dd17700021d7a262c4c51a2640ea929d0e505063e84acd889710e604fc92694850421459e0969484a26711e45ce931909721184a0f5131806e11e492947098e12496c36c864aa25f11cc0a48aeea253054c2175121a592574288bc26d26bd078e0f1802095eb12b457a9570a217558c7d241d38d26074a87fc1e504ed427622a952c8cb7196c341464d8a4e0e1c3b7461b8d9a3a64a7288fa83b3187c11941d383a6186c3aa85990c99074e32786510b32165cbc5400583b200140e9472d8e5a5082847c5930b16465a818c921285e4932440c47511013ece83a81531f093c865b290aa9c8b1534a624e438d7e1ae42814637a6ae4ba431b4e418b262d9486c4baf895a2ebc28a4e3fa49a35cc43b844b269135ce01397169ad71afc35684b69acf032c2a7817699cb054c0a49072991f339464685d1191d33962eb85d51ae52d962c5858d21591d8609e97ce8dab0bb416f82168d4f0934a934585804a586201fd117007e43fa276c47316c904a6554959a807f3ecc2398761224204fc2338ce5282a423cacd8897112a21cc90e8129271a02148858001007e106c79797cf0b2644c2094c14502925cba01fc40908e601ac3b09121007e44a42338ce5282a423cacd8895090213c420884630c1a211c90e82af113e208c44b8873027e390c71f84190836129436a84a920b252bc29990310252052408884ed0b0a0214044818f03161a9c01a8305073e207a672c761224249ac01f912908ce3c8404a9167197b12945a18bf48ec332f43b0908e997b11cc01f91292b36225c44a8807243a241c81884fd2a420514ac5476196423c84046813108e6578ca8c415989160564aa5474faba64e3231dc48126fd0d563a7863b0ec2586a094ce411c8a44c42e1861a807f445c2378fb3007e40c4094909d1e4104a6094908f222e505487f84692c5644c201fc09d0252423c0988fb3222e11bc01f8453282a3c8401590ff0912225c44c88732a5d00fe094908f1f66445c2378c17028a00fca0a8f212a4a397201fc129211e305c0a28131299e05947d9803f222e5b2c88585371c8239142278469226243fca7f8f21207602342b68593080a2c9a094c03f22423ecc29b817f0ae204a48188355022e55fa1aac03f22423ecc29b817f0ae204a48188125013a2ac404a835528661294059805b17bd0d56afc91168253054c0bf853701e6044c4858175103222ac5618b85031e5874037813d181e0d5c797403f807e423c9e38f211f66445ca7f814502b65cba01fd11721fe11bc01f9031091e2254448967d097222643f5889710e65b2c88583552266120c09f8cd3225e558c2dd8f2126c210d201fc46f2d96442c1aa9133090605fc29b938f296613dc09481450776265487f91311f6605eca7f803f1e4210dc3af912f000234521aad73f20620d54bae8f2086ab3394b9f90312d96442c0bf809d0a6e104401e80210ae604a45ef84f72c9a4f5c7978401197a0d5468b4ce58a6e5cfc81894b3108a027432b817f2d96442c208975d1e4200f421b80210ae61a842cf8d671ad619741168ce4aebb4e3c0a2911729fe3ecab9fc4eb00da43fc2049117027e5214b429130abc721ccaf1572fa71e40c2b65cfb308ea5cbc88b55e3aaf2493489855c58ede2cb2abfd67b1e5d55a6a2387e910e6578aa7dc3112bc105e636681791d314aa69548e98a9d7544c2475233804648caa73c79f2eb9241623f890487f3159c1fc52cf86364b3a6cec1371b39533e04e94e68e3b0ea438e54af89f252baa32c4852e7d036601c80d8a437189490d53ef819655a28bac0d52fb538062928e009d5709d47554dbf8c5636fa8b8c1412b89458e24293ee8a3b06cc28e514d88c253aa89fc72708c544ee0a484ad09ca533ca1496cb115508461418211227d43b6237909daa4a2dca81fd7e909113f060ad84eb11053cae2368661aa4a24321fcc4f12ac108467e0847309160fe47958211213a45c4048889710e60fe479593ed2fc5084610883f99f8219848a6803729f62ec42399465213a566c013889522ee48748b1808526ce13c40a283f9207d198601394fb1762120401e84111f8211ccacd957f112e22748b1887311d213c4233841b08c644ec306926b2ac610dc0479175086243b41308660aaff3f04a32909d2b36225c44a921d100e53ec5d8847322ee241c000903f2ca60212a7dcfc12afe43b42478895243a11cca32909d02a6525c9c694fb000245348ba95af2ac644eaabfc48f112a48747e0808f28ca4274a4b80012afe5f8e9359162aaff45dc7e0551f828a5482a32d3c722c63f04a2fc02722ed4fce048813127f5) (q (ReplayFast.packedGroup 6 0xdf428d46a98ec2015a1cdc45108be194a147d6431af2591c2af419988a2078a02bc3132bc20664189828f00ae0bb41fd81ad0362539457d41998d520c4c147805705da0fec0d8839b07fa1e640cc81ad0d8e142c368834d0c162444408874486530e9c194474582fe046c07a8ac28d8f0c4c147805705da0fec0d681b116591aa6189828f00ae0bb41fd81b1015a06b458e460b869a1d121cdc28f00ae0c4c176839b07f515864bd80208693115ca7e42298bd608620abc05901e1015e054815700ae06b4935405782ae0a3c056840104522fe402b42298f86158429740578626055c64780570452119c14784012a0a49ac05686a9076a2ccc5f985650f8a03c41f48c910c0e14cc02c805118e6182c34084f308ba5884363920b26120d246aa84bf17b91b1e1a490d319ca3fea0abc3132bc2015c147815708020e6e0d881ad03462ac20abc0570d520ed40548ab302ae0d265c0805b1549055e0548ab3191e015c0ab8aab00b62eb20abcb3300ae1aa40548349156653941cd83b50f322be45918c79057602a43cc831305a2038c3638ab9154e2aec55b871903ba1bc418595e911f2213c96e87e50656055c3be4b239666015c16086a905e24c3c0548349156653941cd83b50f322be402c805b01520c4c16880e30d5e1b1c5f48b230a6e14fc2b7920b17d92c8e9c4891911fa2e4caf48be495f32df45e28bc7062654145e082d101c61abc5e18af90efa246447e95eb171e017c5dd4af98a6e14fc9058bbc95670b0435482f1261e522a1a4c31305821aa4178930f01e2173c18980a900ae0a3c18a950504320d2402d8ab3156e175c5534229815208a236ac5cf16e115860d8970a87d7244c9c4434986922f82114d4e50d520ed448a40578d520ed4a72810f122a043c2b0845500fe02b41f5828f036210043e2810f0ac2324422a845f06261aa4a82807900ae08a4b104057836210043e587cd00ae014436a8b2e8ac30c4c14783eb036210043e687c50f96043c3548af92a0a2c64356821108ce158403c83e900b2182c63990d9022241e258cc4690c952be6a728c8f046653941478b33191e0fac0d884010f9a1f143e586a915f2324c11c82c9046e06fc2c981d695f30c4ca828239015a043c23386070ac21a0403c805b00b2182c6398af9163204447d082832a9a44f258cd07b2562413257cd0db256242aa303c44f2f890faea7286a9076a043c48a83eb191e02b4b0a852f1926181c208948b007a588457c94850d5b1ab41088117022a406a57cc59315f12c4e699850b1a892be60878b13037e0b2411c81d68d5b0844867811120dd181e1f594e50d520ed4b0a828f0802323c5998607062603c41899505021e2454056852f0d5a016c028805915f21a346ba4af9862a230c63b857f0b961054b1046ad821e01e422784551af21a04981868d164610e45d88b19069a2be2303c10f015a585429794e50d520ed448a828f07d6100459983131aee5414356860719251ab608780ad0a5e0c4cabc82d101c6016c02c86ad0f9e17343498c7711852c4e687807e8c0f0c4ca8280ad06260b4407186af0d5a1f3c68c85cd0d3a2c4c02d80590c0d2c4e2ae810f0a5e2c4c81e4d77821e02b4b0a852f29ca1aa41da891507d62ccc14783131aee11a46bc8c93012a2c4c16886af099e40f6591911923a255348f74d77821e025403c4d7581c61f3a649cd751926429c08890489aeb44e481981132121324e08b8115201d2cbe639860b11852c4e9d78b2c87d7539459986a9076a06b41f58c93015a35dc2ae946315f62cac5978d750abe13ec94d8b2d069a2c4a6bac313090235d468c4d79889e114c2af4d77821e24546bb8bb12af21dbc57d834d165935de591920b0d5e1aec3b68afb163a2b0c59680f50a160d3481c4c93821e02b41898c928d530c4c3544c8f86260ecc354c6a92e890a3e14783e9191d17260cc85c89aeb1abc1684d118082120cb7e4d0f88aa08ca354c6a905a132560898f7699275784297428f851e0a8c15680a900ed324622a9798851f0a3c93582a12a4d0a3e9a086e90152029436f828f29ca323c0d682a705420a543058c911186042c230823299232e4c5f081cb1741323e05493fa96472cbc591853f15852fe6aee87cb0a5d2e5e5cb93a304212e5e39d87392331230e461909b207a044c8b048c39186406408a90cc9187045c088906c8b930ed4461405780ae172259cc5330ae92cce37c83b72e892b5e1d986fb03e25d12461c10502e517260d880f087d3016c908434b992a2a421a4cb930bae2f92147c31305a21ab435480a90c4e038ca8285cf29ca0b04147974507d20edc5cb823911860d2488b85c88693323c156834b15ae343c5fc8d751aee35e41a48b138f363cba56bd52f16650d2e1a58f2f1626174c56b4b139672175c648879b1925230e18982d10d5a038ca8285cf05520a9c10e8d1100be352c4618b12972f0c4c2e78b9705520a6c10e805f1981344690685cb09064d4a5cbc0a9076e0c4c16886ad01c654142e78b970b96172424193530546445a5cbcc8f055a0a8c03b428f86260294071950529ca0a3c0f194af191e0a8c14b93870626541407194e5051e0704b10434b972e0d2c1b08b8f0bae2f0a5cbcd1106922e5c2eb8c029a2334442e98c64aa5f17545694105af6a0412a57c1ed295d0a3e00f845f2a5e) (ReplayFast.packedGroup 6 0xb4c7d083f1026609241c8413382663e82169c0cf1c3a09d431589110d7a1ac419c83d7027e38943b8873f0e39033e48887fb019e09d4315869d07d60b4a38ecacd162631ba1f5c1310a4904ce099852485a709d43fd82c505860f5c169860d0c1e397c124823487af0b0c1608b7125062c4c1eb8347069a2e321ebc2c30582314c1af8b8e85a70b0c1eb82d318be1f3463042d387ae173c13a8799135626b41f589b10e3a0b4c1d4817918da1edc64d43eb8f321cc43e187ab0f7618d44dc89b718e231b446c955b1d32596c1f5471d87ae26ac4d6871d250e31ba38ec7b70e3a4a1c64e49ad8b9e1e6442988fd1d3226b44d8c7c90f8e31aa4d6cc6d0f9a32224d5c2c118aa1f3462b43d78a4a05fc3cc82c305820f141eb8c53073a26ac62d8719064e214443383e1250231643e38c5693571f0462b43d78b9e14940bf82750f320bec1eb839d07c221a443288fd109e4b7474c89ab0e621eac3dd8635139a273c64d88d92ab6596c9c449aba50e32643e38c8a87af0f142e7852502fe1fec17482e705ba0bac16182c1171e0f5c6328395135a397c72b8471135526b616185250ad631824d5c2c3136226cc284951087af0bec3cc87ab0f762df2067c9110f321fec16182c11d622d7c755869d0c1e173c57c83c5153a0f5c0bf8b2f16e20a0c06783951d421eac3dd863511b226ac17d89ad16fb319c63192a92aa126b617d839d07c221a443288fd25ba3a644e689cf193624749c449ab85860b044d589ad18a6316462e891d060e554496f938896e30b0c1608b71067e36b25b8c2c305822e3419d8b8e965f1af4358813305062b3409a877087af2be470083d105060f5c1e287fb16be1a742e789110f320b0c160813d072a1f043dd8c5702f2322254ecaf9078a0b0c1608731153a0a0c09e839495f31fec5af869d12222be459785fd0f9231a2597c5cf0f320b04597879905821f3462b8b1d19112cbe62a8c6d163b0c040bc4af992222be45898c6f0f8231aa589c7c30f9a322a57ccaf90f9a0b0c1608c57068e318257cc2c3058231541a38c5e959b0b0c1609375153b0b0c160834106a6314a488c7fb0d3e18ac13a8eb51c3a0b9c16e82c305822bac56683fd050619141e98c5518be0d1c63747fb96be3aac5dc8a9d0ff60b141618af91c62368c7528dc7005611cc4888b2e95f32a743fd82c505862be46c48e1d162636ca57cc2dd05d2087c48886b10d821674ad2843d08224c34014954f15f236646c295be95f3008c2c292371cd52a7658e87fb15f22a745dc8db2953b0b0c1628479153a2dc257ccaf91d56255c36086bd0d62386474b8e8f011e1a442928e9d0b3a4f1c754858b1d261da4726873b16692dc690f921d112a122c5dc8e1c963b255c3fd8b7116fa18ac13a8b1c96fb255c5be808d0a4a2c76747803708f22c725bec27912ae0ba416e8b7d0102361410c8b93005200dc9868bb3125d2e4eaa58b1d9d4a361458e4b7d9d561b04358859b16fa162c1248adc96fb3a94aa68e7c96e337846e04b1d8406503257cc62b0d1609d470e491184020ba417382dd05d6080c6d247fb8d1e1a1c4888eab0ff62be4aa68911163a1fea597ca9d28192c766c88b1d1b712c8e2488201004648c258ec2c505862c4e0158a9d2a952be62928db31b12008c6f78cdc95af11bcacb4ab7a43a2ada3fdc9111b321a3c70e8dc11b0a00ac3fd820128191fee3478e1d1b0a37044888d990d1a3ad43438eab15ae21e458987fb1d422be4ad64b13a7da39aa57cc14508f23a3c208847d1d4611ac16184672cea13c497f8de7268a05242b38e0095af111c16182c111c24c1c31a9407050e1cc439c8ea1078a0a0c0a18394956f2a746f549118d1a1a1c34795631d56244401f8db31c3238742398525278e389439b848d112e2254974921d0c6a487c306825724bd2446ab18eab0d7a1ac416e82c505864ccc69d825704925c7c3b5808112223a3c75a8dc10506487c1e9936492230b0c1608525278e023455b89111e5e3b1457b873f15772bcc19d8afe922324447438e4c956f37446da891187a62bda267c557078603543c986bb099d1df61d580bf0fc90e060158d5c80af015c908877c86ff342c07a8c3e814b105422f85a10b461a4c3594057814a1ba402b837d06fe01dc03f805108a224441c04ab38e5e4d8a555c2ed04312a9e27e97be922315f4b1046c7a872168a359c4510ca2168a354c761080917261d9829508050fa61d9829708050f961d2832687031d842d141ef876e1e4a0f5c3b70f66100a078c6191d710296056805706fe03c41f48381014a2c4c5ef40a58efa06b402b86c706fa0dfc03f844f08a607ac1b480a50ade172499281ee83d70f942ba40f187d203c4588805706d20dfc1be86c707d2244405286a900a20164189807f089e114422a9621038208cc0e18ad703d610c437b86b30daa3aea488c1ad00ae0df41bf836900fe115404a829504651d16ada919681e3015c05286c70d520df41bf8369062601dc03f81ad08a2114c22a97bf122203c47398744922301fc22a845100ee06b406d85931d82433c8ea906f1fea009c0a489110e8a3d6a488c47303f91d16028874490231f3435141ef83de5d12212c58b21f107be21281c103de08ba1f4c3e90ef910960e0842504691df602b837d06fe01da3a2c23303d70ecc0f546c780ae))) (q (ReplayFast.packedGroup 6 0x1b8c25b4c6d895a3e3a633c24b18cd31a63a4875526c5319e1268c631f1a117c228865113ba1a5c11d8f8a98cb16a451c4c639f1a3e7c6328c630e7209347cd4c659f1a3e7c631873b2a4e3e52631cf8d18c609144f98c6504823e6a632c4111f22117c22884150ca21a2c34a8f9d1f32171c2d48a8c98c73e7c7c68f8b08020f4c51f4c5f8ea21d8c9b14c5d889618c262dc4df18b31cdc2864acd8402008c5664c5788d20494ae18be501293156390933a843f0bb416f821e98a7194432787310b065faa60fc1e10cba239260ec3a725c6058440b885698330f4c11d82868ccb1ddc9e686650896169c2a084b92ec9113626f847b08992bbe2398aee97f34d5c42595350a212f96129930497bb11cc8bb8489178f0004a8b4bc5890a2ec25e1c08f1783084c5dec2452efd2eee2a282570eea1a025dcc03d086e019a5d9c23d1f412eb611e820128152e4e24f85510a052e3ebd48650971b187c234846296fb1ecc3c84b718e320ca2597c209246d2be657c8b138476084257fc027246d2be611c90ad004e3e6c28d978d21892bde09e807e95e71184a4994ba818700aca1587f71bd500ce061900b006608f480d823b0ec240322c2c02b0b0900ce0199012808301042e284308067403c01380332032163420d8879260e030c8058203299606fcaa682852036210e12b824d2bed16ce26f943306b21432195c73f27da12b4ac240338066404a0ffc46d299100ce8078f73004e210c80d8469006640745a181f98836160c12694368067030c8058f7308fe09840199011006e55248094033a026107c2088f7308fe210c80d80c320162bcc8078027081207e40ff8469049a00cc80b8481248e55c480a40338186402c130847f00d6173c6e98dd5091a227444a930711d2487427482871bd610bc1d0803326a2207c429886911aa0cac57b87770b664f3257bc61f203e0f84349833919421944658822d2f51185634994708b67199430a85b295e7404c061900b1ee609846ec8284959b00aca4148438186402c807954d2025030e061901310863b947b98473201e009c68a94e320352af639f9754953b094ca934843a0263dccada80c2905b48dcaa5848b19ba07ec1028895243a02141d580bf10590c2601896050095030e80c8dd31baa404c55e8ee5153a09147b9806b08e600ac566901b0c3e1a54234900f0c9e194420480250b065ea46ae841b037e21c443d8875243a1f6c3f88899010a37ac0619447091e0eac18481fb10852b367b99149201d2af67b984732c5a538c087813d027e406c8069015201e2ade39f84ad1e492a7680c82430ec204f480d807f201e3dcc22784552e06493480e88710d1e5d3c9649010939f45dc7c549cd890a1a249ae49b980d65daa4dbc3071367060c6a449b186361f2c71b49ad876e4e7a4d5c3bf280922861df96a091271b7482147e1871a4a6a16ac305108220f43f0886705aa03823fdc213266d1b0622595728d63148c25b422f8a4212da099c22f0ff604ca162c60f08fe224a117c9ab11420a0c4d68e010c5604cc36086b105ce0b1417582c30582093c2d185931b06379c4d8822f1b8205cc0a48ac5183e0a440e48c08936304cc1278e01183a04f47508113174926b66ce8132914304cc45089ab0482164c36086b10c56168c700813305ce0bac6e08ca902e6379c0a48245182126ae2928911914204ca46cc24125611a6e09982c50586091434d47fb957a3aaa35ec58b191904ce3fd8ddd058a0b0c6c48e1d04ea04cc709924d1b6621c40158ab6826734ec11c8132819f1af406782391a751fee2928e1c8d7b2af40678239058a0b0c755891104820a0c117829911751a6e9cc94d2843b013cb7040cf819e0914067821d011e0b14161939900f508764d586bd019e0b14161821d0d2a37046cc8e6b1d5611fc015860f0b2618cc46c921d048a5024117421d9cd61fec98f80cf0d821ac417482dd135a1c2c363821d0d36094c752858d199d1a6e4d687fb0d3526b635e80cf0d2e366475292711d5526ae06789118a4a22860488e068d7b1fec35e88a11b551af63fd8dcd0ff6033c75885250122367472f82750c561af435882c3058256d476486991d9e1dac39c8ae115e62bfc151833b15ed22863fd8eb104ea149406793c71b3a3b0c72f873f2eaa3a2a402c79b148109c6319827111b90f5e130847f2819033e1eb8e1d0ff63ac406781f71b82098423f940d005600dc6cc89571d1d1c76322879b147d1c6e2d48a4a87af033c17482dd1bc2085a169c4710c1e2364450974b11c620e490e8261120a48ec04482872bbe0e8cbe5853d26a21c6c68d42c788e2183cba5921d04c2241491d8089050e577c38a83a32f9614f49a88d1a819f0b4c06787fb05d20b9c1eb82011b320b1c75082771b8239ac38e85931b1a3aaa38ec7fb1d62363423f806b08120b0c755860f292a236442384dd09ca52c46f342c7858652cc6f38eb105d20b9c17582c1058e04fc9e3926b0162380402d82771b8205cc130814918310f5e29283d7026a14943fd82750c561a7c06782d307ae15ac17482e707d6119c13b8275058a0b0c65782370c1e54fc2308805112d0fae16082c724850f5e67c85248723183c027937285a71fec099ce3b1c3a09d430782d311c2227409942d38c66164c7094133aa7e3872067c2c3058224440678e1d0a4a) (q (ReplayFast.packedGroup 6 0x353c165883d10ce028463e829f02ae086c5b78045030e0b52050c3070baa354c0508ce104fe2dda18ec2c91ab2351c5ba8c7d02ae2dbc26b84d517fa34d20abc31d02ae2c6a192cd59183a2fa408e8d5b1a3a1e843648307252226da08ecd5717d230746a38d591a3a1f04322846b023a34d429086e30b7a4bec68385750e26356467a86cd1a8e347418382cb1076213c1948b1b033e30d208ecd591a3a351c60e8be9023a1f042358cf50d9a0c1c16583791a0e20ec427839d064a0de468380f5095230d2321c4d709a22dbc69e854d241512a62688d3d09ae15345b7819b0ae504766ac8d1d1a8e30742358cf50d9a0c1c1658841101e1f0411c8f2f18422edc2828b7518fa0a7c7d083db023911ae32287c10e6208e43778a530dca2fc41c592fb0ed631f43218c2116ae084468387130e42148436582bb073a11ac69a8283090e225c97496e10c6a18441938853119e218c47384a91aa619b48a04c1d9a8e34746ac8339183a356c61d8be9067e0d446838cf50e4a1b946ab87c1254130ee6ac8d1d1a8e30746ad83390a4e355c610c7c1255530761ac835317d233d40548c1d16dd2d8e1cf839d16c5307605784d71a692ff68ba8d3c97e30e2ca7d4bed86720e241c58be916e2356a393c27b198609fc68e837d1aae2c6c3938d46977f068c9b84bb79a9e1b843988cc31aae190452987c116ae4bec19d8d0696af1dac32182110e4218e423588e116ae0a0a5cac31705360fea5bbc39f07bd2dd60e68cf496cf0c3c1be83fa96c7341c1128ce082af032c0cb815693071b6c967478b89e214c2393c1b30f9a329235cd5bb0236203c42b467181ea307217fc2ff2bc90d1607a83448cd3488caf240c584920312323c97112ea07344c14555863638da084c1ad2451031615683b70f6e351411c83c5194a0ff493392d3036606b40ce82f91a9219a438f86b90de603146108ceb177e31845b38d0d0572077c1af95e51f4220ec3be828327220a1a062c6690e520ab41db87b71a8a499c9698ca5035a06746a481b311de0314084867110c1042638f871302fe14dc3c5810886ff007405841098d3e19040848b9517fa07345db4109821230fc1bf8b77068b02fc60e4109869a0d1467e40c58d720ab41db87b724ce35141fe82e10cd21ca4393871f0e261aec9698ca5035a06746a482e303662dd443086470a6e3524084817f17e2155413b8bed16962d8c7d08b53050603d460e90411eee03146234b63869a0d145b14bed987613545f64c3b987623c426a8c389877077c0f08c5097e3156c231841109952dd639486718ce619c4039933e8d730ab41db87b707fa0b8433486b90e521c9c6ae8ca503662dd4338807314e6118a5bac2ad076e1edc477926725a632940d981ad033a0ff46a482e10cd21ae439487271aba3424430853704ee35a45ba8c3b190a338c6aa8bf09abb19ac6a685cd0822120423186478c8e1a7a334c2ad0f6e0edc9698ca5035a5ddc3c8819d1a9219a41db87b71a8a4df411b4d5583ba23c26a4c72b108a484c3c8932f09fa007403992fe9a8b0c3c1be83fc9a771b4c1af932883e31bec0f882f69a6717cc21c4d2ba5c259c268dc67b03e21a0268ac6292739343e2bf85cb082a0082685c6190d0e19ea413c4b3096a209a67cd08f2331333eb94941a996309b4bdb4caf89ca045412097310a2132a639892f8994312b45ed4c918b125afa579caf3192132762b5941c99372cb459587a1160532663439546991f48743078847001a48ea633cd6f1ae21e846954c658d16551a631c2e305be05ea57bd7b30165228645082491142319422f8451003e2886bce807e933f093c57b48a198ca117c228801f1142091440e807a91433e2c6318f9b18ca3e3c00f924d10f223848a18f9d133e22841fd499f87620ecc99948a19142318c20a85a30dd21b9c632801d063202d2450cc631f36319400c801d18ce22847c68c8f0482279c1228f8b07f64dc41878317138a080476880b100de0182450cc6508be114400f88a11f16093c03d807f052a0db411b48a19f1e318c7cd924d10f223846338c6508ba007c00e8db11b5e08f48a189e71f3a0e0c1be836b2666260c0858a2104e600cc07a899f25c222840584c8f98ca322e22f801f1915319e6318c6699170ec463bc3b3046d318e126876108a201ec6328f8f08223e4422f8db11b5e318c634840129c60ab47688f930c9e0094236965098c711442098db11b5e318c1cd81d30b0631dc7cc4c6598ca3e4a636cc5f0ca131966328f8f004e106c43a8899082223cc7c84c659f1e31946d88daf0b06164c2c68f9b1f3231b434986951f3e3e2c1e98f8d1913317c12a839a98db3e3c2c98f9b0b06319422f84511b6236bc327864b18be31a47c68f9f07a631b263cc02528b931de7c784111f2211446d88daf18d23d1c7ce8f932f5a57ca639c43d149931c61b9823498cb31945168a3b18e24d3451b4c7198ca319e7cd85931f1d319663389dd18ca3e2c3b0823b1f193196633845f08a236c46d78c7118be1944345869518ca3e62638cc6708be114463894c318c531c6633845f08a2105400f84131b6236bc6388f990d2a193c2cc93c90d8931c6633801f277231962e784111f2210546328f9c98db091c7c54c6798da319a632c5c718c931b622e84510826115c6d88daf1d963e546368a2f18df) (ReplayFast.packedGroup 6 0x114403d824508a201e403d80590612432401f8097126e0f446d040c380b20c24864871b29c2428456580c3007d1c6e2088059237610545fe808f0eda1a5434591e5087a171c38d91ea8edb01645fe82530ec23ad475b845f08a2105400f84570c9e194437093a727921db25fec24d007e016418490c90ec23cbc20083d118692b2e228807b00f2538404b437b86f608d2421ca07068e286a1aac0592325030e5658f2e80b30c2402c803f01862f94a71884321623cfc7ea812506a9210e02c803f0186538c20888431fc63b8c012969b17f9210e02c803f0186538c20888431e9600945a18bfc908711cc02c803f0186538c129884317ca5a6c5fe80252a4e04947af8ef922d223ca5fec059007e030ca71825329c2104422f84510836160c3278695055610f44ef899f839626f2421c4110612117c22890bd1e1e2284012802b1086106c2c1943b0c9e438c34a953b21b9210e18484112d3642f2061c059007e11444cf80c286ab545482940c380b200fc421808f08be007c2088bfd0186461c79f8fd500620d52061cc5100b200fc421808f17fa3cbc22f801f0462095c1208f6f01864022628c059007e210c5fe845f003e08c414c89ee97fb0164122803e83fb008c0fe434397fa27741a18a0697fb0cf419d89d897d3061451a486588be2192421c05917f90d5611882572a9501661848059216231441848059082242f4236801f0916225490e8f9f006e210c6f5405997d209e4184805906aa1d84797840107a224dc61a8f2f06121174228801d0c8a01bc51f89790222045c1af9053233a281c82c81070d7e038c05696d7147a2564610c4d514610d56610827917d21a7c32b86a318fa3cba02cc41106aa0164aa691ce80b309e45f483550d3e195c3518c7d1e5e56ac5f4835504f21a8c34f865718fa3cbc236848b112a21f444e930708be114400f805918da2884642845d003a08e4037836b018a0a1c08582570692169c2f4958912f63fe40898f88990b114403d838300f101665f4835504f21a8c34f865718fa3cbc228805900f601e449c8389269a18044998941039a24ba02cc35504f20c2404a8ce1198626f402c895b030a1d3c6424cc388da122c44a921d1985338613c835506122fa4351846d0916225490e86010aea270c661c27f243e3216aa6900898fb09e4184833907a21004636ca2d254a18042f485fd146e26ec51c8a3d08475b6c4734355a90a0d542368be90916225443e830904f21d842008f2f07a228b449b845f08a201bc4ee8c6d147e194c1ae85830be6281ca2e92950152000451e895909aa108a636c93700de117c00f8c61824a5ea21aac30917d21d84292845d08a2115c2088e9f18c20d5409f8533094a009cb254c6188220c2413c84011e5e0f4449b91c5022e25e40378c35847627725f4cc3518c21d845f44c6186123e7c1848411217a11b422f84570916225490e92c9121a438a61ac309186a42c4628d54d21c130d65f48c21827a2fb6228959497d309e41848f2f08020f4451d430997da104461a83091fc6308401f8fef011a58247714309984200fc5f684110612173c046843d0436080c4de43098612308401f8c35004e31449e88be898a3308401f8bed061230d4aa68027011a31449e88f6e98a32fb40468c6d18c23142636cc21007e10447b5843d0402086c4de4c51986a009c5f6808d06123144610803f27a23dc2630cc35004e117c22884570d0e4b2443881f886133144610803f186a2fb422f8457082246ec8f291eb011a3d5c01293f1040247a4343830898a3308401f8acd08fe308401f8bed17d2243490e8895091602347ab4c3b804a26da61acc21007e10448c3919317da02347ea8f3f006e454c9aa4c2181222fb260ec45f08a209446364bfd807e1144a684bed88a249d25f4c451082250547a54bb7882210ec49c4b77882210e25baca3f142e0cec5144b6f948a2c5c4ad4b638dc2166a5abc4d109ae257a58dc413003a03a49ff4af792f2286c1a68a3e936f081cab449b3811e52d2070c0bf030a03824cac2e325ad242601e978e911313dc4ca4865803e08d2086c01d020e0ddc086484188ea00dc0a980850e4f526c9c246bf8a5602bc298466d97f2225a321c4df17b5182e05a8af701c516f697493570e6e5d6ca0342a9862e0aa4972459d8f361c54aab451787660a54254c1ad26e10b4e16996e0893b1c943b8446b85be0b8416e82e505c65602192ca030f42280218ec0392d790b5628b88888453127425b40cb81960f0c2a78177108a52cc2b84179819a032c2b14157817e0e843f2411dabce23e2050c0a100de2c6a050cc1d1a8e356468e811d1ab6028467a8d570f421b245f4830702f21c0c0ab8b6f09ae135469a8d3d0dd645d424d8c35136e21944278b711a0e0dc4797822905c650f42b284b6845308a4a828d4e82af173c36483130452353c374864102ae54142ce80ad12120dc435f8d35109e341c3218bed186908a6af585d118fa354c14f81e9045105e63d086c917d20c1c47d8903116e4a644d98c3502f22dbc0cd80ad1a6a142c3058d07044a33845bb82790e4e2c6c63e8059012905e63d0830712064a640c38b6307c1055e18980ad2a0a34d41b8850b0c16341a050cd591a3a04746ad87a1183a0c1c0bc8d59183a2fa408e8d5b1aae34743d086c9060e173c1928c35063a)))) (q (q (ReplayFast.packedGroup 6 0x94487c835505f20e6c20a84131a1a0c444eb8a3d140e27743cd835d148228d489e8393108a4a342a586e71ae931b62688a2e93af0f6c1e987a11a6a42ac89e8399119306a44a542f993a628fc18883db07a642ac89e894d18da0e62139c70b06aa0be413981e704a243e431580590c82232418f831115d6275c54b8a3f150a285c36683d30aee1f8a4ebc3550e161904464831f00b2275c51a8d358f4229e24ebc0590e160d5432088c9063e0c440f3825121f234d44eb4d8392d21e844ac4d35882a104c1e9873b147a281c8cb879b06be0d1c52089791436148c376928c93af079c125913c91930d5417c827303ce094487c862b00b2271c68689bb13a6271494a83d30aee1b3c4d787e38b2a23243f182ca8e170d5402c831b062e274438589d30f3627544eb80c5125d275e1aa83170636274402c870b13a61e6c4ea830f135e079c1cd89a906ba590489e97771ae11c2e3228d7713510d5613981e704a243e473e8e8100b21c2c62f913d07a634d43228d77135227744f483552e92499c8d389d70cba27d26bbc1e71cfa3a0462f913d04a208ec87c4d3580b2079c12890f91cfa3a0462f913d07a634d451d4d75945e35762688a309a6b0944671c45f003e3076b8f8d5d07f91c2e02c845f08a21c2c60e865118fa322c1288a0384960ff2385c2730e1634d450183552e4635c2501c70b1a6a079c12890f900b235d43398d77215636241e9913d1b06280c13e8ce29b071c2c69a8d750ce6079c12890f91aee360c8554d89947e360e0f3805908be007c00e8231046e092c9098845227a4ef439d91969aef01641ed89371a7a28b26bac70b1a6a09ccb91834899c7092c4f9470b83ce094487c8e7d1d0201646718d0d13761c2c1e986db191244f2671cce3138606cc4974d7188be007c12582309abb0ec411b4ce383ce094487c805921560f6c4dd840108060fa48774273882a104495f89cb04e6104467181e71cfa3a0402c8d710bc23222139c4150822172c17682e10b4e079c12890f900b244f41fe827299c7169c0f3825121f239f4740805918be362489e827387a635da0f3c251082a10442e7827319c635740f386450c7e36346ba8d830bae292c95f89bc9b1b10542088a8b150627c495f81cb13a1360e67181e70c8a09cc2e78251082a10446ba85d71b0636346cec66b0b8d363622889c70436017403d4d83819e01646c1879f1aee36244e38d8d06921a826c6c3172e45362620a84110df6172c62f8d8585c249b26c1c41508222a3c95f89d49aef10542088a39257e26ea6bac63f019e016420a841114fe1bec2e385cb0cd6317c17082ed150e0ff43cf8a3683cf357467182730b9e094402c8415082235d40fb8d770b8e172c337866b1b06352421e81e70bae2a143cd8a8683cf0bb41708059003e006454b8a990f3a28f453c84030366079a6c1c45f003e10442e7841504e6338c6ae8d751aee171c3378641046135de2088a8b0bae29fc6998a4a9aeb357467182730b9e094402c8d7115162bac54689c70f360c5c5478a7325ca06cc4a14d71882a10442e3841508224afc33589d113a61e6c4ea4d5d8b9e10542088d5d0b960b849574d6f93a61e744ea4d69950a07344e94d5d8b9e4a54671827314223574322928f13d207244e34d5d8b9e09cc02c8a8d1aba2a3c3ce92691471357613985cf082610445398c812c0e259452c84d314ce356e2a584c69aaf06c40584ce38b9e09cc20a84111512172c1708c1d1aad1c266718a9084e709cc2e7845f08a21c241398d579aae2a426acc31f1839355e38080589a0f1be438f936286ab5d24933834884e709442e78355043609cc6838cfd00ba25042e8894a9aa7117c22b82a9062e0fa43424cfd99fa2922683d26506ab09cc2e784111a0d09ce2e782731a120d5413985cf1a12105400e84110b421ba43738d531a9e10f46aac05b0169354e02c870113a1353e2ea8a4e9a7b104402e843c84e7094469e85cf082a168437386e90c82117c00f801d046209cc91580b49a93293c528879b14a534f62e78d3584a21a8268ec4111cce16a47464325864a27da686cbe913a50d561aa892e9a13105436d85a084a3094400f94e105325162683cd0708722922683c4110ba610e44de4cfd8ba2293a128c251048e3b3267aca911512338e2ea89ca983b117c22892b70e161b6c3254aeb95d62a325fec1c914112fa64dd87a113a12bae54587a114711dde5168a4f0f422942128c0590d2a1ddc1288aeb1839094622f845104a2194437b86f917d22a54548879f14752fa61b78bfc8eef1a5402c845f08ba115c5f482e505e21bdc37c8be31d1a2a5454887770f3e39e453b8a3b264a06841ff4ce185422522661c1cd142531f65498a910f4228ea5f4c69508be11445f4979e98db06a453d4be984f230d45f44c51952a1e7c5484c35922238aa5f4cbe917fb117c00f824704692fa634a845108261c9495e946695972a543ce8a928e37007c00c801d127d043622e810c86ab17544a5430997d22672061c3232ca90166184845d003a01648648eb71d6a1c6c1aa803f018601bc1248f2f08020f444bc8111022e41a48ec810b20b212d4b2740c388a201fc09e8355007e016406191e906124324797840107a208fc4ee435580b20d540618fef23d210448dd845f003e09141188257243e1db6b1287f48e37) (q (ReplayFast.packedGroup 6 0x69c03d46d785f2189c13985f993de0e6e0e48a12872f0be4128845f003e0e141cb831b18390e5e12882f9070a361413981f70c92105422b84110c0a0e5c2e695090766351450981cd15010e5e13981f70c92546c17c838504a2117c228841508ae00741db871f1a8a0ff416e831928aa4ff405a42f98dae092c36b839705f209cc0f3825100b2277413d89f71476033c4028e8118be0e6c51f8d09147a1e6c2fc8a40900b277451d845f003e08d440289a5839628da36bc451049a0be436b8a3b00b2117c00f8235100a194cba097a8900b105420985f10c7e166451e8a3f251a201236bc2f9072e09344ee81e7047644f2337c415082219bc6bf4397872e15dc1cb82f904e61b5c6ac8a3703962772487d63d0392072c50746d784a2384c70b8c5f0802115c228841508be5154671831b061e243a1cbc2511c2e384c0f390f908be007c20992bd072e19249e4439784a2079c87c859905f2016422f8415003e104c19e83970dae17c432088f19aea352236bc05905f2079c12890f9067a29341cbc25103ce43e4209859900b2117c22884150bee17cc3288a9115261e6c54a83b7251a35145128a13068e0954872433d945a0e5c2fb8c7c85f3079c1288059078a0be419e90f90dae16561cb85948daf0be42bbc24d07350e5e2f985f10eed0cf617c83c504e607dc1288059082a104c00c83d307b60a0419e8577212235dc36b88f10b324a341008eff072e31f42fb904300cd0e5e00c85f30c82019c1c980a9072d23c66fb8c888daf0f6c6fb83d321222b2c4eb8c8b0be232222bbc33d04e60a0417c80590aee2b2c4eb8c8b0bfa1b5a462ca7b0f3a29f236bca510f3a294a2bbc33d05f20f1402c845f08a215dc325859598fa17dc526457785f20cf4139868711e217c41cd85fd00b20f4c12885770dae29ea2bbc33d04e60be434388f10be2179c02c83cb07a609fc0f3862b134a27ec5398a712eee1b3c2bb872b0b2a287caf388c4934b0be419e82730d0e23c42f8839b0bfa01641e982510daf07dc00c89a500ca1b5a4d2c1f7003206bc03386d784961b5a478c05907b60f4c13f83c5082a1044192920f2eee524457587130e5614dc0ef88f11a6a1e844c8854b1296289c4d18a6b0352031c338898a91e32a5c4a68a2914f606a40cf81af131a2694478896a867b0164139827f05f20f14128833d18a20c942fc8c7c9b1334d453d4c5199024a54b0387e3803a02d22fcc6730d410cf602c827305020be400e89d719164a54b038c8101690be6139825100b20be42fc82c10dca1f8c62893630e3e1c946c4828121ca0cf4513879f145536264eb89f10c8a2a424ebc79f13ae27d2628ce1707a6392a3f1c45f003e0e2cbb145f984e6094402c85f90fc631446bb8c5f1c260f6c6fb4d779c2e0f6c6fd4c5183ee35da3f1c7e318be385c1008d948bf309cc0fb825100b217e462886d721ca0f6c8488d7781d20064046806098a30be4128805908be114420a84570e8e0f4c70b9455121f104c6378413003a104405a80b71a32069453c8a5509a2298a3f1ce130402364236bd0e504023c8a2fcce1307a63922139c90f04e60be636c86f708be114420a841308ae0074917946325ce0b74a2a84b7016909ce17c890f0bf209cc0f3862b08be114420a8413082231446bb9285241e0f0432786052a8a08945f886d714ee152c53484d1045e296a36bca831516289c50a857705f60cec36b87e29aef016413982f918a235dc6c489d10c02293a6c4c79f13aa18045294d7788be114432789d71521314617c890f00b218fc628890f0c9209cc2cc845f082a007c2098d75a51a08d217cc2f904e626ec51d8d6f8c0228b26acc645147526d618f922e845f1b8c117490f85f209cc02c89b5121e31f4300877699172a643ce8a96936b0be413980591a1a272c2fe89bc8bf30be413985f91376117c00f8231046e35c44da8645139526d602c8d6f2426272c34395868e3b1bdc22f8451082a115c39294552f4117e6139845f082a007c22b925f046e35c438e86f70bfe17e448794570e4a5e8238ecd7108be007c11b823105f209cc02c89b50e3a484cac3868714751c7651e8a410e3a28ea4dac27308be007c1188059136a275c54c8a910f3a191454b49d78f421e7c54d8645152926d66b8845f003e08dc22b92132b0e1a1c33f85ef1499264602c8d350f421e742db8a9892e3016451f8a3d0f3629042db8a34921f117c22885ff0bf2192a3c8c74721ca0f6c848474787a60f5484042f984a2117c00f82f9062e307413982f90e8e092c22f84510ca217d41cd474785f20c5c128845f003e322c1fe836f070a08d217cc2f91396191431f89a9138a189c0e789ae8e1709d4735435580c210ea17cc27304a201644e989cb0d0e0be44e8879b13aa270c1db87910f2a16dc389872b0a6e152c4c889b51382031c1aa831909aa254a1aac3b725ca0ff40bf81ab067219c44b842f984e609444e589d303ce18ac22f84510bce17c418d89c70ca627142bb86cf0b2a231c4878ce306360ce41c1836b12e226d438c87470a1638dc4df427386aa09cc38589d7078a0be24ebc05918fa35644e5470b84e60d540f3825121f239f4740805918be44f41e982f993960c5c51d427383ce094487c8e7d1d020164385827318be191489e8d7707a62772139c70b04e60e6c684805903ce) (ReplayFast.packedGroup 6 0x191c514c59513be01bc49c496f98a249942ca89bc867b0c7c32381e7067a1054293974714e10cf61908059067a2a143d08a811506180e5248595882217f421c433d80b2079c20281350b290c8609a81e700b2105419085a3080a1b8419e4321863e191c09a8a37064228fc2938a348643079c190807d026a18bc30189dc91930f0433990fe8c07191c09a806f126d0e260e68a06863f191c18f845f026a0e2460e8a3e871304d40f380590712101451b8cf90e6e01f451d438980b2079c5cb8135119228a451b8603137607340e583888c07180c51648c980b2079c5cb8731026a31f46b7813500b2079c3988c7d00fa2fa4464833d146d232631781cd071327741c48a0686ef0e246384321826a28ea18fc64700b2079c1908b9712de0e241bb831f12de01640f387a10e6204d463e88c925160a944a548c980b2079c3d08d3507b62324aa9431f83ce28a418f8c5f9502284c0e68c519396498c526498d882610446ad431f83ce28a402c807d0e6e0c7c4c68cf90bfa28240e689bc931b27144c685fd149126360f38019253e465c640820700c23cd218fc45f053e0c7c2ff82192e465e524b7c1e708be007c6288c5f063e25bc2ff9723046125be51489ef15022634317896f1425317e0f38a2918be272c4f781cb1501317e0f38a2900fa317c4c6862f121e271262fc1e7145226a4a31890e98a301643d08731026a117c00f8c7d0ed2322a190c45f0642191c60ec1e70ede0e3c00f837a86430c843238059152e1e7c54d813518fa117c00f87470ed31da4118497d8dd2168a3b4c45f003e5ddc39582348e8f01bc4a6460b94f631f41c4860b0e8e06a44a6460b87b60f543058fa08e8f42443a3860b854a2532190c76912fa182c19092af14a217f4549460b8826182c5f6c6dd096d182e00e860a94531054514497d8c8e079c20a898d12fa28a636d85a2931b117c00f8c7101c525f63b48a8513e6073c50b47698c8e079c22f801f0ede1b643b48725071e08d24b7c07d039e27ba323c64712ea25bca31898a8c8f007416480b112de262c64090430db626242ff864692df25bc09a897903ce01643d0879f131a26044c7955d0dc625f426b89510aea26040d7892a92df04d44bc805908ba1054209801d100a28a44c5879f1302263c4c485210df2485438f80cf12fa041c4b7875326c6484c372897712ea0cec8198fb509ae05244a8892b035e4242514c981026a25e4402915d12a214844be845d08a2104c208977b05c6132c269897e900b016422e8451003a263429987a11316224cbeb434989a629a2128ca91152a1e6c5494135826a201412881e700b21dbc5cb8a92826b0d2409a8251129220141a4801d035a02c4a3d830f05a120161a48251145220141a44a2986fa0e0c510c01d016206c453b434988be007c510823104a20d2414a894894430d241288ce094070eccbc04983803e4ee21a4c01d08020d2404b837d06d6260c9d884029307117c00f8c768693117c00f834908060ecc118434988020c3c18c845f003e0074bb9823484a3117c228801f04a20d241568401144209441a482ad04921002477c6730d3d0a5e151829686931144642807b05461002128c25103ce260c18d85e7100a0a8c5018c8511de5c7c1a4869e940709444c188050546179c18d81e708be115c062869f0d0a0924b8f4983930620124fbc6e3016d275e22f9630900b1144402498393ae00744c181a7035a189c058498383ce260c4eb87f30edd275e4c182a303ce016422f8451003e1a7c4eb8645018a19cc03c81212741275e22881b3035601e24c1c2a302fe079c03e805906fa0e0c1b583850d3e260c0d981a1129624ac4a68935126624b439b830101ea34ea4c1c36b070a117c00f864511e319cc11b46d781620c64972436f8a9e2112128c25106de0e5e151845f003e0a5e14b823086ff10542088d9c86df079c35182519292079c208825106de32941bf808d18e50dfe15086a286df117c00f881d04a21144969807e86972a043178a9285f30d2c540427380b2117c00f8231046a1724339836f06361912128cbed08be007cbe841e784a20be40f383b304e604241cb88f108060c3c1bf836d0dad23c60d397ce872f094417c81e7076609cc084801d2e3e4b4c18780b084e70e5c13981f71305079e17c825111e2079c208839723020be413981f708ba115c00e8fcf1306069c0ce81b3020e41348c688f3112a487447b92bb2719260e00c84112cbe59aa478cd7108011b5e22f801f049608d2322ca7914fa1e6c53d457786d208d21a2c99d1302287c1a28960872f15dc2cc83970be6190432286d700b2117c20a801f082623c22bbc6450aed1c76208843a8c8b0e5c17c82730c8a18fc313890e8daf0e5c067845f003e1bdc36b864518be1c7411a46d7872e0be44c186f7019e094422f8451003a194c36b93630dba1b7c4eb8097016d275e1cb82f90bfa275c0d98a4693af0e5c2fe89388daf0e5c17c898308be1144329825104960c6c22f845d11de38241fe439788be11441cb864b0b32194417c82510826275c51486d7257a0bc450146d794ee27dc20082d103621b5a514c62b0e1527de22f84510ca20dac1c1837d14ee117400e872f076e355c20149d788be114432882f904a2007418c830f0dae0e0c05846d794ee007496a80b0872f0e5c36b480580fe))) (q (ReplayFast.packedGroup 6 0x297c30080ad1a1a09a60e68a1684cf01641e281630eee058c02c83c518fa104469941638196058c52885f716ed058e06581631525072600e88931c6e076c97741638196058c2fe8a5082c7032c94a8a5124c635a450b41578bfa581a065c05902c6032c0ab8267118a29dcbbb86ab25b60722133c15702c6032c149826704d216543378a53131a5ddc35587130e56410c96d89bd148629244ad8a45143a292c18181df0da2030437a849305760e745da426984ce09a4540426780b21b6c821827d1596296c4b3898d0691055e0b180cb00b2055c133829305f60c9c565859514a50c9e22f8457082226341b785b7063e1c4c1bb83270bc209f433f437788ae2ddc2ca85ed2bfd0c9e32b8a4d137a290c5248a45143a19ac368849305763ee452542fba4c6294c18f86ab25b629320abc1630196055c133ca7724ca072613381c904fa29c2133ca770bfa291a0e4c9c3252a28320abc1630196055c93281630196055c133827d0b2a267c4e281c928c6283a149c4130dba076c40284b684fb17c468441578196016420a8413159627fc4d0898d073e29a437a826915024a5c36d89cb20864a3418181dd04fe259c512818505760d040ab880284d3293493189cb28c6330a133c163019616544bd81631452032a0edc4130a462fb20a7c4150822292c96189bc819701643d083c5131631f419080cb144e1cacbbb814f13e201bc4a5414f88be007caf840cb819601641e287a10e320d041bb8d83029e0bec0548a14829f01641348d8905760f14190839513460e840a794910a9629ac063832710a60a4c3ff414f84d20aec4d183a1078a10542088325129601bc4f8827d07ca214c42a8851105e219c1ee814f03b607842e68aea829f1ffc0a7826684d3268c1d08321078a31f432b866b0ce62bac19281e1129601bc4f8827d07ca20ac134437785760f1402c87a11b120c841ca80cb13460e8463e8305017e0ddc3ff83c1852619ac3398aeb03c20c92149c1db00b231f420a84110b9a2bac0f081df064a34341e0829304ed0e5602c8c7d082a104437986f515d629ac33585cd0a960bb43ca437780b21e8406589a306820e844299286819701641908d89078a31f41e189910a9e35343398aeb064a0f0c2a780590f420dbc51389910ce6335c20884cf1a9a358c5358195019601643d081e106820aec4b4830501821bb20b1c0590f420f1400e810f06b21ccc63e8d8906420cf40b180b112d251ec0598377030e289c1ce862f13460f0c2a78d4d072918be20980f50d72141425b4163821e01643998d8906420cf41e28c7d06b21e84208862f1346060c3a383a1015a58dc50a864714d60ae417d95e5144e1bd4063883b107a1cac42287e51026219cbbb853702c60f7412c83248e8f060c1ac810f003a02dc52e83770a16289c1ce80f50d711cce087801d0e66224ca3180b68e67043c00e97d6872b2bac1ca86f3021e01646c48321067a0f1463e83590f4210542098505096a4a3451382bb073a191c0568969060a061c35c80f5134626448ba867314d60c9406081e10ddb1ffc42992888c8f0d64087801d142a02c417d95e51076213c5b889a30c5f0f0c0cd8d66872b1bcc02c83211b120f1463e87a1082612dc93086eb1aa25ddc50a8a6b064a0ae417d95e5073e078441d87e5018e268c18fc3c32bf90a7e2698a44826b0c7c09a829f021e007405b889301610c7ea31813483cf26d451a4135853e043c09a805908be007c18f8c7d0c5e28f451f879b148228d419e81e70e565ddc294823083cf0a7c08781350c5e016418f8a3f147a28d43cd8a41067a079c63e807d0e6e1ccc39c845f003e0e544cb88f112e10e5650d810f08ba114407a83292066412442b83950a66203c08d8181015a2562317c1e700b204d418f8c7d053e043c22f8451003e3624190833d00fe01e4152869f0ce608dc294c24924250dde20a841324260b3c946433d88ba0074085836f020d0c8664587a10f3e2a6a18fc52903ce0ddc14f813500b20c7c190876e863f1b9400e810f08be007c19e8a350a4202cc18f93408c1706bc49b433d85821b94683801d021e26d429080b306260cf2294c29f021e04d402c801d016e1b8c2948521146a26d453b86f90e3e033c9b14529853e043c00e80b707271b8c20984b686ef1b9439283750ed50cf6168832188be007c18fc38b04690a7e18f8647053e0c840a080e286430a7c190831f0c8e04d40f3805908be007c19e87a10f3e0ddc63e860b0ed22a6a1bbc0590a4e0e341c9433d853e0c8418f864703ce01641bb833d0a4e0e4e37292a313690dde22f801f06ed0cf602c813518fa0c846c4864708be007c4a581a900de1e4414c8230853f0c8418f8647026a079c02c841508260cf42c1896f0a5231f46c4807d0a461bb41c98a97142a322c317928d13e20734686845f003e0a7a1c9c96f067a160c2948647063e01641908d890a461bb409a8c7d082a104c3d0879f142e2a6c9468c1d0e8e0e4a14fc29f119208da60ec1cd039e274c60e89f28a5325bc323831f0a4e14a45f44c1d853e04e43c84be994aa29e426b84d112c22c5c53149b594fa1e7c53c496f863e191c4b785270db22fa44da92db138526d64da89ca97d325bc323831f0a4e283419e496f92de29442ca8a9292df0cf44b78be9198528360e68a0c97d3079c03e833d0c5e) (q (ReplayFast.packedGroup 6 0x2ec0bc8a9912da269c0d583b50806072463141778342046c05580bb02f2069454c896d134e0ed40d5899502ee07262a684d514dd06ae156894e834b058c0d080ab0176006420882a9034a099c0b49518834b0ab4030843d125a1a3c2db40f5830203d401941a182c6104421d81a112ce058c02d8948834306840bc8a95131a5b0a0d1c4d512cd068608d8a908337117c00f8195854208c20b1ca4d023602ac05d805902c60aa46a44163815602ec0b189bd12720ab406292e513be0c3c5fe4169a5ca0b8433995f482c7046c6a48058823702ac05d81790636046c2ca8a5325ca0ab449c411b81560c6c05d817902360ffc1db8a94823702ac18d80bb02f2117c00f870d0d562a541db81eb19622df2084c90f138a26bc0e789a88157058c06580bb146a02ac2b940bf82b600ca055c0cb147a28d405f8a0706020ae40bc8a410a96153c51889970212286c38c8347015613544ac4109818e032c51e86ef00b231f40bc8a41082a104c395928d077a5ddc32b866b064a2bac1d581e105b62344ab284d1146e1b9c51740ab819605e45208a3d146a152c518854f021202ac63641098196265c51e80bf140e0c04369837712f102fe0bc80cb148210542099463147a28d405f897902124a340b48a31032a153c4cb811b030225640568c6c832b032c0bc8a410176518c51a80bf067a06540ba8996832b104c20a817901962904084928d0176518c51e8a35017e25e422e8451028a046c0c08959015a14cc2b84169882610540bc80cb148204249469463147a28d405f89790822152c267920b132e046c0c089588213032c05d9463146a02fc22e84510dd62ce205fc0cb02f229040578a2f147a26346ae40bb819602fc51a80bf019602ec0e4817914822634518860b145e134c4ac40bf817602fc0d581c9003a06c405940bf82f202fc1db8a7c817f02fc05d831b07fa04240b480bb06d602fc0bc845f003e08dc125871111de294a0b4c0bb017e09f40bc845f003e08d412881dd13ea28640e78a86821302fc05d831b07fa117c00f8109046a0db422f801f0aee2882084c0bf01760c6c1fe83831a8a288205fc179072e2a541f380bb063602fc3918b7c817f117c4c1828b1af605e41cb8a9507da02ec22e801f0032115c00e8411242621141de816924ae4ee408382a10536068c0308a4d0bda10f205dc109017606540ef8179017e1c6a0cac2ad036629da05dc10900b2077c37781790196105463e8a41146a066c4ac830d034a286c15d81a112e206541e1854f063e195c339866b0d1e1a2c19e817d0d560c94575859b01760e940f08a3705b62344ab241a18196077c51a819b12b206840d2c17901962904422854b1841066e0ef80cb146a05e4520810902fe117c00f819b034a0cf408d921319620ef2084c1df02f2032c0848a41146a0b7c422854b14621354305895885bf032c0848a3505be067c49b42df819604240ef8a35034305fc08d81a9126d046e065899714361c644bc8af7065203d44298857107e203c08d850b145e06844ac80ad140e0c04af241a1874e0aec0bc80cb1482016463e83c1087d042602c81df02fe05e422e801f0032007416f810f017e191453b893f076e03140ce810913ca2674083896106c2099c50f82bb0e320e9c5b8834510a614dc21f88611a9a19cc53981e113f502fe16f810f02fe117400e81a1036606c40838949125a253c49480bf04ce24d205fc0bf076e252415d8719069a0e9c194867110a614dc21f88611a9a19cc4a181e112610b7e16f81ab036624aa16fc01f003200744c081a7127d0a5e2fa86410809099e0ee921284a30ec4187836907f9077e0658a3d03be29e20eec45f003e1cac1b59777046105e606580590eea099c322825102f21e6c51e829703ba077e0d9894a83bb01643cd832703ba0ec400e840108060db49d841dd80b21e6c50a87150de2117c22e801f003a289c1d48327080221941c1898b021607744e8831707d208da0eec995068e1b4c17e81df1402077416f8403076a268c1bbc3292b82214a16fc2b905be0c644b495e510761df41bb87e483bf0bf41a382b9076619bc1f48a8b0632077c4b495e51076213c3f2832906ef03044d18a6b0a9a05da14bc267019601640bc879b147a1dd4128864508be007c187829707d20c8411b4327855a252a190c30f07620da41ff4297861e01643cd845f003e05fc0d081b10356268c4b4898b017e0c8451383b106d20a5c1fe43218e2a104c208834d0ce214dc29f84c714d505e602c82670eea19140658a3f152e0c841938a5f02f2135c4b5417988ba115c0d8805702f215ca193c267019628fc02c877504a20c9c156894c864f1dd402c826704a2033c0658a3f06421bac1a48645061e0c9c201434988be117417883b115650c9e0d9894c8643099c02c877504a20c8419386011a910c9e02c82670eea0c9a190c26700b21dd4190832796ee3522190c9d3142e0c840e68a848643099c02c877504a217cc6a442ed85da0b8415683038366100a133d46304ce29dc0b1917918bd0bee5098a81039a272a133c27d0c06058c38882668527291c0e48a4284cf058c93485ff137a518c0e68a0882c7032c51d85951459032e02c80cb0eea1e741908acb0b2a2942065c0cb153601640b18d89078a2a5c1338a850eee26345368c7d08221354268843912d6) (ReplayFast.packedGroup 6 0x182154c01d055205dc24e822f01650e4e3008d3c871b10541f442a985521f041c986e50a4e0e3422f801f07860b0422f845118d2193c1729504872713a42938177093a00741c980b48a9b0184208843908760174302454b93ee4d8a1c2c6f70db24d8a1a7c38519490aa6154806086870d0c50d834f1409148e20a97468a3b0ab4969451780de018219dc33b12ea0cfc502433b86a20cec4bb44e982ee133e00e842d893a02c21d3c177082210b41d382eb05ba4b3424e89930d86148416f449d80c2124e208843e885b05dc0308411085a10fe02d843a885b007437c871f06aa02d2212d3ab05050ffe09597ce87fb145c11843f38f9a0bba1f5c9e312aa134c4f0424b85ce092a18bc31715562e521f2c99d0a7e298a1e0c12528410e3e22e845701aa1562181c0610606032a1aac41508260f92155d20f04610a461488230855306a4aea4293a74a49bcb39419b833601820cac2950329066e14a819b00c105de5238a4d02ee26f40a7838f149e0a4c3cc87cd0f821ed45168a5114a61c5415585f503bb0a7c15481dd13f10a4e0bb89bd071e293c0678059012e29441498a2d0f3e294c68386e306a90e3e3e39264853f025c3cc86c9082a104c48b88b7053e290c37384b724ee1414315874083bb0e8c38a80970f3201842098411289a07743bd42ab87461c5418380970f321bfc03084130822292467e83a911f2232c96e8c1f289a1dec4fc81dd8a6e195c26381dd148a14fc4cc42938f82105420892c300c20aac0d984010aea354c3b3869e82ef01841498a4f078209e41c783eb14a21f0402c83f3145a06cc200838502ed0fce3cf827f14a64a144fc43eb8526293c52484130822025c3cc87cd0f6a57ac5168a5311f209fc46592dd13f2513433785371496131cb848d86871f0e3c52880970d921e643e687b5145a294c13f82810e2a0e8c4fc89df0cde190452583450baa2824af483530c3623e4b5b92dd0c1e1dea1e0c293149e0c2c00f8019003a0f041c78a51012e1f343da8a2d14a60fac2b0835507db104c37386b087d70e8c38a80970f321b2420a835907be21a443388fd116e1c0c2ce87430b9e290c3159276871f1b841c743c18526293c52483c107d608bc52843eb8616007c00c801d012e1e643e687b52bd628b45298903039a0e8c94c8a0907be02bc1ac856087830a4c527835594860a7e26884d716dd0a4e20984110f8e0a4c04b8a5122ba48bc4ad82e309960a7a030c94906aa01841e0893880c3018438d43c19292104421c80190876018c58b83c087d318fc2f9859a86331054208831887cb0b0437286c4869f0d3c4ed43dd81aa0e4c16d43c3893a08d21e0c94b1276134449e438f882a18fc2d1437b871e0dea1dec23f15f10ea636585d10e050bc617282f107f50186030822f882608ba1d3c6e31a0d0e960fb841502121b842d1863f0bf10d3620a8411069a171a1aac59512710a8e54a80ab8cba2a22032ca830baa29fa030c0ab054600645db8065129201843e383550bfa0c544e18a0d14e10186030894a86db10442f48438815b1044349843880c31c6c1518019176e018458b80ab00ca252420887cd1a6610e42e7836d126e02ac4a6830b054600645db8061129224f44a080ad039a24ac0548932815b0d643cc86c90e0623ec45b87b5129e167426a893b12522c74056893287430e84212807c874316342c9912a872f27442e889c4872b104c37584b686ef117c22896de86db0a8c49741b1836248a21b0c38308be1144328840484e709cc5ba43558db6006403280610bee16921a6c45f0032115c00e84111a36343c33d434993de0d745094345882a25f219ec9dd06a62762139c27310850ca637b86f90fa10c9e0d18a68863f0c7c54843259506258c26a8a64863f2a242e88a8085470a8c4a4431983d217bc2e5430d949e135452242fd94aa258426b8a7885b7298c16d8a5485df1f243db82ed81aa0b7e4b082df14c5035622e841308ae104426384cb01aa157a16fc4d514f10b6e269896085470a8ca6f42bb99fa292a154c65d2acd0a8e3008938853743cc2c991128517104c20893928197032c04b8a3e82f3025c0bc8a9a84fb0d2c4f7427386a60d04502426787d60fca125c3b7069107d609d8c9c83d711d4b5241df8f9a0bb20eec291206d073e3e2864c839304cc61a40418906010204bc731012d054615f81508357052466f41a588f24c620d0c45322a905de3e6851c82d311548a64163822644ea08dc56510dd04362be82ee818b11ec27440bb88165c32055c94d012f02ac0628a77012e0ab438d4097812e016408d80c514ee191405580bb08be007c200810d04e60ef411a410d818a1c6a04bc0ab00b2046c0628645076e29dc05d801d0546025c6a286d6818b068405580bb018a0c641f48163082210b400c801f087217a40fa843b00b615cc2098d19019e05e44a786f9076e153c06c82f6818b068405580bb02f2007406281ab080204341909772821b05e405d80ab02ee03144b681a1035621942008145012e0dac086898f01ea28aa062c177028a058c0d080ab017606942008169012e03141b5810d125224d407a892a82d302ec05581a102c606940b489d6834b0aa400c8411039d05de0b181a1015602ec00c841102ee069415481c9039f0ab41aa41c9867a10040b4836d2a3106960d0811b0156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3487e40cb80b2032c8554133acf600ca065c059149a04d434690af214a1a6484088a100b2104479590a2816f0a8c4ff40ab8e964d8a04bc1a315210166139809700b2065406580ab0faa06e405b819b0e0a114422f81330c960ca420984111d564d8c3c184c705b6105402c8097019602dc0cd87050826065405587d5251a06e4228845f0266192c194845d08ae12dc35f917102f20842055c0ab037202dc02c80970196066c38286ff08a2117c09981950c96104c22b84110f620a2c25284b70aca15ac0bb85ed0cf622340ef8489112e225444c8873243a229420c84d9000202147ef84bf1ff9077e20881de851709cc0ca8967032a296c26982ee81570654055828b016e016404b80cb03361c14228845d0826296c9c584b681570a2c05b8059012e032c0cd8705032a104c20880ab098e159425b8a5a81570a9c02c80970196066c3d8845d08ae051425c8563037202dc228845f02660654325841102ee17b433d82a10a7e471c8fe91dd1ffa02aca9e42a1832a2a52145c28b05420bbe02c8097019606e4228845f026606543258413082212b415384c70aca47048ea88ed1fe90a9e0ca8a6885430a2c25281b9016e016404b80cb03361c14228845f02660654325832908ba104c20887d50a5612b475e93630f06131c534428b832a05dc24e84d312cd09ce24e81768373065409996ba8337065402c80970196066c3e841a9ab721a120cac0b7032a17f40bb4195882205dc21c806102ee0e4c099805908ba11442098411032a06e4139849d098e06a42b7853300de0fac15083250516072c4df428b96ae134c53541a980b2025c0658061035215ac14542a192ba25a4268895e851705dc2088b1b087509ce0ca8be8837306545f481b90a6e065402c809701961a64349868d0b9e1ed42b28273095a04f41458491112e2254439921d05423e8488f88d922390a86208924d238247dc4868ff48517475cb9c91d48373065402c8097019601840bb801d0372531c1f442738266016404b80cb0f32297c5178a5714ba29843678269860e1c0c489944c8373016404b80cb0ad209a422e841308ae10442ad8d19037109a6030828b032e0b7a125c48b178e55ba0cac177093a104c00e8195096e4984a3d806108be007c037813d078106560bb8411093a129402c809701961a4c3468133082606543e9856b0aca131c446832508225c9c2c981dfa18a47748db8cf71fd5065602c80970196117422887b5271504ce05b81330be605da099c0b7032a04cc0cdc059012e032c0bb87d9152212744c68326832b02dc02c8097019604cc3e84179812e016413940b7882210e40bb4097816e077c04b817702f2127417741418dce117c20a86b2816f01640bc8177016e00740cd842d08be016405b817903be025c0a087cf076e018400f8517103a007c28b8061034e117cbce8061082212a41b492cd05bd05060bc80b700b2018422f845d08a2007c20986dd0636092c25b85310282069c0ca83fa83bf01640bc8a7a8363104c2088557098d066e22e8451015f02bc298839482f302dc02c8413082226c40bb849d03620e540cd8a9712d61354536898d098e15940bc419b816e26c40bb80590822018421c843b00ba066c54880b702ee104c20881b1072a025c2b284c700b2018421c843b00ba066c24e8326836301640bb841100c210e421d805d0336284c02c80b7136205dc2088061087210ec02e819b036209a40ef82a1069109a654880970f32104421c85cf1639077e02c80b7136205dc2088061087601740d8849d03660ce41af835d06d24b340ef8061131601bc4f841df84d213544a881df12a509a64e0897f03bf07341f6832483631044030843908760174549819b80c206cc15687cd03be17cc4ca809702f22a14599826913a502de02c82a7076e0c0c0cd80b70f7206c44c6809714da2a5c26a896a816f0c0c17e819b054e0edc030845f003e00740d684a907060f0c2bb80b6878701840d6819b08be0a9c1db84a90706007cbce4383803a2d9c1c180b686070a9c02c806108be007c0ca87b3012e0c6c1db830314f50ece2028108874f29eca968980870f018422f8451055a0a8432842a7854e05dc03081b3033612741c383b30553007405a82a927050e1e02c8179054e01841c387cd13ae0e360378988870f05dc24e801d021e02ca153c17700c2124c15382fc86d30b8c9cb42a780b2007405a86f708be117416086df26c61cbc1b482a68553007498d42a7803a5e920f3c41508220c7c95f82f882af10545b141338bee05da02cc061003a10440bb83a7055204cc153805903ce29dc2fe8157087a4a546aa4385882a17dc2cd42a785520a9c53b437b85861c941c242a78786117c00f837b02ee0f0c030845f003e0a9c1f4806f02425ea2032c0650bae174c54542ed8dc20e32153c1770552018402d87bb07b904ce09983c300c2069c0bb805d054e0252099c0610786069c1c3813304f210043df82a9074e05dc04a806100b60bb2099c3c3070e01840d38133033610041788c6900de13a22b0cef51eb63c2c2768ede89d3148c313810887d30184208843d0d3202521e1c177003a0f0c24e83e90dee02c41aa874b28c50fa61548177093a0f761d382ec878705dc0308411087e0aa41d383dc855305dc00e849d045e02cc28b82a887170e2caf043938726) (q (ReplayFast.packedGroup 6 0x10440cd86510be610f402d80a50dce02d2032c5cf080a01920eec05d043506e626780ca8363117c22886e30dce192a0bcc4110872032a040c0cb0822020469980810c56053c02c81350f322a444f78345142605e43848523163a2a4c509806106be0e320bcc0cb0bf610120bbc49d0169040e38e80ca8103077406584110876016409a81030d1a0aec14f8065029e10440408fa121e20a440bb81df043a225439f921d10fa43d40bc90811f4609cc9b3902082f3016420890f10196018402d81350ad63e8c65182de8103032c030805b0206016409a868d02f20a7c315814f08220204134860f05a206c40dc82ef0cc61dd43e982ed147e08741e882c285df016420888eb11d21ff444e953f22f624347e442ed8e7e1044065806100b6016417683d105de077c44a921d05fa3e3c48690a285fb023403042ef80b204d48c4856b21490bb602c8411147a25646df828709aa45ec7e497d3106106e602c813502061a34134814f053e1e64723828303be087444e8895260e23a41638fb48363032c1c98179053e016409a865d04c206e43da81b105da1cfc7da42ed93a609fc51f41b184ae016409a845f003e104c00e84110fa60b7c0d884c711423f2c11b93bd24250b4602c83f3026909a6065806100b6040c02c81350d1a0e4c8c881df112a487416883f304d10b462088059230a487c7e941038576032c1c9829f00ca18ac0a785a700b210448c090f90206463434e80810cae122c1348895243a487c7e742bb8196018420882d1011e10f20bcc065029e1cc415d827903ba0a4410e817885a3053c2d38059026a018434c89ef053a181215dc29f00ca169c02c813508be115c15d82d1227a4504346867b0f5a29da168c2bb0e620a7c032862b029e169c0658059026a1e6420882d103ba0e4c3d587c302ee09a40408dbf09160f341e38897113a4ba498386350c720a1430988e71196234447c891b07521dec54c42d180b204d422f8457231a39bc8c8868d0cf61e0433f89ef0f5e08941aa8ac914750aee398829f00ca053c0658059026a01840ee80cf07261f0c10e829105060aec4d489dd04020f4479982c3811a429215dc28300c201bc15d80591cde007416187250a950b0e19d8a3707124a0a15dc01d0dca0b441728313015602ca0eec5a703b90a9e0658d3d00c102ae02c813508261b8c05584b685471b0c5f442a180b2117c22b8be31d1909a603282a104d22742150c059026a1e641508a37084626ea150c1e100b204d43cc827f060e27141d496d911c90a7e06585a703ba0e4c22f8451003e09240848c7100fd0a4602c8135231a1a6487941df80b21044a9f848b08da4612081c059026a1edc03082ad078a18ac22f84570822460434e918d21f21a142368257020506e64ea827f1481053e2d380cb00c2117c228801f0472053c0cd81b903be0d2c1c98231046a0a6403f828b06e60422145c2411765077e02c807d03bb153406541b9829e019411c819b0b4e016409a8415082606e40ee860503be3a14744874d042208e402c806108be007c11d829121f5077e11c845f003e08f40ef82c30469077e030823908be007c14881de85034f241aa41dd829e08e40cd80650372032c02c8135019e0e4c03e87ab0f861a640ee81df050226920efc059026a10542098e170e9a09047d041dd829e019402c81350f3227144e889d513761b2c18383a30e06240c94c8241047a0f7a032c5a701960c7c0328393072d06e602c8135082a104c7408e7d234a1d34120913c8337016409a845f08a218ac329864f0e161a243498c691a3a3a020a7c2390196016409a845f08a2066c0dc819b029e016409a875d0e92032c176823908263b345ae92bd05ca57841d241b9815a19420cdc1a3029e0d141cd414f829e066c0d1d34d0195066e0658061139617ec69e414f829e08e40658059026a117c22881570ca2272c2fd8e7d1d0231a20cac059026a1d747248e4b18d1055e0658059015a04d20a7c2390196016409a814f015a173c766414f8b9e1012065ca4d00b204d40ca8a4d082a10440cd92c30196173c15d814f0c7e055a0a7c19b149a07dc06585cf082a104496182bb149e077c529814f00b204d43cc8a510e2a291c3e681dd1459066e0cd80cb0b9e293402c81350f3210444de8a4f1a9e175c5258a490cde0dfc92089f914a6195c34483ad02ae294438a829f2aa9066e5268059026a06563e38a46819706e4145819b019601642098411098e06540d184130822131c5228a4d00b204d434c868d111a122c44a82a1097e43c20caca4d00b204d452387c10f8e1ed40ca42a180b2293409a869300fa24943cc8407148e1f043e387b50f9a29445278a53145a1b2429c83a307a2566469b419b837201640cd428b8372032c282817f0ade291a139c05900c2117c22e801f003a3e8c90f938d04ae0514a7c426984fe28f20cac7cd00b204d43cc819483bf293402c81df026906c620984110362346418489608373293402c81350372077e3da8a46837314dc5268059026a1e641c787c10f8e1f340caca5314a2293c51686c904d1032e065819500b204d42b48a468337462c2098411098e066a0d1d7092301066e02c84112e1245ea0cac0cb149a016409a8061032a12e452387c7035e0c344ad41958822104cb83417980b204d434c8691234d05de02c813521f2) (ReplayFast.packedGroup 6 0x7a42f29292821300dc897410399da06140c18b4a81ab04fc065d52709ee02b205bc73f195d02d69e9924c815f0f540888bce815b006404e8107299e05ec9eb8836815754741ba812e814b1e743cf8b3e812f093c04a4081aa2644a2032c01903da07cc010406180324e7c89f879280b311b4656401f8816137c9e7401da8e608c200cc0190196016409a845f08a2104c208801d003e1f1c21c85f70c96019429b84c700c25b148c1406180ca016409a8019003e1f1c22f87b108ae032c20884390bda19ec2038061097e46148bd8927152a14e4b42406580b204d400c801f0f8e032c20884390e0a1f2c24e841312ce01940ed84b70aca15ac8548a3b030e2622032c06500b204d400c801f0f8e032c24e896709a6296a032c059026a006400f87c708be032c208843908a200742fb864b0e3a0184052918e80c3016409a8019003e1f1c22f87b108ae032c20884390bda19ec38285f7003a1bdc22e841304fa018426582eb26c61cbc11280b7230a3f4c476919080c3006400f8059026a1f1c534401f8032032c0bc85fd14ed007600c80cb00b204d4030845f08ae1ea43df87bb0db2007432a801f0bda19ec03282c105ce0ba474580b702120a3413b40658032032c02c81350f7a1ea406a86f700c21044055843f05b5007e02c813500321ef43d480d50db21bdc00f870f05b60b74055401f8196018402d8442803b006436c837b0dee032c02c8135070a1d240ca864906aa0d0a00cc0cb08be1144208801f003a0064032864b0bc610e2032c019003e016409a841508221a2434985c68033007400c801f0196016409a8065015a1f62032c01f0196016409a80ad00ca032c24e89651516006400e8059026a1f444c684d514cd0076032801d14e6019400e8a8b003e016409a862b045e1c2c52c8c690dfa1344533401d803e016409a862b0df61c2c6344019803e016409a80190f8a1d6c00e86fb0101007602c813500321ebc00f875b0f8a1f0c030801d052a02dc15182a118d1007602c813500321ebc0328a8f003e1d743ad87c5003a02061518c68803b0164030845d08ae1bf499082f11cf206741f24019803e032c02c813500c2117c228838701021edc3258097015e02d400c81dd19e90066040845108be007c02c81350f6e192c04b80af076e1be41c384150032007420885c71a1e1e041749363036206e40818060816b0204228845f003e016409a87b70c96025c05783b70f721be41c3806108ba10542088e7d016a171c3c09363036214ac8cb83a70207069c1b08bbf055102d600f8059026a02043db8097076e0e1c0328061082a104c5468a11016a0ce41af83470952261451181a7251a06c415440b580ca2a2c02c81350f32007c04087b7012e284474c88fb107a0c0454686c9059502be00f862b00ca032c02c81350f32105420985cf0b32178c9468a8b151a28445118719068e186a040c0cb093a007c02c81350102025c3498178812f0c3c22f84510ca20df41bb4081803e016409a845f08a200743f181790d26192c3e783ed0161007e065801f06da016400f806100ca104404089e9054a025c87890f308da122c44a887d2b123e8a04bc065003e016409a80970f9a29ca04bc0651516025c54686c900c2007c04089e9054a032c1c989c700b204d43cc8a3904fe27f405782250ce6288c34e8341073a173c08e95e8815f019451c8a8d1516032c1c989c70616016409a879908222a3c1d1849d12ca02bc0c3835907c221a469988fd2bd629fa057c06113d201bc4c24097803e019402c81350f8229ca040c0cb0726271c0d181cb14fd007e03280cb003e0c64544401f8102019406580af0102025c02c845f082a115c2088605016a09f48c1801f13ae35fc8988fd0803f117c20a801f08220aaa05ac0970102546c00f845f0502025c0844081812e016409a841508220a9c20282f9010202d474083b304fa171c1a6878106a902d60328a88812f032c208843900c20194081805d012e0bec057c5e31511025e04b8411019610ec032841100b245ec09a806108be023404790a521e63f24ac48cf7110e462c3fe81a5121a464204bc34501960184208854d08761bec02d806f011a019405780b508da025a05ac0590822428c5488967131213540c08a691c8a268204bc489112a21f404b8420815f0b0422e845117d202ac05740a5882201648c1813500c2117c046808f215a43ec7e8803719ee311c8d081a52355020602c81e723490196065805900c2117c22b84110b4e020405280b500fa460c03291a5231e05041a2860500ba0a741888f3b21f6085c018935503ca1fac33f88992b8d05060a780b50102016403e89ee816b02d405280cb08be114420a8141033619442f986e90b410506030806f290902d605282c100b204d405a875d18d20b94af040b5814a02040a785a700b201f403291a513de0d145f88604814b020402c813500c2117c20a801f082606e405280b51d0a3a243a6806f18c102d605281410372169c02c813500c2117c22b875b0eaa1d740ab82a318d2341c5f18e8d0fae02d405b4141819600741178176816b069c14a82f0814b06e4030806f0102053c02c81350f3227c44ec89f30d9a029403e80651d322c744808339067a231c05a92c113cd02d6030845f003e00740a083fd016902960658059026a018422f8451003a))) (q (ReplayFast.packedGroup 6 0x68c04a87610266071415341a58c4a06920e2c2730492149409e807f089e0366312803708e6122caa5889504ae487443e935f04624e34ac48b9d065a006c0e081450b4e12e416680d90d0a1be417b41338ec20714099821d217259ec85d90a30812598cb4380328267598c7c88f9d1f36102c2458133112907ce191935e8347068c0f997412116420c23696292101068e0f982bd045e068a131d15f21a908be1178273054e098c16082c30e7e0ef4239848b057e225c9748b650c710b0e23990ad25e24362160c5cf04c60afe32b84730916225490e938d10fa2e740639589243e09641d5889725d20ef407982bf0e7e18e447288d3102e457c0b042bfad6242b2131d0912a9a08420d1c1c5034642ec13190928347068c10ec8f3112a4874486821c8347598c7c68f9d03463e6a0fcc02703f10af6ba081f2838b598c0e290b485774e6cacd42ab8d1a0692154d59b0543242c44a41f383e600cc15090831f16421c7d0803709ca04541409089025200fc14f8625034a1a34aa5825700b2169cb46429f8c320a7a094c73b02510a8610b822f05420a9e85182a3aa9a42e2150c033053a324c84890ad0e7e139413ecaa911e509ce7c78269aa9a3e6a117d0a72a9a433a10bc1f3045e428c7c88473042d08be11782690066139430c846904fa0934a42810f04e60a4414e90ab11e6080c44a8177121642c4854829f8d12069214ec46d2d610a4600c824d006e11b420584690066149434394370b060a346fd8291215212145c68629052b13e495e429189ca01b4a298bf90fe90a36236802728b90a060ad874e84fb00cc272846904724c14087823b04e711b430c9091004e4bc484d868718a509a623696b11f1d08be853846d08d2093401392f1219a5944a1b41f3806607cc1174263872242e2117c22f21064234843908b08165f1c479422facc601b411790bb2146424c85a90b908121394a98422f80da102c0e281dd09ca0874a9886611f350876857954d21bd07ce0199485021e07cc843908109ca53b20f9d66303e6428c10bd6b1216907ceb3181c500661394a42810f03e653b479590ae83e753b47c741ef877e4b2c13b41e18e5a08d20eecf8d0cc2427a0edc80927d507167ca866121a105e62c5820302f1069e00c861908d2523c783848f112e21cc0929305004e4bc420c841b1e1212942c18687269659dc58c83130715068eb9496e4829f137cafc8510825f1a4ca2540f78c3e2e3a060c46d00961222009c1dd15e2004c0d180c1029d012e0118031081622540978895009621f43798bea8183008c23680c11f2a55c47c740c18cae455c23681db214e37e46fa81e0809309047ca8abd1f1d004e0d1802303ba053c018846d0816004c28296eb03de4ac4a9f8e511caa52347078897112a22640e381fb040a1bcc90e887d0fd612c402480c11f1e01acaa5938d017604bc3ed8265092e03dc29d871709dd0266127851a8027068c01181dd029e00c4236840b034e0714a9f8e511caa52347078897112a22643678587038e07ec10286f310fa1fac25880490182004c0f9809900d6552c05d812f04ca125c9134099881604ca009c0312a7e22643f5804908da225443e84b10182487470786f3112e102c39f8e051f2a01acaa5938d0176004c13284bd01ee02620e2d15708da43447058e0d03c23e720d3c023006211b4205824103de183ca9f948d1c1e225c44a889903f608140e581c50de64ba490e887d0fd618c42588049018207cc099806b2a964e3405d8013025e099424b80f70a761c5c0d384ee82673e54b64813283e7425c6f881a71f1907be13c8e0b1c1a06547ce41b18b4e580a0d1c1a315e207720d3c06b004611b42058897112a487443e921f271a2fac258948d04c6196413280c7040a212c48e821c8347085c011814f034e42b486c8e410346106a0d3c217004607740a7846d04a611a40d88c650c321a2c0d381ef0911069e7cc81a71f1d06c6011814f08da06c40f9822f1ca655c4855422f8046436c4db90ae83e73e647298f9c83c31224025c06b004600c4236840b112e225444c921d10fa1fac90f938d17d612c402581e10756031c10287ff103e205446a85b10af2212cac784e502c107be00c8031112a226496481f30fd6116424286750e3e012c0fb81ee842f053c0ee802311e6523444b889510e6085c347846d243a07dc11793ed215a094c2348c990c323e3c90f81f32592095c38f848503df0ac43d781ee845f429c867945d04a611a47e2421d8ffe1394bf3421788da23cc44a921d112e21cc7078045043a085c11793ed215908be236840b08d21a5462b94670066160c03684e528ba212c7c78659243d087685390cf28ba11a4bd14217a7da42ba0f9c031243a21f46f5970117d5076e011846d03b507b6278952a83cf025493541dd83ba053cb7c908083bf0f4c14441ddac16053a0edc59328b906e60118cf28363434472990cc834f58e40d1d3d32559066e873848e82af1cfc31a88db2e51053e0a781570cae09e40118dff1bfa3e44239802b105906560158473004620b20a7d0bb032a053c85c4195ae06428a0a7c1571f22094c0a790a2830b0254567415782ae420a0bcc639000a0d4c144417789220f4c99541578402008c91b8f90829f00948bb95272169050600c809d004104d64538834825f0af415f87da823b) (q (ReplayFast.packedGroup 6 0x2bbc0a2836086e759ec108435d864a11b4b588fd0864b0bc4009835d064a47ccb4e91968677189424282a306750d9eb3d8bb0865b05249db4325865a0c9401b875f2d3a465487a808f29a6091422784530567084c01b846d2a96122c44a825711ee0acc34c8574864b5534192967b02124122192d54d064a124401b875f2a9a465427e8895243a0d9a1b6c48508da122c44a92c92dda23da192d1392092324c192432d806e1d7c8f788f3112a48749b3832d27190d767fa969d1f950d262b78b2885e3004c17893b51ece5a7479c43018b26101421e8b1085e3004c18082f106ba4ed41a48f3a86cf547c9c64349802600dc8978eeb069254fc44b967b25d20d64791434980260d247888037225e3bac79e868f0c4a0914136967b1e46090439f83671f7a3cdcbc294dd19b50d9e3b78cd4869300dc8978eeb08da0d221b0d145209d0d760098301276a3b5a1acc2412dc50d56b3d834d85165b8c7d0434b8e7e4ce21a4d4a5068b59ec79142f186020bc4009432daca641ba193c90d04c230a218ec76f2ead0c2e9eb814086030c040094303829a303a180c29d11e6225c43996d1249a3d6a12acff52a9a3ea20c9c19329c609540c9801306020a749da8f388603004c18193b506010c0e34a84692f220a32180ced709da315c77542558326538c009825505e34ed479a425580260954b68874f0292315c7784255ada23b6a0fcc75f23d9064e0fc819305e2004c12a84691f9e33dc276919f0582413212ac61908da1a1c244889504aa3e8c67b92c9090a43da12ac46d0912227c4118895112e4d5c2928255060237240a283032e820c6467b830a86333de44408fcc86071a1c2348619090a0b04a328281259213ec27c8303257a511212ac46d0912225c9ab868708d2186412a97cf286e3264087812b0b32165c3988751065a0cecb0e830b89da412a180c6870c323ed467b830085e3064c0fc801308d243d43b091391f960c9c67b8c93058246520c9c1f905e2004c236848903260c2cba09020861745a47d141938ec211b4244889f1046225443e921d113a4c1c44b8807063a3cac7da811707a257640c9974126ae0c2c26996891ef10c2e20584210cb20bb47bc42f186321242177c4690c3e49120fcc46d2d620bbc00981f911e6225490e830a83f311a4479889710e607e2177c76108da5ac400982ef11e6225490e8fa926ce5d0481342ef91e6225c439802708362274983885b05de3cacba082f085df3fdc01b874f0ebe0bbc8f84343961e15d43498b14867b0f443b9433b890a2f8c91f8280865b11b42058f7900da139433684888653045c1b3961c864f21048ca82c120920c969b381490e4d0c7e2769020863b3f4c483974120a10c6644a921d233643d44868fca862759ec775430dac163cd2185c4691fe600dc3af936723da0b0483643098d0e1864a1b834f0c950c0e181851109ba139414084852c3a3e02181c11719290c065e292c885fb045c0898ee885f70254a2742f9acee58549a542f18b0611a47dd8f7f0c3e09341e895bd022221ac32942ef828a0524a91907085db01b447a42eb890a0a8a174c2570b4e43a2173c14504ae458a00cc01906390b9600c8d1485bf006462a42dd803220da16dc01913550b4600c97aa858700645c64055803201520f1c01903c50b0600c948e857f00649a342bd8032521a15dc0190e410a9e00c9540854700643144291803248e2140c01908c5008600c8020803b09b400e41dd8032372a099c5a7284d0126abd8416802704a49358129026622ec009813304e6004c0998049048a504c136862529a6445c227921326a61a14347857e834f1a44a9b40498252004c0998049034e428c85d812929c25c0c85c41a79176069a0e2c3ef2161069ea7081a703ba424485681c5215d07760ee8273848a26ca0eed4e1034e5a7401984e50d5a12b415d41a7a14e4344b8190ce8347092403b4133834604a4b674049825204cc45d94e11f3601247c641339f1609cc094944e802704a40098f011da23bfc782969d1e161d8477e8eff02663c3423981a700664bc408a82911e1104ce7958efb050253840ee8f0a825304cc57880130266023c78081291dfe5a743b08f0a850301acb3d803309ca1d8478580bb2b9104a6099808f00263c0477e81291e165a7477f426991e6162cb9041dd9dfa071639f860f0482013c31a412988d204cc04780131e0a3c04768803708e63bfc0948f0d2a763c2434a9467004e5942094ced118ae2f94019810f09ca0a040948f07053e3c3a099c1dd2102077484181330d4e07120eec1332b56077210ed30711d20b1a0eec1dd0266428c10e82a30032119c3129541216e3e44239824d290a575c087803312164922131cd61183108760ee90a32176087485c822f809e450a10ec6a70265077600c813308ce077410e822f0c4a55048af90a8845f006409981dd043a08bc23386252a825534131422f845e00646e590a9212208ec1268e9b2bae1004858803302ea0f4c0ad8c0a845f00646e5846d08ce0934a4295d7021e00cc978802708da23cca2e88950b06242ca1b90d2843b04cc0ee8f8f04d2006430c8dcb08da4bc40138f990d0e3e34a2e8583289610047cf83d30ae634920eec1dd0d4e08720eec46d03ba3e747c786a7077a4ac47cd4133834604cc84190810ec20716b4e908a8267) (ReplayFast.packedGroup 6 0x18c0a282570b4e005401c803b036a1a1459980b083ff11b4b1481fe84ab112c1de41ff84aa107c2e780af074e5054229808d08da396c2458897112a4d5c44883c11f6a3f3439f84df03fe14440a28115182e3de21e0d279077f3de413e8fb484ab18ac12a8fca874f107c2e780af026250641df83a7083e173c05780bb07820304b4e8f10818302ec20f85cf015e05fc06043c1806e11b4245954b112e227444a82571152487443e9589173a169cb05954d271a0514312823d07820f0e8af8f36878312149fa86851e7e1dd439b87a309a216f21dfc3a7077e3b4c23696131f450efeb05954d1dad0ef625696dc874f0c34b4e90f4861b553418640c18cae173c03580c084fb13949a742658e7e5d6c9b9416189f60a0205dc41f0b9e02bc236816104ca02eca0a846923ee505423496b1235502ee132816101760e947b64265883e173c05781312832107c2e780af04ca5054234827d02c211b4b5890fb1e563f42132c1610176099213ec161083e173c057827d282a11a488e8f2b1fe909f60b080bb074a3d6a132c3a51dbe3cac78e416182c2107c2e793f3015d058620f85cf015e02ec0b082652d3a0e9c2368f3d21fa03a4046848b112e2254974921d1cb64e348a081450e7e4dcca37844b04fa41421d3cfd32a9a3ec2132d11f2a9a466a0b0c41f0b9e02bc098941901760e9c20f85cf015e0ef4307846d2a7e2274474974b112a21f490e889710e6102cae5817f00d600dcaa5890d271a56245ce891d109612f41328145018e05842d684dd09c6205460b8dd7204212b4431858f082d0ef620f85cf015e0ef4b818fa2877b54fc44b92e92dca553476b8fb50753023472d43a7874e54fc44a921d121a0ea205dc41f0b9e02bc098941901750ece5cb919c874f5c0c7e540bb8b9e0e9c05d83b32c165f7487e43b3adf2466a05dc40b083e02bc1d995cb2a7e225490e889710e60ef41df806b271a5c0c05d81452042137460b43bfa7da3e8a1dec40b2b9654fc44a921d112e4ba4307846d26e624341de967b2c263de21ded6131f690ecea9f83b322a23f2a1d9d53f112a48749fb83a9ae0643d213ec11504f90e9e1d283a7083e173c057813107525064236911d2c2643ea1d4d53f112a48744868fd12fba3fd21d3c3a523565f748fb43a5883e173c1d1d5a1015d0e7613d8cd8873740bca919126872f12b420b43959dbe1d3c0a295230ac10d161a28eea8633045c9bc428d8e7e31741a540d988d24662057c0d900260c640578389051a33dcacd8895243a4d9c06a904a851b0e24057801308da122444a88911f9a07ac081c0d51ef102be00980af006e1d7c1c4969d020647ec3a7916719c9040e01b875f24d604fca9380d502ea0a343a7858302923eccafd86190d0e5b447798be5020502beb4e80ae86fb1214278932108ce0a9c311813f104e4272057c013004e0e2405788f3112e21cc20c84a520b2400c7c18ffb0ec222047df40afada20df406a802724d604fca93809502ea02bc24795af112a160c44883950c321a1c3b08103a896040a1cac1eb1f090c2630c9448820715cc1ae8ca5184a345c02d8102815f04fc93584671ffa3e0414686190d0e1d842c18bb128960c242b980af20010df6935813f011e0df21c9c467071f13c415f438d86ba57b40c7438988ce0e1e31282a686fb02545f28ede86330364009837d2d3a0e1c18c8505006e1d7c035860f08da102ca9382392b365a14be08897113a22542c3859125d223a490e887d2dc25d2c9b3938d173a1c5c0a284bd271e222c6ef888e86c308e428d828a86335a741c3801308ce04fca9382390922225c97496e10e620d84bc18fd525a2035418c438780265a741c38cf72b36468c44a84f1243a4d9c9c6951f20a10e1eb4e8fd286fb03641be8387071246ac5788f2b21f50e261be801307123cacb68838b0e9e05140a4926b271e023c816438b806e1d7c7b184f10e9e05140a495211de90e2601b875f23fa13c43a781450292548483e43878d4e03621c2d6d100250e0e200837f86ba345a1bec0130d4e0dec7e88467004e3b7c4798897112a21cc4488419094a4164935813f2a4e3e1404781eb1ffa13c429682490aca084434f8ca506ba04445ea437ba76a004a1aec33d007e0f547d0432585c20b42178c63d15e5064e34a82ee81b3064c06c42b78e6e072cbb041cf84821cfc08b863681b30d7419282f108da004c06c969d039e413415b90f902560dd489e42b7a94a0aceb3d913c839f04247e740d986ba004c19282f1056e0364a2f81cf2cf60acc236837584821cfc244889726ae4ba49f342b3856e3e84047803729a6091422784530ebe0acc1b341cf80260adc01b912f2042084c1b6903304821cfc04781ce86db023c45d40d9806e004c2368f2b294a1d7ca2f80d906ce59ec27e91410c4a0db206cc01308da00dc3af94a51e5644bc292903320a2412c09e8249090a036215bc37506f65a747d18213056d04ae047812a856f023c1bb833904821cfc0e7d62d048a2b8456d876f039e1f0415b437bad3a11b42058fa31ef2023c1099687177a3f4a1bac46d294a55341ba8377acf63ed21bad54d047a11b4246889726ae2254a52840b1ef2044cb6484e52e9a3f4c7da8fd5027a09243468ba686c35bcc7da435d80260c941ae945f06c104ae127812b00ed0d8601b8cf709da)))) (q (q (ReplayFast.packedGroup 6 0x3eaa094c0bb018e042414f915f02510a7e488804b2786549c11c813f08ce159c979837d0e62394487e4129821202ec02593c321ed0426b7c80ae818f012c09f846729aa02bc063810900b202ec87d4109883e0e12063c0af0176016402593c3205a43ec02580bb00b24f0c7d780c71f824492063d3c31f5e32f41fc40af8176012c93580af011e04247d18109009649ac057808f083e031c00980bb0e9e05248104109ad3a04a2057c129018e02bc0844133827e49ac23394d88213107c0098eeb02123b5a057c0590096549c935841f012a0a9405785cf0b1210f42028d4a8253107c063801301760164025926b0252023c81681091f5d04a602c804b07163b7a063c0bb00964f1c9e18f1101760164b4e8f1c8177582c236848b113a4c1c44b882525d2107c02580590176031c09480af0b9e04ca094d3c71dad031e094839908da122c44a921d083e21f4ac486f3173a4e3406380372a96096412e804b2a4e08e4057846d091622743ef9307112e2094974829e8733012c05d80372a960984236848b112a48749c6814510fa2e7425c93c707320f0a14fc179053d0e669e08f3c825302ec02c804b083e04a400980af0573080cad581b9042104a69e38f3a8183159c1be40bb88da48d4025841f08da4bc405793c72a9a01642338edf1e563db431282a722be3d8a02cc6a7009702ec09480c10096016415c808f1176538c7e88fb5048a101428f82e984822b7215cd1571dad06e69c895bc8253016402580c1017604a40dc4269847a2c4a0dccfa311e6225c44e92e9104a4c1c099cfd10a3e08f41018639051205e40028731078a3ed412482c9027a0e62094c059009603043b0846908da107c094941500263e8c7da82b9091104a67d181b91dad016602580c101763f3a025c13302520164025803701820ba4a9d80bb080a33e48cd91571e6a023c45d8b3122721a4412083b304d10ba6099812900b2012c060841f01b2543c00994d5024a41bc9b387f70fd64ab4a698f5a8267012c02c8129018202ec09942b98406227410bd3072b7904ce8cc8e7121ea33e4479874f047a23b4a9e8897113a031c1d5826904b24ba441293070fbe05e415c412980b2012c060841f08d204cc5f294e129c6543c092812908da085a146c26d222e484c33e42179e6a41240118149040e03aa0ffc2032b7904ce02c804b018243d43b09139083e080ca4297410262085c82495bd22b64d9a02cc04b018202ec8cb404b83fe012c09980c10176016417488f3112e4ba49ab8059011e22ec20f93f3002613b42c5828d072f09cc81942e983fe00dc025953b0266030420f807d23560ba4098812500260c1e276904e85d3023c03c844f08aa448214fc58b057209a202cc0372a76107c14f88f30e9e23b4a9e8059112e22740a280c707561bd412b85a70b564d5c9748825260e1f7c17480130ebe13b42c5828d060e08e411e828b2abe4082183c58b0c7218cc30682b921fa5a3487b42b984060a2400285dd060e0ae433442e9880a04c4074808d036e06d4408858b16610a7e01b953b083e01f48d588f32a7a016444a82570b4e48749c686252d1a4b248d0844f02a6505400941ff83fe00dc060841f27e6004c3af8aef09da4ed40a28f372a463baa0ffc0bb0436012c06081ff22ae3c420ffc04b0266030405d841f040656d421e8f3b080a5692025c0bb083e02bc0258131011a03a420f8e5b03fd012e20f80af0262506420f80af0266030405d90f908da012c2458895113248743f5890d2b3e3da2025c17f08da457c245865700d62254025921d10fa3d8490f82e92b1104ce0608397006e04cca9d876108d20304236841f29c6505400984890ebe2bbc276889d112a051498388a9243a21f490f958904ae169c1d18fa10736186487b8485053e1a141ae803f0eea3ab21d1c0372a761d8410195bd17620e8cba09040874711a41609032872f11a420f829d17ca5384a878125025213b49da8eea853b521409882fa8267107c1d140c181825aa4099841f060202ba060d6a901820a7405d91f3072b553488d40c1883e04cc234941501810c06098962c83ff10e484c4133ad3a0c0420f81ff015e04cc4058f5a8603107c0ff80af026611b4244889710e60c04186c589072d0c06236841f015e004c244965d1dbe0e5401b875f1ec507fe09980bb083e10f40ff8301074a202c78b830d1eb50c060ff81330176107c8f983a701220c021d3c0bb03fe04cc8f9830d22350e9604884050b1a2c420ffd6a9026204cc05d841f087a07fc04888bb06022abc108811520f202749b79003028a1d3a0ffc133017611b4b098f1b2a9a3d9a099d5a1083e0306b5480ae8177107c2e780af018250542348455089e023409980bb02620e940ff8fd0874b107c2e780af018250542348455089e023409980bb026207fc14e8ff483ff0ef4ae840c1883e173c05793f3083e173c0578131290a030414e81331eb6582c88e40c1883e173c0578131290a0e940ff813301823cea1d2c3a5026646620ffc8f3026622643f5841f0b9e02bc09894851f5e48cc76f41338176107c2e780af026211b431583a701d202340ff868f1176084c98b93bf002a00a46b5947b0162168c07184890c0a04cc44a41ff883e173c05783a7282a1154227808d026202ec23681ff24920ef6074921d10fa4b249c6921f2b12) (q (ReplayFast.packedGroup 6 0x774afd888929c643dc7d0902102220e6424841d988e642ac84090912152080c11d80bf249e095c126942103b230140e092c51b850a8600e956328a20a941509197060613b48264303aac6538c87c846907fe0b048cf913d02a6045c9c293591136566a150c76128a20074152861908d20f8c26e94e30606324c2398491112e227444a8807260e487418f81ff02920a8407c41ff83fe40ca18fc31f21e90e6644f8823112a054c485818f20660f448104303a9c6514400e82a508d218641f1848306050e3623981530a850c0e23482c10922227444a889f260e4874448882305522ec40ff90f6855311cc26e81532b4e151412b87752a121a241c642a5aac642ac3b094e30552429c84090910476080cacd889d260e0a1409a8257054a42c2154c3030066324c15490a886070ffc84894e32102080c11d817721621a24126944f1982017462742a1801250d2148c48f02220a82123d45f25e2433200ed451003a091c1488fd72166538c88083032bf6077414191b30476054c12683992bae05d2181c4690c320f0400e94e3220245ec181833b8ec20a0a181d1b1216646cc0a981171b92206c9ab91b12c4646ca148c24728a20074009846929c60cec7d282911fb60934a428c99021e0f947ec95fb2bae149c7db8f7b02ea08ec18143e588d2093464c87312c3a22d441187612e823edcb4c8f7a8523004c7e3802708d218640ee82911fb23dec1f0c11315e90f7e0378b7e86775144234862b04ea091c343824d05de32642c185990b2e0cec398801329c600741f083e5290a04fc01383df22ee46f21f2d485021e09348bf815307ca1d8489a43e584760f449c2881b1032216c90e836500b2569a1f0d0f1220a0f7e01395ae87bb340c2434247a8a2091c00e91b508d2538c1268761003a440410190b3050608ec1e883dd03ba3a6c2b9840119690f7600e90b322020a0c1e88e911d1e3f5c8d88135237606848d9856f07bd091e1239451002600741ee8fa51fba080c248889d260e56f43b08fb687bf32d40a9891f181d0f76a288013048e0074234824d00f652141ee8761021e09342348013003a0f7c11d8491112a227c90e88232e8240d40a494a92b4d0f7e00983df03ba3a6c200835d0ae632d21efc0130c5609d400e83df05820f840d0840106ba15d465a43e19d2a13b46f243df8ade332c344851d06ba32d21eec24d2a4e5d041e642478d1609b4123911728b215fc0e192570cfa1214b1a943f108a1d542d043cda20613b481143c784ae0a921d9c20327a907ce0f980fe80b3095c02c43ab822a1394256850e874b11bc2398fda874722fc48b95668737225c9ab975e8343186424281a10501078e0f1821885630b3410c401d803a1d8415883a329c6315c1d1841f01e10ac61d1841f29020484078428da71a02fc025839b2181047623c8037074903be07793ba81e31a2c1368247051a445c909935301e25e1c491811d05610e8ead082fb0d4e0ecc0258619074643cc2348761004e50541419085022e12b4a789429221e13741d543a38d4e0074343861908d21d84a0a83a3024a0b045b09305015a140427f8d05257a2c6463782f8874711a400e861907460f06242828109f20f021e1d4ed1f910e8e02586a708d250543b082830766012c126817507863df41d18f92878715bc025823b07864184860816323150f0e05f8c0e87831a1c30c848517c611a45af824d05d64af4a1b43bd877a079a1ccc39929090ef609c948487330934a278e9b25a60e6460540bf82a602fa08fc09d023e51d21d9c29d00963f9400e84691d421a1ca0a90bf2e820bbc82f85970b324d9c19d87f72ea247421d5c48505010e9e95e82ee84cf099c0da403188d2543a00ec0310c3211a4129943b18ca1b8400e439b806e012ca4b936720c100c6018839b0096444487983a718763c521d3c04b073643cc8888031006e012c2349415210a58e4438921d292e4d9c88782c120490e960a481da8737107c21c827900961d84141824d0736086c103823b18910e6e0258761049a11a420f8439260a513c046974107361a247a382ef01ee1d54a39439b850609e49698399047632ca018c62b00610e2e3b093fc83bf390c28186af0b4104d61e9873b0e02077c09a87a68063012c7f5838b0d1611a430c82530c9e160ca71803087170e2c1cd43a391023f9a1cdd5a100963e9c3b082831f260f447e48fe904065044b1c439987360a0a103c20707323d421cdc35d2e2642121ccc20704063c521c5c04b07163fac02594e31fd23f242c680308717012c7f5804b1f4e1d8411d8282840f080410391108063012c7f48fc91db200c41038025284a106a184c4650d120c221c2c589095a53ba0b0c61d02c106ee25784a7117d01960328d0e80c306ec030867a856f0adcbb4437b889e4d4a173c5b1084d0a9630c89cc853f00dc90e887d010e0b9c9c64129a67a48ca084c03b04ed031e31585cf21d102ee2bf828c815f129405395608157121415f862503c1016619181d88097012c09f846729aa012c057938f028a02ec23680590912225490e938d1f450166b4e805880874e3c82c809d09ee549c09f926b08ce4f1c0b28197033e02c405593d727ba0084170804280b3012c057938f028a02ec02c874f1f5d02be05780c7083e0dea063c0c7015e00c405d804b2786042414f81292e56) (ReplayFast.packedGroup 6 0x56ac5d8826907a24edc0a480d520e90b1e14684a30692079cab182c72a9a468a255c239047e146c5d844a3851a012c8e38493aa9a45fa1a4c349051a128c24944a784c25cca163c23d2a7e5f0444b889d112a164c974930711d23f3473a82c72dc1128e21b9690892f57641b94349812a0d22249c013074a012c8de91c71fb652945d884ed2cf6415a19fc3672095087610e82d2862f10dc58a428da3ba0c5c8c5833f051a443c9e38496851b0cfc0f3833f2316443c7f390c123ba0a348ef82612286238c41c95ab2bb22ec2146d56323160cfc8ee91b31fce4934438921d01aa0a3219fd10f23164774249833f092f54047a7433fa3a2462c204808d092e3f9c8ef847f221e09840358ae51cb62ec411f96e52a622b7c4719657044a20e40908afd050e0cfc55a44979fce462c887956323a2023411e86251cb62ec439f91b3095a49346b9887110ee112c96492510a26113c0879488892747447f390c123ba462c256924d02c621dc83092512cf64f7c5d84317a21e47748ed849723163f9c2c28f4f278e462c8ee91db0b12443c8608493176208fc1e88405040634b466883171919029e24180a7057d127621787fd0589125e8e88497221d124e249910e892f47748ed918b0b1212b420b887911c25c741418493a3ba476c8c5858908c7101422fc23d0492334222ec47f29ad115e0a48cf1092111462389612887f04b4982443dacf60f02209c89d112a23a44488412887710041ae8d24885b012c87844279e7a3f4cada91a68847468c7e98f3d16e6414208ec1130239108613c828a81570af4055430588ca18520f0c46103c1038618280e0882b13e425143a588da0e9206cc46701b1104e23d8664882301ac6474407804e357a1fec0172d190fce00b946a87df1e645cb42c580d60b1216ece411e4105f616e817c87db350c68b879f1a8d0e76b51839d18d50fae00990b287d344047d283cd21050f968ac8540878302fcbcd8f92877b0ef47e690a90292412a1dec0bf1f1e05347bc4357988631043cd8c3e86a72d1c5e68bd6814b2c340528b0b16110d0663394e71ada1e74693431f8dfa598215dc2bb06a60d1c68042bb99d60d0467741dd95d22aec1a0835315cd068690592b481772d145c184d7171500765f38ba106ae2f2200bc761003a093418f80bb003a005c1de82790392077200bc761002e0682024c4ad0091005e5af8016834306841e041df805611f4a2392f7010d06863b08279039211a4241825318ca0aeca1d946103420cec0ef41dd88d2518424181dd0c321a2c1298c6517c63a6ca2a85c12fbd0e9e0128b2e802f0e9c00b439bacf641120d0c4690c32121414082eb0d16094c5f181a081e30e6c24740bb867603c4129868b01764ee21e3c02b0ebd0cee129830882bb43b40ae401788d2518424186190b760cec685801724262b021d3c46928c213fc28084830c321a1c5f183a68783007414e431f88d24c1473b807a8343068418f433b890616ec68584350e522e4a18fc64f254e59a2184c12526090b0625282f885534fb49e99354854303fc004808a852311bc92c41ff8eea560c2a241d988e648744488bbb2b4d066e08a890a82bf066cacf415d8812008c015806b091e53fc44b889902ba057c43987eb17ea106ca2384ab040a07ec0e39094826b066c925401d8d4e076400e956328a207fc09a94e305223f948e9910d04065d04160905f02921d84141823b05510a460ec945105420a44160c10f2f9e1092154d6392e8621c4005800f243a486474142a183fe07641ff8283022e0a46234801d0c320f8c26e94ed026b07fc0ec801d2ac6186423494e307c643cc8c68fc9231213741018291208e0cec0899563231a080c11d83d10542462c09a8083078e464a150c113029211f41cc96988523538c879846907fe0b04141918b022e08ec1e88153031e4cd441041ff83b20074a288619217e4294013846907c613742569485021e50a20ecc01d2ac6514430c846929c60f8c0ec81ff05222224afd81dd02ea0aa410b8fad1f063efc7fd823b029a0934a428519181d085e15080270b1a50b410195af10f2085c5d842a99f32334c7cb429183fe076400e861908d20f8c26e956328a20a441548ff3004e0c247c18113293d0c26ab180270c3211a41f184dd07fe3efc08b949e85535a540ec42a199a63eaa148cf95004e5bea0ffc1d9003a538cab1945108e60a8444495fb03ba05d415481ff19ca0a44184831e8733206c40c8807243a564a18fc1dd1112558c83995fb17622db4b474309804e0774ad7858306120c0e1ae840106050a46444902b22460a447d043038ae63092154d451003a0a840ec97af2ac6222401981dd21a6282caf6890a85430764a71801d2ac6514415081ff004e0aa48bb911b20da0524acd889f0ec2208c461938522c10aa6acd82a108d20b0400e956303fe0c0c8f683ff0c320f8ca718483112a227c90e889110460aa2181d45f03b10a8623981d9003a558ca2881ff2d6243320ffc47325e2076600e945103b2538cab18fcf1f1e3e8c0dcc20303721d847da41d9803a186423483e329c6558ca2882a1111257ec0ee84f502ea07640ff90f9209a44f48cf8ce5054b044448588192d1d07fe30c846907c657ec444847309ba0a940ff81490922225c44a8807243a50d400495ed01f107fe9c881fe854b))) (q (ReplayFast.packedGroup 6 0x146e20890af294a13b4287d1412cf641420ffc46f002607fca52913489f718340ec44d7880a11bc26b8f8f0a3e529411e850f19a1135e2478897104a225420284df08de104426b84fb0c4a120c0ec81530ade0b746b244fba15e469c26cc75f047a136226bc48f112e2094025846f002607fca52875f084213ea160c21b080a0b02132ce5b1f6a123c44b935704fa12ac91e8f7882bf015c26f80af087a123c44b889d25d24c1c0af826509ae143428cced7047a0804142825726023f4c1ac85178a2e143e1248fb48a1b012c7e344d78436101416082010a3e3232132c04b09be02344a389452d0a099423dcfc7084f558c7e94265811a251c4a296451cb611ea0afc0af00ae123c44c87eb009610f4132842700ae123c44a84df08de1044448921d02be0f94a078f3c87cb137c237862525fa16ec24182570cf637ac3ba802907c9109eacf8f3082bf123c44a84df08de104490e821b084e1014312815f09060b04100802b191a321c4e480871372095c316868109621eb464b44b1ab6a46a2160c4c71e71057e025815f1e6109960468e5b09be123c44a808d128e26e423d8b41091e225c9749357112a012c89a873f0336099459e82c1208911ee594848f112e4d5c2028b310c5a2cf4baf876f0f7a2cec26b80e9154511de34180fe88c7120cb73443daa9a02ba0ffc01300960924b3d817503fe3dec11e814d182907fe0a9851a83bf1dbc59e40af815e07fc02b843d1f923ccc11e820128164644312802308c64bf412b81de88c73ccc7e4802b025304a48bd443d8436101428641ff83fe02bca808f4c83ff02bc0ff8329aa023b62173c73f194107fe0578329087a0a0c02b82e72cf6015c26f806b08fa53040ff845f80560aa20ffc47d09be3d5477786250b76120c256815b0cf607fc9d242e78b9e01ac92688712a020b9c7a0443d8692015a194c207043610142c98c8c815f015c057918909be08f419490a5087a117c8bd956323223f2423d860f225201ac98987f50506212c12489ec88bf46247e49361214910f68c490a5047a137c8c684050b1633442928da086534624046843d007a5d4c194443da2f63f248c483c389be03a444197d5028a51bc8234329811a08f48c684050b16131c6688e5b05061cfc6be8bf101d204c4bc98bfb022a411a057c057015e0ca47f2847d078642fc0a9823d0b2610f4231956323ae143c9759128887b42fc14183d11fca4edc13091d72ac61014622891f1a590ca60578057078610f41e1832909be01ac23e845f2ac608f4a6090c70ade054cb3d824902ea303a22fc3c3065210142c9845e86530a0c11f873f09623e4c1e8966d253a0ca423b83c089630a0c39f823f09be1024035847d097a54c486395630b26101486184c7040612c46688d7d29f601bcb458cfb06a22fea1e1c08d007a5d4c16340af80ae02bc7f29031236102be02b80af1fae0f0c1f58153097a0a0c1f5823d049259ec82a8175022604f45bd44b18b122cc493f8b3c8787023472d8283069312b49d288b1095502be02b834909be12c47c983c3022e044c05744b18a32148c141443d89be3e4c11e85930a4a0a0c124967b087a12c2292c34b26225c72291c2492cf605d41e0851b847a30521a4c057011a0d2228cc73f094300dc035847509410d2628c8349095a2c94a5f8b1e8a33396c01b894508ea0a0c39f84a19242007ca3686c0893f127c250810a8a2f27b44f596848a1f450c8eb44ef89de1042286c4c72319140e02591c08a0300ac100826907ad13ee000800b26d6452a0bcc23f02f113be482853d085d13a6101858b2fc11366101858b001600040ea44cf8c1e5912265d70f0421087e10f8796898f162cad944bd82a659b2258c175182912ae26f873f0a1911de06d82c926f50ebe06d945a85cf224443e921d097e11d426f960108ee15042a186130c220ebc3bd89191db2233c01b921f04b20b9a1a4c4bf1fad0a3611c823f0a360a0a057c2832cf63df202bc28d015e015c89291231f560d2487b438185162af21a4c4732d3d015e057828d00ae0d248fd91a109623d8a1a4c057015e0a341a482030701015e1468057015e12ac0468405058e2cc425bc58b233d015e057828d00ae12aa258c025165e3ff2255d1fb23425ebc7fe418182925a3a02bc28d00ae06021c0c40504361af20c0d54d2151015e0578381080a162c5988d650ade15cc2558cd100de2fec1248bb107a234b41b4891f0f8a31146be818106be2de402b8cfa87030a340578349aa9a467a163c5932e4902be14680af224a00fc1638fab21ee0d24b819126869343dc239804b220a38bc48895631e320094ab89119026215ac015924d0b2621c41c0921d01b637ac04f825725fa18840b440af86920b1c14684b123fe46842b58ffd278e3d8c5a195cf17ea02bc8fe44b1851a0d2416393c7096255347e68f370056552c62382572602468a1a4c2c7051a0d248f791a11ffa11cc25b96131ec512de02591c7094702345a04349858e0a341a484a28963012c7a2950122fd128e25191952a023d62251c4a30922225c43993ed095f503c7e644a3aa9a3cda249d1770002311a1a4c08d062e012c249421d913a087444a42c7851a0b1c84483491e3243dcb598faa8693449402591052ac6449cb8190f6858f0a341a484a3058e079c7fe956308e63ff48fe826121aa) (q (ReplayFast.packedGroup 6 0x56ac02b80af003200848c7821100c242b41e880d50246413a030d1ad0096460c7e893c71e76141406c80a70a0246aa010c0610042079c0574123829a044409f8bd526622e22030c129015e119c01080190096048c0fa8f3f1faa461c11e806083eb119c0fa813904925672091c1290042006402580af08ce087c09181290042006402b80af0ad6012c23382d305b60e9cae7828d1ef10e9ea75842285b7029c16d42d38ad6012c76b8f311dd601ac05384eb03363cf2091d67b0252008400c804b015e119c091821f9e7e3f547979187047e0186258820100c2502c8d74123815e119c2b581230e6204a40108019009610841698351014e15ac27b813924d65484051819d043e110c30b435180960b6ea078fc685a7363c76b8f3105a6029c79e4129815e008400c805723263f247998129208e500c5b9412988ce13dc0fa8283047e3ccc7e4802b0402502c8c880a702510a36275806d033729d4b424197a08a59648c24021815e56ac010804b015e4f1c233801900ae10840cd8175077a065c60a806f17120a3416d83511f1e3ed40888f7886a34f1c237848d112a227c90e8823085e42bc828968f22810b6e312956309060f8c20284dd188a147c24781d911290a360099135022241120cdc0af278e03520cbc175077a2b1a010c0191f9200640578057033642940a9847d047a00840cb9563232209849db83d12e31065e8c684050b1603542514021a14a054c8bd938d0ff222f485281eb01aa411a00cc0af0032079c14683c1003200848048057015e04e476f82010ad60094237848b2e4e225c44e8899094a209498387eb2b6e4d54108826900160a245f9835103a1008600c80af03ce0a341e080190096015c057802108ce065c7b791cf2b9e01849024197851a015c05783c10032008402581971e5215ac0138da902723aac237972728ba12942c195610a5e13d427985c30b021b120cbcf291e9100860108f6f074e480a010c46708de065c01080252b9e2cbc053920080434bc47b3401987820a3402b80af004240249e38f9b19a6400c248889d113e4c1c411804b1fbe3aacad582112b7a5a640fb8f8500324cda11bc0d520f1008611b8057015e4f1c16d843701aa008216dc057015e0a341e093c7009611bc0098153010212243af8897112a002406a880711220b6c82d4237851a015c1e080af278e08da16dc4eb054a11dcb7f423788de065c978846f091a225486c823702a6120c06a90790c4a13ac0ec4237a1b20204900419780964bc48e64061890616ec3128060814715ac27b94cf271e06740cb94430e0e047a010c175017e30ba00cc437007a4f1c27b812d2bae4f5c01080192572028c484842b2eca116c37d85b9095259d411b8c6305b512a6ab183350666510436282150e0a1d5c5dc84a90fa1134e05f80848323134c0c843c1aa9a0a32194c14504950a360578057051a0ca4ad580d520ca3fac8628153054a0a0a194c057051a3fac05793c71ea60ca48328b730fee1fac7f5959f1ea50ca614680af00ae3fac9e38f53004a11f4100971101d50a36057832903ce015c0578329051a03541e08f7d1f2656ac141968f2c4a206a146c13f051a03541e0851702ea1464b8c451b82222e1a28cc47d1712146c1e88111276e09842c990670a32311228dc47d00d61024019859309d6212462290c70a33558c202451788fa05ec28b84eb2b560a0c08883992709145e67b90548527183c149417ba0620faa04dd27b299e026c0bd44a382ea0f04622432983360ca4a808f568653066c251832889970bcc2648d10894702bc0cd80570272119ca80847d00d615ac204823d20623d040538f550c1e54cc25282928583110c10d8405040e164c63a419ba78e02be02b80af05823f448c7819b281e3cea0cdd18f1fa2012c8c1919908de137c0cd90ad02a602048d58483091a225427d90ea8337012c8c1803d0336469421b808d26d9066e247889d260e225c9ab88952332080c0468b1515aa396c02f821104d2066c144904f237216ca160c0af00ae0b047fa91d508e6128c81f8f5a8947012c8e084730946433c04091f72ac64bc48f944a388e6117e02591c125e2128c8f9408181021242160c0572e5a015c0578feb05824314013845f1ea608046c0445f9fd643140a9845f236e15bc25685172ac6479c89487f50ff24d5c9ac96891b92132a28bd1e3080a163426bc20319062c9c02e8d3e88bf009c0af42c180ae02bc160443d807a137c141826907ca5d4c8f143e5895a009c2c68203080e2f6c1af942885830b047a9845f1fd50b067f5808d1cb60a0c160803d0736419409096d300ee114c185439b8336045445596228583009c8db815f895a50c449040af80ae02bc21e815f0582429c2478895243a08f41cd8f352c3e3f2a1cdd0a71f96123c44a921d112e2094025917d22521d7c8cd800b0002558c8cb8cf926150b06237823d05823cd401182011f96012c8be940b00562cbc8cd940d22d6465a160c23d009645f40468e5b2272123c44b889d25d220949838179232e4cdcab18fcb03ee2e6c8cd41ffa94a13b41cd913482bf015c057843d02be135c160804b03fe123c44a8891243a2274983889725d2137c237851907ca146a160c4d704360b04100856f190d135e26b848f112e4ba444a804b09be11bc0ff95630a36109cb72823d0a2d) (ReplayFast.packedGroup 6 0x2cc14b844708da5adc7ef432982d601a40918473011a03a40988063002a0a5c05942b1809645f2034c08d01d204c421c959102fa505c034803b05610c76025917e862f11cc24784df08222252160cff7299a3fca14bc4a52e4d08a68b9937f094a0ca20dbd47b045202ca0b5c08d289e048c0b58fc9036e023472d813101d20234031801501664984a3d9667007a45ec8c79189050605f41e1927d0e7e17f48c59279208e04545f78b4d09aa300a0dbc16b011a396c8c7918905061cfc09181e9231a023493a80e9026205f403b8439007a02bc98b9047052e04540db858b17fd06de3e0947e82d70234160816b1cb606dc8ea416b811a396c16082830e760f4c3cc876f02d6048c34f956306230234074813102fa018c30085fd002a00e49df947501624b341878d2316d6135469842c1811a0b048ec91e9047a396c55e8282858305ac091868d011a033c074813100c6005401e803b007202cc25286b5261e06f40da8569028a0b048ea829323ad0b060468e5b05810b9e2c9840685830234098807704720a0c55e8feb236e4d248ee4219a45a08620b5c08d1cb60a0c11d816b23aa474c2c9802704063244a1194bd0836101c1af83470896003c43882c9243203a407e979320bd05ae0468e5b02461a7431281e9019e49d4074813102fa113c2298439007a0c7c16085690f0a35e42ac81bd02d610a41fb95b907f90b06141823b0506023455e843d23b907a635180170d41048ea28812283bf2434256950c82af055c46d844b2441048e0f48123058243ec7d78473278e5ac488e41238246077c16081e902464f1c1738ff5004e12b4ab8841908da11c443c8fdf200e1f7cab190030a3e0eca173c47328be117a16dc04b28be4702163d3c7011a08f47e58fc708da121c44b93570b7a129472d9173077d0b0609181e90582077e9e3808d1cb61e641f781de85834f1c04682c7062e396c02587990ede0b0459e8739228d0b4e2c4964884a3104c24641e9811a396c0f4911302464f1c886873705a507a60f4808d24ea114c07493c70246396c09891d50f320a0c3b783d30e763004697811504a24192169c08d0f32077a128d79304a252c20f4c08d1cb6023409193c70f320c7414141e5915e21d49d241b785061ce411f97548247079409181b7007e07a47ea93c71ff2023493a927908d23e2480496b907560b6a0f4c1b703ca048c04693c703d200f493a927902624db4234843705a646748298ab5022a0b6e72d8f2e85a70b6c72d876f05a50b6e16391f885a73cbc23982c1075641fa160d7d9167907a6025918728be47120f2c08d289e048c0db93c723b247a40469279026241a472d82830ede5f6408a8ab8836f023472d81230ad2023493a80e924f204c4703817d089e114c22a9323037a06dc3c483f702d60bdc63f93c5042a07940f48439086a155cbca94792ab21f3c3558654853f102c2728847115609f2024c73f09ca01220ccc479053d048ea28805681ff012cab89102811311ccbcb405780ae006404481992226048c845846f1f5e43ec0a98409091e1d7c44b889500120354403921d112240b4ad396ff09d652b407f96d50222196a0ccc123211644748898faf207643ea091c123278e3c748898faf29fe05140ad938f2059048e88e81231e3a444c71a8e391f5e057487d4123811a44747d790fb0246441c2568199205a0b0408a8e5b04210b0626f9429000621b20ccc08d2da602be01e80e92f2602749b69317062206640574123811a137c7e08883205a051472740f982ea30aa051d67b1f410226091801905a643d402b80a3011203e47d180d502ea408409f84eb02a601ac247875f0522225c44a8009001a2e24403959905810b4e02b80190146048cb158088858303fc088868281f342048a48f8a8113022484290f3221a3e9c15780f91e290abe012949881f342148798fa702a6102406a902502ea13ac1579563222a183c1629507101a002407c81112e310abe09f971921e644442c48111080a2e1a044c0892c5610b2044d10d011213ac06a9024833759ec810412380ae006405181230a0a15bc26f82af058258ac7d1806b033643f4241815300d6137cacd875f112a003427d9644858358ac84042afa10a43cc7d38e1b1c3e00d414181632e3507d621690f28247137c0448013009643c481d8fa48113421488088c11f4d00d623e84df19b600d4455860f21d500d60a984df19b6045c45588b5243a22448758823292e0abc04485450c26063c01a9567075a0f3a051c057003200fc051812303e90a36788846f1f46122444a921d16e63974b88902083eb58ac094cf111f46123c44a8899243a1fac5b98e5d20420514a3780db0046481a091c057003200fc051808d1cb604a49e3846f024658a487a41239f42048c0fa821f886e05f20fac73f2c5643e42c59721091d05f6046813101d24262094cfa1278e012c87883492205048e04693f88147048c78a90f31f4e04a487981231e2a00947d081f5221a49ac87981231e2a00947d081f5221a119c7d3813102fa3c548798fa7005600947d081f5221a0b0492680a710e2028c90e9453204907d626f82e682fb44040af8fc1221a010c812412980565f2490e94532e35048e879808d2e6a4f1c1a4910c823f047ca3a801b02f902be21b821880c31bec2194021a236558c88f4019815e))))) (q (q (q (ReplayFast.packedGroup 6 0x6aeada91f2826b56d486641299a3e433a030c6fd00c1037605f8e5c810b04d40428f10810f59bc1168140810b04d47d180850cae38547088194810b04d47d184730056566c44a921d010a051444c87eb112e201c87e8087210207d40d590f72a464082043c1351f46566c44b802b08e6225490e808721fa4ba470a8e1102fe04c4a4290fb0252183c011834d21ee337491b967b01ba0adc810803f2b520bb42b483f114650c1e08b811500650b9e95c84c909fe041a163c4ed205d053e12b96cc81e311cc0784035822e053c01a41f5a43a07d2150c2a11e190a8e12093ca854313b477b41f79daa3bf42768ee883eb054c0fb81f4841f187cbcf41f78986569a0a7c737029d07167f080171fbd063e7cd80171f3904d609a818f038a02440fb94e11e7507de09a818f038a07dc1078f2306b2237c928827c841f3aa40e241f7848a0244aed8eea838b3bfc76b84ed048a363c6c98eeb068a045c0e28f3709be496c9ca93571e7e00d42888f3b0e6211a430f94c2838b012c798847109fa120416183751e75063e9f981c9026a0a8c2388505031e004c6fd803309ca07146499091272a42c40fb90ad04a611a434b861f2f7603dc328857d00361cc437087490d8a55acb0e85132152129420a41f7854207160e28761215907161278f8f1bc6095c011820f2a7e225c44c92e90fd6511c0fb82b70389076e30784e508e254fcb428897112a103c206935727b61444943873d058d063e09a82a3031e008c68f850519260b9c2388fd11ef23ed4129846909ca4e547ea86970912139444b9357195214420c7c2a305ce11c41278761027a3f44827802b08ba13940a481130fea0e640c781db26ae0f14bc442e7aa7e225c9ab92e905ce0efca8a835920650b9e1278023027a22ec03f84551a3e54fc44a860f08e23de4ae5811327b6261c191829904650b1e39a885885470a8c16380231a3e0a8c62b8fd0858f315c85642a388e259ec01182971a3e0a8623890912e520d6214bcf8f06ea3ed209ac1351e7a4fcc00b8f3b043f3b5c2398eff043e0dd4791421f89da0c4a0fac4df21d504d69f98023026a087c0fa42298c3e58ba10fc0170452087a09ac023026a07d60fa90ae826b04d4ada829700265d3c8554297afca04d67c782a11f9a0a8c7e78297092204d41de8f79112e0024089880729550a8e025974f1f8d0a867c782a11ef2124444b9357034e5ef47ea42a180963f1cba782978c56147c2488897039e486c7da426589da4142114c0171fa242b418380171fa213f4a8f94fe843f3f448d083c7215908660909418841f3e3cada90aa83eb347c7e941dda2864bac21741bd8b2610140de8b8700de2b120dec4050b2630420dac4690c3e093417786510b061cc4ac2841c82d75b9413088e310721122091c73f023f164c9d2973d10f2112cb3f40fd8f321a3402b40e78902131448440af822e02ba067c3b1076a57ba057c1530e4e44a2034c04b2205018e12b85a707f9012624082a280731cfc0ab400f8092048c01c800f086e023409b933700f217ac227925c8073012410f800f8072003c0fa4039a8a2023472d8038807711b47194039811a01245a08069009202bc091869f001e4f1c04680cf01d204c40be80630c0200ec01c93bf094a1ad498781bd0ad25ad4b9340af801e4f1c7d0812300921a3401f80af0ede01a4046927501d204c40be844f08aa018c03b85e9005208e418883c5037a06d42b6854f028a1a1412b80e708e6549404540af8e721cec88e4069811a513c0468e5b001e3e8488993c707024432024c08d1cb60234a27800f009243cc9e390f51f4611cc09197291f4243ec39f828b074218e2024d45107524f1c024800f1f4201a4b1c88751132122c2398faf07023ea2034cfa122560e0488d4049811a513c0079111011a0ea47d093c7221a444c2c4927500d202bc8128115009103c62388fb081cf3ebc55e8fa8811313ac0ad82a080fb11bc044400fa78e003a02ad24d11ee21c2007c08d289e01540078fcb024601f40b580f1011a039c21b93370bd64974240826481cf003c02a80f10a3e3f2c091807d011a49d40578e5b1ef202dc7da400f81e200f4046975301e205ac02a803d011a396c0738ff31fea3eec11e82032c725d0cb5b82e72eaa21c400781bf08960d7c1a39219028203f47bf40e781ce400c108823b004e55c422283e481cf009cb5b84472ae101560b580f1007a023409180cf043201f408f9563086e4cdc031869f041e17ac073925d2eca113c24086fd08824ae4a44807b261e1abc35d8055026e02a43b8822703ba450489c83171761047e078812303d2086403e816b08e6023472d842109162274983803d011a49d40748131262e02bc0fb8289078a06d40de856925ea2aac08f421981e200f4046975302d603c409181e90d3a11cc312848b113a4c1c046848308e600f40748131262e08a403b81f704720a141448257078a06d40de85690f6a4bd410c40f1811a513c14b806902d6048c0788fcb011a03a4031801500fa04c407480b1011a396ca3a830f058e06f47ea856904cb09947e640f180fa012c8be83a9026203a40468063002a02cc25280b1005249d422a844f009644d40be94750e7e17a418780f1188e552c0de81b522fe461412b854f0d090a5e046944f00d205ac0918329011a03a40988063002a) (q (ReplayFast.packedGroup 6 0x5440fb81950ac107de054827902a207dc04a954d2a7e225cae796f524d63fd20fbc02508e255bca9f88990fd6225cae7954d104a5bd47fa8139094a0094026c04d2a4d05463b08151003507b630f97ec809b08e41009355075e01320e5c10f15e906ae26e899a82a309e414e401b82522bc400d40dba5d2072a05ec11103f5006e0ca81290152021405e801b01b6062c793801703563d6a06dcf5d1e4e315c46c8f5a803702f40ca8129031602140548129032a02f40a881c9048a09b49af83332826070400d84850c4a034c00b81a70ede07b4a918125028a05bc17b97cd094a036c76a84730495036e09281a7022e036c39f857517ed036e08b9523028a005c76f847301b507b6b4a81ec82a302f40ca812902a2062e04e812529aa114ca9094cf11fd05460fb80850152065405e815103163cb47708473022e548c0a280da831707dc04280a9032a02f40a89523028a081408b818a840b2f7476a418baa46051423880db8912225c44f935710e6208c0c580db2cee12949ef84191dbe000457741f782520cec05e41519e1a5d04b818f0a81ef07d492440bd8152065409480bd01ee05420f6cf092e9e004a0a8c28d0ac20544b3281f70e7e1444928889b2b363b7207bc245051a11a4a7080f7038607b40a8cef11eb20544b6041ed8c3e005cb328205112e4d5c2888731041e194c34a8697055a1b1cb2085710f1e07b436d8340840b123c7b28488817b02a40ca8129010a02f42b08255051a08140f68737092207dc44b889d113e4d5c45488230a2a09f4bd3803284ab0a340d38254851b0a347938f0502223bc2146c30705fa3bf212ac2552e063d7212ac29508e22adc0fb40bd825206540548085039211a45f2810f0c3e005c05e825481ef516414c80f684ab012c10281ed04aa0a3414ac2a11dc10a369ca81f684ab1374272828109023bb2102cf271e0a3bc476d8f5f03f70f5422b41ed9e1e3b8c2768ef8817b012c23482450d2e5eec10780f70b061b8439881c317ca16840878baf1b3e02f47a141cb848248920d5c1a71ebe056639c8158832b4fcc094415984825d520a8cf5912163b6a094c12924d602540548085053a3c74b8280a900963c4c09484671b16072427883f9090212cc25a82e4825302a478b81291e3a054478c962b010905460548ed308e602a4042840909122f7444b814526ae21cca91825505da3b9a094c0a91e2e02a400b8f1f08e25ac404240a9810a02a40ac8129039a05447d791250056566ca7f88971132056c43987eb2c1a40b2094c0a9032a079c0944195825207242b3837d025202a4042802501e255bc25283f882bb121426085bb109905663538128828f04fc1789526825305740548085004a065404a8129210e347c7d44129825207342448897026a0094439841b039a10240ac8f8b03da3dd209ac1252b8601dc22980ac8253012c01281ab139e07ec0a38fa51f623ebc09481cb1f5a16ec09a41fb804a584c23983e11ee907b69ab84e509da044c17695751f5d06ae32b81ec832b057405482fa82bb06ac0548e271c460214ad0911d1f525c0c0ca415982b240a46eb8ddb02b9056601581cd21da38a47168159224907e63c2868d0cf507b601280f12ae10736239846f1f5506aeb7b808482d3163483c4129890a12047f040a9848a549c054411b88ce04e497983f90ace13c4242932105be05a408d40a98152021409481cd002e07b401281aa83db012c32b974f038907360f680848397009416941ab8a3e592209ad3ed27a60a340d5963a8253021459080a9010a04a409a41ab8052456209ac0172d263fd2094c017004a04d48a48128828f11cc0129523028a051c96c80db0fea1824b3b413588e6012c00b950f168649348e08c3b23e64c7412b8de8815302a404281c9026a06ac03e96128357012c2288fe10356401c0e596952009072e2408dcf0d2a071a0d5d3f31f3a0094926887710ea494444c8489088a0d2c7e1824f027a01fcabb83e11f0d064e9ab84e529ee0bb209ac085164202a205ec481038d02a60548085017a3fdc1948ff51fe256c42c194cd03263fca05ec0a9010a4fcc05e802b026a30ec0fc40bd810a02a401593f303560adcb8180bc835743443af91f0815302149f980a9039606ac160804b039a30ec8df41cd88d230ec866861f2c5e545483641cb856e05462c98c7881534fcc18882b702a23e547fa8695091631e444c87eb04a6037c02681cd03962f9465580a916b5071e234816105de0a541614151856e02f6015806b004a1024ab7848b18f22bfc5e588950b0608140fd81c7243a1f6c24a80bd03263afc0a890ce86535c0c7fb4311a7e65c0c18890d0835706ac7fa42b788e611c47fb428d804a136a0f6c0250b265922042c085056e3c42042c2b7085a0d1c04290f506520a320b4c467054e1884241813907f2159c979816905be13040f64347856e021487a83470d4e43ea1a3d0fd1f46008c23884671a3e54fc66e9081112e225406d81392a4e4ba490e95ab04724b647d096e1028a1ce4398946f007e4b44bbc428d851a43da194c48307250ade15b808515e23cd218bc04b1e610ade0428329010a0c5c57882b71f950ca657882b0862f02145788fcb233611cc015953f112a487496c8245028a0c4c853875f29ae4654a919048862702449ec4311afca3fda15bd74f0e89) (ReplayFast.packedGroup 6 0x4041ba41d1800e023c3fd821311664944470889b11e62ef41ac9184829f001c04780850ff600a415840858052053c0b680850367001c04788bb000e42447da84ed072d02160d98fcf010a42aa0d9d3270e7e4ba4151416d8602001a0a7c405000e023c67c824515ba090445d9138820311b42398fc681d303a4098816d04cd00a62788029090a07da063c5db04ae013e2d380c6805300a4070804f020203c4aa6810081e303c4b14410188ce13c487e804b230a12041408fd30c1a11cc246889725d256ac8a084210c6a1cc439c813f25a246ba027d5ab2e06013a036c12d0a61013e2338007029e013c240843724ba169c080842102963ed4248889725d25b84bb8873100da3f520a5c2612edd0406240860f08e2119c2788fa1048254fc44b889d25d223a4bb896e10cbe00fc39887750aca4b4402493450d7e04b40808d2b0575013e0258361226a012c73090f11f8e1244027814a829f053c0d7c421035e06cc28f97c083670984238953f2f825abcbb7889d0ba64c1c224913c835f0b74be0414f9f425f0c87c40e198f6001a04cc04b22690216239837480534f1c003401b82265a24b3e814d297100263b0804b049a006c004804b06120f3200dd7412069002613095d8800f006c00383170036001c0708f37029e00242338ed708e6021413c80990906123444a8625014e0afc90e963309ba3baca29815b00522b5c0ec84b908c607a20a7c01b010a09e40f3800881c30024233863b0133006c0038099010a3cf423880e11e6e065476b40e18036021404c8009047a006c0038f3d013254fc44b92e92dc21cc42338f3d2b563c8cbb88f3f00db04fc96840098036001c79a8ed700da006c0038f3701320214239848d112a076c79e921d112e201c004823f0132006c0428473091a225c4038895243a001c44e930703b63cf479b8009090622a441292e904f218ac0bc8f390b7603f40a78f3e8013137c00d80071e460d1412494531d8e056c004825703e501b600d80071e6a3b5c00d8099010a08f4239848d112a076c240801b000e3cf43128099010a123444e88a90fbe4c1c44b92e903a2107c6c78d9300da3ce42dd81f91e7e333ca03814f0b7a161c3098f230376092446688010b5e396c664819f036606bc6098cb701c22d620edc4730036001c04c808507221044272834483a3001c04c801b043d00460898010832b123c0bbc89d112a23a490e84ee82975dc410e406d8b9e026400d808504f208f42c5820302ee018e2ed82850c1a018a008c4710c1e01b48b781db029600420bbc01b010a01f404c412991964b743bf877905ae1a942da40078252006c0038fcf010a082404c82790c56086c202851f2de104a600d940f0109031611f819480fb08f416c402f8252327a016c23f1999001e017801b010a026413c862b000e03f40118201005a48dc237801b010a08040118099047a36ec6db8fd5091e2c8c0bb932d2d5e225c005839f07b220940ea81d106b6164441d82ca805b006c2578084800f006c042807d0046080412f9237003602141008023013208f46dd8db71fa6123cbe0932d2d5e2c8c44b88950b0e16441cf825b0016001c006802d2f9620940e880c509ce54a212fc01b010a3f3456691a282a304c4be6402f805e13c40a8848108ce0a043068625026604e497987310036021404c823d0046080431a923711c25db47e9402f82a2006c042825f0b76008c100862503f248dc00d80850402008c04c823d1f9636dc6dd8fd509221cdc591932d112e002c016802f07960f6497488250b7a07543ee86350b0e184c0dd425f8036021404c826308e208f4011820128163f2c6db8dbb09225f04b57932d1646225c44a85910b0e096c12f800b005a5f2c41281d109c61384a94426380360214a078fd2832b529408b88da82a3006c1a880848277123c8d1409982a2006c04c8f3a825352dc65a40a9ad5a124204cc01b010a0544a078fd0809b08ec848401b852a006c054804d02a25ebc7b3401b8036553404c801b04f20254935828c813301340ca81511eda012c7a485bb04c63d8c09480a908e60544131804d1ec606547b6848d112a487414680990276012c7a48deb2b4e51f401481451dea118c27b816505cd098e0268151032a3db46d380c105190266026819502a23db400d804b1e9216ec13c821101323d8c07e8f6f025202a42398263003504a61468467009a06540a88f6d0152012c7a4848304ae189415f96330d0a137477a877502b60a4204cc151009a06547b68da702360a3200dc01b02520264146c28d052b452405441f9890a07e2146c151009a3d6ca2f80a884ab0e1424840a982a20134b498ede802b005495c92b508c6110a026c0a91e520132125d17723ed0136054954d009907ee02596fb1fb101360a880a904f2013404a926b2dee3fd20a7c73907a618d414387a50c1a053a0fbc467057d0136054954d02a202a4b7b8ff503ee3ff409c846f091622643f58897104a0094ab784a5009907de0a881952dee3fd48038eab018106560ca954d02a207dc0ca8edf049607dc0a882551dea41640fd425583ee05440ca8edf04c209547b195cd28f909560fd819504f2079c0fd81f702a2065476f83f904971294102c471188e0004ab741fb82a207dc7ad819503ee05442498ede832b5c0c0ca801b013204a20cac01b2cf6))) (q (ReplayFast.packedGroup 6 0x1f6003800f210242348438409099d01a6ad5803a809f08f42c9967303aa4e94225827f03220e3201dc0350072001423980292c5211cc003828b00d2558c01d804f091a01f487e9141097a466a03ec89508e605dc0fa90f4809f001c0079081215e429c1c890908077001c034956308e6003c03e81530ebe1234006889f104600ec87e91412d324e1402790508077001c44a847300d6003c30781772d0a5b5426e9021025a00ea03ec473000e003c8408195215d01b627b806c80d311cc003800f0026054c04c848d009601f444f90f10562208cb4c9385208a013e08780ca807702b4aeb4039800a00d401480070072013c03495630076021406291f109da59ec83b40c5881211cc035860f091a5a1444b92e910e6164c9d291430c62141c88c4085ab5600e2034c005005200d401c804f08e6012c8828593045e08f48e480fd2b56472c66791bc809f11cc003800f1cea43dc854823d009645fcab191a304c20f7410e84888073001401a8029229200e201dc007001e422411790d680732ec42398007001e43dc854828b018a0f44025919522fe00f4ab18437234609840a593b70b4e05141de843309ee04b495c8106806b001c04788bb000a00a401a8039000e023c3fd803b00d2004c0708085000e084c047804f177a3f0a027d42f009d0216307969d1f6e5a9c7ec4069800e023c3fd93c71d52012c7db83491fb1013e5de8ff68077001c04787fb0a1900e6003808f0ff60e94b148fcc806b001c04780290ff600141d28035007200ec027801302a6001c0478bdd24d607da027c007278e012cb588007011e1fec10981f2807700e4003808f0ff6084c0258bbd239100e6b818035806a012c003808f0ff6084c5de9184806b001c04787fb074a195c01c803b00261d7c0068037091a00d444a94f3032d00ee003808f0ff64f1c754915f22fa44d40e884ab04fa12948b990448073001c04787fb063900a600280292c5600e48a4954d1f5500e6b158007011e00e445d8bb0807310140ed4035800e004c7e38e611cca45f40ec8035025644d2014c0050052001c13c800f007615bc042803900d211bc2468895243a225c4038e7b1cfe3f3c8cb8907006a013a034c46f091a22749838897104a4ba4202800704f2003c0bc80692cf605d41de812915850216202800704f2003c85582dd09ad017e41284e8807700e42478897104a00ec02f95ab00d33ed426c913c80bf123c44f8823113a4c1c0038279001e5a6467f820301aa413201dc89d260e225c41292e9000e09e400790ab02f256ac8484039800e09e400790a9233e08f4101932d07a22ec41b395ab049205d41de94f4805300140038029007200ec00790f72102073487a848d112e4d5c66d805f1f41018e90e89070335017e003800f00be420201dc03927e615bc003808f007610145938cf905ba12dc246889726ae336c0d9403b88de11cc7e6403981c20734246889725d243e400393c7210243dc202858b06c256aca4a8c371f4243f430696332ef205d4810813f0a3500a6002802901c2001c04784390d6e001c01484391d5205f2014d0f721e2457c7d140118096001c007801300d200ec1f48489112e073c05140058072021401480052a9a004201cc039010a00a4002801100c60404003956301e104060258fa517ba594c1e640638022173c00380692e06008201cc08500520014008954d000e003c03190868023053c003800f02ae040401c803d0902558c21b84310b4e06bc2138471294a54fc44b8807112a36ec1bb80111ef106be23984ed294a123444e88e9094e143a080c00700263e3c01e84812ac610dc2398431215e12342d3810082af001c00790811f46012c878956321fa54fc276889720424ba41aa414f800e43d4025917d007a1204ab184370862466c7e585a702950406b1f84a68073012c7e3810103fd00160428005005200e412a954d22923eb2031c007001e517c7c54039ad2a0e52002c0850052018c01c800521f23f3c11e84ed00fa013e159904c800b018c0028039080a013c02f8129800e092411e82030b16031e626805d197d017e7d184ed0335013e003800f092222743ef803900960a2c03e8fa1226a053c101858b007a06bc27e81412962176c8a0822d009d00e6003800f21020b748558f8f092208f410197c108e62274b5790af0fbe031a002c063080a14dc01c96cf0516001403e913c800b0a2c003800f00fa3e84101858b0922012c5888b2716625f04b0b8ad3112e22742ba87c10f6a017c41287df166a2cdc55080050bb60bfc094883a80735b3c003800f002600f4840823d212200e4087830700ee13f4185407d8e7e045c0ab4063a32e43d467c823d04061244be08897113a466c97493070fbe018c03e416d8b122eba042c007011e072c3fd8085005205b400981f7000e023c3fd924d10ea2264acd942f11765a747db41f7800e023c9268875113207dcacd88bb1f7507de003808f249a21d444c821311b22ef4acd8ff683e72ef48e141cb880a021401481f303ee009c003808f039601da0fbc5930472493443c887511c22264b4b41f3800e023c0ed824500ee04f4b13959b1f75076e2c98007011e091417440e9890200f418f808f04f21a6c07441d989da012c822414fa1223ed42769032810b02140a78007011e1fec025816d0026076445d913483b3) (q (ReplayFast.packedGroup 6 0x4c24362843500b6151c2a98551021a0a3c177875503d10136025800522fa5d040ec40398096001487a90f109da11a41149020805305fc002945d0b0604bc200835d0ae6345a009c0052bf605fc30f824d087e0c141de81750605003601a800d005211cc0348013004e00e42398005290a043c246889512165d040194039aae2432a009c0070026018c21b8473000a005c85790a9210209847638039006642c41ff8693009a0934660406388e601a41238005002e42bc854908100c609841ff8ec7006501a6353800480c7001400b90af215642041018261009a02a201ac00729c60012006c0050c5609d40038035007a120418f800d086e242421884c10b7201a4031806d08d205843628473000a18ac13a846902c24af400394e3049a52140e381ed03a617ac3b187e1004e55c4a2e9087212e08ec653406d800a18ac13a8017215e429c234824d290a0b0c0e3816103a6043c26e85df0d8a42c40f693950ec64242034c481000e00f421b84310b7e0c7c002862b04ea003c04982130d2a03bc1f3826b05690036239802900c6091c03180350052001c2398005002e42bc85590a708d2538c244861f049a52148408c47112e58bc08782610406003401996af03261aa40264063806a00eeb078004806b004c014c00528a2001a002c03b00c6001c0148005006a012c7ef803d004e5a5480184372ac6401c238953f2ae25c9c44e889f1fea1294983882320b23e14ad582112b7a228cb74406380da01a4239803b000a001c014803500c6123444a921d00fa558c01395ab2cf6092c0408b91085d018e0038069000a00a403e9563004e02141258069000e00f4240831f0076001401a827500c6566c44a80e7243a41bc0a4842e810b00a4003806900fa10dc013848124ba16e448484c1007a0c7c036800504ea119c27881430ea6566ca85853280fb01b401480052f5e018cad591f280db0014108806908e600ec0038029006a09e4007806d091a227444f93071046060403e9563010a009caec826104950216aec826101aa41f203ec029000a01f4003803504f2003c01480052f5e08da036c005042201a401d8007005200d40369563010a009c12582611bb25762042c069090201b400282110076119c27882810c1a1204003843724ba169c2398005006a09d4acd889d113e23a441181810a6a558c01e8481063e039c83e406d80d2120401d8029000a01b403ed7af00c647ca036c005042200a401a846709e20a04013959b2a4e225c44f8873104608ac20d8181296605a2034c03b00d2001401495ab05b501a600282110052001401a804b004e0b6cacd8897113e21cc41184190302129482c905a809f575c1159674807700140038029006a09e40078f9b00265ebc01390d92ac6437c01a80070052001413c800f1f36098457c9177040a54fc86784a5113a22542339527027e4164983921d049200cc143947d01ae4354b7790e0806b001401d8035000e00a47d7804b220e009c0bf80632b36447444b813f10e650b420c912b094a10dc82c902d029256ac10880bd022200fc5c092ed17bd00ee002803b009e0842031d45f0051013e1b68006807700d401d811724a600a201dc007000a00ec63d8ff4807700a400280072b36225c439803b011e1fec935963923e500ee003800518f6140a01cc251000d00d6003803b011e00e401a403b800a001c007908a80730014003803908e211b42378473038a063c0748ffc80735ac40144035800e001401a8ff5278e3e6a01ac473000a00a4003926b219e009c243889710e650b420c91f3094a084c09893be805300147e880050052001c13c800f215a012c8c18473006a13b4244904f113a4c1c01c8203234a558c8d58261092d00e60028029000e09e400790ad2b7a0dca01ac005000e00a413c800f215a012c8c1803d1d1209d406c9199006a469421b9563235602048d0848109e210c414085a70c1a536c073904e806b0014014800704f2003c15c90ac8053001400390fb1fa200a4856803509da09cc8274035800a001c87d80d929a500a600293f321f500863c3820c8023119c0364005800a00d40148011004200e4aa68007001e00ec025847b1f9a11bc003800f0c1e3f2c14b967b077a5a0c7bc403b9f1e58ac7cb40398042004401a800700523e8c204969d0b263ea47d295631f62572cbe08f752cf60a2a010c011000a00d4003802908ce008401c804b0076013c7ff848f112e227c974887310460d842c993a50c721294398968100c6558c7c395ab2d323f0a031cf7b2b565a647db404f809611ec003403b800e00140148035001e004401080392d8e3f34247889f104656ac7da9699020500e601480350022001c01c8fa32d3a442c7d84039806a0d840028fab0c1e3e8c2c98c368043001c00780132ac63e3c7ce83610b265f02008c035005200e401d806900fa054c3af848f0016000444b8895113e4ba44128873243a224441195a70022013c01c8029006a001401d806900fa00440408153000e003c124967b02ea08f4607857101fa09948cd401180fa123c44b8807112a1d7c00684730b9e001c04280630b2659ec0089563058e0082031c06321e9021630781f52daa59ec813407d80d6001c00780132ac601f404290d1215e123c2c9823d112e225497488732cf618e49d280330a16242a042c4730329) (ReplayFast.packedGroup 6 0x101406280010406064c2c68b311a96017464640c583b607641b092b080af195c34e805701c207ec0628327019356ac10b405788fe07d42d480c90416076c43f88850c1e162c1b092e911d204e431c865f0dfe1c043988775007e015c2b287ce83eb02a400081f4816b00acb9b93f6803702d4b1d4001840608f400d800107ad006e1018261047a006a0cfc8d9042d04e62ec9539041500460088107009a4fcc0e8800f159a024a008c01115e21a9c09581e10c1e5adc0b44011a78e04e4a4284672a1e004401d802f049600e2008c251159a00aca93823924d6119ca8781db0c1e07642048255025a541c073938f033e0044103425588ce543ca93823902724bcc398820684a3119ca87807d03ee183cb5b819a849754040b0420783b607643078d72800b00141034247800a0a6a11bc005084908be00295a2845700146cb4229800a366210fc00523cd08760028eae842f00141414213800a431a106c0051d6108160028eb283ff001470141fb800a478a0fbc0051ea507d600291b683e700148ee41e1800a43120edc0052225076600290f283ab001488a41d1800a44320e6c0051c41072e00291d4838f00148e941c5800a47620dcc00523a106ce00291e0835f001486041ab800a3d3a0cdc0051e65065e0028e68832b00147364193800a463a0c8c00522f5063e002918882fb00148c54179800a464a0bbc005231905a600290a482c300147e44157800a39aa0a7c0051cdd052e0029190828f00148ef4143800a3d5209dc00523ad04be00291ea825b0014887412b800a4212094c00520c5043600290c8820f001485f4103800a411a080c0051ef903fe002906481f3001483340f7800a4182078c00520bd03be0028eee81d3001482a40e7800a4092070c005222103660028f5081af001486140cb800a3d02062c005236902f600291b0815300148804099800a46ea049c0051e9902160028f5681030014781407d800a3c52036c0051b3501a60028fec80c700147c94061800a3f9a02fc0051fd101360028fe4809700147eb403b800a3b6201cc0051fd500d60028fee805f00147d340298602003a00dc3d7050a002c02f88328027120427882808013163410188d70839001e002800f210900160348013000e002400280171fa63fdc3b08fc3022e494a003c01300120014315800728a2063a009c01300d2006c01c803502fe15bc0148005000e00bc21b8d410d261d841c1403980d2006c0098035000e05fc0148005005e00f421b8061090201f448484c10ec2001423480290c5609d41269485038e0b0c0e9851d0a8e0dfa017c009004e07ea00dc069002611c401a8038802711c40048005000e538c0078f8f00263f2c2448897112a227c9ab8891104600bc7e6801b2e823de2017c4710012001c0028489112e4d5c014804b1f8e11a46de862b04ea12040b0890909824af4a4282c303da043c0d5401380520024003800529c6003c7c780130012012c01d8fc6805300a40178005002e0024802402fad2a00a40048005002e3f4a014c06900520134017827908e200143b08009090e225c9ab804b049a0c240368063042e3efc7f983ab1f0501b67ec958d1ef50136017802904f211c40348039800e003c00496b11f2900be0148279005e002400281b91f9d00be003800f00123e3a014c029006a0024a668fac805300d40048fa2801b0e740174009807200a40048035001a05fc239856f009a020401397af00da05fc2398005002e001cab891f523e21d8421b815322ca30ac1e8891f1a2d020600280172336468c09d84ed02a6227c828882307fe37248a040398052002401a8473009a00e401397af00da001c01e8481063e0034239848d113e208c0148009000a18ac13a80172ae247d43b080e722ca0604838406d8096001400b9571238501360028017223e5ac487e4029809a002401a800d08e602040368085001a11cc0268027006a51742c18005000e57ec30f824d00520fca042c473001a00d4004804d0102001400b91a32bf6054c8a082a522ce4142040c04b000a18ac13a8017000e442471e90fd2bf6009cb4a912d028e00a621b8028809b003401a8009009a0014b07806d809611cc00280172bf6121c8a7889f2e82208c0c0905c809b13c40028465009618ac13a8017221238f42408147050100463988010801301a401a800d08e600140268009091a227444a9307243a009c0368261010210bcaec814917620ffcab8906a80db009c239817f0ade03fca66802708e605fc00280072ae2446c88c843702a65d0407c4009800a003401a8069009a01b430f800508d2098401384732ae2121c44e8895260e4874aec842f02920024b178761207100262398487113a4c1c004800480fb0d0c002406da99a009c002846908e603fc30f962f09020b0c003803d063e05fc31582752ae2446c8138437038e1a4c48481490aea154c615404d80d200d40068039009a0984239848d010222748ca930709da576419f404d88e643d407b90f68073003401a806900720134003803d09020c7c002862b04ea11a41269485289e0b0c02484f900da10dc48481c703a64af421885470aa217ac2f381ed0b021f843628c4b0ec608ec28e83ed1e5d01b600280350ec2018e0028481058613e423480490c3e58bc003944f049a00f418f862b04ea005c0f081c30b3e)))) (q (q (ReplayFast.packedGroup 6 0xe2400d403396aa2d3c2688b508037006c0e880330036076c256804702c6020a00dc0330026010409d801b04e603c40a48bc30396071c2c4808f1176085c139840504820914a099117182206fc1dd833702e6075c93082c91b890106019801b00820942024c16301fd010604788bb285e085a00dc0410396024c015801a8083004c0c684ad028607dc0208047842e045c0914041831a058c90d80ee806707640c781930066004c0478041029605f409a88bb0206324c10b827d1156091488b9219018501060478013029622ec10b8bc302ee10142c58241048a069c2ba8cc68067064c0e480330092063c0cd80df0082064423c8e630206548c0a281fc8083066c0c7802b0092013c0bb8047027a110c06f814f00820414081814902262e045a492e107e9013e0c7819b01be5d3c0c88479016d01260c7819b01be05f423e80b6808f085c2c5924b039e1fa2019c0130295009e0e395630179004e009801103da004c0ff8e01008e020402780870cae016423487610c3e0934ba08217006608ec0b4839b004e06bc0ef83eb09020124161810909f206fc0e186c50146532c06b40a389020b0c27c8469009205a412681ff1c0214142cc890903a603842a3838b198901660f68013009e07840628168809f004c04381ed0255004e043804f00260934a9381d104c2028c3b0847f01e2085c0a483d104764eda027c47f0026013c256824d290a043c02c80a30ec2021c10b80e704c202bc01380f703be03a424095d9058620cc26e937681475d04009405982921394b4480591155004e00980fb0396028c02784ad02d603ec04381ed01fe59ec10e812516c202741308657042209a41e880af022e07cca91818b02e22e645d5819fa6e22d9c058418b813a344c13b82f3064903ee05196c7009d031625682928147021c0ed80130146013c307808708fe03140e840a3809e183c043847f03a212b407d80e70246028a062c4ad01f6045c05180e6810759ec073404f8416013c0628761042e0f44130811701065d040814109846250841dc8109028105ae0a4968929ba10ba062c1930416013c0b58217027a05ac10b823d2cf609240818113029213944b9849c816b0524062404f810e0762023c04f016a011c5e98010816b07b402780870255013e0f68087008a011c05a818d012a49ac0e84047810e07b4027808701be011c0ec40138a0a004a082c12716c2090c04e956d2efa0cc4093832f08c213fc1358105122a08d417a913681174e3c07f408788fe022c0c5819f01be094ca938309010e06347318102810f037c0c7808701e1067e045801103da05a49f6887724a212b40c5846904a614143b08309006608dc272851318761cc406b8695041d062e04581ed031607840c9818d033d062e04581ed08fe06d406f8247031a02de73181032cf6085c0c581172a46051405b4247811606d401580130036063a0dac60f011607b423f806b002205a420493ed10e2487442384dd09ca00cca749520833f004c0e540b7a93a4b62045c08b016e07b40cf8505095a091c125802704ae07dc34a8c570ec208dc0da425788fe183c9d280fb10ee03bc92893df04ab59ec10b424b895a538c04788bb042e045c0918250848f0204a71808f03c222ec3078217040f1cfc103419f816e004c12594e3011e072c45d819e80b348647538058811702dc0f6824701020364221858d049612b40b1841701de21e462b812511c207dc2028be12ec21424045424b8026024a123c1ed29c6023c45d926b042e091c1258117283e09460b1827301fd092e46c81e0848f23640e540fb82260524bdc9688816f082c0cd847f00d6538c04781931176183c10b80b701f6064414f8246816f538c0c9808f1176085c0bb858b016e091e13981028417004c0c741f5801e066a0f6d5a102fe00440f6802927e607d40fb8bd303b507d60bf801103ea082c26f84ad081201ac30782c5123a11343fe88710e7e4fb410b807d04c251f4b3d80ee841704b45e981aa840f164c9d282412e2907d6ad0817f002207b4256802903ea2f4c14981f683eb07d49f981da83eb05fc00881ed081211fc035860f03ea4fb4438884709ca081c93c8ea901cd081e0bf801103da11fc03584090c1e07d49f68871108e139410b873f24f2039c18982391ae507d6014807d012207d40fdc8bb042d07d60bf8011095a00a493c80ef022a048a0f6c1ed0052066c5d6819283db4fcc0ec4009804e00220eec17f087502b609280ac830b11f426941238482048a09cc01701f9022623e8088803309e400c40fb811e1fea070c46903d9007e23a801e81b7102416a408b881211fc035860f01b5016690e92190116016407d40db9cb24e92027cacd0255004e0088013009d021e0128086808f008c0158201008d013e0bf8132802731ec23f95ab042e004ca938239049a076c13083d1009e03fc9c78145276d013e0ed83d104c211fc196401398f6004c307862b2b56085c0278361048e09c2027c60f04c2112406d8832802756ac10b847f08ce0764145826107a20c9c9db8191028a054c0a4817d0206013c00940c582a603da043c1492f6100065788001005e0584b6386a700710006578817f0002015e10d800508860612000c6a715e2195c34e8405000203840fd817700ae09842c981dd007a339c0a28149010e04a2000c6570d3a) (q (ReplayFast.packedGroup 6 0x4fc5bf878b0a5a07bc3a5875728f212cc9c040498036010410b83d104f252cc06a952724d6089c2b28141012a014c68b4041ab56009e0048013027659ec07c81630295006639f81171c7d00360a482a48013006400d8009001a009c10b823707a201040248193031a07da024c217283e066c0818319115a09f2020c18f01e2024c0a480df04421fb40c44027803609e404a96ce803b063c0e5950101250036006801b04f2002404a8019003a085c1e88125026a570c03b84fd08aa52c403293e4803b027400685cf003609e4004809500320ce409381352a46570c03b8aa708aa0de41b8836b00ca4d2c058857511262bb402c8b1d1655003600d827900ae002600c801b0012003400e85cf0092010410b8237004e016ca0f81028083558c0098339027a0924020804f0292044c2728163032208f423c811d16f62e8c1cc854f26b61a0c5d4404f890a04f403f845308aa558c08180e9055615d402a40418b9e009e0c7802701e21db49b3401d803609e400e800d001200640248041042e08dc1e8823f00a2063c0e380f10292013c0338071015606fca654067973e34ac5bd404f8036002400c801d008208dc024821700a2071c0c7858907a209e4037804f080a34ac5e840418092006c09e80410492019c089840500e605dc2c9823d174901ce089823d2941019e08181290b1200ca020c18f038e16241248033880a08f410180c6803b00340048019003609e4019813d042e01042e7956300920074200868d00e603c40a4806680e7016c0d280e8803b085c024823f07a22b6403a82eb003a2afc0a480f102061cfc2568cbb24fa2c02033c18f0396020c0134041806604f410b810f001a002400c801b04f201240208d2b009e014639f805100b709f4456818080a3040c0b68128809f085c024823f031e03c40a481bc8083085c024823f07a22b6403a82eb0082007439f8abf1976052493e8103095a2c02024c1cb0092064a00ec21707a2121400e8b028083063c0e581c70b1210145824033801a12140048019003609e403c807708a600cc020855f0f1a1e142948afb15622b0c07a8183153e2c0c0768402808300cc03b85750492085c11b83d1154a2ab40a487c501e203fc39f8ab88067068c13c8217046e34ac1e88aac803b152415f400d8012006400d80b502ea15bc561800d021e04f40378217181e4e1411f881903e6242c07f400d803609e400c8009016a15bc0ba8ac3170a08dc006801d027201041ed8c25132a133461c824900fe303c2278455006617242018c1b076e280c13d86850bd6301a019c0ed06362d4c26a8c3e803b10e4615400d803a003461e401da5720344264849b0166016c615400d807a4ad461c805b16a6029426a8711187d002600c801b04f20274019848509fa0494a918b61299e05bc004804f003a01442ba9321042a0af4039806701da5f34166947b016235ac96684010b46518c2ac86770019019e13c92b305a20032028d52302de13f409294cf2962121404e87850d1a0af422a867b0d022f8c0f8821501da1c1c116947b0af6014c0a0401d824a2d84004843909fa0494a67809d04f20af4039967b28d2085c1e8801d07f632cc5e4823f022e072a00ec21708720b8407697cd28f602c42028d6b24fa0c3ca3b80e30daa007408b81c6809f04945b080092a4605bc27e94cf2962121404e827900f201dc22a805100ca15d4990821515a2013c19e9368809f0b341b582d1009d019634682251be50146092807908aa01dca6794b1087259ec9eb82252132050406994a28013548c0b784fd024a533ca588485013a00f4ab1831f02820af422a967b038208b410b82f707a203b4be6947b01621294b33830f01c60d4c08b818f0396071c00481590389002624287850d0a169c00440338032006c13c856f024a00cc032804107b60144229927b0136533c63194c5256638dcb088d211a4e13545b4405180ca04d4092856f013a01fc05681b701da014402d814101324acc68b4065806604945b0809d027210e4032807f08a649ec04d94cf18c61ad4b0893c503c6019a032c033026a049404e80ad08b211840db8051028201940438099844e59ba043d3ef2c221e1c3424033826a049404e803d028200cc056927b299e042c03f8c632c2208b422a8764806700f404e84ff036e016c0d04019803609e40f3846700660e1c233952724d604fc282801b0026035405a8175003215cc02083db184a0d3c2978531135a15541ab4041836633dc04c401984f21e6409c8019087230ac3cc87c70f821f343da8c31014230cc0208c228067119c241838f010e558c00d8279016a05d4019857303d230f2019c087016a006c3cc8019006607cc07f82a5019100ce09f80a3013e255c01e808702ea02d4ab1846700664ae426482e32b5651d2052cb53184a061c5c2403389060c7c21a82230cce0f8c9d684b50eae02e42978315059e1ba43e680bb0066085c0c38111184e040c2c48128814700f4241846724d6039402d925d256a199c26484f307c5021e23382bd01a9020e3b6938c80b302941b78c9a809f2b8c13f8b0280831b241e883c91a6d006e009804f03aa010400d804f00fa04b415781d88037006c2338387009e0764027812d0036035407381752a4e08e40ed815319ee02a4ab181bd02220322027caf10035011e0d895888083) (ReplayFast.packedGroup 6 0x7625693ed10ee494400e80390e7e12ac00a8061020249e49ef8062803b12b412980310612018cb448100801301340b084ad005e01a400481012e820a4c01c4009809a01a40048063002705842569689115e21d4a814009805e003c01d8161009a4fb443c88e1026252148a18038800f5b941e89678800b10041ae83df1815000e00195a1000d000e00180130296000c009821f004e00140078006800b000c00981d52a02050a001c0170006064c00481f7000e000c00281cb27da21ec3f8802527e637b40ed400588ce0e1c0018007000a02440ed93c703ee064c01281f308fa0804075814502b6022a002c7f3000d000e00280450006001c93c801f0042085c016801d2a02040c01593550fd24d5c13e402d8042085c0038003000a007c0989279005a010439f80152832039a010c0070262000c002801f24f201147548033003a00dc0818021049201fc2728625040208f40cb819500564d543f487ef0fce4d5c9749307243a00fc0bc940718b20a1414484470c22184c0dd825904ba0f6496c81550fb900fe98a82ab032100de01995010009007e098846725e6007ca9380c10e62183411c8d7302ad00ce0038ea9000649e4002804512220e240ec81cd01ce00cc01284ad006e1064272887110ee21f49288c59007e15a43c283f10d1a4f848998759015205742dd916c808350640ec40379d5200862218020806704dc016d41903a1005627281152e750016003801504f2003c114800303ea08f4002811b042e024c39f84ad023e045493c80ee800b001c00a827903ea003c2c9823d0452000c09b80c1012612b49d2887910e2189412488e100fe506c04285690f0a06640659315080a086c0028c4c803f119c1534015800e4fcc00f400380060114003802d006604e40208043006e053c0ab817d020608bc0c7817908fa13ac5b98ce90fea1fe40c89357117a120c00a85bb0c4a316c9638545094a12e43ba8151241206a201bc043005a000c0198139004a540401b812c808701040168003006600ac021817d03b2040ca008b728087010401680030066549c11c8043105204b2021d50101ce1db45b94041805a00cc09c80072cf6085c020856d0ede010c02381d902f20f4c5968d29033a06b4a374047805a000c01981392cf6085c02080430056011c0dc82a90259011e0128045006e0074256864280871ce439f81c48083001c3129633008500de0e8803f095a1cdc3214033800e1a3c0488033006e091488b807b24260dea01bcea9000d00ce10c8006805b000c02284430042009e9f980068043101410d800518ea164c2c581768007001c01380030042066c0d58093095a137c0168139010a079462c402d9d520102010c007001e02345e040038006009c009806b0012066c0d5806d0456024c07780d9095a11f426f815b061a162406d887110ee1844309921d2432224492885430a8a1b0462d827d09761a0c39e83a30111002601480068007009c00380090042066c0d5806d0456024c0658037000500860909419001d00260038121004e120c0108093002a00cc2dd804708a611540858219003e04e400480850ada1a1439b967b044a085c3b7802c808f06ac0cd84ad008e04e404281e518b5011eaa1824f00830d2410b40218906048400796d3011a255c01e845308aa0c7c235816504de00842b6816705ee171468884cb0d0a211424f40218d224fa401086808067066c0d5809301b212b4186887724a212ac12a4027800e4f1c0d58027000e4f1c0cd93c302720214a9382392b565d6410b4027800e4f1c0cd80272062032a013c007278e036423393c3003e029c202821b03d2131a00fc00f00f9000e256800702fe01ac26f815f094219e400f97d5124212fc001873f0e7a1cd408c861110fe1264407888e801304e442240078026002400382128037162c9aa83632e39001e312801b0012001c083801703c205a425680270256164c9d2823d10f221c4470887d2836043409c81f90b4e16ecac483ea804f00240038107095a006c00b81e12e9e0fac9d2903110e206bc43e8485008d006e004801703c2035c00d812b000e041c0b4830d0b12161443c808111c25c7410b824900665aaa00dc00901ae002400381690036023c61d80808037041c0b484ad048a005c0f08077021e048c0fd4007802600241098467070e001c0228132800f001c0048081035e035cab183eb006e248444387fd01aa0612003c0070012005c0b481e1035e4954438921d01aa0372003c0090102005c0b481e1035e05ec0b4801703c231ec00386250b1206bc2e7963302ea02fc2028c2d04060036604805d24d50026006801b0012004c07c814b02c604ea004c6a70011006eba08008801b005c004c009003609e4009821f0082003409d8027042e12f40a38051013a033c09293b2801b0104004801b04f2004cad5821708020da4233813f2a4e012407c8d2b001a051c278856525a214b43d793430aba1204966404989ee0274a67819e8083004c004821f0036010410b83d1047e012409d8117097a1cfc0a3885d009e014602d80f8809f13f4a58833524fa0be2024c0130012087c00d8041042e08fc1e8827900921a7c097873903ba2c1c65c8d2f00de14845ea811120b203e2024c4670036010410b83d100260024106820504f2012407c8149022200340a384f10aca))) (q (ReplayFast.packedGroup 5 0x162493988790b4e1f7c2ee86ff001e001400680010436101411e97668027002c00d84532ada000c00e8012803704f4000957d012e01fa005c0030036004c098800a803700ac0088017001a00b410b400b8022005c00682170056002c009802d0005002e0088017001a085c39f8019001200ac00a80230482506400280fd001e162c31c88dd242e13a4005801a8033004400b800d0032001411e87372eaa000a00cc01927e6004a00cc0192cf6000c00ec02b294e009a00cc7990022005c282876f0032000400880170f3214143b7817f001a001404a84012751006610b83d5022e05fc0088017001a1cdc3cc85050032009c04e812517ee2f642b884fd019e52c469c83210161006608b8011002e003413e88b310be0914312826d04660c8c1208364800f00440038018802b0054002801d0a0a009400b800d00520084a808002802b024400e8505004a005c0068029004200c42b480090e6e49e401396cf002a085a018c01d00625b3c10b80090a0a009400b800d0e6e0ce4ae24031803a14140128017001a00a401093e3004e5b3c10b873f002b0054001401d803e001c1c48018800f001c006801f153a007c00e802f8002079a003c007000a195c5788024800f195c00380118a0a0092003c01104f200040bf8095000e49ac00f40078002008413c817f012a080411e80072d9e085a016c117065500ae00080208007000c0b040278006040200cc00300d1004e0018062801f000c02f400d800600e2004c00300690016001802e8003000c013800f0012013400081012e8200e4233802f01aa416415e8161094a0a4c0344001800600240268027001e018c01780f3002601840ba814d0002003401c95fb042e08ec088824d0c3e513c1828004801b000c013800f00c6004c030800d009607ac45c8873249a0582006c0030026009c315802f047a0004007806300c2053407981750012013401e84372ac600ac6178c2b181a30b42fa85df0d3e1f045dc9337086610c403780cd287a181a000c003004e003c031801300c20534079817500120134017805f0002080c03480170072162c202800d1859004e0018009009a009c017813f290a00e41c480692d8e0582004c003004e003c0318009042e59ec00981008013000c013800f00c614140048017007200bc11e8018804f000ca71803906da085c120808f004e49ac026801980320582015c0030b260582013c0030602018a012c00300110086001803a803f000c026401d82fe0042004c01d001201340b084ad049e22ec189808f00c600ec9f6887724a25a240828100803b01a4004804d02c212b410b801d0076538c01c860f040d) (q (ReplayFast.packedGroup 1 0xac9f98005002e54040064009805e0004578801e8003002c00981372832004c00a800b003200240088017001a00ac00280fd001e0824124800324aa) (ReplayFast.packedGroup 0 0xe000400f80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41377 : (runProg 6 (evenMask 217) (s41377,get4 s41377 0) p41377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h36 h38 h44 h48 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s41377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R Z7166 u71 71),(R u1 Z3 1)⟩,⟨(R u18 Z1001 18),Z4412,Z7849,(R u18 Z1001 18)⟩,⟨Z1656,(R Z5188 u56 56),Z1656,Z1656⟩,⟨Z2692,(R Z6318 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z320,Z3645,(R Z7424 u98 98),Z320⟩,⟨Z1212,(R Z4680 u56 56),Z1212,Z1212⟩,⟨(R u101 Z1995 101),(R Z5390 u48 48),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2856,(R Z6556 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z647,Z3862,(R Z7652 u104 104),Z647⟩,⟨(R u27 Z1398 27),(R Z4850 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R Z5656 u48 48),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3069 44),Z6784,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z778,(R Z4164 u48 48),(R Z7737 u98 98),Z778⟩,⟨Z1539,(R Z5063 u36 36),Z1539,Z1539⟩,⟨Z2537,(R Z5958 u71 71),Z2537,Z2537⟩,⟨Z3239,(R Z7063 u71 71),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3473,(R Z7333 u98 98),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1041 u82 82),Z4492,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1786 u36 36),(R Z5251 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),(R Z6464 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3699,Z7443,(R u65 Z443 65)⟩,⟨Z1241,(R Z4745 u8 8),Z1241,Z1241⟩,⟨(R u121 Z2106 121),(R Z5427 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2910 u104 104),(R Z6606 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u70 Z699 70),Z3890,Z7677,(R u70 Z699 70)⟩,⟨(R u91 Z1430 91),(R Z4874 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,(R Z5725 u48 48),Z2367,Z2367⟩,⟨(R u121 Z3136 121),Z6828,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z813,(R Z4240 u56 56),(R Z7760 u98 98),Z813⟩,⟨(R u27 Z1559 27),(R Z5092 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6010,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3277,(R Z7107 u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7351,(R u65 Z130 65)⟩,⟨(R u18 Z1113 18),Z4552,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5296 u48 48),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2792,Z6490,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z522 27),Z3757,(R Z7463 u104 104),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4776 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,(R (R Z5469 u36 36) u56 56),Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6664,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4028 u8 8),(R Z7695 u98 98),(R u74 Z716 74)⟩,⟨Z1504,(R Z4902 u8 8),Z1504,Z1504⟩,⟨(R Z2403 u48 48),(R (R (R Z5770 u36 36) u48 48) u56 56),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3179,(R Z6848 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4284,Z7784,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z5132,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R (R Z6138 u71 71) u104 104),Z2632,Z2632⟩,⟨Z3304,(R Z7125 u71 71),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3604,(R Z7372 u104 104),(R Z188 u66 66)⟩,⟨Z1158,Z4620,Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R Z5356 u48 48),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2829 u56 56),(R Z6533 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z586 u10 10),Z3816,Z7487,(R Z586 u10 10)⟩,⟨(R u91 Z1380 91),(R Z4811 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2281 37),(R Z5550 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2977 121),(R Z6746 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,(R Z4096 u48 48),Z7719,Z747⟩,⟨Z1520,Z4982,Z1520,Z1520⟩,⟨Z2433,(R Z5820 u48 48),Z2433,Z2433⟩,⟨Z3201,Z6874,Z3201,Z3201⟩⟩,⟨⟨(R u27 Z954 27),Z4336,(R Z7811 u104 104),(R u27 Z954 27)⟩,⟨Z1629,(R Z5151 u36 36),Z1629,Z1629⟩,⟨Z2675,(R Z6254 u98 98),Z2675,Z2675⟩,⟨Z3337,(R Z7143 u71 71),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7171 u71 71),(R u1 Z9 1)⟩,⟨Z1008,(R Z4432 u36 36),Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5202,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2698,Z6338,Z2698,Z2698⟩⟩,⟨⟨(R Z324 u8 8),Z3661,Z7429,(R Z324 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4696 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5400 u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2887,(R Z6560 u98 98),Z2887,Z2887⟩⟩,⟨⟨(R Z668 u69 69),Z3873,Z7658,(R Z668 u69 69)⟩,⟨(R u27 Z1402 27),(R Z4856 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2339,(R Z5688 u48 48),Z2339,Z2339⟩,⟨(R Z3099 u108 108),Z6789,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4176 u56 56),(R (R Z7742 u98 98) u104 104),(R Z798 u8 8)⟩,⟨Z1543,(R Z5069 u56 56),Z1543,Z1543⟩,⟨Z2553,Z5982,Z2553,Z2553⟩,⟨Z3247,(R Z7067 u71 71),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z7338,Z88⟩,⟨(R u85 Z1075 85),Z4508,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1799,(R Z5269 u36 36),Z1799,Z1799⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6473,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z497 74),Z3741,(R Z7448 u98 98),(R u74 Z497 74)⟩,⟨Z1245,(R Z4753 u8 8),Z1245,Z1245⟩,⟨(R u44 Z2119 44),(R Z5436 u48 48),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2930 121),(R Z6617 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z3976 u8 8),Z7681,(R u74 Z704 74)⟩,⟨Z1470,(R (R (R Z4885 u8 8) u48 48) u56 56),Z1470,Z1470⟩,⟨Z2374,(R Z5736 u48 48),Z2374,Z2374⟩,⟨(R u121 Z3143 121),Z6834,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z818,Z4256,(R Z7765 u98 98),Z818⟩,⟨(R u27 Z1566 27),Z5101,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,Z6020,Z2600,Z2600⟩,⟨Z3291,(R Z7112 u71 71),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3575,(R Z7356 u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 (R u70 Z1129 70) 85),(R Z4568 u36 36),(R u85 (R u70 Z1129 70) 85),(R u85 (R u70 Z1129 70) 85)⟩,⟨(R u37 Z1881 37),(R Z5317 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2797,(R Z6494 u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z3783,(R Z7467 u104 104),(R u91 Z541 91)⟩,⟨Z1307,(R Z4786 u8 8),Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R Z5489 u48 48),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z6694,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z726,(R (R Z4036 u8 8) u56 56),Z7700,Z726⟩,⟨Z1508,(R Z4911 u36 36),Z1508,Z1508⟩,⟨Z2412,(R Z5774 u36 36),Z2412,Z2412⟩,⟨Z3186,Z6853,Z3186,Z3186⟩⟩,⟨⟨(R u18 Z894 18),(R Z4299 u56 56),Z7789,(R u18 Z894 18)⟩,⟨Z1614,(R Z5138 u36 36),Z1614,Z1614⟩,⟨Z2642,(R Z6156 u71 71),Z2642,Z2642⟩,⟨Z3308,(R (R (R Z7129 u71 71) u98 98) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3616,(R Z7376 u104 104),(R Z193 u66 66)⟩,⟨(R Z1170 u21 21),(R Z4636 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z5363 u36 36),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2834,(R (R Z6537 u98 98) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z602 74),Z3824,Z7637,(R u74 Z602 74)⟩,⟨(R u91 Z1384 91),(R Z4827 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),Z5587,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2981 121),Z6768,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4112,Z7723,Z754⟩,⟨Z1527,(R Z5005 u48 48),Z1527,Z1527⟩,⟨Z2471,(R Z5844 u48 48),Z2471,Z2471⟩,⟨Z3205,Z6879,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z971 91),Z4352,(R Z7816 u104 104),(R u91 Z971 91)⟩,⟨Z1641,(R Z5156 u36 36),Z1641,Z1641⟩,⟨Z2679,Z6270,Z2679,Z2679⟩,⟨Z3352,(R (R Z7148 u71 71) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,Z7298,(R u1 Z16 1)⟩,⟨Z1032,Z4452,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5216,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2706 37),(R Z6453 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u70 Z393 70),Z3668,(R Z7434 u98 98),(R u70 Z393 70)⟩,⟨Z1233,(R Z4712 u56 56),Z1233,Z1233⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z5410,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2894,(R Z6572 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z674,Z3879,(R Z7663 u104 104),Z674⟩,⟨(R u91 Z1422 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z5700,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R Z3103 u108 108),(R Z6819 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4192,(R (R Z7746 u98 98) u104 104),(R (R Z802 u8 8) u48 48)⟩,⟨Z1547,Z5077,Z1547,Z1547⟩,⟨(R u18 Z2559 18),(R Z5990 u98 98),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3259,(R Z7073 u71 71),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,Z7342,(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4524,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1814,(R Z5274 u36 36),Z1814,Z1814⟩,⟨(R (R Z2774 u38 38) u56 56),Z6478,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3746,(R Z7452 u98 98),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1249,(R (R Z4761 u8 8) u48 48),Z1249,Z1249⟩,⟨Z2134,(R Z5450 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2934 121),(R Z6622 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R u70 Z708 70) 74),(R Z3996 u8 8),Z7686,(R u74 (R u70 Z708 70) 74)⟩,⟨Z1483,(R (R Z4890 u8 8) u56 56),Z1483,Z1483⟩,⟨Z2379,Z5750,Z2379,Z2379⟩,⟨Z3158,(R Z6839 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z822,Z4265,(R Z7770 u104 104),Z822⟩,⟨(R u91 Z1580 91),(R Z5117 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,(R Z6112 u71 71),Z2616,Z2616⟩,⟨Z3296,(R Z7116 u71 71),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z172,Z3591,(R Z7360 u98 98),Z172⟩,⟨Z1136,(R Z4584 u36 36),Z1136,Z1136⟩,⟨(R u101 Z1890 101),(R Z5333 u48 48),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2803,(R Z6502 u104 104),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z554 91),Z3789,Z7477,(R u91 Z554 91)⟩,⟨(R Z1355 u82 82),(R (R Z4792 u8 8) u48 48),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2226 44),(R Z5495 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),(R Z6733 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z732,Z4052,Z7704,Z732⟩,⟨Z1512,Z4929,Z1512,Z1512⟩,⟨Z2420,(R Z5780 u36 36),Z2420,Z2420⟩,⟨Z3193,(R Z6859 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u18 Z904 18),Z4304,(R Z7803 u104 104),(R u18 Z904 18)⟩,⟨Z1620,Z5142,Z1620,Z1620⟩,⟨Z2649,(R Z6166 u71 71),Z2649,Z2649⟩,⟨Z3312,(R (R Z7134 u71 71) u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3632,Z7386,(R u70 Z288 70)⟩,⟨Z1183,(R Z4652 u48 48),Z1183,Z1183⟩,⟨(R u37 Z1961 37),Z5372,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,(R Z6547 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R Z616 u108 108),Z3837,(R Z7643 u98 98),(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),(R Z4835 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z5602,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6773,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z766,Z4128,Z7727,Z766⟩,⟨Z1531,(R Z5022 u48 48),Z1531,Z1531⟩,⟨(R Z2485 u104 104),(R Z5852 u48 48),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3209,Z6883,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z980 91),Z4360,Z7835,(R u91 Z980 91)⟩,⟨Z1648,(R Z5173 u48 48),Z1648,Z1648⟩,⟨Z2684,Z6305,Z2684,Z2684⟩,⟨Z3359,(R Z7158 u71 71),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3469,Z7303,(R u65 Z27 65)⟩,⟨(R Z1037 u82 82),Z4468,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5225 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),Z6458,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z429 u10 10),Z3691,Z7439,(R Z429 u10 10)⟩,⟨Z1237,Z4728,Z1237,Z1237⟩,⟨Z2086,Z5415,Z2086,Z2086⟩,⟨Z2903,Z6588,Z2903,Z2903⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z3883,Z7673,(R (R Z692 u6 6) u10 10)⟩,⟨(R u91 Z1426 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2359,(R Z5711 u36 36),Z2359,Z2359⟩,⟨(R u57 Z3112 57),Z6824,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z809,(R Z4216 u36 36),(R Z7756 u98 98),Z809⟩,⟨Z1552,Z5088,Z1552,Z1552⟩,⟨Z2578,(R Z5998 u104 104),Z2578,Z2578⟩,⟨Z3264,(R Z7078 u71 71),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,Z7347,(R u65 Z116 65)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5285 u48 48),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6483,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3752,Z7458,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4766 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2170,(R Z5460 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z6654,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4012 u8 8) u36 36),(R Z7691 u98 98),(R u70 Z712 70)⟩,⟨Z1500,(R Z4895 u8 8),Z1500,Z1500⟩,⟨Z2394,(R Z5762 u36 36),Z2394,Z2394⟩,⟨Z3173,(R Z6844 u98 98),Z3173,Z3173⟩⟩,⟨⟨Z826,Z4271,(R Z7774 u104 104),Z826⟩,⟨(R u91 Z1590 91),Z5127,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z6130 u71 71) u98 98),Z2623,Z2623⟩,⟨Z3300,(R (R Z7120 u71 71) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z184,Z3596,Z7366,Z184⟩,⟨Z1154,Z4604,Z1154,Z1154⟩,⟨(R u101 Z1895 101),Z5349,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,Z6512,Z2819,Z2819⟩⟩,⟨⟨Z560,Z3810,Z7483,Z560⟩,⟨(R u27 Z1372 27),(R Z4802 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z5535 u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R u121 Z2973 121),(R (R Z6740 u71 71) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z738,Z4080,(R Z7709 u104 104),Z738⟩,⟨Z1516,Z4961,Z1516,Z1516⟩,⟨Z2429,(R Z5787 u36 36),Z2429,Z2429⟩,⟨Z3197,Z6869,Z3197,Z3197⟩⟩,⟨⟨(R u18 Z909 18),Z4320,(R Z7807 u104 104),(R u18 Z909 18)⟩,⟨Z1624,Z5146,Z1624,Z1624⟩,⟨(R (R Z2668 u36 36) u56 56),Z6246,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3316,(R Z7139 u71 71),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z3639,Z7392,(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨Z1201,(R Z4664 u48 48),Z1201,Z1201⟩,⟨(R u37 Z1971 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2852,(R Z6552 u98 98),Z2852,Z2852⟩⟩,⟨⟨Z640,Z3858,(R Z7648 u98 98),Z640⟩,⟨Z1394,(R (R Z4839 u8 8) u36 36),Z1394,Z1394⟩,⟨(R u101 Z2313 101),(R Z5636 u48 48),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6778,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4148,Z7732,(R Z774 u71 71)⟩,⟨Z1535,(R Z5043 u56 56),Z1535,Z1535⟩,⟨(R u57 Z2499 57),Z5856,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3232,(R (R Z7058 u71 71) u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u18 Z990 18),(R Z4384 u36 36),Z7841,(R u18 Z990 18)⟩,⟨Z1652,Z5178,Z1652,Z1652⟩,⟨Z2688,(R Z6311 u98 98),Z2688,Z2688⟩,⟨Z3386,(R Z7162 u71 71),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7167 u71 71),(R u1 Z5 1)⟩,⟨(R u18 Z1002 18),Z4416,Z7850,(R u18 Z1002 18)⟩,⟨Z1657,Z5190,Z1657,Z1657⟩,⟨Z2693,(R Z6320 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R Z321 u8 8),Z3647,Z7425,(R Z321 u8 8)⟩,⟨(R Z1223 u56 56),Z4684,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z1996 101),(R Z5397 u48 48),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2857,(R Z6557 u98 98),Z2857,Z2857⟩⟩,⟨⟨Z656,Z3864,Z7654,Z656⟩,⟨(R u27 Z1399 27),(R (R Z4852 u8 8) u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,Z5657,Z2325,Z2325⟩,⟨Z3074,(R Z6785 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z780,Z4168,(R Z7738 u98 98),Z780⟩,⟨Z1540,Z5064,Z1540,Z1540⟩,⟨Z2541,Z5966,Z2541,Z2541⟩,⟨Z3240,(R Z7064 u71 71),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3475,Z7334,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1069 85),Z4496,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1787 u36 36),(R Z5258 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z6469,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3726,(R Z7444 u98 98),(R u65 Z450 65)⟩,⟨Z1242,(R (R Z4747 u8 8) u56 56),Z1242,Z1242⟩,⟨Z2112,Z5431,Z2112,Z2112⟩,⟨(R Z2911 u104 104),(R Z6610 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z701,Z3891,Z7678,Z701⟩,⟨Z1447,(R (R Z4876 u8 8) u48 48),Z1447,Z1447⟩,⟨Z2368,Z5730,Z2368,Z2368⟩,⟨(R u121 Z3137 121),(R Z6829 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z815,Z4244,(R Z7761 u98 98),Z815⟩,⟨(R u27 Z1560 27),(R Z5095 u48 48),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6014,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7108 u71 71) u98 98),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3570,Z7352,(R Z139 u71 71)⟩,⟨(R u85 Z1123 85),(R Z4556 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5297 u48 48),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2793,Z6491,Z2793,Z2793⟩⟩,⟨⟨(R u27 Z524 27),Z3763,(R Z7464 u104 104),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4777 u8 8) u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,(R Z5472 u36 36),Z2211,Z2211⟩,⟨(R u121 Z2944 121),Z6666,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4032 u8 8),(R Z7696 u98 98),(R u70 Z717 70)⟩,⟨Z1505,(R Z4903 u8 8),Z1505,Z1505⟩,⟨(R Z2404 u48 48),(R (R Z5771 u36 36) u48 48),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3180,Z6850,Z3180,Z3180⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4288 u48 48),Z7785,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z5135,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2633,(R (R Z6140 u71 71) u104 104),Z2633,Z2633⟩,⟨Z3305,(R Z7126 u71 71),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3613,(R Z7373 u104 104),(R Z189 u66 66)⟩,⟨Z1167,(R Z4624 u48 48),Z1167,Z1167⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5360,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2830 u56 56),(R Z6534 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z592 74),Z3817,Z7488,(R u74 Z592 74)⟩,⟨(R u91 Z1381 91),(R (R Z4819 u8 8) u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2284 37),(R Z5567 u48 48),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2978 121),(R Z6747 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z749,Z4100,Z7720,Z749⟩,⟨Z1522,Z4989,Z1522,Z1522⟩,⟨Z2434,Z5829,Z2434,Z2434⟩,⟨Z3202,Z6875,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z964 91),Z4340,(R Z7812 u104 104),(R u91 Z964 91)⟩,⟨Z1631,(R (R Z5153 u36 36) u56 56),Z1631,Z1631⟩,⟨Z2676,Z6258,Z2676,Z2676⟩,⟨Z3339,(R Z7144 u71 71),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3447,Z7295,(R u1 Z10 1)⟩,⟨Z1009,Z4436,Z1009,Z1009⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5211,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2699,Z6341,Z2699,Z2699⟩⟩,⟨⟨Z326,Z3663,Z7431,Z326⟩,⟨Z1229,Z4700,Z1229,Z1229⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5401 u48 48),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2889,(R Z6562 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R Z669 u69 69),Z3874,Z7659,(R Z669 u69 69)⟩,⟨(R u27 Z1403 27),(R Z4857 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R Z5690 u48 48),Z2348,Z2348⟩,⟨Z3100,Z6790,Z3100,Z3100⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4180,(R (R Z7743 u98 98) u104 104),(R (R Z799 u8 8) u48 48)⟩,⟨Z1544,Z5070,Z1544,Z1544⟩,⟨(R u18 Z2554 18),Z5984,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3251,(R Z7070 u71 71),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,Z7339,(R u1 Z89 1)⟩,⟨(R u85 Z1077 85),Z4512,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1811,(R (R Z5270 u36 36) u48 48),Z1811,Z1811⟩,⟨Z2753,Z6474,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z498 74),Z3742,(R Z7449 u98 98),(R u74 Z498 74)⟩,⟨Z1246,(R Z4754 u8 8),Z1246,Z1246⟩,⟨Z2122,(R Z5439 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2931 121),(R Z6618 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u70 Z705 70),(R Z3980 u8 8),Z7682,(R u70 Z705 70)⟩,⟨(R Z1473 u21 21),(R (R Z4886 u8 8) u48 48),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2376,(R Z5737 u48 48),Z2376,Z2376⟩,⟨(R u121 Z3144 121),Z6836,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z819,Z4261,(R Z7766 u98 98),Z819⟩,⟨(R u27 Z1570 27),Z5104,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2604,Z6022,Z2604,Z2604⟩,⟨Z3292,(R Z7113 u71 71),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3577,(R Z7357 u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1130 85),(R Z4572 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1885 37),(R Z5320 u48 48),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2800,(R Z6496 u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z544 91),Z3784,Z7474,(R u91 Z544 91)⟩,⟨(R Z1330 u10 10),(R Z4787 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2220 u108 108),(R (R Z5490 u48 48) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z6702,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z727,(R Z4040 u8 8),Z7701,Z727⟩,⟨Z1509,(R Z4914 u48 48),Z1509,Z1509⟩,⟨Z2414,(R (R Z5775 u36 36) u56 56),Z2414,Z2414⟩,⟨Z3187,Z6855,Z3187,Z3187⟩⟩,⟨⟨(R u18 Z896 18),(R Z4300 u56 56),Z7790,(R u18 Z896 18)⟩,⟨Z1615,Z5139,Z1615,Z1615⟩,⟨Z2644,(R Z6158 u71 71),Z2644,Z2644⟩,⟨Z3309,(R (R Z7131 u71 71) u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3617,Z7383,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1176 85),Z4640,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,(R Z5366 u48 48),Z1958,Z1958⟩,⟨Z2837,(R (R Z6538 u98 98) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z603 74),Z3825,Z7638,(R u74 Z603 74)⟩,⟨(R u91 Z1385 91),(R Z4829 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),(R Z5591 u48 48),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),(R Z6769 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z757,Z4116,Z7724,Z757⟩,⟨Z1528,Z5010,Z1528,Z1528⟩,⟨Z2477,(R (R Z5849 u48 48) u56 56),Z2477,Z2477⟩,⟨Z3206,Z6880,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z973 91),(R Z4353 u56 56),(R Z7817 u104 104),(R u91 Z973 91)⟩,⟨Z1642,(R Z5158 u48 48),Z1642,Z1642⟩,⟨Z2680,Z6274,Z2680,Z2680⟩,⟨Z3353,(R (R Z7149 u71 71) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7299 u104 104),(R u1 Z18 1)⟩,⟨Z1034,(R Z4456 u56 56),Z1034,Z1034⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5217,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),(R Z6454 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z396,Z3670,Z7435,Z396⟩,⟨Z1234,(R Z4716 u56 56),Z1234,Z1234⟩,⟨(R u57 Z2067 57),Z5411,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2896,Z6578,Z2896,Z2896⟩⟩,⟨⟨Z675,Z3880,(R Z7664 u104 104),Z675⟩,⟨(R u91 Z1423 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R Z5708 u36 36),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,Z6820,Z3105,Z3105⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4196,(R (R Z7747 u98 98) u104 104),(R (R Z803 u8 8) u48 48)⟩,⟨Z1548,(R Z5078 u36 36),Z1548,Z1548⟩,⟨(R u18 Z2560 18),(R Z5991 u98 98),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3260,(R (R Z7074 u71 71) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R Z7343 u98 98),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4527 u48 48),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1815,(R Z5275 u36 36),Z1815,Z1815⟩,⟨(R (R Z2776 u38 38) u56 56),Z6480,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3747,(R Z7453 u104 104),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1250,(R Z4762 u8 8),Z1250,Z1250⟩,⟨(R u74 Z2150 74),(R Z5454 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2936 121),(R Z6624 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4000 u8 8),Z7687,(R u74 Z709 74)⟩,⟨(R u85 Z1487 85),(R Z4891 u8 8),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2380,(R (R Z5754 u36 36) u48 48),Z2380,Z2380⟩,⟨Z3160,(R (R Z6840 u98 98) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z823,Z4267,(R Z7771 u104 104),Z823⟩,⟨(R u91 Z1584 91),(R Z5120 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2618,(R Z6122 u71 71),Z2618,Z2618⟩,⟨Z3297,(R Z7117 u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z174,Z3593,(R Z7361 u98 98),Z174⟩,⟨(R u70 Z1137 70),(R Z4588 u36 36),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u101 Z1891 101),Z5340,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,(R Z6503 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z555 91),Z3791,Z7479,(R u91 Z555 91)⟩,⟨(R u27 Z1363 27),(R Z4793 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2227 44),Z5496,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),(R Z6736 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z733,Z4060,(R Z7706 u104 104),Z733⟩,⟨Z1513,(R Z4930 u48 48),Z1513,Z1513⟩,⟨Z2421,(R Z5782 u36 36),Z2421,Z2421⟩,⟨Z3194,(R Z6860 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u18 Z905 18),Z4308,(R Z7804 u104 104),(R u18 Z905 18)⟩,⟨Z1621,Z5143,Z1621,Z1621⟩,⟨Z2651,Z6233,Z2651,Z2651⟩,⟨Z3313,(R (R Z7135 u71 71) u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3633,Z7388,(R u70 Z289 70)⟩,⟨(R u85 Z1187 85),(R Z4656 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1962 37),(R Z5374 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,(R Z6548 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z618,Z3840,(R (R Z7644 u98 98) u104 104),Z618⟩,⟨(R u91 Z1390 91),(R Z4836 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z5608 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6774,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4131,Z7729,(R Z771 u71 71)⟩,⟨Z1532,(R Z5029 u48 48),Z1532,Z1532⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5853 u56 56),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3210,(R Z7053 u71 71),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z982 91),Z4364,Z7837,(R u91 Z982 91)⟩,⟨Z1649,(R (R Z5174 u48 48) u56 56),Z1649,Z1649⟩,⟨Z2685,Z6306,Z2685,Z2685⟩,⟨Z3382,(R Z7159 u71 71),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3470,Z7304,(R u65 Z31 65)⟩,⟨(R Z1038 u82 82),Z4472,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5228 u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R Z6461 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3692,Z7440,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1238,Z4732,Z1238,Z1238⟩,⟨(R u121 Z2093 121),Z5416,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2906 u104 104),Z6590,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z694 u10 10),Z3884,Z7674,(R Z694 u10 10)⟩,⟨(R u91 Z1427 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2361,(R Z5714 u36 36),Z2361,Z2361⟩,⟨(R u57 Z3117 57),Z6825,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z810,Z4224,(R Z7757 u98 98),Z810⟩,⟨Z1553,Z5089,Z1553,Z1553⟩,⟨(R Z2588 u98 98),(R Z5999 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3265,(R Z7079 u71 71),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,Z7348,(R u65 Z117 65)⟩,⟨(R u18 Z1106 18),(R Z4540 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5293 u48 48),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2781,Z6486,Z2781,Z2781⟩⟩,⟨⟨Z512,Z3753,Z7459,Z512⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4767 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2171 44),Z5462,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2940 121),Z6660,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,(R Z4016 u8 8),(R Z7692 u98 98),Z713⟩,⟨Z1501,(R (R Z4898 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2395,(R Z5765 u36 36),Z2395,Z2395⟩,⟨Z3174,(R Z6845 u98 98),Z3174,Z3174⟩⟩,⟨⟨Z827,Z4272,(R Z7775 u104 104),Z827⟩,⟨(R u91 Z1591 91),(R Z5128 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,(R (R Z6131 u71 71) u98 98),Z2626,Z2626⟩,⟨Z3301,(R Z7122 u71 71),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z185,Z3599,Z7367,Z185⟩,⟨Z1155,(R Z4608 u56 56),Z1155,Z1155⟩,⟨(R u101 Z1896 101),Z5350,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,Z6521,Z2821,Z2821⟩⟩,⟨⟨Z565,Z3811,Z7484,Z565⟩,⟨(R u27 Z1377 27),(R (R Z4806 u8 8) u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z5542 u36 36),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2974 121),(R Z6742 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,(R Z4084 u36 36),(R Z7710 u104 104),Z739⟩,⟨Z1517,(R Z4962 u56 56),Z1517,Z1517⟩,⟨Z2430,(R Z5788 u36 36),Z2430,Z2430⟩,⟨Z3198,Z6871,Z3198,Z3198⟩⟩,⟨⟨Z936,Z4324,(R Z7808 u104 104),Z936⟩,⟨Z1626,Z5147,Z1626,Z1626⟩,⟨(R (R Z2670 u36 36) u56 56),Z6247,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3317,(R Z7140 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z3641,Z7393,(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1202,(R Z4668 u48 48),Z1202,Z1202⟩,⟨(R u37 Z1972 37),(R Z5379 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R Z6553 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z642,Z3859,(R Z7649 u98 98),Z642⟩,⟨(R u27 Z1395 27),(R (R Z4842 u8 8) u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z5639 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6781,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4152 u36 36),(R (R Z7733 u98 98) u104 104),(R Z775 u71 71)⟩,⟨Z1536,Z5058,Z1536,Z1536⟩,⟨(R u121 Z2516 121),(R Z5857 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3233,(R Z7059 u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u18 Z992 18),(R Z4396 u48 48),Z7843,(R u18 Z992 18)⟩,⟨Z1653,(R Z5179 u56 56),Z1653,Z1653⟩,⟨Z2689,(R Z6312 u98 98),Z2689,Z2689⟩,⟨Z3388,(R Z7163 u71 71),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z7168 u71 71),(R u1 Z6 1)⟩,⟨(R u18 Z1003 18),Z4424,Z7852,(R u18 Z1003 18)⟩,⟨Z1658,Z5193,Z1658,Z1658⟩,⟨Z2695,Z6325,Z2695,Z2695⟩⟩,⟨⟨(R Z322 u8 8),Z3649,(R Z7426 u104 104),(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4688,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),(R Z5398 u48 48),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z6558 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z665 u69 69),Z3866,Z7655,(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),(R Z4853 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R (R Z5668 u36 36) u56 56),Z2329,Z2329⟩,⟨Z3089,Z6787,Z3089,Z3089⟩⟩,⟨⟨Z783,Z4172,(R Z7739 u98 98),Z783⟩,⟨Z1541,(R Z5066 u48 48),Z1541,Z1541⟩,⟨Z2547,Z5970,Z2547,Z2547⟩,⟨Z3245,(R Z7065 u71 71),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7335 u104 104),(R u1 Z39 1)⟩,⟨(R u85 Z1070 85),(R Z4500 u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1788 u36 36),(R Z5261 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6470,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3727,(R (R Z7445 u98 98) u104 104),(R u74 Z488 74)⟩,⟨Z1243,(R Z4751 u8 8),Z1243,Z1243⟩,⟨Z2117,Z5432,Z2117,Z2117⟩,⟨(R u57 Z2923 57),(R Z6614 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z3934 u36 36),Z7679,(R u74 (R u70 Z702 70) 74)⟩,⟨(R Z1468 u21 21),(R (R Z4879 u8 8) u56 56),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2369,(R (R Z5734 u48 48) u56 56),Z2369,Z2369⟩,⟨(R u121 Z3138 121),(R Z6831 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z816,Z4248,(R Z7763 u98 98),Z816⟩,⟨(R u27 Z1564 27),Z5096,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6016,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7109 u71 71),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7353 u98 98),Z141⟩,⟨(R u85 (R u70 Z1124 70) 85),(R Z4560 u36 36),(R u85 (R u70 Z1124 70) 85),(R u85 (R u70 Z1124 70) 85)⟩,⟨(R u37 Z1879 37),(R Z5299 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,Z6492,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z529 27),Z3775,(R Z7465 u104 104),(R u27 Z529 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4778 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,(R Z5474 u48 48),Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z6670,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,(R (R Z4033 u8 8) u56 56),(R Z7697 u104 104),Z724⟩,⟨Z1506,Z4904,Z1506,Z1506⟩,⟨(R Z2406 u48 48),(R (R Z5772 u36 36) u48 48),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3181,Z6851,Z3181,Z3181⟩⟩,⟨⟨(R u18 Z884 18),Z4292,Z7786,(R u18 Z884 18)⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨Z2639,(R Z6150 u71 71),Z2639,Z2639⟩,⟨Z3306,(R Z7127 u71 71),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3614,(R Z7374 u104 104),(R Z190 u66 66)⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨(R u101 Z1939 101),Z5361,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),(R Z6535 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z593 74),Z3818,(R Z7633 u98 98),(R u74 Z593 74)⟩,⟨(R u91 Z1382 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z5568 u48 48) u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),Z6764,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z751,Z4104,Z7721,Z751⟩,⟨Z1524,Z4991,Z1524,Z1524⟩,⟨Z2464,(R (R Z5839 u48 48) u56 56),Z2464,Z2464⟩,⟨Z3203,Z6876,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z967 91),(R Z4344 u48 48),(R Z7814 u104 104),(R u91 Z967 91)⟩,⟨Z1636,(R Z5154 u36 36),Z1636,Z1636⟩,⟨Z2677,Z6260,Z2677,Z2677⟩,⟨Z3341,(R (R Z7146 u71 71) u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,Z7296,(R u1 Z11 1)⟩,⟨Z1021,(R Z4444 u48 48),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5212 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,Z6343,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z390 70),Z3665,Z7432,(R u70 Z390 70)⟩,⟨Z1230,Z4704,Z1230,Z1230⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R Z5404 u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2890,(R Z6564 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R Z670 u69 69),Z3875,(R Z7661 u104 104),(R Z670 u69 69)⟩,⟨(R u27 Z1404 27),(R Z4858 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z5691 u48 48),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z3101 u108 108),Z6791,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z800 u48 48),Z4184,(R (R Z7744 u98 98) u104 104),(R Z800 u48 48)⟩,⟨Z1545,Z5075,Z1545,Z1545⟩,⟨(R u18 Z2557 18),Z5986,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3257,(R Z7071 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3539,Z7340,(R u1 Z90 1)⟩,⟨(R u85 Z1079 85),(R Z4516 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1812,(R Z5271 u36 36),Z1812,Z1812⟩,⟨Z2758,Z6475,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z501 74),Z3743,(R Z7450 u98 98),(R u74 Z501 74)⟩,⟨Z1247,(R Z4757 u8 8),Z1247,Z1247⟩,⟨(R u44 Z2128 44),Z5443,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2932 121),(R Z6619 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u70 Z706 70),(R Z3984 u8 8),Z7683,(R u70 Z706 70)⟩,⟨(R u85 Z1475 85),(R (R Z4887 u8 8) u48 48),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2377,(R Z5739 u56 56),Z2377,Z2377⟩,⟨(R u121 Z3150 121),Z6837,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z820,Z4263,(R Z7767 u98 98),Z820⟩,⟨(R u27 Z1571 27),(R Z5105 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,(R Z6106 u71 71),Z2606,Z2606⟩,⟨Z3293,(R Z7114 u71 71),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3579,(R Z7358 u98 98),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 (R u70 Z1131 70) 85),(R (R Z4576 u36 36) u56 56),(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5321,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2801,Z6498,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z548 91),Z3786,Z7475,(R u91 Z548 91)⟩,⟨(R u74 Z1345 74),(R Z4788 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2221 u108 108),(R Z5492 u48 48),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),Z6704,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z728,(R Z4044 u8 8),Z7702,Z728⟩,⟨Z1510,Z4919,Z1510,Z1510⟩,⟨Z2415,(R Z5776 u36 36),Z2415,Z2415⟩,⟨Z3188,(R Z6857 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u18 Z898 18),Z4301,Z7791,(R u18 Z898 18)⟩,⟨Z1617,Z5140,Z1617,Z1617⟩,⟨Z2646,(R Z6162 u71 71),Z2646,Z2646⟩,⟨Z3310,(R (R Z7132 u71 71) u98 98),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3619,Z7384,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1178 85),Z4644,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1959 37),Z5370,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2838,(R (R Z6539 u98 98) u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u74 Z605 74),Z3830,Z7640,(R u74 Z605 74)⟩,⟨(R u91 Z1387 91),(R (R Z4831 u8 8) u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R Z5598 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2998,Z6770,Z2998,Z2998⟩⟩,⟨⟨Z760,Z4120,Z7725,Z760⟩,⟨Z1529,(R (R Z5014 u36 36) u48 48),Z1529,Z1529⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5850 u48 48),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3207,Z6881,Z3207,Z3207⟩⟩,⟨⟨(R u91 Z977 91),(R Z4355 u56 56),Z7833,(R u91 Z977 91)⟩,⟨Z1646,(R Z5165 u48 48),Z1646,Z1646⟩,⟨Z2681,Z6282,Z2681,Z2681⟩,⟨Z3355,(R (R Z7150 u71 71) u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,Z7301,(R u65 Z25 65)⟩,⟨Z1035,Z4460,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5218 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2712 37),(R Z6455 u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3689,(R Z7436 u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1235,(R Z4720 u56 56),Z1235,Z1235⟩,⟨(R u57 Z2074 57),(R Z5412 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2898,Z6580,Z2898,Z2898⟩⟩,⟨⟨Z681,Z3881,(R Z7665 u104 104),Z681⟩,⟨(R u91 Z1424 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z5709 u36 36),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u57 Z3106 57),(R Z6821 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z807,Z4204,(R Z7754 u98 98),Z807⟩,⟨Z1549,Z5085,Z1549,Z1549⟩,⟨Z2562,(R Z5992 u98 98),Z2562,Z2562⟩,⟨Z3262,(R Z7076 u71 71),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3548,Z7344,(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4528 u48 48),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1817,(R Z5276 u36 36),Z1817,Z1817⟩,⟨(R (R Z2777 u38 38) u56 56),Z6481,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3749,Z7455,(R u74 (R Z509 u66 66) 74)⟩,⟨Z1252,(R (R Z4764 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u74 Z2162 74),(R Z5457 u48 48),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2937 121),(R Z6626 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4004 u8 8),(R Z7688 u98 98),(R u74 Z710 74)⟩,⟨(R u85 Z1493 85),(R Z4892 u8 8),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2381,(R Z5760 u36 36),Z2381,Z2381⟩,⟨Z3166,(R Z6842 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z824,Z4268,(R Z7772 u104 104),Z824⟩,⟨(R u91 Z1585 91),Z5121,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2620,(R Z6126 u71 71),Z2620,Z2620⟩,⟨Z3298,(R (R Z7118 u71 71) u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z175,Z3594,(R Z7362 u104 104),Z175⟩,⟨(R u70 Z1141 70),(R Z4596 u48 48),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1892 101),Z5341,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2805,(R Z6504 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z557 91),Z3792,Z7480,(R u91 Z557 91)⟩,⟨(R u27 Z1365 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2233 44),(R Z5504 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2954 57),(R Z6737 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z735,Z4064,(R Z7707 u104 104),Z735⟩,⟨Z1514,Z4934,Z1514,Z1514⟩,⟨Z2425,(R (R Z5783 u36 36) u56 56),Z2425,Z2425⟩,⟨Z3195,(R Z6861 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u18 Z906 18),Z4312,(R Z7805 u104 104),(R u18 Z906 18)⟩,⟨Z1622,(R Z5144 u56 56),Z1622,Z1622⟩,⟨Z2656,Z6235,Z2656,Z2656⟩,⟨Z3314,(R (R Z7136 u71 71) u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3635,Z7389,(R u70 Z293 70)⟩,⟨(R u85 Z1189 85),(R (R Z4659 u48 48) u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1969 37),(R Z5376 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,(R Z6549 u98 98),Z2847,Z2847⟩⟩,⟨⟨Z621,Z3841,(R Z7646 u98 98),Z621⟩,⟨(R u91 Z1392 91),(R Z4837 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),(R Z5616 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6776,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z772 u71 71),Z4140,Z7730,(R Z772 u71 71)⟩,⟨Z1533,(R Z5037 u48 48),Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),Z5854,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3211,(R Z7056 u71 71),Z3211,Z3211⟩⟩,⟨⟨Z985,Z4368,Z7838,Z985⟩,⟨Z1650,(R Z5175 u48 48),Z1650,Z1650⟩,⟨Z2686,(R Z6309 u98 98),Z2686,Z2686⟩,⟨Z3384,(R Z7160 u71 71),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3471,Z7305,(R u65 Z32 65)⟩,⟨(R Z1039 u82 82),(R Z4476 u36 36),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1737 u38 38),(R Z5237 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2734 101),(R Z6462 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3694,Z7441,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1239,(R Z4738 u8 8),Z1239,Z1239⟩,⟨(R u121 Z2096 121),Z5417,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2908 u104 104),Z6598,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3886,Z7675,(R (R Z697 u6 6) u10 10)⟩,⟨(R u91 Z1428 91),(R (R Z4869 u8 8) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2362,(R Z5716 u36 36),Z2362,Z2362⟩,⟨(R u57 Z3118 57),Z6826,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z811,(R Z4228 u48 48),(R Z7758 u98 98),Z811⟩,⟨(R u27 Z1554 27),Z5090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2589 u82 82),Z6006,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3268,(R Z7080 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z7349,(R u65 Z118 65)⟩,⟨(R u18 Z1108 18),Z4544,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5294 u48 48) u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2788,Z6488,Z2788,Z2788⟩⟩,⟨⟨(R u27 Z515 27),Z3754,Z7460,(R u27 Z515 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),(R (R Z5466 u36 36) u48 48),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2941 121),Z6662,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),(R Z4020 u8 8),(R Z7693 u98 98),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1502,(R (R Z4899 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2398,(R Z5767 u36 36),Z2398,Z2398⟩,⟨Z3175,(R Z6846 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z829,(R Z4276 u36 36),Z7782,Z829⟩,⟨(R u91 Z1592 91),Z5130,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,(R (R Z6132 u71 71) u98 98),Z2627,Z2627⟩,⟨Z3302,(R Z7123 u71 71),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z186,Z3602,Z7368,Z186⟩,⟨Z1156,Z4612,Z1156,Z1156⟩,⟨(R u101 Z1898 101),Z5351,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z6522,Z2824,Z2824⟩⟩,⟨⟨(R u44 Z574 44),Z3813,Z7485,(R u44 Z574 44)⟩,⟨(R u91 Z1378 91),(R Z4807 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R Z5543 u36 36),Z2276,Z2276⟩,⟨(R u121 Z2975 121),(R Z6743 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4088,(R Z7711 u104 104),Z742⟩,⟨Z1518,Z4980,Z1518,Z1518⟩,⟨Z2431,(R Z5789 u48 48),Z2431,Z2431⟩,⟨Z3199,Z6872,Z3199,Z3199⟩⟩,⟨⟨(R u27 Z941 27),Z4328,(R Z7809 u104 104),(R u27 Z941 27)⟩,⟨Z1627,(R Z5149 u36 36),Z1627,Z1627⟩,⟨(R (R Z2673 u36 36) u56 56),Z6250,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3319,(R Z7141 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3642,Z7395,(R u70 (R Z297 u69 69) 70)⟩,⟨Z1203,(R Z4672 u48 48),Z1203,Z1203⟩,⟨(R u37 Z1973 37),(R Z5381 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2854,(R Z6554 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z643,Z3860,(R Z7650 u98 98),Z643⟩,⟨(R u27 Z1396 27),(R (R Z4845 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z5650,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6782,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4156,(R Z7735 u98 98),(R Z776 u71 71)⟩,⟨Z1537,Z5061,Z1537,Z1537⟩,⟨(R u121 Z2523 121),(R Z5858 u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3234,(R (R Z7060 u71 71) u104 104),Z3234,Z3234⟩⟩,⟨⟨Z999,Z4404,Z7846,Z999⟩,⟨Z1654,Z5180,Z1654,Z1654⟩,⟨Z2690,Z6313,Z2690,Z2690⟩,⟨Z3390,(R Z7164 u71 71),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3443,(R Z7170 u71 71),(R u1 Z8 1)⟩,⟨(R u18 Z1005 18),Z4428,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1659,(R Z5201 u48 48),Z1659,Z1659⟩,⟨Z2697,Z6326,Z2697,Z2697⟩⟩,⟨⟨(R Z323 u8 8),Z3651,Z7428,(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4692,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z5399 u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2886,(R Z6559 u98 98),Z2886,Z2886⟩⟩,⟨⟨(R Z666 u69 69),Z3868,Z7657,(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,(R Z5671 u36 36),Z2335,Z2335⟩,⟨Z3096,Z6788,Z3096,Z3096⟩⟩,⟨⟨Z789,(R Z4175 u56 56),(R Z7740 u98 98),Z789⟩,⟨Z1542,Z5067,Z1542,Z1542⟩,⟨(R u18 Z2548 18),Z5981,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3246,(R Z7066 u71 71),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3491,Z7337,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 Z1073 85),Z4504,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1791,Z5262,Z1791,Z1791⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6471,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z489 74),Z3739,(R Z7447 u98 98),(R u74 Z489 74)⟩,⟨Z1244,(R Z4752 u8 8),Z1244,Z1244⟩,⟨(R u44 Z2118 44),(R Z5433 u36 36),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2929 57),(R Z6616 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z3958 u56 56),Z7680,(R u74 Z703 74)⟩,⟨(R Z1469 u21 21),(R (R Z4883 u8 8) u48 48),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2371,(R Z5735 u48 48),Z2371,Z2371⟩,⟨(R u121 Z3142 121),Z6833,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z817,Z4252,(R Z7764 u98 98),Z817⟩,⟨(R u27 Z1565 27),(R Z5098 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6018,Z2594,Z2594⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7110 u71 71) u104 104),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3574,(R (R Z7354 u98 98) u104 104),(R Z162 u8 8)⟩,⟨(R u85 Z1125 85),(R (R Z4564 u36 36) u48 48),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1880 37),Z5316,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R Z6493 u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u27 Z531 27),Z3780,(R Z7466 u104 104),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4780 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),(R Z5488 u48 48),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨Z725,(R (R Z4035 u8 8) u56 56),Z7699,Z725⟩,⟨Z1507,Z4910,Z1507,Z1507⟩,⟨Z2409,(R (R Z5773 u36 36) u48 48),Z2409,Z2409⟩,⟨Z3183,Z6852,Z3183,Z3183⟩⟩,⟨⟨(R u18 Z887 18),Z4296,Z7788,(R u18 Z887 18)⟩,⟨Z1608,Z5137,Z1608,Z1608⟩,⟨Z2641,(R Z6154 u71 71),Z2641,Z2641⟩,⟨Z3307,(R (R Z7128 u71 71) u98 98),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3615,(R Z7375 u104 104),(R Z191 u66 66)⟩,⟨(R Z1169 u21 21),Z4632,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5362,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2833,(R Z6536 u98 98),Z2833,Z2833⟩⟩,⟨⟨Z596,Z3823,(R Z7635 u104 104),Z596⟩,⟨(R u91 Z1383 91),(R Z4826 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2287 37),(R Z5573 u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2980 121),Z6767,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,(R Z4108 u56 56),Z7722,Z753⟩,⟨Z1526,(R Z4995 u48 48),Z1526,Z1526⟩,⟨Z2465,(R (R Z5843 u48 48) u56 56),Z2465,Z2465⟩,⟨Z3204,Z6878,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z970 91),Z4348,(R Z7815 u104 104),(R u91 Z970 91)⟩,⟨Z1640,(R Z5155 u36 36),Z1640,Z1640⟩,⟨Z2678,(R Z6262 u104 104),Z2678,Z2678⟩,⟨Z3351,(R (R Z7147 u71 71) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R Z7297 u98 98),(R u1 Z15 1)⟩,⟨Z1025,Z4448,Z1025,Z1025⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5215 u48 48),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z6450,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u70 Z391 70),Z3666,Z7433,(R u70 Z391 70)⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R Z5408 u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2892,(R Z6570 u104 104),Z2892,Z2892⟩⟩,⟨⟨Z671,Z3877,(R Z7662 u104 104),Z671⟩,⟨(R u91 Z1421 91),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z5693,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R Z3102 u108 108),Z6792,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4188,(R (R Z7745 u98 98) u104 104),(R (R Z801 u8 8) u48 48)⟩,⟨Z1546,Z5076,Z1546,Z1546⟩,⟨Z2558,(R Z5989 u98 98),Z2558,Z2558⟩,⟨Z3258,(R (R Z7072 u71 71) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z7341,(R u1 Z91 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4520,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1813,(R (R Z5273 u36 36) u56 56),Z1813,Z1813⟩,⟨Z2771,Z6476,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z504 74),Z3745,(R Z7451 u98 98),(R u74 Z504 74)⟩,⟨Z1248,(R (R Z4758 u8 8) u36 36),Z1248,Z1248⟩,⟨(R u44 Z2129 44),(R Z5447 u48 48),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2933 121),(R Z6620 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z707,(R Z3988 u8 8),Z7684,Z707⟩,⟨(R u85 Z1481 85),(R (R Z4888 u8 8) u48 48),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,(R Z5748 u56 56),Z2378,Z2378⟩,⟨Z3155,Z6838,Z3155,Z3155⟩⟩,⟨⟨Z821,Z4264,(R Z7768 u98 98),Z821⟩,⟨(R u27 Z1572 27),Z5116,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2615,(R Z6110 u71 71),Z2615,Z2615⟩,⟨Z3294,(R Z7115 u71 71),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3589,(R Z7359 u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨(R u70 Z1135 70),(R Z4580 u36 36),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u101 Z1889 101),(R Z5323 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2802,(R Z6501 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z550 91),Z3787,Z7476,(R u91 Z550 91)⟩,⟨(R u74 Z1352 74),(R (R Z4789 u8 8) u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2222,Z5494,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6710,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z729,(R Z4048 u8 8),Z7703,Z729⟩,⟨Z1511,Z4928,Z1511,Z1511⟩,⟨Z2418,(R Z5778 u36 36),Z2418,Z2418⟩,⟨Z3192,(R Z6858 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u18 Z901 18),Z4303,Z7795,(R u18 Z901 18)⟩,⟨Z1618,(R Z5141 u48 48),Z1618,Z1618⟩,⟨Z2647,(R Z6164 u71 71),Z2647,Z2647⟩,⟨Z3311,(R (R Z7133 u71 71) u98 98),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3620,Z7385,(R u70 Z287 70)⟩,⟨Z1181,Z4648,Z1181,Z1181⟩,⟨(R u37 Z1960 37),Z5371,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,(R (R Z6540 u98 98) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z608,Z3835,Z7642,Z608⟩,⟨(R u91 Z1388 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2299,(R Z5601 u48 48),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6771 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z763,Z4124,Z7726,Z763⟩,⟨Z1530,(R Z5020 u36 36),Z1530,Z1530⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z5851 u48 48),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3208,Z6882,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z979 91),(R Z4356 u56 56),Z7834,(R u91 Z979 91)⟩,⟨Z1647,Z5170,Z1647,Z1647⟩,⟨Z2683,Z6302,Z2683,Z2683⟩,⟨Z3357,(R (R Z7151 u71 71) u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z7302,(R u65 Z26 65)⟩,⟨(R Z1036 u82 82),Z4464,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5220,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),(R Z6456 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z406,Z3690,Z7438,Z406⟩,⟨Z1236,Z4724,Z1236,Z1236⟩,⟨(R u57 Z2076 57),(R Z5413 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2900,Z6586,Z2900,Z2900⟩⟩,⟨⟨Z687,Z3882,(R Z7666 u104 104),Z687⟩,⟨(R u91 Z1425 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2358,(R (R Z5710 u36 36) u48 48),Z2358,Z2358⟩,⟨(R u57 Z3111 57),Z6823,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z808,Z4212,(R Z7755 u98 98),Z808⟩,⟨Z1550,Z5086,Z1550,Z1550⟩,⟨Z2568,(R Z5997 u104 104),Z2568,Z2568⟩,⟨Z3263,(R Z7077 u71 71),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R Z7345 u104 104),(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4532,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1854,(R Z5278 u48 48),Z1854,Z1854⟩,⟨(R Z2778 u38 38),Z6482,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3750,Z7456,(R u74 (R Z510 u66 66) 74)⟩,⟨Z1253,(R Z4765 u8 8),Z1253,Z1253⟩,⟨(R (R Z2164 u98 98) u108 108),Z5459,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),(R Z6628 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4008 u8 8),(R (R Z7689 u98 98) u104 104),(R u70 Z711 70)⟩,⟨Z1496,(R Z4893 u8 8),Z1496,Z1496⟩,⟨Z2382,(R (R Z5761 u36 36) u48 48),Z2382,Z2382⟩,⟨Z3172,(R Z6843 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z825,Z4269,(R Z7773 u104 104),Z825⟩,⟨(R u91 Z1586 91),Z5124,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R (R Z6129 u71 71) u98 98),Z2621,Z2621⟩,⟨Z3299,(R Z7119 u71 71),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z176,Z3595,Z7365,Z176⟩,⟨Z1148,Z4600,Z1148,Z1148⟩,⟨(R u101 Z1894 101),(R Z5345 u48 48),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,Z6510,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z558 91),Z3799,Z7481,(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),(R Z4796 u8 8),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2239 44),Z5529,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2955 57),(R (R Z6738 u71 71) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z737,Z4072,(R Z7708 u104 104),Z737⟩,⟨Z1515,Z4946,Z1515,Z1515⟩,⟨Z2427,(R (R Z5785 u36 36) u56 56),Z2427,Z2427⟩,⟨Z3196,(R Z6862 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u18 Z908 18),Z4316,(R Z7806 u104 104),(R u18 Z908 18)⟩,⟨Z1623,Z5145,Z1623,Z1623⟩,⟨Z2662,Z6245,Z2662,Z2662⟩,⟨Z3315,(R (R Z7137 u71 71) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z3637,Z7390,(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R Z1199 u71 71),(R (R Z4660 u48 48) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1970 37),(R Z5377 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,(R Z6550 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z631,Z3854,(R Z7647 u98 98),Z631⟩,⟨(R u91 Z1393 91),(R Z4838 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),(R (R Z5634 u48 48) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6777,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z773,Z4144,Z7731,Z773⟩,⟨Z1534,(R Z5039 u48 48),Z1534,Z1534⟩,⟨(R u57 Z2490 57),Z5855,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3219,(R Z7057 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z989,Z4380,Z7840,Z989⟩,⟨Z1651,(R Z5176 u48 48),Z1651,Z1651⟩,⟨Z2687,(R Z6310 u98 98),Z2687,Z2687⟩,⟨Z3385,(R Z7161 u71 71),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,Z7306,(R u65 Z33 65)⟩,⟨Z1040,(R Z4488 u48 48),Z1040,Z1040⟩,⟨Z1765,Z5241,Z1765,Z1765⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6463 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3696,Z7442,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1240,(R (R Z4744 u8 8) u48 48),Z1240,Z1240⟩,⟨(R u121 Z2102 121),(R Z5424 u48 48),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2909 u104 104),Z6600,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z698 74),Z3888,Z7676,(R u74 Z698 74)⟩,⟨(R u91 Z1429 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2365,(R Z5718 u48 48),Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z6827,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z812,Z4232,(R Z7759 u98 98),Z812⟩,⟨(R u27 Z1558 27),Z5091,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6008,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3271,(R Z7081 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7350,(R u65 Z129 65)⟩,⟨Z1110,Z4548,Z1110,Z1110⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5295 u48 48),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2790,Z6489,Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3756,(R Z7462 u104 104),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4773 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),(R Z5467 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),Z6663,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),(R (R Z4024 u8 8) u48 48),(R Z7694 u98 98),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1503,(R Z4901 u8 8),Z1503,Z1503⟩,⟨Z2401,(R (R Z5768 u36 36) u48 48),Z2401,Z2401⟩,⟨Z3178,(R Z6847 u98 98),Z3178,Z3178⟩⟩,⟨⟨Z830,Z4280,Z7783,Z830⟩,⟨(R u91 Z1596 91),(R Z5131 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,(R Z6136 u71 71),Z2630,Z2630⟩,⟨Z3303,(R Z7124 u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z187,Z3603,(R Z7371 u104 104),Z187⟩,⟨Z1157,Z4616,Z1157,Z1157⟩,⟨(R u101 Z1899 101),Z5352,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2827 u56 56),Z6526,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u44 Z583 44),Z3814,Z7486,(R u44 Z583 44)⟩,⟨(R u91 Z1379 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2278 37),(R Z5548 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),(R Z6745 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4092,Z7718,Z744⟩,⟨Z1519,(R Z4981 u36 36),Z1519,Z1519⟩,⟨Z2432,(R Z5799 u48 48),Z2432,Z2432⟩,⟨Z3200,Z6873,Z3200,Z3200⟩⟩,⟨⟨(R u27 Z945 27),(R Z4332 u36 36),(R Z7810 u104 104),(R u27 Z945 27)⟩,⟨Z1628,(R (R Z5150 u36 36) u48 48),Z1628,Z1628⟩,⟨Z2674,(R Z6253 u98 98),Z2674,Z2674⟩,⟨Z3326,(R Z7142 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z3644,Z7396,(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨Z1206,Z4676,Z1206,Z1206⟩,⟨(R u37 Z1974 37),(R Z5383 u48 48),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,(R Z6555 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z644,Z3861,(R Z7651 u98 98),Z644⟩,⟨(R u27 Z1397 27),(R Z4847 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z5653 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R Z6783 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z777,Z4160,(R Z7736 u98 98),Z777⟩,⟨Z1538,Z5062,Z1538,Z1538⟩,⟨(R u121 Z2529 121),(R Z5863 u56 56),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,(R Z7062 u71 71),Z3236,Z3236⟩⟩,⟨⟨(R u18 Z1000 18),(R Z4408 u56 56),Z7847,(R u18 Z1000 18)⟩,⟨Z1655,Z5181,Z1655,Z1655⟩,⟨Z2691,Z6315,Z2691,Z2691⟩,⟨Z3403,(R Z7165 u71 71),Z3403,Z3403⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41377 ok41377)
