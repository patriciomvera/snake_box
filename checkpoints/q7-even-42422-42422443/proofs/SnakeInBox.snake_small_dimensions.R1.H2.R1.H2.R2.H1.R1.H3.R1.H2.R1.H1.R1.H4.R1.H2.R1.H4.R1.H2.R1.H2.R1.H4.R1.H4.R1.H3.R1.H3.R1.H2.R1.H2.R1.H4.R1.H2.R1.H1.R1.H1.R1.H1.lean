import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 1044949469739221012) (lf 90117)) (node (lf 1026919682161262724) (lf 1135019265344110668) (lf 8191291214212866113584) (lf 1026919682161262724)) (node (lf 7047028805) (lf 8486340039101441851438) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 1044959919260631078) (lf 1941707) (lf 1941707))) (node (node (lf 1646725) (lf 3408249) (lf 1153040261929697302) (lf 1646725)) (node (lf 26941189316623) (lf 1117018059967332359) (lf 1153049060707205182) (lf 26941189316623)) (node (lf 122609439694991) (lf 1135032462503542884) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 7674566187574735667212) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 102263507337260) (lf 7674638256163890004000) (lf 14026940559)) (node (lf 12416606359) (lf 119858848317530) (lf 12416606359) (lf 12416606359)) (node (lf 52232909840411) (lf 8486484171881704013902) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 7674521152677973508110) (lf 2056379) (lf 2056379))) (node (node (lf 8043618172539877081226) (lf 119858847760389) (lf 8191201135623248773156) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 112162266251308) (lf 12819325087) (lf 12819325087)) (node (lf 128108474179749) (lf 1022407284896333838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 1044917583901540372) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3424599) (lf 7010483406417541988374) (lf 1597573)) (node (lf 2751782949) (lf 113258758275150) (lf 7305766438277950718008) (lf 2751782949)) (node (lf 6107537483) (lf 8486529190285791756334) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 140754334187576) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 3441023) (lf 6494001596149522546714) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1135033558861054054) (lf 140750776664134) (lf 7010555477762724118670)) (node (lf 101553901283135817486237712) (lf 9150503897146556252218) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114405) (lf 792710506405560332) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 8926396460) (lf 7231970441589584003104) (lf 12013756563)) (node (lf 1107989973884518550) (lf 927853684028194892) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1826911) (lf 125351842578518) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 8560009904213916385294) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122606352326807) (lf 138550545711109) (lf 8560136018197622521894) (lf 122606352326807)) (node (lf 4094107697) (lf 981896874993221676) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 124807857881108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 87967104499732) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3277151) (lf 7010555464011580047382) (lf 565253)) (node (lf 15637749925) (lf 8926396502) (lf 1044936275599786040) (lf 15637749925)) (node (lf 51132727140421) (lf 1116994974249844794) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 140752387334238) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 12080889989) (lf 8560145018799807512602) (lf 1171471)) (node (lf 7583703081) (lf 1144052852273938437) (lf 140752387293276) (lf 7583703081)) (node (lf 14698569923) (lf 1026922977138868282) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 7674728317161321299980) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 837765197262700590) (lf 882793494069411872) (lf 3825410071)) (node (lf 32439015923739) (lf 126454441230422) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967054545) (lf 1144034160576168026) (lf 14967054545) (lf 14967054545)) (node (lf 9408965512754617893054) (lf 7674674275065304383502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140627843072142) (lf 1026922978548154426) (lf 7674674293757002055728) (lf 8191210140627843072142)) (node (lf 1613893) (lf 138546787303468) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1022413882771505178) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391789) (lf 891809487940616212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335877) (lf 3391851) (lf 7969840199041750106134) (lf 335877)) (node (lf 12550758563) (lf 119855828041818) (lf 8191327249606954909756) (lf 12550758563)) (node (lf 1062962225558880396) (lf 1117005969366122574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 999876089398591500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574581174406) (lf 126454441230343) (lf 7674584212968361459744) (lf 7600842271574581174406)) (node (lf 1466531) (lf 98967724736558) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215052822) (lf 112157702930508) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 738668406630416398) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1270046982567772170) (lf 1116988374025961518) (lf 999887084515459104) (lf 1270046982567772170)) (node (lf 1548349) (lf 136350046027888) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 1144052852273938544) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 8560226076996030562318) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 927853682350473292) (lf 855780692398161968) (lf 12013854883)) (node (lf 56630687948871) (lf 139646433361964) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150634525732254580904) (lf 1022431475360464928) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440955) (lf 999902477677985812) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3457357) (lf 127550328897556) (lf 90119)) (node (lf 88859811084653856798556166) (lf 113258623844430) (lf 999895880608481328) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 9371783754641110941742) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 1022431476434206768) (lf 1958091) (lf 1958091))) (node (node (lf 1384601) (lf 3187075) (lf 8560289131788860375062) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1135032458745249799) (lf 1153035866970128452) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 1135033562015170662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 8560009903114404757516) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 113258757996588) (lf 8560081971703559094304) (lf 11879587985)) (node (lf 12416508055) (lf 136351522734200) (lf 12416508055) (lf 12416508055)) (node (lf 104576584816600607743361050) (lf 1026933972255146062) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675347548) (lf 6493947546356924235790) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684894349) (lf 125356405981189) (lf 882795693092667428) (lf 12684894349)) (node (lf 140200551866527) (lf 125356405981228) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 1044959917650018318) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326229) (lf 936833390257324052) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3227993) (lf 7969714098252183502870) (lf 1597575)) (node (lf 3288670245) (lf 1135020364117164037) (lf 8191210153817619808312) (lf 3288670245)) (node (lf 14698520779) (lf 1035923579323858990) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 140754334220348) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 8925839367) (lf 7231916395095520575514) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1144040758250029158) (lf 8191327260602071187536) (lf 8781505959783715618958)) (node (lf 14027448521) (lf 8486430117691059191866) (lf 14027448521) (lf 14027448521)) (node (lf 2072821) (lf 6936804511016068513804) (lf 2072821) (lf 2072821))) (node (node (lf 151734014066692) (lf 136348368306220) (lf 8560136014899087638560) (lf 151734014066692)) (node (lf 1405189058262794264) (lf 1035940075085283404) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364418639) (lf 1117019159478976598) (lf 69825364418639) (lf 69825364418639)) (node (lf 115457101795695841518534718) (lf 1153011674090078222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 105014032031895) (lf 139650057412734) (lf 1153030367398641702) (lf 105014032031895)) (node (lf 1441185969646010416) (lf 1135019264605519916) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 127558583386132) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 828752495148040212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3391845) (lf 7969786155846221561878) (lf 1105927)) (node (lf 8560118009301034123428) (lf 136348502523990) (lf 7674701321951836094524) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 112162266333260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 6493893502061884063756) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 112160790339660) (lf 7969930273233320935450) (lf 81605370723237347941498886)) (node (lf 11879694480) (lf 12080889900) (lf 11879694480) (lf 11879694480)) (node (lf 134154915823812) (lf 9150620990736868098106) (lf 134154915823812) (lf 134154915823812)) (node (lf 2023655) (lf 8560181039900245147660) (lf 2023655) (lf 2023655))) (node (node (lf 5972893717) (lf 95666437799982) (lf 7674737335355692335136) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 139648580960342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14966988961) (lf 9298194966416557129828) (lf 14966988961) (lf 14966988961)) (node (lf 141304291885304) (lf 1153024868229808142) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 10805829785) (lf 102262098051077) (lf 8560118009296671146032) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 1117012562409111596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 1022431474957811738) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522861) (lf 999895880608120852) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3408241) (lf 7674701301061115166742) (lf 598033)) (node (lf 33538124898341) (lf 1135026961187028997) (lf 140750105575484) (lf 33538124898341)) (node (lf 44535523139599) (lf 12080513110) (lf 44535523139599) (lf 44535523139599)) (node (lf 958563) (lf 6493929530858903093260) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 136350046150776) (lf 6494001599448057430048) (lf 2214731791)) (node (lf 103916265447603) (lf 95668115521582) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549287205854838808) (lf 1026932872743518284) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445854497302812360888) (lf 882783596853755918) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579283) (lf 1144009971790233646) (lf 1153043561135718432) (lf 10671579283)) (node (lf 8389107757) (lf 98967723819052) (lf 8389107757) (lf 8389107757)) (node (lf 1859779) (lf 1022405085738827788) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 999877188910809102) (lf 3178765) (lf 3178765))) (node (node (lf 10773096719422698307588) (lf 1026932871938015237) (lf 7674728336952530599984) (lf 10773096719422698307588)) (node (lf 927851487757353094) (lf 927840490962403374) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893027) (lf 1044959918857977888) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 104459779162132) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 5903651740395191353366) (lf 155659)) (node (lf 127005338443943) (lf 1026933971449659397) (lf 1153043562209460272) (lf 127005338443943)) (node (lf 14027399365) (lf 8043708253324154880046) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1044931878828441648) (lf 2056363) (lf 2056363))) (node (node (lf 1138699) (lf 3416479) (lf 7010483408616565243930) (lf 1138699)) (node (lf 105015240155307) (lf 1144039658134208519) (lf 7969930297422576746566) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 139650057355376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 1153011673955860492) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 119852807585797) (lf 7305739403486046912544) (lf 1204243)) (node (lf 16577454247) (lf 927843788423544890) (lf 16577454247) (lf 16577454247)) (node (lf 1126021967331868826) (lf 9298194954321929224270) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852565098911132447113276) (lf 6493974567954688507918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103364831690892) (lf 126455917625349) (lf 1153035864822644772) (lf 103364831690892)) (node (lf 140200551768223) (lf 138550545711148) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 124804904730644) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 792721498568917012) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1153009475603660822) (lf 1335443)) (node (lf 7046832169) (lf 1144027564110495822) (lf 8560172056890246201400) (lf 7046832169)) (node (lf 13893197963) (lf 1144009971320356910) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 1022439174492110918) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887652990688889487364) (lf 125353251864583) (lf 8191147086930162090010) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 139646903238768) (lf 1044949469739319376) (lf 62125695688749)) (node (lf 941365585509941392) (lf 102262098280506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007221) (lf 8560117989505461846028) (lf 2007221) (lf 2007221))) (node (node (lf 10256777027746147745798) (lf 138547391594540) (lf 7674701306558673305632) (lf 10256777027746147745798)) (node (lf 16711622825) (lf 113260301566030) (lf 16711622825) (lf 16711622825)) (node (lf 17114587355) (lf 138546787516502) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887647) (lf 6789194530728616263694) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 918836587625283642) (lf 8560262118987189125158) (lf 122608365592731)) (node (lf 1597507) (lf 1035941170838618156) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1022401787874983958) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 140748494503956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3539301) (lf 6936804516513626652694) (lf 581639)) (node (lf 3959791659) (lf 139646433148933) (lf 7969885255928744820796) (lf 3959791659)) (node (lf 112713566560397) (lf 112162266546252) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 720652908340871180) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124972175) (lf 10604306518) (lf 1153040262198132762) (lf 113810124972175)) (node (lf 3959840803) (lf 10603905068) (lf 3959840803) (lf 3959840803)) (node (lf 16376283332) (lf 1135009369001164858) (lf 16376283332) (lf 16376283332)) (node (lf 13872496543863466164280) (lf 1153035863212032012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805780631) (lf 1026916379263352837) (lf 1153030366995988512) (lf 10805780631)) (node (lf 103916399583387) (lf 1144034162723766362) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248755873) (lf 9372081021903331885156) (lf 17248755873) (lf 17248755873)) (node (lf 3416479) (lf 7674737325460087685134) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 1116994971229945914) (lf 846773493143404592) (lf 1319057)) (node (lf 15369543875) (lf 1117018059967332396) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 1022408385615937568) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 882806686598234132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3506545) (lf 7969885235038023893014) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 1144034161180262490) (lf 8191246185913173721150) (lf 33538124849165)) (node (lf 52232104501263) (lf 1026940573888315482) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 8559964867118130970636) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 139648581017726) (lf 7674593220167616217120) (lf 3288473613)) (node (lf 134702591025317) (lf 95668115734574) (lf 134702591025317) (lf 134702591025317)) (node (lf 2040025) (lf 1117004865827897420) (lf 2040025) (lf 2040025)) (node (lf 9445854496202495295672) (lf 78071499751438) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12550627475) (lf 102266662084666) (lf 7010555471708161441828) (lf 12550627475)) (node (lf 16980091061) (lf 981880382318559276) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280644) (lf 1022421578413490188) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293453) (lf 720658405899026452) (lf 3293453) (lf 3293453))) (node (node (lf 10773348923201055662084) (lf 112157702848517) (lf 1153029268558086192) (lf 10773348923201055662084)) (node (lf 1035941177349128326) (lf 1035926882019491886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909387) (lf 1022431475628900388) (lf 909387) (lf 909387)) (node (lf 3522881) (lf 936857579513495572) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 6051252714582900473878) (lf 548883)) (node (lf 15503515811) (lf 1035941172919189582) (lf 8191201146618365050936) (lf 15503515811)) (node (lf 15638077641) (lf 981880382318886958) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 1130517868027969592) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3539325) (lf 1153009475872096282) (lf 1812062219)) (node (lf 105015240155279) (lf 126451354222599) (lf 1153035867104346182) (lf 105015240155279)) (node (lf 62127843434513) (lf 8043699252721969889338) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 7231916387398939181068) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422773267) (lf 125353251864620) (lf 8191183119025716002848) (lf 3422773267)) (node (lf 1107989974287270054) (lf 1035930179480633402) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 68725718605901) (lf 9372081009808703979598) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606975676) (lf 7231844330904412749838) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88521357615247) (lf 136351522422789) (lf 8560081975002093977638) (lf 88521357615247)) (node (lf 4228358177) (lf 1026922976333217836) (lf 4228358177) (lf 4228358177)) (node (lf 135805726957799) (lf 124806381305876) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277083) (lf 882793492458504212) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3539291) (lf 7305658333195195957270) (lf 1089541)) (node (lf 12416524455) (lf 125351037157381) (lf 8191291218610912624696) (lf 12416524455)) (node (lf 1679437) (lf 102266661683258) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 999913473130086480) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731940491) (lf 10604306476) (lf 8560117997202043240474) (lf 9731940491)) (node (lf 3288703017) (lf 1135043454599921784) (lf 1153049061915164752) (lf 3288703017)) (node (lf 6107586579) (lf 981886980865081402) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1153024868095590412) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 139647037456428) (lf 8560145022098342395936) (lf 711652314142883974)) (node (lf 1116994424494424216) (lf 1135020366399242318) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587295) (lf 1026940569324912730) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 792711605917188110) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7010483411371519295630) (lf 102263507566650) (lf 6936804530807277813808) (lf 7010483411371519295630)) (node (lf 14161584323) (lf 119852807929900) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1022431474689376278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 828759092217905172) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8560117995003019984918) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1026940570734198874) (lf 7969930291925018607676) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 981897980544761934) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 882782497342128140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198828687) (lf 119857371734106) (lf 6493992592248802672672) (lf 113811198828687)) (node (lf 12550840499) (lf 10604118060) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 8043708269816829296716) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456473) (lf 1153043559793541132) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563942553) (lf 1035923580867362862) (lf 8560226086891635212320) (lf 14563942553)) (node (lf 9224227824150620029082) (lf 1135032461027147876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388292768) (lf 9298276032309361573990) (lf 140752388292768) (lf 140752388292768)) (node (lf 3547567) (lf 8560181040999756775438) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 1135009369739460666) (lf 7231979457584931782704) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1117019159478976556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 1022420480244023328) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309881) (lf 140749836845076) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3424627) (lf 8191291199919214952470) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 125351842578439) (lf 1153035866567475262) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 1144034164200161370) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 6789122472035066576908) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 12079955973) (lf 6936768493214165762080) (lf 5436219409)) (node (lf 1098979476296319140) (lf 102266662273082) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 9372062994310682837068) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 5903633721598635327502) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 113261778346062) (lf 8560081973902582349860) (lf 14698373275)) (node (lf 8523341883) (lf 1116988373152940076) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 124804099375118) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 846759197344448532) (lf 3244303) (lf 3244303))) (node (node (lf 125906229469349) (lf 1117004866700378188) (lf 8560181059691454447664) (lf 125906229469349)) (node (lf 5973286983) (lf 1144013273076580398) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 1022418281623388198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227973) (lf 140750776483860) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 140751447654420) (lf 155653)) (node (lf 1026919682362613892) (lf 1144026463994478597) (lf 8560226095687728234544) (lf 1026919682362613892)) (node (lf 5973352521) (lf 837765195719196718) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 140754334040102) (lf 1941675) (lf 1941675))) (node (node (lf 1253521) (lf 3424633) (lf 999881586957320214) (lf 1253521)) (node (lf 34637904994319) (lf 1117018060974129252) (lf 8560181070686570725444) (lf 34637904994319)) (node (lf 122609439662223) (lf 1144039661758300260) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 7969714092754625363980) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 102263641554988) (lf 7969786161343779700768) (lf 10805715085)) (node (lf 12819308711) (lf 125356406456420) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825608357357961290) (lf 981897975981359182) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 7969669057857863204878) (lf 2072701) (lf 2072701))) (node (node (lf 10805797005) (lf 119858848112730) (lf 1153024869706203172) (lf 10805797005)) (node (lf 17114325179) (lf 113261777895468) (lf 17114325179) (lf 17114325179)) (node (lf 130307497435301) (lf 1022418280012775438) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 140747554865172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3473751) (lf 7231844335302459260950) (lf 1138823)) (node (lf 3288670247) (lf 1117005965339246597) (lf 7674701319752812838968) (lf 3288670247)) (node (lf 6107553867) (lf 1026916380069101614) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 3473791) (lf 8560036932408750424090) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 1135033558995271782) (lf 8560289158177139441734) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 927843783591706682) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2040053) (lf 8191147079233580695564) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 7516553223) (lf 7305757417884556427296) (lf 14161240211)) (node (lf 1515577) (lf 112160789938252) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 1135032458745249878) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529086) (lf 1153009475066789902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 105014166282383) (lf 138550545784956) (lf 1153024869840420902) (lf 105014166282383)) (node (lf 4094107681) (lf 1026932871938015276) (lf 4094107681) (lf 4094107681)) (node (lf 131407143297191) (lf 124808529051668) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 999887084514967572) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3318163) (lf 7231916392896497319958) (lf 1155205)) (node (lf 12416589993) (lf 9060614230) (lf 8560289150480558047288) (lf 12416589993)) (node (lf 44535388872717) (lf 1135009372759359546) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 140753059471464) (lf 7449927727) (lf 7449927727))) (node (node (lf 43433863553039) (lf 12080889863) (lf 7674728324857902694426) (lf 43433863553039)) (node (lf 7583703057) (lf 1144052852743716988) (lf 140753058463836) (lf 7583703057)) (node (lf 14698569875) (lf 9150611983537613340730) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 8560172032700990390284) (lf 2040055) (lf 2040055))) (node (node (lf 5972893719) (lf 927837185984806917) (lf 8191237162221244547104) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 10604118102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248805081) (lf 9372081016405773746266) (lf 17248805081) (lf 17248805081)) (node (lf 17249067261) (lf 8560117990604973473806) (lf 17249067261) (lf 17249067261))) (node (node (lf 8191210140077751713934) (lf 1026922978682372154) (lf 7969822198936891752496) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 1026940568519524396) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 1022418280818081818) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440941) (lf 936845484885409812) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598021) (lf 3457387) (lf 8191201127926667378710) (lf 598021)) (node (lf 12550758539) (lf 1117012562409111557) (lf 8560262131081817030716) (lf 12550758539)) (node (lf 1062963875027648652) (lf 1135020367875637326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488242360368) (lf 1044912086343385100) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7600842271574514024582) (lf 126454441500774) (lf 7969732118148251156512) (lf 7600842271574514024582)) (node (lf 1466515) (lf 837765198806204462) (lf 1466515) (lf 1466515)) (node (lf 103367511432038389123694614) (lf 8486484170782192386124) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303956054201) (lf 792711602964168718) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1270064574753816586) (lf 1116988373152940039) (lf 1044923081460252704) (lf 1270064574753816586)) (node (lf 4094124077) (lf 138549069316208) (lf 4094124077) (lf 4094124077)) (node (lf 843875) (lf 1022395190134030348) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 1153035863346249742) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 112155958018053) (lf 8191210149419573297200) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1144052852273938476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129196200) (lf 1022435873407041568) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473723) (lf 1044938474622779412) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 1044957166320730132) (lf 155655)) (node (lf 10847144904496058220550) (lf 113258758062158) (lf 1044931877553274928) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 918829989012013102) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 999895880944042032) (lf 1958059) (lf 1958059))) (node (node (lf 1646745) (lf 3219847) (lf 1153049058022850582) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 1135032459483644004) (lf 140750642446404) (lf 91277957880799342247591950)) (node (lf 8781587041621250719886) (lf 1144040761269928038) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 1153009474932572172) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 5771722757) (lf 1153018272367902752) (lf 14027071633)) (node (lf 16577405079) (lf 138550545989756) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825607806998102042) (lf 9298185947122674466894) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347516) (lf 7674539167076483022862) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364831690892) (lf 125356406251620) (lf 1153030367264423972) (lf 103364831690892)) (node (lf 12819226783) (lf 126455917625388) (lf 12819226783) (lf 12819226783)) (node (lf 9003056068993060733092) (lf 140752723230734) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162391) (lf 1044919782924828692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3277145) (lf 720658409925640214) (lf 1204363)) (node (lf 3825541157) (lf 1135020364855738446) (lf 8560145035292481929272) (lf 3825541157)) (node (lf 13758980235) (lf 9150620984139798331438) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 1022431477373730878) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 12080701445) (lf 7674638252865355120666) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 138546787516421) (lf 8560262142076933308496) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 927843785336537146) (lf 14027448465) (lf 14027448465)) (node (lf 16980549813) (lf 7010591487311040937996) (lf 16980549813) (lf 16980549813))) (node (node (lf 151734215417860) (lf 136347495268359) (lf 1153024869437767712) (lf 151734215417860)) (node (lf 12416622761) (lf 112160790151244) (lf 12416622761) (lf 12416622761)) (node (lf 1576312102422495310) (lf 1135033558256894038) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 141304358953199) (lf 7674593210272011567118) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122606218076311) (lf 139650057355271) (lf 8191291208715307974694) (lf 122606218076311)) (node (lf 1441185969646010400) (lf 113255469662252) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8781695141208057757862) (lf 138004279394324) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 882795691481792532) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3424613) (lf 792716003963699222) (lf 122887)) (node (lf 1400875) (lf 138546787303429) (lf 1153025970828460092) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 981896881033134156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 7674485122781442850828) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593105863934074886) (lf 113260301951054) (lf 8560226083593100328986) (lf 9961593105863934074886)) (node (lf 97318457376912) (lf 102265185058860) (lf 97318457376912) (lf 97318457376912)) (node (lf 14497235140) (lf 9298194943326812946490) (lf 14497235140) (lf 14497235140)) (node (lf 2039929) (lf 1153030365653811212) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 95666572017710) (lf 7969885240535582031904) (lf 3825475609)) (node (lf 105016045559987) (lf 1026940572411920474) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248805025) (lf 1117018059967430756) (lf 17248805025) (lf 17248805025)) (node (lf 3162371) (lf 855762000700489742) (lf 3162371) (lf 3162371))) (node (node (lf 10805829777) (lf 102263507779642) (lf 1153022671488221232) (lf 10805829777)) (node (lf 11953940561512800755716) (lf 1135026961187029036) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 1044959918455324698) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1044931877552914452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335897) (lf 3441009) (lf 855766398747000854) (lf 335897)) (node (lf 33538393350181) (lf 1135026961791287386) (lf 1153043563014766652) (lf 33538393350181)) (node (lf 52232238784583) (lf 136351522422870) (lf 52232238784583) (lf 52232238784583)) (node (lf 958547) (lf 6789077436038792790028) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 138549069316101) (lf 6789149504627947126816) (lf 3288473615)) (node (lf 101716973740197) (lf 981880386882322478) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 9298185946023162839116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445854497302812229816) (lf 891790796242714638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579275) (lf 1144009971924451374) (lf 1153049058693939232) (lf 10671579275)) (node (lf 12685107381) (lf 918829986595848236) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1022408384273760268) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560289127390813863950) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 1026932874152804428) (lf 7969876242132420296752) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 98967724146734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 140752723378208) (lf 893003) (lf 893003)) (node (lf 3375425) (lf 1044939574134423572) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 6493947550754970746902) (lf 286731)) (node (lf 15503532199) (lf 1026933973664432206) (lf 1153049059767681072) (lf 15503532199)) (node (lf 14564270277) (lf 8486430111093989425198) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 140752723509296) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3441021) (lf 7231844337501482516506) (lf 1006739467)) (node (lf 97318524510351) (lf 1144039658738401380) (lf 936857580318883910) (lf 97318524510351)) (node (lf 1712209) (lf 1135043457619820664) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560036924712169029644) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 119855693643820) (lf 7674674284960909033504) (lf 1543675923)) (node (lf 16577454231) (lf 102265185288250) (lf 16577454231) (lf 16577454231)) (node (lf 1126021967331803290) (lf 1117005965339525198) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719037) (lf 6789122473134578204686) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12617728140) (lf 126455917895782) (lf 1153043561404153892) (lf 12617728140)) (node (lf 1144019321196232862) (lf 139650057355308) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563847118798918) (lf 124805307432980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 828750296124751892) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3440987) (lf 6789140491931134230550) (lf 1597587)) (node (lf 7046897705) (lf 119855693643862) (lf 7674737348549831868472) (lf 7046897705)) (node (lf 14698504387) (lf 9372080992216517935150) (lf 14698504387) (lf 14698504387)) (node (lf 138554371768524) (lf 1044959921408114758) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 9887797105876965343236) (lf 126452897726469) (lf 8560081968405024210970) (lf 9887797105876965343236)) (node (lf 3288719401) (lf 139647037456496) (lf 140751447752784) (lf 3288719401)) (node (lf 1728595) (lf 1116994970223034426) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 1153022669072302092) (lf 8523817079) (lf 8523817079))) (node (node (lf 1252047977019793414) (lf 138547525812268) (lf 7969849211738563002400) (lf 1252047977019793414)) (node (lf 16711622809) (lf 981897979068366926) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 139646433362006) (lf 14967070879) (lf 14967070879)) (node (lf 141304358887615) (lf 7231916388498450808846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014031999119) (lf 927843783054671877) (lf 999890383050342438) (lf 105014031999119)) (node (lf 4765294659) (lf 113257214492716) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 1022405086409916438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227943) (lf 792724797103849492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3359079) (lf 7231952421693516349462) (lf 1171591)) (node (lf 3020251147) (lf 139646903238742) (lf 8191246184813662093372) (lf 3020251147)) (node (lf 130306155323589) (lf 1117004869854494796) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 738667307118788620) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198713999) (lf 119857371365381) (lf 1153043560733065242) (lf 113811198713999)) (node (lf 3959840787) (lf 119857371365420) (lf 3959840787) (lf 3959840787)) (node (lf 16376332484) (lf 1144016568390123578) (lf 16376332484) (lf 16376332484)) (node (lf 13872496543863466033208) (lf 8560262104693537964044) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416393367) (lf 1026916381478387758) (lf 7969930276531855818784) (lf 12416393367)) (node (lf 105015911276715) (lf 1035953269224816740) (lf 105015911276715) (lf 105015911276715)) (node (lf 17248690337) (lf 1117019159479058534) (lf 17248690337) (lf 17248690337)) (node (lf 3449251) (lf 7969885230639977381902) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 1135009369000722437) (lf 8191201142220318539824) (lf 1335331)) (node (lf 13758963909) (lf 1135032458745249836) (lf 13758963909) (lf 13758963909)) (node (lf 128108608659657) (lf 792721501991600160) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522863) (lf 936849882931986452) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1187975) (lf 3539313) (lf 8191246163922941165590) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 1035953265466703877) (lf 8560181067388035842110) (lf 90671650296583557193433100)) (node (lf 100949364644900102929465414) (lf 119858847940698) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 1153003977374351372) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 139648581034110) (lf 8560036935707285307424) (lf 5435957261)) (node (lf 846777897163571364) (lf 1116988375703683118) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777817) (lf 1135019264605814860) (lf 1777817) (lf 1777817)) (node (lf 1024123) (lf 999877188910219278) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 112162266718284) (lf 7674638258362913259556) (lf 14698111123)) (node (lf 138551150198964) (lf 1026916379263352876) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 1022425976460066828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 738672804676943892) (lf 3326221) (lf 3326221))) (node (node (lf 99517145063587) (lf 112159112429644) (lf 7674737344151785357360) (lf 99517145063587)) (node (lf 1646665) (lf 98967724359726) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 1044959919126413348) (lf 909355) (lf 909355)) (node (lf 3547567) (lf 972886377069330452) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 6493974572352735019030) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1035941170838618119) (lf 8560136028093227171896) (lf 15503581351)) (node (lf 15638143177) (lf 1035923578652639278) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 1044959920468590648) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3359103) (lf 6493992588950267789338) (lf 9597722763)) (node (lf 131403519221903) (lf 126452897808486) (lf 8191327255104513048646) (lf 131403519221903)) (node (lf 62127843418185) (lf 8412634134196832010298) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 7305703363693911605260) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 125353386082348) (lf 8560118000500578123808) (lf 10403111059)) (node (lf 1107989974287270038) (lf 102265185501242) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 191321265094732) (lf 119854284357718) (lf 191321265094732) (lf 191321265094732)) (node (lf 1153060609606910140) (lf 7674566188674247294990) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 105014166282395) (lf 136351522529400) (lf 1153018272770555942) (lf 105014166282395)) (node (lf 4228325425) (lf 1035930175722176556) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777095) (lf 124806918242324) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293467) (lf 891800691847462932) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106501) (lf 3195229) (lf 8191102048734865047574) (lf 106501)) (node (lf 15637749927) (lf 125353251864662) (lf 8560226100085774745656) (lf 15637749927)) (node (lf 44535388921869) (lf 981886985428484154) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1022439175163199568) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 95668115906606) (lf 1153022670011826202) (lf 13758472331)) (node (lf 62125695672361) (lf 1144050653720461432) (lf 140751984623704) (lf 62125695672361)) (node (lf 1794259) (lf 9150566947541339553850) (lf 1794259) (lf 1794259)) (node (lf 8523800663) (lf 7231979437793722482700) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 98967724531758) (lf 1153025968949411872) (lf 1253401)) (node (lf 1531963) (lf 1144027565653999694) (lf 1531963) (lf 1531963)) (node (lf 122610245034143) (lf 1035947768579670106) (lf 122610245034143) (lf 122610245034143)) (node (lf 9445881521099734106302) (lf 8560081961807954444302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191075032088930599054) (lf 102263641784378) (lf 7010591507102250238000) (lf 8191075032088930599054)) (node (lf 13624729795) (lf 125351037157420) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1044959918186889238) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260715) (lf 846773490995822612) (lf 3260715) (lf 3260715)))) (node (node (node (lf 139271) (lf 3309929) (lf 1153022669743390742) (lf 139271)) (node (lf 11745452195) (lf 1035947767908483077) (lf 8191291220809935880252) (lf 11745452195)) (node (lf 1062963875027697860) (lf 1026933976818548814) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577312605488510992464) (lf 891789696731086860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6420178585566483398790) (lf 125354929586181) (lf 6936714450018637217824) (lf 6420178585566483398790)) (node (lf 12148170915) (lf 136350046027820) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8486430127586663841868) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 1153049057351761932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139161) (lf 95666438012974) (lf 1153035864554209312) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 126454441312358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752388227232) (lf 9372081023002843512934) (lf 140752388227232) (lf 140752388227232)) (node (lf 3383707) (lf 1153030365788028942) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1144016568860000314) (lf 7305766433879904206896) (lf 11476967587)) (node (lf 1630279) (lf 1135033558256893996) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 1022421579755667488) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326265) (lf 882808885621522452) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1187973) (lf 3539315) (lf 8560226081394077073430) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 125353386180708) (lf 999903577189875774) (lf 90673421238057828838834188)) (node (lf 122609573945543) (lf 1035953270701211748) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 12080685100) (lf 7010555469509138186272) (lf 9731956877)) (node (lf 1098981675319574692) (lf 112162266923084) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 52233044189267) (lf 9372081008709192351820) (lf 52233044189267) (lf 52233044189267)) (node (lf 2072827) (lf 6124994650483552600078) (lf 2072827) (lf 2072827))) (node (node (lf 102815008776339) (lf 113261778362446) (lf 1153018272636338212) (lf 102815008776339)) (node (lf 8523341871) (lf 1135002771930857516) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 1022399588314824718) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 891795194289242132) (lf 3260687) (lf 3260687))) (node (node (lf 810740302977712260) (lf 1135019264605519877) (lf 1153030368069730352) (lf 810740302977712260)) (node (lf 7047028807) (lf 837765193974366254) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125)) (node (lf 3260741) (lf 972891874627551252) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 1044953867785797652) (lf 286725)) (node (lf 1368103) (lf 1144026464464650316) (lf 1153035865627951152) (lf 1368103)) (node (lf 7047094345) (lf 9150422825756193669166) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 1022418282294476848) (lf 1958115) (lf 1958115))) (node (node (lf 1384593) (lf 3449251) (lf 1044917583902113814) (lf 1384593)) (node (lf 25841409253391) (lf 1135032458745249797) (lf 1153030369411907652) (lf 25841409253391)) (node (lf 131406606491791) (lf 126455917707366) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 720652912367501324) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 112155286667269) (lf 792721501521838112) (lf 11879456909)) (node (lf 12819308695) (lf 126455918084198) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825608357357961242) (lf 9298140911126400680014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 8191029986742780477454) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684894363) (lf 119858847760391) (lf 7674701308757696561188) (lf 12684894363)) (node (lf 105015911243935) (lf 12080300076) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 1022425976594284558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 720660604922314772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3178841) (lf 7305631311597431685142) (lf 1204359)) (node (lf 3825541159) (lf 1117005966212005966) (lf 7969849224932702535736) (lf 3825541159)) (node (lf 13893214411) (lf 9150611976940543574062) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 1022431477239513148) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3506559) (lf 6789194537325686030362) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144040757645852677) (lf 1153043563685855302) (lf 8781442908838841073806)) (node (lf 12396716465226405969936) (lf 8043708259921224646714) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16712114357) (lf 8560081960708442816524) (lf 16712114357) (lf 16712114357))) (node (node (lf 945853788618670227) (lf 9060614188) (lf 7674692299359418548256) (lf 945853788618670227)) (node (lf 8120639529) (lf 981896879556739148) (lf 8120639529) (lf 8120639529)) (node (lf 69825364451415) (lf 1144039658134208598) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902398014) (lf 6493992582353198022670) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 122606352326799) (lf 138550545711111) (lf 8560145025396877279270) (lf 122606352326799)) (node (lf 4094042145) (lf 112157702848556) (lf 4094042145) (lf 4094042145)) (node (lf 135805189808295) (lf 15234465812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326241) (lf 1044923081459761172) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3514795) (lf 7305703369191469744150) (lf 1351813)) (node (lf 15637815465) (lf 136347495612421) (lf 1153043562746331192) (lf 15637815465)) (node (lf 51132727140365) (lf 1144016572014116922) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 639588114242846732) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961448974183116652550) (lf 12080889991) (lf 8560172040397571784730) (lf 9961448974183116652550)) (node (lf 97318457376912) (lf 1144052852877934716) (lf 1153049062854688862) (lf 97318457376912)) (node (lf 14564352197) (lf 9298185936127558189114) (lf 14564352197) (lf 14564352197)) (node (lf 17114783975) (lf 1153029266142167052) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 927837185984806919) (lf 8560172043696106668064) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 136350046027862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967054497) (lf 1035953266137808996) (lf 14967054497) (lf 14967054497)) (node (lf 17249067257) (lf 1153022669206519822) (lf 17249067257) (lf 17249067257))) (node (node (lf 1318945) (lf 1035930177802911802) (lf 828759094633889840) (lf 1318945)) (node (lf 11953832472922519257092) (lf 1035947767908483116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227529) (lf 1022420479841370138) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 972874282441244692) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3285391) (lf 8560136009401529499670) (lf 204817)) (node (lf 837765199679471754) (lf 1117012563281772634) (lf 1153040264479834172) (lf 837765199679471754)) (node (lf 1695823) (lf 1144027567130394702) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 140746883760140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187857) (lf 10604306544) (lf 8560027928508030550048) (lf 1187857)) (node (lf 12550824099) (lf 918829992099020846) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 981896876469731404) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 828740400520003598) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1270064576834265106) (lf 1116988374160179246) (lf 140748226527264) (lf 1270064576834265106)) (node (lf 8389107771) (lf 139648580960368) (lf 8389107771) (lf 8389107771)) (node (lf 1876195) (lf 124803965157388) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 8191327224318187470862) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 112159112216652) (lf 8560145030894435418160) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 837768498414829614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020815994978472) (lf 124805307924512) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506491) (lf 140750105313300) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3539277) (lf 140752387293204) (lf 286727)) (node (lf 10847144907794660253702) (lf 981897977390645326) (lf 140749300269104) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 9298077843139431333934) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1022439173015715888) (lf 1859787) (lf 1859787))) (node (node (lf 1646761) (lf 3375485) (lf 6493974574551758274586) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1144039658134208517) (lf 1153043563551637572) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 136351522422896) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 8191093036038052151308) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 8926183468) (lf 6936804522011184791584) (lf 14027202705)) (node (lf 12013854871) (lf 139650057617534) (lf 12013854871) (lf 12013854871)) (node (lf 122610245001371) (lf 1035941171509903438) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675216444) (lf 6051252710184853962766) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10738679948) (lf 125356405981191) (lf 7969930278730879074340) (lf 10738679948)) (node (lf 17114325167) (lf 12080513068) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 140754333843470) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211543) (lf 140747823333396) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3342681) (lf 8191075027137100775446) (lf 1335435)) (node (lf 7046766629) (lf 1144027563506122757) (lf 1153025970560024632) (lf 7046766629)) (node (lf 13893198019) (lf 1116988373153480750) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 1022431477910601798) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 113258757996549) (lf 7969786158045244817434) (lf 7453250302387237781643)) (node (lf 1450033) (lf 138547391594608) (lf 1153040265822011472) (lf 1450033)) (node (lf 14027432137) (lf 9298086856935755857978) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 7231952416195958210572) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 136348502523948) (lf 7231979448788838760480) (lf 1237015)) (node (lf 12416622745) (lf 1117004868378099788) (lf 12416622745) (lf 12416622745)) (node (lf 1576329145188302926) (lf 1144040757645852758) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 141304358953183) (lf 8191102044336818536462) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 105014032031887) (lf 139650057429118) (lf 8560226090190170095654) (lf 105014032031887)) (node (lf 1441185969645944864) (lf 981897974504865836) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076843046387410583718) (lf 17181728788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 936838887815544852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3457381) (lf 8560081966206000955414) (lf 188423)) (node (lf 3154485291) (lf 138547391594582) (lf 882808887232200764) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 1026932877306921036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 1152999579327774732) (lf 16040911055) (lf 16040911055))) (node (node (lf 96216999387275) (lf 113260301967438) (lf 1153035864151556122) (lf 96216999387275)) (node (lf 11879645328) (lf 112160789856300) (lf 11879645328) (lf 11879645328)) (node (lf 16376332498) (lf 9371981919621785370682) (lf 16376332498) (lf 16376332498)) (node (lf 66527500640313) (lf 7969930265536739541004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 981880385204600878) (lf 8191246169420499304480) (lf 5972959257)) (node (lf 105016045559963) (lf 119857371545690) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248755921) (lf 1144039658134306916) (lf 17248755921) (lf 17248755921)) (node (lf 3187075) (lf 1153025967741452302) (lf 3187075) (lf 3187075))) (node (node (lf 1319071) (lf 102263641997370) (lf 7010609521500759752752) (lf 1319071)) (node (lf 13490495683) (lf 1035953265466703916) (lf 13490495683) (lf 13490495683)) (node (lf 108807751456828358694338600) (lf 1130531060154433562) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408175) (lf 140749299908628) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598041) (lf 3457393) (lf 8560145016600784257046) (lf 598041)) (node (lf 26941055082509) (lf 1135026961925505114) (lf 1153049060572987452) (lf 26941055082509)) (node (lf 44535523106831) (lf 138550545711190) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 7305586270103599759372) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 138549069389948) (lf 7010510433512864399392) (lf 5435957263)) (node (lf 103915996995749) (lf 1026916383156109358) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549304248486395928) (lf 1035940071998275660) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9187586568371679461560) (lf 936826793187508238) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550660251) (lf 102266661453829) (lf 8560036937906308562980) (lf 12550660251)) (node (lf 139100906021045) (lf 927837185984806956) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1022413881831981068) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1153043559927758862) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 1035940071326973957) (lf 882802290162434096) (lf 10773348921001831055364)) (node (lf 1035937878814244998) (lf 981883686490947630) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 892971) (lf 140754333990944) (lf 892971) (lf 892971)) (node (lf 3408193) (lf 140750239547412) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 7674539171474529533974) (lf 548875)) (node (lf 11745419427) (lf 1026933973798649934) (lf 7010609525898806263864) (lf 11745419427)) (node (lf 15638012101) (lf 927837188266770478) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 140754334122032) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812045835) (lf 3473789) (lf 7674566195271317061658) (lf 1812045835)) (node (lf 105015240155303) (lf 126451354222597) (lf 8191291226307494019142) (lf 105015240155303)) (node (lf 62127843434573) (lf 1144050656874578040) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 6789194529629104635916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 119855827861548) (lf 7969822190140798730272) (lf 1812111379)) (node (lf 16577257623) (lf 981886983952089146) (lf 16577257623) (lf 16577257623)) (node (lf 1126020317460381850) (lf 1135020364117442638) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224653501) (lf 6936696425724523053070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12617777292) (lf 12080685168) (lf 1153049058962374692) (lf 12617777292)) (node (lf 4228358201) (lf 918836583665713196) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 124805575901204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 846764694902669332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3473755) (lf 7674584207470803320854) (lf 1597603)) (node (lf 11342766245) (lf 119852807929863) (lf 7969930289725995352120) (lf 11342766245)) (node (lf 14698504331) (lf 918836590645182522) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 140752723689542) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 9060614149) (lf 1153018271965249562) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 1135043453861691397) (lf 8560289163674697580624) (lf 3288719377)) (node (lf 6107619411) (lf 1135009369000951866) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7010609501709550452748) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671562903) (lf 139646432804869) (lf 855771896305139744) (lf 10671562903)) (node (lf 136901614280873) (lf 1035941174596911182) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114587343) (lf 1144052852273938518) (lf 17114587343) (lf 17114587343)) (node (lf 141304358756543) (lf 7674638246268285353998) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218043535) (lf 927843783054671879) (lf 1044926379995136038) (lf 122606218043535)) (node (lf 13356277955) (lf 1117005965339246636) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 1022413882503069718) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260711) (lf 1044926379994693652) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3408231) (lf 7674674279463350894614) (lf 1237127)) (node (lf 3959808043) (lf 139647037456470) (lf 8560181066288524214332) (lf 3959808043)) (node (lf 114912724033677) (lf 1135019268364009548) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 792710503452540940) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938911371) (lf 119857371717722) (lf 1153049058291286042) (lf 96217938911371)) (node (lf 1378133375235407890) (lf 125354929586220) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 52232775721031) (lf 9298276008120105762874) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543862660726840) (lf 1153040261258608652) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563877015) (lf 1035923578652311557) (lf 936836689597956128) (lf 14563877015)) (node (lf 105015911276699) (lf 125354929684580) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752388292816) (lf 1135033558256975974) (lf 140752388292816) (lf 140752388292816)) (node (lf 3482023) (lf 891790797719519246) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 1135009369605242938) (lf 8560136023695180660784) (lf 2617548835)) (node (lf 15369576645) (lf 1144039658134208556) (lf 15369576645) (lf 15369576645)) (node (lf 128108608659625) (lf 1022413883174158368) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277107) (lf 972878680487821332) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1253511) (lf 3359091) (lf 8560181045397803286550) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 125351842578437) (lf 1153030369009254462) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1117012566435889242) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 95666437472300) (lf 1153012774809681952) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 1135002774213197870) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885001) (lf 1144026463994773580) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 1044913185855012878) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 112162266251271) (lf 792723700545093668) (lf 12550627467)) (node (lf 1564735) (lf 1035923578652311596) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 1022431474018287628) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162383) (lf 792716001010696212) (lf 3162383) (lf 3162383))) (node (node (lf 125905424130211) (lf 112159246647372) (lf 891809489417191472) (lf 125905424130211)) (node (lf 4899528773) (lf 1116991675312308270) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 140754334023716) (lf 811051) (lf 811051)) (node (lf 3178821) (lf 999907975236206612) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 6789122477532624715798) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1035941173053407310) (lf 1153024871048380472) (lf 8486285992611741450374)) (node (lf 1663051) (lf 95665028513838) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 1130531062167699512) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3383707) (lf 8560027925209495666714) (lf 10403029131)) (node (lf 105015105904783) (lf 1117019159478976517) (lf 8560262136579375169606) (lf 105015105904783)) (node (lf 62127843418129) (lf 8486421110491804434490) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 7674638245168773726220) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 126450682658821) (lf 1153022670414479392) (lf 12013723795)) (node (lf 1107986675349635222) (lf 1116994972773449786) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 191323345494106) (lf 1135026961187029078) (lf 191323345494106) (lf 191323345494106)) (node (lf 1139548161054703804) (lf 7969714093854136991758) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357582479) (lf 136351522422791) (lf 8560118003799113007142) (lf 88521357582479)) (node (lf 4228325409) (lf 102262098051116) (lf 4228325409) (lf 4228325409)) (node (lf 131407277777063) (lf 124807186710548) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178785) (lf 936836688792256532) (lf 3178785) (lf 3178785)))) (node (node (node (lf 172037) (lf 3342685) (lf 8560036930209727168534) (lf 172037)) (node (lf 11879653541) (lf 125353386082390) (lf 1153035866164822072) (lf 11879653541)) (node (lf 42336231399437) (lf 1026922981702271034) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 1044959922079203408) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758505101) (lf 95668115922990) (lf 8191201130125690634266) (lf 13758505101)) (node (lf 7583703085) (lf 1144050653250650119) (lf 1153049062452035672) (lf 7583703085)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 855760901188861964) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 98967724548142) (lf 7305793446681575456800) (lf 1677910037)) (node (lf 34638710399003) (lf 119857371365462) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699514015) (lf 1117012562409291866) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099733975230) (lf 1153018271159943182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843104918) (lf 981886982408585274) (lf 7231952435987167510576) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 7516897324) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1022405086678351898) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309867) (lf 855780690384781332) (lf 3309867) (lf 3309867)))) (node (node (node (lf 204807) (lf 3342697) (lf 7305757412386998288406) (lf 204807)) (node (lf 12550791339) (lf 1035947769988956250) (lf 8560226102284798001212) (lf 12550791339)) (node (lf 936861435992506508) (lf 1035941176073306190) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510992432) (lf 936825693675880460) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600770206283894702214) (lf 125354929586183) (lf 7010501426313609642016) (lf 7600770206283894702214)) (node (lf 12148170899) (lf 138549069316140) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 927853680941187148) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238713) (lf 675618010907705358) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320454294) (lf 95666572230702) (lf 8560262115688654241824) (lf 972878685320454294)) (node (lf 9224218816401005428890) (lf 1117019162029260902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140751985574048) (lf 1135043453861691504) (lf 140751985574048) (lf 140751985574048)) (node (lf 3178761) (lf 936826793993306126) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 1144016568994218042) (lf 7674701315354766327856) (lf 12013838499)) (node (lf 56630151028807) (lf 136347495825452) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425576) (lf 1130507970812559392) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 936852081955274772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253509) (lf 3252619) (lf 1153035863883120662) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 1117018059967332357) (lf 140750239793214) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 125356406079588) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023669) (lf 7231844329804901122060) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 12079955975) (lf 7231916398394055458848) (lf 10805715087)) (node (lf 1098981675520925860) (lf 113261778550862) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52233044189211) (lf 113257214558286) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089211) (lf 6493929531958414721038) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776331) (lf 12080685142) (lf 7674674287159932289060) (lf 102815008776331)) (node (lf 69823216705583) (lf 1144009971319816236) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 1022401787338113038) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326223) (lf 936831191234035732) (lf 3326223) (lf 3326223))) (node (node (lf 1026913085091496068) (lf 1135019265209892940) (lf 7969930285327948841008) (lf 1026913085091496068)) (node (lf 5436416069) (lf 8043618181331607306286) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 114355383959572) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 140751984590868) (lf 548869)) (node (lf 10846892702916925472774) (lf 1144026464598868044) (lf 1153040263674527792) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 9297996778346138517550) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 1022425978875985968) (lf 2056431) (lf 2056431))) (node (node (lf 1646737) (lf 3473785) (lf 140747555438614) (lf 1646737)) (node (lf 34637770711055) (lf 1135032459349426276) (lf 8560226106682844512324) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1117019163505655910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 8191075021639542636556) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 113254932512773) (lf 8191147090228696973344) (lf 14026940557)) (node (lf 16577454265) (lf 12080889968) (lf 16577454265) (lf 16577454265)) (node (lf 104576584825608357357895706) (lf 8486529207877977800782) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 1153003977508569102) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684845197) (lf 119858848129114) (lf 8560145024297365651492) (lf 12684845197)) (node (lf 140200551866543) (lf 119858847760428) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1022431474152505358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293461) (lf 792718200033984532) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3211609) (lf 7674566193072293806102) (lf 1335431)) (node (lf 7046766631) (lf 1117005966346223694) (lf 855785090444673080) (lf 7046766631)) (node (lf 13758980291) (lf 9298185929530488422446) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 124807186972732) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3539327) (lf 7010555466210603302938) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1144040758115811430) (lf 1153049061244076102) (lf 8781505959783715651726)) (node (lf 14027448525) (lf 8412643141396086767674) (lf 14027448525) (lf 14027448525)) (node (lf 16980549861) (lf 1153018271025725452) (lf 16980549861) (lf 16980549861))) (node (node (lf 1243006692703223812) (lf 136347495268357) (lf 8191201133424225517600) (lf 1243006692703223812)) (node (lf 8120639513) (lf 1026932875830526028) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 126451354222678) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544365527102) (lf 8560027918612425900046) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 87421577519247) (lf 138550545801340) (lf 8191246172719034187814) (lf 87421577519247)) (node (lf 3825606689) (lf 1117004865827602476) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 124809468690452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 140748226035732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3375461) (lf 7674638250666331865110) (lf 1613957)) (node (lf 15637881001) (lf 136348368306262) (lf 1153049060304551992) (lf 15637881001)) (node (lf 51132458639373) (lf 927853685504589900) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 5903597691702104670220) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593089371192508422) (lf 102265185689658) (lf 1153030366593335322) (lf 9961593089371192508422)) (node (lf 11879694504) (lf 95668115193900) (lf 11879694504) (lf 11879694504)) (node (lf 16443449541) (lf 1035930176393625658) (lf 16443449541) (lf 16443449541)) (node (lf 2089207) (lf 8191246158425383026700) (lf 2089207) (lf 2089207))) (node (node (lf 3825410069) (lf 927837189810274350) (lf 1153029267484344352) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 138549069316182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248805073) (lf 9150621013826612281444) (lf 17248805073) (lf 17248805073)) (node (lf 17249050873) (lf 7674692289463813898254) (lf 17249050873) (lf 17249050873))) (node (node (lf 158331889188880) (lf 1035930177937129530) (lf 8191183127821809025072) (lf 158331889188880)) (node (lf 97926681079912863791333380) (lf 119854284357676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 1022425977399590938) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506477) (lf 96763197653012) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335889) (lf 3375473) (lf 1153024868766679062) (lf 335889)) (node (lf 33538393350187) (lf 1117012563415990362) (lf 999902477678247996) (lf 33538393350187)) (node (lf 52232238784587) (lf 125356405981270) (lf 52232238784587) (lf 52232238784587)) (node (lf 974965) (lf 5903633720499123699724) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 136350046027781) (lf 1153011675298037792) (lf 1140973581)) (node (lf 12550824083) (lf 927837191353778222) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 9298140910026889052236) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360920) (lf 846754799297921038) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1270064576834265098) (lf 1135002772535476270) (lf 8560289137286418513952) (lf 1270064576834265098)) (node (lf 68723570860077) (lf 1135043456143425656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892579) (lf 1022399588180606988) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 1153040261392826382) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 981896877879017548) (lf 1153025970023153712) (lf 1351717)) (node (lf 127007486173379) (lf 918833291707645998) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1022439171941974048) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 936853181466918932) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 140753058463764) (lf 548871)) (node (lf 11745435815) (lf 981897977524863054) (lf 8560289146082511536176) (lf 11745435815)) (node (lf 15638012103) (lf 927837186521940014) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 1044959919931719728) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 3391869) (lf 6789122479731647971354) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 1144039658604183652) (lf 1153049061109858372) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 138550545711216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 8560027917512914272268) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 9060401196) (lf 7010591498306157215776) (lf 7674638256168252850316)) (node (lf 12819161239) (lf 918836589168787514) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331868874) (lf 9150621001731984375886) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050138345532) (lf 6125039686479826386958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12617777306) (lf 125356406268004) (lf 8560226089090658467876) (lf 12617777306)) (node (lf 17114325151) (lf 136351522422828) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 124804636262420) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 738678302235164692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3359067) (lf 8560009908611962896406) (lf 1597579)) (node (lf 3825606697) (lf 1144027563976278094) (lf 7674728341350577111096) (lf 3825606697)) (node (lf 14698537163) (lf 1135002771931398190) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 999907975571947590) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 9060401157) (lf 792718202986954778) (lf 1155085)) (node (lf 3288719405) (lf 138547525812336) (lf 999913472794525776) (lf 3288719405)) (node (lf 14027432081) (lf 1035930175722405946) (lf 14027432081) (lf 14027432081)) (node (lf 16443547829) (lf 7674674273965792755724) (lf 16443547829) (lf 16443547829))) (node (node (lf 1252013892092182534) (lf 138546786959365) (lf 7305766425083811184672) (lf 1252013892092182534)) (node (lf 16711622837) (lf 1135019266887614540) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 136347495825494) (lf 14967070927) (lf 14967070927)) (node (lf 141304358953151) (lf 1153012773601722382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 122606218076303) (lf 918836587491065914) (lf 1153035864956862502) (lf 122606218076303)) (node (lf 1441185969377509408) (lf 1026933971449659436) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870067985174806694) (lf 17181925396) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162407) (lf 1044925280483049492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3506533) (lf 1153018271696814102) (lf 319495)) (node (lf 3020251171) (lf 138547525812310) (lf 1153029269363392572) (lf 3020251171)) (node (lf 114912724082829) (lf 1035940076561678412) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 675616911396077580) (lf 16040911023) (lf 16040911023))) (node (node (lf 113809185431691) (lf 10604290134) (lf 8560262112390119358490) (lf 113809185431691)) (node (lf 1466419) (lf 113260301500460) (lf 1466419) (lf 1466419)) (node (lf 134154915823812) (lf 1116994970223247418) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543863466164312) (lf 8560226075896518934540) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 981880385338818606) (lf 8560181050895361425440) (lf 5973155865)) (node (lf 103916399648923) (lf 1117012564959494234) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564335777) (lf 9298276031209849946212) (lf 14564335777) (lf 14564335777)) (node (lf 3227907) (lf 1153029266276384782) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 1116994971095728186) (lf 7674692308155511570480) (lf 1319065)) (node (lf 13758931139) (lf 125351842578476) (lf 13758931139) (lf 13758931139)) (node (lf 108807751488355205487591464) (lf 1022407286104293408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440943) (lf 855785088431357972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598057) (lf 3482023) (lf 7674737329858134196246) (lf 598057)) (node (lf 33538393350157) (lf 1144034161046044762) (lf 891817185998585918) (lf 33538393350157)) (node (lf 52232238784527) (lf 139650057355350) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 138549069406332) (lf 7305658338692754096160) (lf 2214731789)) (node (lf 103916265447589) (lf 1035923582410866734) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777865) (lf 9298194953222417596492) (lf 1777865) (lf 1777865)) (node (lf 9445854497302006923448) (lf 972855590743343118) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698143899) (lf 102266662068282) (lf 6789194542823244169252) (lf 14698143899)) (node (lf 16980091067) (lf 95663283355692) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 1022418279878557708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 1153049057485979662) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923200854310916) (lf 1035940073407561804) (lf 8560172052492199690288) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 1026919682764734510) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411)) (node (lf 3473729) (lf 140750642249748) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 8559982887014198624278) (lf 286739)) (node (lf 127005338427555) (lf 1035941170838618117) (lf 7674692312553558081592) (lf 127005338427555)) (node (lf 14564335817) (lf 9371873826633658515502) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 1022431476971077688) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3506557) (lf 8560009910810986151962) (lf 5033271307)) (node (lf 97318524477583) (lf 126452763590758) (lf 8560226107782356140102) (lf 97318524477583)) (node (lf 62127843434569) (lf 1144052855897833596) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 7010555458514021908492) (lf 2007157) (lf 2007157))) (node (node (lf 1812127763) (lf 125351036813317) (lf 828750298540867616) (lf 1812127763)) (node (lf 855785096216887446) (lf 1026922980225876026) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956382669815962) (lf 1144027563506401358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 7010483402019495477262) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521357615255) (lf 12080701552) (lf 6789194543922755797030) (lf 88521357615255)) (node (lf 4228358193) (lf 927843783054671916) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 124805710135316) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244315) (lf 855771894291628052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 8560027923010472411158) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 119855827861590) (lf 936849883737489464) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 927843789899939898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 1022435876628267088) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270329483268) (lf 136348502523909) (lf 7010591495007622332442) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 1135043454465704056) (lf 1153043564356943952) (lf 7583703087)) (node (lf 6107586627) (lf 8486484160886587736122) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 8191201122429109239820) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546515) (lf 139646903238700) (lf 8191210140623480274976) (lf 10671546515)) (node (lf 136901614280857) (lf 113260301779022) (lf 136901614280857) (lf 136901614280857)) (node (lf 14966972575) (lf 8486529214475047567450) (lf 14966972575) (lf 14966972575)) (node (lf 140204310388959) (lf 7969786151448175050766) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365592727) (lf 927843786880041018) (lf 1153049059096592422) (lf 122608365592727)) (node (lf 13624713411) (lf 1135020364117164076) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1022425977131155478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309863) (lf 140748628738068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3424615) (lf 7969822184643240591382) (lf 1368199)) (node (lf 3154468875) (lf 1026940568519524357) (lf 1153030368875036732) (lf 3154468875)) (node (lf 130306155323533) (lf 1144026467618766924) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722499121) (lf 828739301008375820) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198697611) (lf 119857371365383) (lf 6125057710773940551712) (lf 113811198697611)) (node (lf 1482931) (lf 126454441230380) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 9372080998813587701818) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 140746884349964) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416458905) (lf 1035923580733145134) (lf 8191291205416773091360) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 1117018062517633124) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122060287901856) (lf 1144040757645934694) (lf 122060287901856) (lf 122060287901856)) (node (lf 3514795) (lf 8191246159524894654478) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 1135009369000722439) (lf 1153024870511509552) (lf 3422871587)) (node (lf 15369609413) (lf 126451354222636) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899593) (lf 1022418281220735008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227961) (lf 1044936275599491092) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384583) (lf 3391859) (lf 7969930271034297679894) (lf 1384583)) (node (lf 90673421184014633310388236) (lf 125353251962980) (lf 7969930293024530235454) (lf 90673421184014633310388236)) (node (lf 100949364644900102929432590) (lf 1135026964945403994) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811059) (lf 6493974566855176880140) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 95666571690028) (lf 6789194540624220913696) (lf 5436088337)) (node (lf 1098981675520925874) (lf 1144009973467955246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711884953) (lf 9298276018015710412876) (lf 16711884953) (lf 16711884953)) (node (lf 1007707) (lf 140747017977870) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 112162266734668) (lf 8191147092427720228900) (lf 14698111115)) (node (lf 4228341807) (lf 95665028186156) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1044959917515800588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211535) (lf 828744798566531092) (lf 3211535) (lf 3211535))) (node (node (lf 125906229436579) (lf 1117004865827602437) (lf 8191246178216592326704) (lf 125906229436579)) (node (lf 5436416071) (lf 1135006073821823022) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443)) (node (lf 3195205) (lf 1044943972181000212) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 6936696430122569564182) (lf 1204357)) (node (lf 1384489) (lf 113258624057422) (lf 7231979461982978293816) (lf 1384489)) (node (lf 5302231115) (lf 981880383795314734) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 140752723574840) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3408255) (lf 1153011674895384602) (lf 11476770955)) (node (lf 105015105872015) (lf 1135033558256893957) (lf 999907975236386886) (lf 105015105872015)) (node (lf 12396576851988690042896) (lf 918836586081779770) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980582645) (lf 7969786150348663422988) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 7516553221) (lf 7010609512704666730528) (lf 14161207443)) (node (lf 1107989974287171734) (lf 1135009371282964538) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 191323345494092) (lf 1035953265466703958) (lf 191323345494092) (lf 191323345494092)) (node (lf 2089087) (lf 8191075022739054264334) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282391) (lf 136351522545784) (lf 1153022670817132582) (lf 105014166282391)) (node (lf 4228259873) (lf 1135009369000722476) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288199) (lf 124807320944660) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211553) (lf 972865486348091412) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3162463) (lf 6789194535126662774806) (lf 303109)) (node (lf 12416524453) (lf 126452763508822) (lf 1153040264211398712) (lf 12416524453)) (node (lf 51132458688525) (lf 102266661896250) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735143) (lf 140752723771472) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 12080889861) (lf 1153024869035114522) (lf 918813498284261508)) (node (lf 62125695672337) (lf 1144050653854679160) (lf 1044957166320730204) (lf 62125695672337)) (node (lf 1728659) (lf 8486529196882861523002) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 8560145011103226118156) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 837765197128482862) (lf 7674728328156437577760) (lf 2214797335)) (node (lf 34638576050203) (lf 125354929586262) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530023070) (lf 1135026961187209306) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9445881521099197104318) (lf 7010591488410552565774) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8191210140627843104910) (lf 1026922976333217797) (lf 7305739412282139934768) (lf 8191210140627843104910)) (node (lf 8338874188302428700867) (lf 136347495612460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 1022408385213284378) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375405) (lf 882802288551657492) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335879) (lf 3359083) (lf 7674692293861860409366) (lf 335879)) (node (lf 11745452171) (lf 119855693824090) (lf 1153035866433257532) (lf 11745452171)) (node (lf 1062963875027697804) (lf 113261778174030) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111225344864161882050265136) (lf 972854491231715340) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7600842263877932630150) (lf 125354929872996) (lf 7305649331493499338784) (lf 7600842263877932630150)) (node (lf 1532083) (lf 139648580960300) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215151126) (lf 9298086866831360507980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185305) (lf 720654007852498958) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 1116988373152940037) (lf 1153040262600785952) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1135033560538775654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 1144050653250650224) (lf 1859683) (lf 1859683)) (node (lf 3211529) (lf 8191291195521168441358) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 927853678659469317) (lf 7969849220534656024624) (lf 11476983971)) (node (lf 56630687899719) (lf 138546787516460) (lf 56630687899719) (lf 56630687899719)) (node (lf 1049465172316979368) (lf 1022425977802244128) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391803) (lf 103360267517972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384581) (lf 3375481) (lf 8560262110191096102934) (lf 1384581)) (node (lf 1433647) (lf 1117018060839911524) (lf 1153043563148984382) (lf 1433647)) (node (lf 122609573945487) (lf 1117018063994028132) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007267) (lf 7305631306099873546252) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 12080701484) (lf 7305703374689027883040) (lf 11879456911)) (node (lf 12819308723) (lf 12080889942) (lf 12819308723) (lf 12819308723)) (node (lf 51133398212635) (lf 1135020364117229646) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056411) (lf 7305586271203111387150) (lf 2056411) (lf 2056411))) (node (node (lf 120409073901723) (lf 12080701526) (lf 8560118002699601379364) (lf 120409073901723)) (node (lf 12819325103) (lf 102266661453868) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 1022405085873045518) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178773) (lf 972859988789870612) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 1135019264605519879) (lf 936845485690978352) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 8412553062806469427246) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 1022435873809694758) (lf 2056429) (lf 2056429)) (node (lf 3162439) (lf 999913472794427412) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6464a93850422324c3e78629171d1f4e9aa889a8f9f17ec302935b047608d41088c930f961d6464a87cf0de618d4391889b0eb622343858369171d1f2e34b869d0b0e31fa3acc21119264d6c11a823b047208dc04682050c96321c3298bf5191a1944630860b0c0e267c363875906ea0adc1bb8c4116120b7c1af831b02fe06ac63a8c6b07de148c1f091f68eb3323430d864b190e194c5fa865118c21bcc31a860b0c0e18142fd899f056e1f2c620838305be0d5c8f2917123ce0d842d9934d0e6231fc8ec91e30b0e4d1c34b91db0e1611c444c935f0eb21f4a3e5c6f306ca095414487cb0f9a1d6c3a8888d0fbe1c2c3368342842308445c7428b8caa3182108d35b04220a2c64a87cf8d72084c643428b8422192c9b98c8684234d6c11a823b26d231fc3128561046e18d41028211192a1944329864b18c232345fa8c87049a0ac49be8e110b2a214c42a88570eb61d443a9886710c21f3c32f85f908d20a2a108cc8d0dea4d6c11a823b26d231fc3128635057a4e14391889b11461d6c3aa88670fa219749b785b317ea0844643538586f6083c5fa53798dea4de29c1c88510ad4dbe31a820526db2e3c9b3c24d05620a229adc20526b607649b68c7526de2fd410b86550ca6318464a852726cd4d969b28594a6fb16c42d9936918fd4d9e6468c870d72158c31a872111421d4c42b85950b6631fc3569366a6df4db463a86f726b6076431a820526fa3254328864b18c2321c211938526de158c9c192e1a5c217e29c2cc8d0c96186c30c8c9318fe1a9c9b353838ac6215463586bd27030f842cb537f90b221bc411537da6da31d437b935b040a4dd49be85210a4e31843268c87191a0adc1bd85630c6a1824391889b1142228c3ad87530eaa219c42b87d10b2e0a2414783db0bda030424484930cc14df69ad937d26eb1ae49ba537da6da31d45c782050dee18d49bcc24d06f64de29bdc72926a20a229bcc72911461d543e882af05114dde1c08356a6db4d6c9b693758432321a9b6d36d26e71af463553678c0a17ec9b3536d8b1e4d6c0ec86050bf64db463f93730bc61054356858ca6db4db46498c8d0c36158c31a82050b661a742ca88530eb6211c433888d0ae6186c37986350e1619741358b8ea6e74d6c0ec86050bf61ab42c3536d8ac64d6c0f081d90c6a08149b685950b624da463f93718b6632329b4c6050bf64da29b7c24d171d4db642b8753114218d430486070c0a17ec25d86a90d2a143c38b872d0a423254390c6f50e414d9e2c392e90b194d8e249865aa6b731ac9b1935b0c9e321c3298c950d721bd42b1865518c218d410283e126cd4d9637a9364a6d71aa438b53698d4e161a9b3c59726cb215c3a988a10e414d8e9ad8653192a19549b08c60a6b7267c10e864d0c96318464a935b26c314a4635535b97ea4d6c635535f8c6a0adc147535d85be4d629adc64b192a1bd46468635040a1aec9ad83750e52228c3aa87d116120dd41c09360a6b7192c64a86bb0dea323431a820526b60b7c620825506fa1ca445187550fa24d7a9adcb090c96325435d86f5191a18d49ad8729113e228c3a8875510621f449ae9361988209549afc2b705114d763268c610c96325429486f50c16181c1af817f02be31d425a84230a154d6e305860706fa31049acc16d06bd4d5e4179355913a22329a9c86f0fa14d463e8886f11454d3e07180e10056020c09c534d8b620f042b7858918fd4d2e4328762a6930b8c34a811f06354d1e1da83ea85fb011411a81d903fd0bce179868305f94d163c0816791161e7a0b2c167002205929a1c2d906ad4d0616b831aa5931b24964533f9f8611547df5339a672452c1fb9152a67b4cf487b823322114cf6117823122354cee99d915d080a454a99dc4070806456299cc3f90806452299bc1d903f94cd635882f6a66701641dd842507d14cc62b2856907b14cbe89783fb22714516995914507fa4562996d32d229e0fd48a2532d87f6100489e532b880a100489f53298812102c22d50d7a1ae43cc11090e4a1af089c11690d6a64f088c11890f2a64b08c411690d8a647015c11c808e9f2b061c7ca532180b2103c047531fa2d64c7632c915aa637159c37e86c50d294c660c482fa8f53222c3d45317846a08ec8bf47ff91121ffa98ac4ad011d4c4e0e685390ab11f8620c808e8bd317a4388888d0eb61f7443a83430bea19ea2f4c5e90bda19ec1a18879110a1f82988c4f10ab14c3e25d92fb8dfe14bc97d530d8caa1242985c89d0fb94c263a8889ea5974b2c28b530785b20bea982c5650b094c0e25d8510a6031bfc2148514a5ff1bd432284230e4219c428147f18eb21fc297ec70f0bda0d0a97dc42f0a1d4be62b283d70b194bde38092f585be0d5a979c6f525e54bb637a92ed0eb6223497587df0ea2227c979c7250e4e199c2f3870aa5d70d1433692eaa5e3227c977c8910fbd4bb637a87dd11360d143398724a5d70d1c2f6870aa5d310542f152e78dea20bc418875b0ea2223444f87090bce1c82972c2df06b94b8e2fc889f25c3224443052df8d32189c38552dd855e191c1bd83a90e464b6e3f592d9913a226a96bc62906d21c3a96ac6a90e394b4e1bf8356a5a31454349835ca59f12ec28a52cd8a2a4b2e26084c3006d4b262b3864f043616ba963c6c70e81177604180890599176e2ed808d0bb9) (ReplayFast.packedGroup 6 0x1c829acc36f26b14e8e43185f8a6b305fc9df53098976143a3fac1790fe94c0e37986bb0e4942c638090b10a21499e38081790a26144430990b18d260d7a0bfc17f18ea05e40bf87f518e9223e3a8888e9c1b125433047f58e024c0a3e5c6f70842189c9ac417f8dee0b245c7930918a61084315817f0fea499a0bfcb8f2612314c31586f72162057c3e58c9526b61c042fd86031c1a0dbc3168c8d06ba31fc31c817f057a1a249c3889b0eb6219c32e85b10b664e8a933cc930a32499c1b0870f111a1d6c4179389a792140a933c2c906d2499a984c6f72162057c3e58c95171e4d6c98486310e914d6e16487010aca159c307869118fe321c1ae86250d7218fc1b0836f0e42324c44d869d0eb622343855309971e1f2c64a90b102be1bdc42f930926b6324c314836927124e1a9adc2c90e020dbc646871d26b61a0c904835d04ba0b1a984c7cb192a217c858815f0dee1c0427f8e0d06de323438e93870c3e1a0c353889f06ba31fc3a8824b0ac221842fc4e0d8f961d2242fc7010c6a19143238c6117ea109412e86148f9742c40af86f705921d0c6468c93278a186c85e8bf5056e4c2428c84ff18a62e3c1638369049a383470585f910be1d6c3df8867111a09d432e93910e16079c2d887caa61342c4646815f217a2fd415b82c9058e482285ec70104ba0e1c32987410d120d7a858d0bd2612325464682c926b62c2485893b0a7b3036424653d787ae116a984c71f217a4c249eac7030e914f460b693a6a7374e6c41050bd8dee0b2438093d1192a42f464992d5191a18c431c8c53270e108444f875110624f2a85ec2c9171e0da485e93d382da2c22858c25d06a20b1c85853d1991a4d6c3a18c9305924f345c782c706d2474a9e7c6830d2613329e6c70104ba0e1c32983570d121d029e5c50b279312d463553c7913a20ba9e2c7010c6a18dc31e8c8717ea1b141c38740a72b1bdc28385050be24e529c3c2c9270e1c829e1c6f50e4d4f061b793bf8e024ef63548718a7770dfc5fa53b98c8a1c9a9dbc3ad276b223c44887eca7671bcc44d889f0eb61d4444688310a0e14142f5866b0e114ec60b693aaa75f098c0be8266a75b05b4133c3810e02099a9d5c7010712099a9d4c6a909994dde38082df26ed4e9e38082df07020d629cfc4bd097e00da965c70107121d02164d39f04c6098430985210e02267c4cd82c918ea05e496542c9859232549d2c52518d50b269cf860b0e020e0c29092c6858f0b2404282c6a74716a4643539fa73e2c229d0c17918e94e7e380937b26b94e764338660a73722144505399886210b401b53978dea1c249c7c7d3271b1bd435c863f0e45165e2b18596a7131f4c3875375870e1cea9b6c38d0e754da611d82350b0d4d962b3856b04394d869718720a69b1d6c42f85f8906f17e4446889d10bd1d5e3ab8836a6130dbc64947f58d521c049b447538c4e14643a6c5270dea1d2c384888d0eb620bc44d92fe8e97149c21186450dea199c33587210422140a25cc891106105fe4cd817f03b208d40fd44b7886a10cc01b44278856109c01b4211a61220c20bfc20502fe084412e8b8f17ea18e437a936106f61c9c9a89366842308445c7424f85ce00da108c17f0c721bd43808211040a267c4cd938d18a64d849c78c75049e12dc30a842b084e12e4390872726ea0dd401b82e706be05ec58444b9840a05fc9c69361096e4e3c63a824f0846187c31c86f5113e1d44430874b0bf212e412686b926991d2e44d875b10ce187c2b0874a8973226c3ad886702fe4e34629938f18ea093c3808211040a4d8425b8615084e10ac211861f0c7212e43a5cc7f0d5a161c2d8855e897318e444f875110c2187c37a85f9049a2fd4450875310ae226c3ad888d0e0208144cf899b0972321c10b803705ce05c41ae836106de4e24649455f857a197225cc5b30b2912de31c855f0aca159c63f8c870d7216cc9b24253a7062282127cc5326c2187c31c86f50e02093c12982698e4e0dd4133c2df06bd094e3188c9311361d6c44683692721093e6298631192618bc63f869d0ac2108c9b0861f0c721bd44ce899902be4e5c3ad884710ce22349c8836126da227c3a8883110c2142c2fc84b70972094c127826704d2006c33085770e96125c3a687f507894db637a870126da1c9a9cbc6f5105e226c28593958ce21c829c7c179271d4e4e2b4856b006d4e46318862f19264e2463f538fa71a314c2148701259d4e3630f8639092a0af433088670eb6226c9c58c6aa69b4d34643538b8d7614a4390480990de20229b6c37525e905fe630817f190e4db49a653898d3a1c2a9b6d36d270f1aec63553858cba4df6447889110d14db61bd86390dea081439188a30eaa1f449b6537b87022c229b9d2d910cd4dbe21086f526b14da61b7871ca6bf19749adc2bd171d4d6644f87511062226c3ad888d0a321c243358502a69b086c5fa51db8c72476637a8722a2e30af4330417f82fe2c22708c17918a6146463a417f82fe1f7e16f87cf8e020e0412e93588a2f1594353862d0b0d05fe4cf858f02fe0e0416f8701043a077c9ac417f842208dc11d93850f9e0e045fa86b90c721bd438082050fbe092c301860f0c262e3c15891e526f631ac2d985210a4a31fc63a858702fe1a0428b47df85be1c049ac47cf81b209741c282a68eb309741534211a6b6)) (q (ReplayFast.packedGroup 6 0x18fc2ca542d814e0372a15c25d06fe0a9aa14c05300ae0a926a1c6f70dea350aa12c5610ac635229fbc6b90d7634aa199c33328491bc635193f68ddf1bbc33e86f0a84f1a8c25d8694a84b0cc404754239f3a3b7c2368f9aa8431b0c19981350635507e96c8846a83b0df432387dd8de61f72a0dc69d0c421c2e379870a8f8b21bc3e25419808e4d5627884ca8e1b1bcc3864505896a149428247dd8e164d543ee481390de204aa0bc5250e41505644c87f107514e3e379938f0e15504e0c0818ca8231a4c268540f808a503616c836b05f5502e352940aa8070abca01540b808a0b5c19782f8a813088470053e7a7ce01c2a03c07127ce02daa02d30b0fd5500e1268288a80312ec26853ff89e21b9a9fec6c30dcd215e42b888510214fee16f8318a7f301ec03f82c4909b21bc42653f789e2133a3bac04b11121dd4063536f8c7e164a3b0c87d0ec201c23d2c81d038e1fa43d244a389464dbc038538780e24e1c0f453f58d3a18842b082f905ee079c1b085730e164fce425888511254fc63ba88890f3a071a9f7c153011d0a5614a821ca7db20943c5c8890f154f2e0ab93ca90ef224443b867aa7d711b426c8a0a8ec71d8c0384d05838e34143c753e9904e1e064458780a7cf4f743af476b822604c20b3c1670ed530ce1bc8c32a7cb015402b832090f3221443c867a905321f441453e38f3a4f8644487749a3b20a4682c87d0f4133fe6828cff1a39341629285291a094dfe35e84dd26fe164a619c37718654f7e40b93dd91161daa9edc1b706394f4e0ac93cb8212023a9d2c15506394e861b388faa72b042c047539186ca30f29c4c07103d64e1e3d4875e8ec71d8c09388650f094e06276934b80e24d2c415536fa6de1d829bac82926df21f440c4a93951e2a4c047536b8202023a9afd2db07514d760ad808e99ff149c67f535b84a20d9c1a352f58282053c26f52d58df64b523f3c3470fce142a969c3bd07d14b3e19083190236054c09c44d3845207a2265c4cb0d02134a2c2c6ff0a26144430485849c830ef41da84c89c231bf432993748fcf1f9c3f9883891371bf4362864b0e75218e37d936a904322144104859a51a15bc8c9482f8c72149435d93608e4f1fcc3f345ff90de21622fcc2af05190b2629c826882ff32341648c9502fe17fc9d28c7482ff0b2464a863902fe310437a85f906f21c9a2fcc2c9192a05fc62086f50c2e226c44e888d0bf2314c3189391171e0d9c64945f9914621bc43182c9192a18e42ff8c7502fe310437a861708424dbc649862d18fe2e3c2b082510bf11f7644d87dd0e471bd43918673068517fe25d86010bfe4d6c287475b8c0217fc9844751a61622322c2c6870e810d6e30085ff02de144a134c5ff0bf609a2164c5ff0bf62c2429c8269871e4b1a127c563270105fe1278c610c8a05fc4188751113e4e1a127c17f10621d4444f882f0eb6223497a8c9304d22fd412e82c90e024e1c12792f306c20b7c969424f86ea2c2406c935c82ff4bd464986f502fe0b241ad8c53049e4e1c2f8864518c21614708938918e9384612793870c8a31840bf853b1611161628c852f18e9093e1ad8c530b0a093c30092f519260b2438087cb259e31d22c2d2f519260b240af85852729267e35c863f0e41161697a8c931c220d6e127861725ea324c37a8b8f191a0da431c93910fa64e1a145c0ff01b9093e97a8c9304d22fd412e870106b64f2c2c2824f0aca159c3488c7f190e0d7c34e862106ea4e5a127c6f506b60d849e585851c8231d4164870104d22fd412e828b0a0619c433592f51926267c4cd870d111a1d6c44d92ff270e1c94630863506ea18541af842d08620b941274e41a5ea324c1348bf504ba1bd4380935f270e226c3ad888d1c814d7e31a86450c2a10bc63045858b0a31d40bf935b8a662c2242fc3e10b2516161b092f519261bd428c8c53171e18a49ad885f270e226c3ad8867111a1c2c34b869d18fe0f5c2c285b126be32329cad3a127664e521adc35b2797057c1348bf504ba1bd41648701133e266c0b8817902ea31d49c9828b27954f1634182e509924eee1e7803685171074211828b0c294bd61b7826917ea097438092f504d24eea1adc26917ea0974380837f06b54eae2ee93a784860ce29aec6350c7e0aac10d8c8684d309a4584535986d24b9615783aca59b109422d50d3882a023a720c70f0c4e314c635c429259d12de380875506ba4b4417282e7096d21861b787010c624b523c9c8890f251fd63d187d1a69601c23aac7010c26098413192cc84d309a445187550fa2227c3a8883111361d6c3f5838105be0dec32386f502fe0b2438085370a66318463a8c6b08461aec25a850b02be0d7c9d3824b06c22e3c157937925ba0a341d682250296030c0e387d786521e8443e87d684d3191c9c3417fa6ba182c9e9817f192a4eac584417fa7a61fd463a82c926ba18d430586f70e0209a49e9935d0c161c04972889f0ea2218444d875b111a1fd463a82c902fe4b049e990d309fe4d64649851918a639049ae86350c1218142fd86f706c22e3c314870b0bf21a5c34e824d18fe2fd41eb864f08b616342c284ad26f709042f1535da6f60dfc9bd825d0e024d74584537ba78a32545fa937b02fe0b241bd927e8fb3210c3ec53c9896a137a9e2c17f0e021b1c39c53bf8e020e1c39f53b18c72) (q (ReplayFast.packedGroup 6 0x194c43d54d585ae0cbc17a54d381de02daa61c627298553463108629179d4ffe35f93fea99f194c1c38740a99b0dac9a154c186d65302a65c4230c9211e2a64c6bf0e79531e36085aea98b191c61447118c4e1c42a61c6291749530616c8358a7674ecc39252fd8c924bf2a5fc5b10b513376211842119b952f63b08778a97716c42c354b9810e0f62a5bc5ef0e4152d635884cca967133426586ad07b152c61e784c8a95f0b6417b54ad8f021d72a55c36d0e3912de0bc84b6a60305e498054a986c609441a354a78caa1852a52c2d90d29528e3ab88a50e495286359869925cd527e1308263273d4dbe21493088ba317449b7549d8d8a192c39c549b8c520da438552e7a5ce140c2f585f10e121f4c3905499a5b2140c2f88720a92f21342b854958b620f6c2d3545f885218bc1eb945f0a82116aa49c4e50d9d524625d84c8a91f1f4c385548d83ba07eaa45c101054d52263198614a90f0ed41f453bb85b64eec2685485817a023aa41c64b0d8a16bc2d3823b0bc952061ec84c8a8ff046c09c43cb8fe60f2aa3ec4b90a0551ee1e287fd00e151e642f86cf28ef207c43f547586460bd2a2cc62d28b151ce05180da89eb1a8c27a86eaa8e3223c440546f8d3e501aa36c2470bbd51ae34d85b50da151a612385e2a8cf0dac1ae546584ba0d5a283c7110a0d518e05180e2a6df18bc9b74711a6ae1c42a30c42f2611517e25d83d70991517635282f6a8b71ab498254598d4e4c12a2bc4a728ab1094a29c62f27ad514605180dca89f180438b544d894e1094243544b8ca6512635f8738a88f194c39f54458c4e1c229bcc62f26f1510e3188862a88318b4431543f8d3250be313851927ea4d5c38454278c621c6aa03c6310e2d4fd625a85190842140a9e5c6510a6a1ce29e2c63108bd4e8e11e8202a6ff09142ef53798d5a4dbe1eb9304a6db09142f153678d7e4d6e3288738902320449a7c82109b94bfe07f80e0a5fb093442544898c121222975c3b507d90b9e17393c48947014425152dd8076501a96bc6f327e91f9e37c87e6905f1bd441745e98de617a2968c6f325f9029602980a4a59f158c9bf4f95a7ca4b3a44ec6f325d5224637a92dc90bf1af442f488b8c8e4de2444c70125a1221629392fe9107158ca17487d8dfe509a43dc6fd26d91dae026876a90eb158c9b7429580ae0a52437c2432795141637a850490db1be49ad44d3807e134a432c6f325ad217631e936690b701549a7485383063e52424c10505990d1e37c83468ae315842b845938ac6164a0f7c03f03dd07ae01f81ea83db00fc0f641e9807e07a21e3c041078d0f1602083c4879301041e440b5807602d2058c03b016102ce01d80b2816f00ec05b4131809a04c2099c04d026504be026812e818b012c06240c980960322063c04b018d032e02580ca8413013c104420b809e082a103c04f040d04ae01e812a879701041e541f1807e07c2106c04f041904a601e8128824f00f409343e380a20f8a1f2c05107c91c9637a87248b2b158c2ca47c191221f02422c89110911d9e44e8766903f2274429481b913a207a12cc86504b11fee43287fa8f6b21943da47ab90ca1eaa3b7c8650edd1dee432877a9007219440d47f990ca200a00dc87d00351fce43e87f88f6721f43d9478f90fa1e3a3c1c87d0f051f263f987c890172114405484b90de4e8a421c86f10d920fe4428882907b221442547e98fd220f23fec7e90ff920ee3f4885c905b1fa4416481d8fd22072402c7e910091d9642187648fef210c42d47b790861eda3d6c8430f591f56445883a8f7b222c3fb479591161e523ddc889107d1ebe44487ae8cf721ec33d476790ea19ea16ac7d505a909663dd82588ecb1ef412c40718ece01c23afc76500e11d763af80708e9f1d74038401b8e9e006aa1ec89f10632244418850aa7731bd49dc43438df20d0a1a2c6f906890d2637c83488e131bcc38447118de61c42387c6f30e1d4b7e37992de8e531bd439445078dee141a285c6f70a15140e37b85028a131bdc28445738ac215ca2bac5610ae915de2b08576a85b014ca16428b80a60a2a969c05925a54efe32993bea77b1bec9de53698aca4da29a3c059268d4e2e322938aa6871c049a15337846a4cda98bc239262d087602b821c87db01641f643f180b20fc21f5c05907d50fa602c83e887df01641f7473d8dfa1cf239dc6fd0e751cfe37e873e8e731bf439c47418dfa1d02963c6fd258d07f602281fc8a271bfc28945118dfe14421afc70106bd143e37f850e8a2b1bfc28a53098dfe4c2238cc6fb0e3107962b581e4877f15a41df40df80a6037a071c05301c516be2b385ae8273015409c40e180a6038206dc05301b5037602980dc817f010c05f45878aca161a2c5c5650b1516b62b385ac8b57159c2d545a98ace16a22d3c5670b4d07ee02281fa8407011410141ff808a07fa100c04504010f6602383d886af1c041ab43598e020d621aec70106b916262b285888b1b15942c6471d8df61c7238dc6fb0e351c5e37d87169a871bcc6a14c6b8dfe31aa9b2c05726c94cc602393309d2309bc1358e90a87703d407c911289470fdc25140a581b60294053c0a70c2950e68db8659235d50dea1b82b7057a2deaa1bcc2f055e2f7aa1ac3ed0ad20ef434a53dba7b60c62a19d12b243a0e9c8eb5431832a063c04e80bea85f) (ReplayFast.packedGroup 6 0x193c10d85a8a25b210c3f750ed8d561c7286ec44f08ae185218fc22b007e01340a087d0862f0c7c3448316a043091c20d86e50bc93e5e0a4811309b204c278bc6cd065139ee0ea806500ce1edc3ec87ad04160ca42da81ec8b6f131426386948b3f04f4a9e42ed80d20bb487d859f021a03fc08291311e2e39ec1fe8093225a54e489a84452a6d167e2cf912d07fa54ec898459f85da43ecaa680470b3e44c41fb8405225e44e412293208b3f011c17690fb2a7e44ccaa683f30b3e0914990808f225e1504810459fa65e167c21c82ed21f60fcc023954d00b2023c11e90dd046e43b40ea95711cf644e4036806900de3e5caa4812b0b6e1dfc3c287af0ede0824059827f0122024c78b8ddd88fa037a2cfc2ed21f60fcc023954d00b2023c11e90dd046e43b40ea83b507b215b4aa742edaa7e44ccab9859f225e0fdc89882ed1cf60fd48968455020e55c4aa683f31f2e37741ec856d0b02437481090d30476554a810d13700aa014c81081c12123136c4684ddd8b3e44bc1fa912d07ee44c41768e7b08aa041c2eac02f017d167ea9d91312a8237746ed953f226654ec89883fd225a131426382ed1cf655c4975859f0d2a1684876859b0b1e4c3c89a83b500b2010caa6806f07e655d484883d90ada16042ea90dd2642075407d81ed1e2e1e9c14095798f5e0822848d1370086376c6ee845108b2123430a809b03c600dc09082dd023a42440de957789fa2c02abad53f226655ce2a1913a81a703ec069553baa7e54ec899557180da01a41f99139265e10142009131225a041c22a8f97290e119423e8f17017e027484881152a26049c36cc7830ef10f0e090869485db0f0c86e82ed0db208d489c8401225a4cbc1f992eb290e55b632686c90b511ec608981268db34cbc89c8401225a10148988059008a55341f9808f0956521a176c3c321ba090417686ad0d62080a176c3c321ba0904a9f913307e6376c6ee87b1225e0fd489684c50b021b6434a81dd05da07fa36cc6d90bc91ec63d886870b3e4bac26847b187864374120954d008a4c841f98ddb1bba1ec4ab8912d07fa44c4ab9956d0d2955ce1de84ab07d155b61e190dd05db0bb4175956caae30904a9f91331bb6377426285810d2a07740fe47b187864374120953f2266376c6ee87b1225a13142c0869503ba07fa3d8c3c321ba0904aa6804526420ff489881011e2e07ec04983c321ba01a403783f3006a074c0ec90ed050244d41f684470b1e02cc3d88208aadf15fc0ff556da23e0e84887556b8b0217921e1c3c31f2d559e036806900de07a4aafc7ad0f0e1dc4aa3c127002202c21e1d5672ad609b4aa695472aba0f0c89783f5225a434c02a805320423c5c08980932abd557603680690026005caae43c3aad6559caa6805904da551c869912d00da0f0c3c2812a878701a4037876f0f5602dc1e181eaaa8f01b4037823b21da0754095954703d1559e136806d00d201bc1f99139265e100489683b51f2e559c3b680b1016e00440098439024e0f643c2856d0f5607aaab3cf9700da559aab5c26d2ad600440498f17020244c403680691f2e44d409384450f0a1dbc05b556b84da01b40348f97016255a63b695678f0604aaab2c30b06021a52ab1c30d0d2955863b680b0aabf01b40348f972abb02c4aadd4ef024d556623e83e8aaaf0454093553f87f244bc1ff912d2a7e4baa420c77b108154fe1f9840322620fe489783ff225a0ed402c840722725534aab83f307f244bc1ff953e8f634f743d85557894e12ac1ec85d521a5555623d83e8aa9f55247cb554d89e644cc1ff912d07f244bc1da84032262101c89c807501120fcc6ee8f972a9a521c25383d90ada160486e954f0d261a1ca1a85a12aa743b40ea95488f1b1e343b555518f02049aaa7c4f322660fcc203913907fe44b404484cd2a9b15f435185e4aa970044059554980da01bc0f6812b2a8f1eb43c35545812654daaa1d3dd0eed55061f983f707fa44bca9fd487225954f608980c72a1f543c3bc5537818e54dc3bb553b8a9a44ea3cbc11702c604c43c78796aa730fcc23283f7290e44baa9bd3dd016554d604a80b12a67058c3c98768aa63026c07d80dc8e474b6498587228fd71fb43f592ef25b21c8aa97c6f92a5a212c3f188a30e4554b633786772a574764a94d2f106854e169c28708aa4f1ac4a92c2f705f6548e11f81fcaa431b0c18c551f827e544c08b951d8ef21e3c09850d3808e434a00cc7d100e21e44402813100320f8a621cc4306c62e42069c09b017d034606880d30725546e41f86d0a9431494a505519a7e615c2a8bc6730685545607580e92201544e04c80c6aa2303dc0768f10aa1f1e3c0974fab807a010401f8faaaa1b1b242d7550b8f5a1d7aa84c6b9271a094c43a550784aa0a32975c40925d5541641f88a0aa0707540f4550186d20d945bf54ff87b6138aa7ec6290e1d53ae16f94eaa9f703f4070478d824e1e043c654f98c9a1852a7bc6470e5153d616f831aa9e708b43e854f1870e0974708868906bd537616f838329b65372a77c76f0f0953b604182caa9d70dfca74c25d06bd13ae3e884eaa9cf1acc39244eb905613aaa72c21b0641538e102828ea9c303cc25293df0169537e313870ea8bb0cbca2e54dd8d8e0e0c39d54db8c160d7aa6cc2df0d29535e3398728a8bb0b5ca2e487b8d8e)))) (q (q (ReplayFast.packedGroup 6 0x1d7c3d487b72c7307a41578206ac6f00fc0a1804d080e53cab1ac13f022e34140975633822a58c60a4812727d213a2b17c11f027158b6240942cac57120c1f45629844207540f6478d827a044c3c656278ff21f4400383e2ac4b040420b847d01be44bc1f75551aaa2071ab11c4090906521a3f0c10d0fc1588602083ff0fa13ad604c80c49d533aa41d1839d1d693aa675483991d55587e0519392aa3f1364074951eac3b03a46c3561b8cb23782b0cc59118b9585e0a38126ac2b044c09754098aca159c63d8c7f0b7231f26f9c3a31b3537be6f794091be5584e07d96118136036ab07c0ef2c1b0254058537181f203ac6c34c87a6e2321a6f7c22d044e37ba9c3c1d5270d56663b0875d0eda551e3c095469b4f181430684872b32369ab05c09b01bd3806b048e0f04463802b04c231044e37dab03c40d1c3d58163c88130ab33159c6d48da31b32365c32c8da108d616446865563810a020c19c54358116023419c53ed8c3256629a5c13127da13a27b3cc7d0b6a32127a7c167038d258e2b2856b12c53d3609f81309e8b01440268db69e5f11fca984f178aca159ca36937f0dd11fde3fb875e9c3f159c2b483ec9b1b0c8c1d44abd88220f62540c89f25de0d124c6ce1b074e383a4b1c23f03fd1ba66f58e1f074e384a0bbc6a70e3905ce0bb8173006d1b6e328853d258d169631c86b323b10c36026830d1e0d168e9a584e889eb17ec30182a6861b01440278f5b1e5e13d42d085a30b4a2a0418686e70db61ba2186cd8b1b1a013c79780511eb613d42d28a810b42258c4c68abd1ece0c3410985b72c06162a55ec04f1e5e0c247a284f5061e3d3444d8abc931b258c0278f2f06123d140288f5b09ea16847b7898d1e2e3d9a4c6c04f1e5e258c17e8f291b1636340288f5b09ea16942d08f6f061a2632540c0511eb6013c79784f50b423dbc2d289631b1a362c34186ad06120bf47a28f292ac63d9c4c6c5b7131a3d3a27ac963009e3cbc02a8315061a0c240278f2f00a23d6c9758f4f09ea1a8c35682fd1e522a047b7898d8ade2632540c23b2c0913d60288f5b25d63d140278f2f1b1a50d4046840d081e13d47b396031ede3d3c794858b1501581620785e0aac71a8c78bc6cd1339258e358804f1e5e01447ad8d8d1b16258c78b815302aa558c7a28f670b421b347b74f179e2e1ac40278f2f00a23d6c02a8d8d1b160c3c18a830d06124d24a1a86950272168c1098219097a0fa417c8537008a023c9cc84ab0919258eb028f170d62013c79780511eb601546c6830f062a0c347a694350436226c4b156059e2e1ac40278f2f00a23d6c6c696049e2f01447ad840f1ede10347b3804f1e5e002c02e805f1dee049c3c387d906123c5c7a24a818d9a15bc540560580aa0c5418683090dd21684a1a4abd809e3cbc0288f5b0b42086c7b786cd12c72af41bd8962aaa355443cf556381160fb41de83152ac5580e0ec81faac031a745f755ff85ca09841ab51818b1a090498245718d3615c275bceb7230209b48e955fd81fa51caafdc05500a6070aafcc4290a2557de25a850aabeb0e0c96355f3847e080aaf8c77b0f3157be2858757114a4e2a388d3f50a321c42af6d48f0e41217e2b1885eabd7054409c55e9a6ae1422af3c8430abd5796a4d937d0abd51c638494710d9d578e36394d88f4f08b43d355cdab9a196aaf0d1012bbf44c41cd9112a8f318ec2b185b928f1577644a88430cb5505e35d9416abb71b0ca6c55d98b861b3aa6cc70129b1575e450883f0d9d4be635692f8abab16cc31b855eaba71b3ca3b8592aba347642f98342ab9f1b44ae6c83f10d5572e15e82748abf187c2af55c9887e09e2ae3d34d0f7d5716a8291d8ab8714d4a4e55c18a621ce2adfc241040556f634384bd0dce56ee20a83d8ab7318e41bc952eab6f0de4128952aab6b0f849c58529114656ce4098472a80b50141d455b18dfa1b1cad7c2d70d2956b615e83a8ab5716c49bc55a98e86218aaccc6390d66170cacc91d8a59b129c96655a7885210cc1ec547591462284426883f0ae61b440f39474ab3b56744514845908a21a2a8dd51b114115c62e18570ab4b21144405497a92e221aad1d2d923b121ce3e48872ab430b7417b559f897652d2acec8430cb94d06361832f2681566e1eb84d0ab334dcc32d5595871e04e2a7cc06d00de0ca4aca8126a6670fb41f4933329f11b6e37286db061216a2ac7c11f023a1a523a7d58f0e9d565e0aa813888c7177ca6385e488bb118c300845c8f4b03dc3d2849eab2b1f643c3559387ea0ecc0939549078908262c88208ab2300b405f480581ee1e840e347b9900a1ee2ac7c78b025d563601d80f30e9d562e2bc845307b15626077803b009a044c3b155878c06184c22f553d883654f2247c6af0b191226244848eab0b192c3a0538990f60b2a3d3c04f007e07549c482090f5e1e9c3a785c503d555e6abc87a68ffb0f143fe8772ab071b1c1c7873ca9db0224a765581825e005c103557f90f60b1aabec2bd016155ee92f83a1247955d625d816f0a2155ce33e8687099955c632983910e7d554e3638738aa9f17ec304845eaa9b1b1c9ad553589fa54d2aa4c7fd0f1155060a49556aa7f1b1c39e5389807e16ec2d99388aa7b1b942f153858c364e12a9dc3fb0ec154e604682caaa6f0b5ca90532f8d8e1d0c39e512f8d92) (ReplayFast.packedGroup 6 0xaf41578c30a9cb1b24a7251c3a3860e6c1ce9102a387470c1cf9114ae8f015402981c0a16342c4309851296fb0adc5be57458a4634caba1c2a305160aaa982d1810bc64c12ba0c1fb0b0d5cfe97b973d8c164b1ab9dc6b50c6e16e42ca94770da15ce630f8278a6d34da4b9bc58725d21632b9ac39d1f215cce07f82ccae6357d430593acae5f14dc06c81beae5b16348c081fa8b2f17fc2cb53d98caa4f62a3ed417096a1494a3e889eae57157cb94d34d10cd5c9e2e18619109a1f14421857104f2110c3325725848e103c2f25723909a210c2b9826b0cb95c8610d970306420c64019971f82a604e2b8ec21b0d9244bc18c85b12e370c8c36857198b621972b8bc2b72b395c562e18b48ae27096c10a81e4ae2314cc2614b498c7a2d22261c4c102e6144428984c3086a00dab87c21903c9130626084330a1d4c562579314ae1b18642e1884d108615c4220865aae17567435983a12e13170cb83d51b0b495c1612385e4ab3b18e430c85a50b865672b77c88d0be65bbab81d2c9225e5c0620783e8adff190c2d98b488a0f108428c8506ab8f0ac412695c704f1573eae7865cadfb54142d256fb8f922262a47d48f23b10b9e34982e6a5c71bd4971401987f200623dbc22b0f6d34760a68d1caabf0fd4aaf5551828a5542adec4c52b7951e635e9478a8ff03bca3f56cf8c365b3a5a4c61b169158fe1b1963e9a0b045c68248418132210294dc6b325355a9e07696a6acdb03bcb36564f8132593aadac13f038d562609f9588aa7b1914ada46af8d5e566aa96c2472a7917be2f7952c8fe7101c3f956f9828e04aab6dc41b2db54e5602a9394aca303b4b28459d84761672b2fc4092cbd5bde0a28126aa8b039caa24209844e0822a35c6b528d54ffe3a293feaddb0414b7641ff848207faac5c4192b155b5620896d4a1db0dc4876534386da4d0aab7c2412add55ae120956aacaf1054b2b563d885e58f2a81c2212a0515c630c8570aa6f0cbca9b485f8c82217ab7ac23d03f954560769514aa2303e4a8854c38c36530a2e8c6a10ba1534630d94d091071ae4441476b827a1daa43ac6b910e90a5611b8294ac4f03ecb13546f8e8e51ba186c04b0619582e07d960a8db70e3c36d55858d8a5612b79c63125a9521e2049486ade310249a35337808a4cdab6cc65501b20aaa971c56325c64e320e5c2dd2db107260e581c9011d5bbe9858342aa57084439445ed8bce17b4a95535d84864d722eac5d507b15bb611e82ccadd71ab42c556e98c621c72b13c09b2a62195406d401980a2136400c962700065812b73c04d02861d82b72c10108fe5b8e0d79450adc3180424641ff8b0207fab51c14f0ec11fce0a796a2878b01043f98761001e0f12b6fc60b0c261242ab3d55d2acd5b76a4185da83d701b403481eaadb71b7c2f247e1848a1f82055c0ab01521852b5ac1072d695b6616d8036adaf09b4ab356d588a6160c1ec56d3814202fa224c62708421464224539582a24e52a52c70129495b460ba817127255b3e15e949b2d9b4df43304b49856e197259dcb491676148c5a8550f8dfa194c39c86850c290aa6a8981172a1d0a86154860b05415b2e31e828cad931944329864b18255b1e1c094c0ad8b158c31b934c82ef18b40bb5343a6861aacb61c6030e395b0645393c2ad7f0b7ca3252a981fa514294dc6992bd93d967b292a908da4a6ab5ec5fb0e815aee1f085b5259d585608996148f6304f43d856b9a7ba5a3ab5bc6a32b1d5ad622a80be87870fa4b2e83ec8247048c1e156b3888a5abe04996aead63176c97cc62f25f15abe07380b2ad5b075410356ab80820ff43e84f4f9e9e02cab54c40d011d594604c9650ad4f1114aa256a588725a3a797c1b51e5d5a8e36684ecad43102caac41a589060694a98569f8fa25a763d181c68ffb110c3fe9694ad371e7c0e3564782b2591a2cec59d0bc555562059554ad33056cb37457f8d6215fab4bc67d06160bda420c0ed08de13f406388410a595a56079844301655a4e22280b2ad2303cc222968f812a02cab3ec1452cf9341609f8d0502615a36123808ead1712ec28a5615827a5852b44c601092151fe2379544832f065ca3f56878126039c0635685ab1e04e2b41c39d23715a060ad9322ac2b049c3bf878b2c2959fe20683e8acfb044caa8567b88820f12b3cc1a72c9159de183967585fe1a52b36d3dd0f7a59b2479c4bb0a2123c647988f1011d59ce328873eace3136c3c6566f848e0ce2b36c447078a0054059566b80a254eab34c01f004a023a178c01d0046023a175c2f105d61a52b33c3f708d6127a0d5c1ab2c91551e9ee9546accb111c0595663876e0f62b30c819102e1e0c9ee954b024d557e02883b328f507ae037826d2aba557c0f5565f876a4bac1f4965d8c9a16a2b2dc1452aad028604f80a10c2959663b0800b024d595e2c083d8acab0a1c0625653846a580ab28c46d018d593e14080c4ac9b00f43b1564b807a05242018762a8e706b4a39564982aa51fab23c0430206023ab22c10d059920061fa83b307c60f143de8800ac8719443a0561189121094243954f0caa5842b20c6990e1558fe1bc82510e4558f629d850e85370a4c14d8614ac730454ac9427d835651fa139c2730bda09f2ab5c4152ad534760e38d1d09d115fe2bf82fc8f6f07543db87ad2c7158ee0ea804f0eba)) (q (ReplayFast.packedGroup 6 0x4eeab1dc03f2c7556962da95a528d55706c1180ff0381525629898ad0e2e525433e86092b8162b629885fb0c025704343850eb15714e4ab858a98c12143aa27c16f0a66513a2d3c6c50b4d629e249845eb14b16e42da8c7c8d570dc435558a38e865102c50c62d3009627e06c930cb13b180438e589b96be16e45b1589982de06eac4bd2ef312b09541a14e0d8c3a3832c49cce12f2e31a2c3cd3090c024b52ad2d5a530f162461da83d8a9271ab49bc83d70b62524c264588f82be06429a5c1432695623626684d109de0f62bedc6272fb5622e2b086233109517ea2f936eb1130f6426858878c121182c42c6f90c8e095442546ab8d561c62c41c6f904a2187c42558818ae257641e084e50991576634d95d8ae471a6cb91587f8a6e156ac3ec41309a161ee0af81bab0db05bcc3658798d36188c2b9586f8caa61bac3bd1d9271a191468858758e4e229c3f28757096a149439498738be2142ac38c5b910bd55e60ea957903d961be06c82a4b0db14cc479586b8c8a317aa27c5110a261a04a2758698c8a14a4394586783ee161ac32c6cf0cb61394bf958638bda523ac30c24d056209daa4ad4950e2d5da62b09768ae47170cb9147098c361c22c2fc45b08324c12a4ac6810a1d208e20f865b292a11ca2cbc59710455da620f9768b0bb16e42c9585b8d664ec2108c211282d616631c9416b0af4bc42d25855a66e0c72bfcc6c92ff1614e158865cafb3108cbec585181b207029a7d34f1141568e32395a2b09f191c94d57438c26182410a9742af4f158cbd3541d86ce0944314941cb09b5afcaff821cb09718644255849831e065404e8180b08f03f406e57a585c25e92c22c37925d9610eb1f87beb06f0944c1b58418c5660dac1fd1c3244960f697797f525c160ee3599832b073011417d58378c8a107ca9758358c7a5d6ac19c37b304d60c61af86890e8160be44b9444b05b03641504831913e057c418467b8dea19eac15c36f27a145c630f9170a9471494a518504b0534f8406558278c8e4762b8ec38b2e3960960bc94eaaba318e430d948e8cf717bc33d88790e4e2284ae845ef8bea17bac11c1c1037a028c06f58218c520da4a4756c782da5b1a05ac09301ce02d2c0fc56308465e9aa9cc0872a7160760bc8754a8cb0b641b59464b0370e3c963581983721cd40dd581795b21b6c5d95815972e1b6c5655813979e16d45eb581186de5afaa32c38728c90bde16b832d05ed169e32585a6b01f0adcbaa580d95e21b6c60a580b8d4e6026316858cb00f0adc31e8660b00b011c022858cb0070e24bff57b18ca60e443a0578f8a6614443438693039a5fb41c595fb2f620c62214c42908bd099e314949b055e0934bc7889482fb158c3208423109505ee34282df0702099c0be93e502f64e4ac00c78310315ffe0b694c0affb4c2cbfa57fb8c763192bacc5372eb15fe632685a6afef052c7a757f58bea19dc1a1477186521dc405957f38926155abf8c12d040a0c82bf7d33705f11a9636186a5065e1bb28e2d1e123895fb6021818cafd71014b4f57e9a7be02caa33c2d928cd5f9e2028760afcb177413e57e38caa1232bf0c24d2b955f7e202849e8ee31f643b85759894e5d621c2c3852e5d5f760a5969e851f013c025828eafb7107c42557d98c92212abebc5c50fa152f6a89814b29795f561cd865c8f6b015c02c85ae8f23081c3da8790aec318dcbb047958f2a0582be9cad9055e2bc2be8cbf3055e2e32be7cbc7055e307abd6d77917e94786bd691e0af9b057c28453dfa7be127abe5d2eb090d5f260ec821c8b2b18dc2dc86b50b295f1e12d81e4ab5b526c9da95acaf8b4fc40634f4f812a03bc7a757c387360e9c89a57c1822a5542bdfd345038d538e32586c52b0a16a41ba94e2af7b16e435a86d0af770b7c1c194db2be95ee624a8b82ab5b0da4ad6573f87065cfaa5ec40529795e262b19788ae270b84b8957b7885e14bc28957b58f7614b2bd9c2152a6d535635294d4af630854b8857af87165392bd6c39d22095eae1bb8255068d5ea60b785330a215e9e320934caf4b0b8c01b57a39916594c364965f0b595e8636485acaf3f14242fb8346af3b18ecbc6579b84360c62bccd12f2e4a4b22bcbc63121d95e5618182a6af270e841d39128af23022c04485e4af1f1f1413c578d892a196abc5c38b2e5d52fe299816f2bf1217631e935310862174a5f855eaf131af443c5787a6a6210c144865d297f0814a5f5785872e44e22c2c16f0b09501612a82b7280a0d0abc1c64b0d8a16a2bc0c6512ebd5dfe3b08804aefb14d4b2145858a621612bafc4252ebd5dee12d821703c95de6329838d258d5dde21d8660a3d747ac2a691e899d7187430c8ceaaeeb129c212845eaee72c7c1bb8af4aee300cc0c0576f82460602bb6cb1f06c62b72bb5c105017d5da6315884aaecf0edc21b576596c60adc57a57638846142a706c63b1c195d862dc865caebf129c2464d598b863562baec45108b21852a74c38729d148564218660a21f48548dd83a5221d5d6e30c85c30ae2211432e5759884a4f62babc5fb0c12116a966c63125995b0eb61835caeab18f432e5753832a0414a1856bf86fe5afaba8c0712e93207424f4b7dae922df45f0574f84720872b9ec16d0a725cf41335733a66e0a8c155823d2e655d3679d847123f15d2e15e8b7cae93) (q (ReplayFast.packedGroup 6 0x5112c85d86d16c16426a548bdcb20f0c640d4831c9a971c7c3638d4ab20b14c4261585f8ca21242bedd7db06f630b2bedc7df16c1354e39286bb1a5d352e6af9907199e641437c8d5f2efa344c39e95850e821d0c6a985fb0c1218d43298d5d0ac630b41b2825506ee642444a888d2fb64c2c678989526de617c3368d3d1a96188433b590984aa354c2b186f92836352cc2f8cf10c4e5f6c38587e30cda6252c2fc6ad07ae617c9bc59079abe641c0b68b60b20f5eecc82c53916c15d8e25a9762afc71094bf1590388160fb2c80c5b110bd612e336870a849f1af4127581f84325432bfed2f130d15e262b0984aae57187cb954837896a1be4bc48341303d19de37c870b112a2234bfe98d68ceb15843108837283517a633a86690cde19dc2f458ff8ace15942f058fd84a20d9ca94c3790fbb1f74c7e866d2a5163f68ec86670fb963ee30d870a869319b41a448398eae229441c872731bd0eee2d785a907765c02172c24103f90986172826106bd63e61e884d0b0e74b649e384b50a4a61cca0b424f8c82093aa5dc71529761972c7bc6bb2bd963d604e8036b1e7191c1bd8728b0c70d8c1a156ef8cf219c4335836506f217b4c3196ef0e1563c6358804505f15f3699b85af2f9a16a2b5dc2bd158d017632096ba80371e0c00d805d024d4e1e027938690db0e9c36b475186ce21b43a8941ab1df14e4bd855d38cf2142a9dac6b707c21904ae95359a9364ed49ac578d8c765e32c70c56131c163b6161875cb1d7184c22d58e9a3e215bc8bd52a983324aa2b7ec6b32df94d8e9b193d8adfb5bf4aec55d38b6a574a608cc190a523042c73c6390d662254449888d108620fc96c865d0da20e6c2d2578d8b865e32bb7c8432edd63961b28ca4b1c7638c2a6854f22d1638e95b855122ad52669e39498ae1b5c34a3e58e18c4a4bf2c45c41f31155416359985b2a0a5762c6fc3792a2d1f4e3e993c2b1bb09349705517a7861c942f99516b1b70734b9758d9855a0a9abf8d7f109c5635e12a97d8b1ab149c9dc54d78dea191420f884b0fc6228ca6b83428b2f04b4102859709c5634e2d98b5cb1a318e49e14caf995e5112c66c36525bd63061b297ab0ea25902be6c40f04821792bcdc6830cfa5e6abb7c3a10cb951c635a861b0b7251c2a95c6450a4e1c82282c5252a561412b46c4232f9957361c485390e79546e359951b30b555c631d863d182d353e43593830b2933362dc85b31a9d1fde27886a30dd5173e3fb85ce999719442434cc9856e3832663c6a909a132fe055976e821304241664cb7a9de1ec2657d37d300d32a60518180993b1a74a4d4c018aba11542654b1988325a324e2c9c516312e6e9b99492938b271429c8537199a630465449c5938a331c6578c011952271c65b9571199a18e4a0b88a30f8a210c6658c9d0c3a1084a3e8b9b2b9a1d1c66482bd0abe5c3433085b1197e11140bb851706c262caae6c9c5180232a44e38cb7198e55c46668639195e1aeca0b88a31086332c64e81cd0c3a5734c668558aae327143a19582980327146638caf31823334a4a87432ae232dc600852317360b1c1589210b18332bc663863b2716228c4218ccb193a524c5cd4ccb998e332c4e2946f1992630466358c38e8e5102be6c64528f958f6217989e8eb71d6c4315493857a38329ebc6bb2761332e2af8b9a938f12ecb1e49c5999607344e28ccd0a7232bcc688745198e332435b8699071e4f5c60086530e8219f434389c7193a634c44a8893109a20fca4949c7938a3334c68838f0a724f5c60086530e821a1cc6198d127ae30044e28ccd0e8a33241c78699195e12d42108519138e5114654888d2e5e4f1cbe653d7938a33343a28cc90d3214e465786db303632a430493d7193a271c9848cb6a7af27146668539198e1d14664981b0c1209a434c93d710d2223cc69d49b17354f5e30d98072e2a124c9eb8cbeb1a3271466698cf8a72560a4e3c523285d27164e38c9d138a52fc65b58cb89e215724e2c9c5319632a2c66c4f11991271665786bb096a271465f869d0a4a0734310864508464e2caf6889f06c212e4285815f031d632e65786bb138a32fc34e8525138e3274310975918022e6c32383692bd9271e4e389c5197e1a7465794858a4a50ba4e2ccaf0d762714654930f196e1494a2b8c9d0f964ec466349c5938a32743a989c7b0da32da4e2c6ad07ae18bca2f9181196e32bc25a84230c8a14a435d89c5138e1c8444f84b90a1607340af84cb031a13cc2779484b1931acc39058c78d5a161ac62c2b707595736a2085590ab632fc27284932bb2170cae658c3af5232daa49d881292632fac60c5b10b864de465f55a98e861ce42fd95a8b17f5414a0b538784424e1aac0c78f0f665602c5ec093018962ee34f8716b03b104c023805301fe4d72a4bd46b0b6a525a916c39f24591d8e0a481150ec52226c0e8888b16f62dc28558b98d620beac5bc15f28cd62d6079964aa95f0dac35894aea94f0974a5358b383ce09cac17c757305d62c61eb84cab15f132c25e83d8b15b044cb26589d8842212aabcc2212af1607e37b981eae7b0e04b9e571786f65c5ab27c0eb2c9d517e356945eb0d31aecc34417b8c1e05ea675c61b19d55c3e170970ea7ff1a8c9ff54958e865252444c36f02f20d74341989d11111d3e027874ea8eb1a6ca3a53bb8d06) (ReplayFast.packedGroup 6 0x647430683db0c0a0304249848b1bb2183c34885650ad619fc0c1991503120d7471395252da1178630683db0c0a0304249848b07ee647430786910aca15accac85e11bb2060cc8a818906ba3714a9396d1986e318c1b38b82a7d708b4b2653658d1e15942b4867f31cd376630685650bfa15a422f990307b117866de85e101da35a404984452fd1178630686050182124c24580470bfa19fc0c3871d0bc228ac9b2816916711786caa8db31b26183430280c10926122c076856b0ad237ac2f081731bb214643d89801093d178630686050182122c2b2856700f201dc02b93eb143a64b436f85e09bb3061c6ec8a0f2da26392cacc68f0aca15a433f99590872639ec7383d8b2b30fdc076849f102a4f84b2859578ace4baa709ce431c2638fac8fc4d9269538ee2b285690822647a718ce3b08da38c20cbc151032d655602a811b26c9654e36f85daa7d737846f180c10c0a183402a80591b66122c9f58ddeb2a311bc2388e2caa87550c05855f1abe2058aca7c46d2a89653626c8d04b29716444e258f580961f429b2c56b0ad2010cc7a4297846e0a5c9b2594985320b1aca3c09501e202c2ca2c27f058d650e14c9472b0bf111405b46e5848e1b94c2f594181ee071ac9fc04f044e1d72c9ec01301610aa60a082a8b27705ac9c94bd78c7218fc5eb59398b6a16cc5b0593780a6015c155537d8cba4df4c7d5935b1e226a2c99d92f1c5964b6c968ddeb2631194b78592f9c7a16446fe592d9ba216446f4592b888e4b729f4d3e909d9646e30786913235649e2b28567048e649ac94c5650ace176ac93c4150bc164966b48dd504da373a6e1cdc11b860e9c6de592384760872c90c0af0319647e22a83d8b23b1a3c33f84d084cf0da41335415a82a506ac8dd6d106b964661af8372b22f03ec04759158bfa19fc0c4871cb22708ec9b25911894e5bc2c87c68f0cfe1332709c6591c25642e2b2856b2de9586e6f4961b1ba9640e347867f31cf104c26656f780225bdab0fc11b2c3d617e20c98fea6d7105c9b5576fa1ce3a2c136910aadc318a4b205689856e479aa50d205232209b476853678bf65b82967c2bd22094b0615782bd12b527761b2870e93871d1c431475b896a528202ec05d2ede01cc02c805300f2270ca378747137627743ad89b693bb1d1c34f89dc93870174bb7805900a61aa44e189b7091215344eec71713b317ecb4449c380ba01e44dd976f00e6016402984651386510c3adc75b096226f42919908938701744e689bb13a213943a189dd0a5254144e1817706e225c202ec05d00a60164bb7936728f226dc4ec84e513764b044de852309e2274496792afa55e3da4236929ea5835dbc9b7936680bb014c02c976f26ce51e44db805d118e26ec29194bf137901762a6805300b25dbc9b39479136e4b0446394bf00ba26f2a3cc4a709114d9e4ec976f00b2014c4d8936713ba51e44db84890a9a617c9608519118e271c4de585f936e4c3c4de8525137551e64e689b12ede01cc03c8465092a12c4a3c985f256d51e63a989bd2ede014c02a855132054d9e4ec89cd136201cc03c84e531ba2714c739367136e12c424a985f0e8a274434c94791375617e02c805328e33d8c2389298a6cf63744e289cd13625dbc02c805309ca1224c2f854d137a4d9c28c89d10d3251c2c73d8dd138a27344d8976f00e6016402b805300ee01e4c7389b70912617c2a689bd0a324b02c73c465092a12c494a91ab256e16443a298e6b2134adc952846d1ed9640ec4c88c6b1cf178c95a585f885e617ac64c41f2a79627e32298c8aedf5dbc4de8533118d5f6e2d989c4aedf5dbc4db97db0a86148402ec4f113a2016402b807700f213944dd84b5259e2764a208863138617942fd805d0b562712967c4b50a3226c4c4f89dd31ba27141f0864100ba4b3cad589c2b1bb192c36287b4b13f1a6435b8645282e228441f86cf0b624de44e6950513855f6ebed976f136d5f6e46385390a6627744dd968d13795dbe29b88c6ae0f4f64c81989ea68f1a6430d86390d664d1cb838395072e573ab83d3470d32186c31c86b30b4a5c1cbb788a2a68f186c34c98e72c813bae31498dc9dd33bac9a38ee8aa530934314837b0c8e1bd428c842110ca2254446884b25b219bcc1345f9849a17e26a5ca21143e00da69ed5291a7a352c0bc8b652f6e5f165a18529166d5aa6253845caa53352c29092670702352e69e8cd31a96357e65585291961352ebdb816f163534f669e838f1a962c6a6aec1792f6d352e1c18d3c9a5f34bc39c4d3d9a7a14849334d3d8b0a2c6a697c609261121f6361887c9a27024cbe24cf1888a11bcaa24ccf80b25aa2646c42f0a2530b60a9827c97bb4b24720970296c32d845ee8d5f071e352a5eed7db199e32346ae8bdd04a20d9c3149909185a34bc67897591a261914a944d2fafb6333c1bc990b1a7a32346ae8519084264246168bdd0c525f6c667836704a207342f48d2f1a2614dc06c96ef10ca22349e3850902be0e2c0df5909991a35745ee86292fb6333cc3ac36704a20df4a6bc6470fb94b8e35d98749a5f149ca6b4c8d9a5e057c6464d538c7e094431592e2991b07346468371031d34bebed8ccf06f2642c69e99090e4e229c6a985251a5d64261bc9908afb70e046a587df185a357c1c097db30560b1c3a48bdd321b0abc8f354458a32))))) (q (q (q (ReplayFast.packedGroup 6 0xfec3e84d9db23a2054038814502561e0c71d8d9d1c2e0e8c7124d9d900a01c240ad91d321e04142098071008e367440a805526ba37ca40ac0711b3a363c6f98071027e6474c878e3b1b4604149b284390826011cc0e935d00b236841fb88149bb3087c2b2856b03fa37ba6ebc0ff32853756b5c875c9ba303fcb714dcfadee02ca5d8cbb106123d126e2c1152c9936f600982069b67091c8694d938c0a183c2b3856b047208749918303021a522a6c5c4d909d135fe201849f26ea13a26b4c3a71add342e07a80ef1ad9329e26c85a2976301440278dfa953314e439a977d2a6129e634d949692c74fc475a492381ee587240acd791b42368c3dbc46d0f491d3e01e803f1b291a1670483a71c2d173e6dd83fb1b6d13de04d80a3032503262b39409019264e42e18c848943045c9a54071976201c42a8990e80e32ec4038991d0d1e19fc6bf84a1082a376c2b484f71a1613322b4c6e1324d13dec8e8bb100e235fc25084150d1e19fc27b98ff0dbe133227bcdd71baa364c0a385690aca10541ec8053008e18342fe856b047609046e88dcf08be026c01b8111024e1edc3c344a189421a3c33f854d099912866f48de1080a364c2508d6901e6173c27b81470292375cc0e8de289ef13dc6e782971ba2013c6f4822d007e011c3ae87810d0a555c6de4685852e3744029856b0ad2028cb0f80371b6604443a745cf9bc212846b480f31b2637a420284f71b9e08b402980472c366494491818d2c3e1e5c6d944a19b26014c02385650ad615a404d8037022212840a381491bae378c209981d07b23754b0d8ca68943014c2b4856b008e026c01b81111b2637846f484f71b9e173c07c8dd5052e37440ea84a104fe049c3bf87af04122052250c0530ad215ac023809b006e03ec34786912c16036c34284a102491a16302860d0ace06d4be545cf9bd213dc6e7822d1bc210142e780530ad215ac023809b006e0444b268d928b9f014440a44f79bd2014c023860d0aca17f42b3856b0ad2258c6f084051b16375c1198d9332164d9401e81471baa586c22f80f901f6026c01b81110d0a378c27b86cb2c9a2a64c9c8a7889ef104c6f08dd501f2586c6f48405008e159c6e284f725d6023c6ef823500a264b42e746859bae37a4342867f09ca1b343768dc5ac362d826c5c5650ad6548a6bac053008e18342b285fd0ad2104c0ad83d9322e117a4b1c053008e1a3c20881011aea08fc4b1808f02b652d26bac56718ba377c1fd8e3b1ad200ec2b28dd732164cdc6ea8dd101e2364c0a3812b0f0264fa5d8c071176237aa685ce3b0822376c6858d691baa03c42b2856907b210e43728d931bae051cab480b69a1715942b582e53249329e21c8de11bd2101407c84a51032321e3c1812897636474c87854f1761317623e96f097634d9402386050c1a17f42b3856b0ad2117c2a292eb090e362c029809b2a6200dc3478691033a066409240c98ace321ca044071b23a01c4064991d1aea1a3c33f84cd0ace1194b7899510a8a38c2064c56708ca5bc46ef846d08e237846f385650ad210441ec84391c7635a4b57876d0f061a3c33f8d93099a06343d881ab1b6501c6c8e807101922056cab8dde819364742b285690192104471d83d908722054aa28d72902b15942b4841107b217862b39910894305a4c9d40c98d1e19fc064991d0942030430686050916159430786910ad619fc6ec82e503060624c8a93191c460d74b6844a18bc20304302860d0c1e1a442b285670ed2122c7198dd926ca10e40c18189322a371c711835d102a128468889c506ce2ec240acd0b175e0d9c65344a1880a03b42d984a1102a4f84a89486f8ede02c23b4c68f0cfe03222f0c68f0cfe38b4064d607099901c6c8e85e10ed203246ba8e3d07f618341ed86050182122c30785671b4601c4715886f18ba64cc6fe82ab050e304a62ec3092c2a36e2437ce2b0c1a0f6c30280c10916385c437839b1c1121be71e80470d0a1a442b285670cfe642c17c8c5d18b625ecc9785b5046e3184376841327a501c66d1860d0c0a030424586910ace15ac33f8071052a64cc437990b05f23172437c567143a011cc81886e80e338f402580c11c124dc411880710f2e0c146dc40719c7a08c401e8e17028e01c44168e3f0aa21fcc71b4d758d1e19fc2a784cc8f2f04f4c5642c589fa136c3cb40c987b6105406480e701d60b1471d8ddb1ad903262b28569082a0f6421c83db01921db4b578dc5058b03046ba40c98f060f6c06080c90022024c6ba8e3b02523592064c0c107b60b142b28569082a0f6421c80c90eee4f740598d751b8b1a142b285670cfe154c2a785db28da1baa6bac6050c1a122c6ba860f0d2215942b5867f030664540c482e506ba0becb688e24858b15942b4841507b209fcc898dc51bfa0a0470482450c1a17f422f81030589371613f9913082a38ec6ed8dc5007635ac1408d6c9bb715942b3937e9b8b371413f9913082a012c6fb8de51bf208bc6ed854f1bfd37962b2856728d937163c182811b89376e1fc96a29b8b159420a856728da4dfc70296f91b311da62b285670ad237842088e3b07b235a421c803b0126039c059876d0ed24f84064827f1b8a644c6e8828126fe37526e2c783009637a41fd8d930f6236cc6e28dd7028e08cc3b04dc58612374414383051bb517862f08de50bc2) (ReplayFast.packedGroup 6 0x1ece3d985250a4628ba3d9c7b314a516260108045008e5c1c30098050b121a842f147b38a4e2822306c2cd054110be33f808f0a425de430688f10f6610bc29093088f67232c29488ce8f231a9cc50476986e21d3e35882d73071183633f808f0a425de4306467f8a425de433f805300aa23c41c581cd03811ba602b80550d261a1c19046e580ae014c3098609055519fe02980550a4219fc342838b03820734342c8d10a52233233fc05900ae014c2908655261a10bcb6f82ab0716234429288d88c1b23c446a8525119d17f6b57846d27bd173e20498908ad303b4b55445f8d8e4f2a104c4d70941043625380d281931e44097407180e264741048e3b0192342c08693650872117c3c082970f6235b42b48d67073e0c146b8445f80e204340a2991d321e082471d80c91a161da422f85b1007a104c02385cf02b6364c7008bb10eba0fec2a68e348b9f0824c878071038a03242a686e88ad303240388d691ad9117e038990f019207142b2856708be15a4ca986e88ad3117c03880c91319117ec8782090dca15347214297a7ba1e046e74209819264749b2860d0bfa117c10485690cfe0a5c71e8e0f0e9e08bc70d42978cfe032414b85cf046608c470242978cfe101414b45cf8412043403885cf001655422e7c10d323a0824038867f0bfa4d94306845f028a032421c81c50b9e37143cb86850f6e370a33fc5fd0ad20824c8e93650c1a117c33f88190f661d3e3a7805107ee205240cc0c9321e6474302860f0ace15ac10f8e011aea5e5410e481580e204340a28dc50f2e372ccaa8dba8f6719fc3d983f700a2643c0ad85fd019215a4104991d26ca183422f8071021a051421c8413008e02f49918dd91b8a1e5c3428dc10f6f65546da47b38cfe643c0ad85fd019215a4104991d26ca183422f8071021a051421c8413008e159c3a780bd2646582434292eb1c0d1d3ec8e990f0826387c7194685807a101432c84a510321e0cb2c467fb21e056c2fe80c90ad264749b2860d08be104c02385671c1238f411880bd264637f402785cf07f64bac71645cf80e2647410485fd26ca183422f810d028a37143cb8dc932aa36e22b4d91d321e01c420981c50aca159c2ed86df1e2d0a5e03880c90d090826064807101ee03d4704410db23a159c975991d321e4d9421c80711b4a36840868da30192366407a83f70412129440b87d50a3e1c0c2fe860d08be104c02383a7073e366c6cf8dad02b615a43718749017a1cd49918da684130324c878d990aca159c32c8dad32a636a2086c0710192643c6cc810d1b521b941d38d9a821b64749b282091b3612bc0864209819236641d38070821b0fec064991d321e36641188e3b1aca01c402880f526ca10e40e2804702b604346bc805326d608fc6ca826d25ba063409f961f1b1d0436c8e990f0826056c02393231b2e16446b280c91b324d9421c86050c1e159c06096af05020a943b689590f66023c104823f03aa3652064d91d321e4d9420980470c1a17f43a7845f021a376c0648da90b9e368414b8233044e366cb408d96852f01c4064991d321e0a5c6cd814b0e9e3594077803b082617f49b2860d08be376c6d4810d087259ac3b6839d2d5e5a3c6cf8d793286364214bc0710e9e6474c8780c91aca03bc01d84130bfa4d94306845f1bb636a40868439008e60749ae8d7900aa012402c96af1b1e36843b6813f2a750326c8e990f08261d3c6ed80710d2219fc14b80ef01d235dc6b1981d32160be427880c8852f0a5c3b6878300e217860a2812a8b9f64742fe93650c1a1d3c2f0845e852f17f4c8e93650c1a1d3c22f85671246205414b99111ae50a5e4918815052e01c40a2991d321e104c2fe93650c1a1d3c22f8ddb0872011c3db96af0166024400480112c9a59f42e780551c3e4e4c08d8dc68b9f159c2e78c5d1af5248ec8e990f08264d943a78ddb087201c40238d770f6e5abc6e58d8900a6587cb3e8dba902b01440388145007a0fec14b875d0f0204aa14bc5fd323a643c9b2860d0e9e117c0868413008e08cc1168227052e35bcb408d6a852f6474c87841326ca376c21c96af321637bc14b8d808f6f03bcb2d877da9de5a3a3a7c815030e04142b585652dea647471d990f082601c4023868f0d221d3c07b89231b4637c46e4805301360a5cc0e965b272637f470b8787024a055404782451cf638f23a7c815030e647471d9365087201c43db8da31b221d3c6bc8d7d0efa4f8440e879d038e01b424f995708da36826bed91d0ace5944a8999311b411d3e2b585652dea6474c8787b71b2a38ec6d1874f082601c414b981d1b2e366c02782210296387c6d083f72efd1edec8e8071008e1edc029809b27260444aa847b7902a061c082856b0aca5bd4c8e8e3b321e104c03880470f6e4d746f28d7d2f8236c42b585652dea6474c878105008e104c9ae8815030e38ec6e486910cfe0be4302860d0ace055470f808f0916091411b8dbf1b8e372c23696189afb01c40a2991d321e104c6c18d7d1b0e36041158e1f1b0a01441fb8dc48f6f01c40a2805500b2378cb3e991d26ca10e40388db71af60fdc3db4815820a15ac2b296f5323a38ecc87841300e2011c302860d0d2219fc17d88151b3a60749ae892300aa01642458de31bca36dc6bd846d12f53796b3e80709bc701c4491967d1b7137861fb87d09bbf)) (q (ReplayFast.packedGroup 6 0x2a9c378881b129263ec1b084d10d2660e44c149498d32506453246f1954e011c5198519288a1c3c34c8361148e25f437898389103223496c8047283225243568881129a4c3c26584e500fa1d6e523938b144901f644692d9112620fc4ad871f00fa01ec03f80810d66616caec875a910350644a486ad12b618e440d8703008e132c2728a47110228ea4a4d419111a4b644ad8639003e2a9c4a6881b129260ec523494d911a4b6400f894d307629924adca41003e256c32389e50dea206c52f8aa7261e1ab450f8a77083e4e2c49098e111451bc634986f093cf0954a6b49e59242007c02289950d62256c4f992f914ee1a74a0e89cb260e0b641b098f1055e0dec47649b98d32266a4b7c6b1281d2436238954491db0c8ca0a48b1808a011c317858c905f18e432e4815808e47b23dbc6390abd1e5e02687968eb7205451d401fa832007a311d1eb23e1007e4178aa111621edc315882f0d2e1ac43ad88ed111a4b643568623003e4c3c4c148ed8e160d9c4b7401f803e1bd44768645083e4e2c4dc8a3b04a24e8433a48ed803e01f403d802100fe02041539703133e28623adc82f0d62188c4c18043008e132c0bc818d0a8a23ca311c82f003e188c3db85190eb61ac44be482f803e188c35987b7121a20bc34c89e50a3251143ad8893107e23b4368832305be63c44be48ed803e1a64359807d00f601fc04082a711d92796311882f0d3222c44f2949a91db1464a1792e72dde26e2417caa7116220bc3db801f14d629342108525096a279c4ea825106f20d8c3f3815f11da0734bf649e7905e2a9c53587b70842188c52684b5003e1494a75815f0a161d5c452985b15592796553801f0c4601f403d807f0102223496c82a730b6297a486c047008a16c4b758aa70c46243452c85b5225e2972486c047008a16c4b75882f003e188c3db890d0a4a50fc549490d808e01142d896eb0c4628ec2da912f147d22c641786230f6e007c48688b09247262c2e18994921b24c428c875b121924665178a5f268e29aa489ca870b862ab2458c913154e1ac447d450f897614cc28748818d361acca8295d90a4a22044479445149920be4588a0d122622c402384cb09ca01fc04087910bca188c41789189163011c26584e50d521344259807f01021e442f28a0d003e188c35987b700f6010c31582cd13ca108441788b114ee28ec491863930b60af4a3e88a31142210c410855f0cc2137c2e485cb088a12743cb8e54905f007c359869b105e2904292912f152e16d4aeb899e905f007c03e807b00fe020441749e5803e01f403d807f0102296452f882f854e5412311c7b7003e011c523862314fe1e443568ab709a22d8425d863910362992311ca470f6e007c02180470ac2188c4f28ab70d5228342688b6114ca12cc31c8421105e1494a0b889f0972142c0af8929032609441b789ce93cb1edc2b68a470872007c34e89e5290a29924f2c02109766234358899a9037108428c947c8f6f007c0218045008e01fc040881b13f24be43db8a7e9037007c0228047103621644f587912dd61ab44fe85b113e61a6431c89e18d66011c26584d109ca279425d86cf317e279a42cc71f00fa01ec021803900420114023807f01024be4265845d092615342a084a70bca29dc51d83e9102a3b64c7192c5201a4a34952814501de172caaf481b803e010c022804700fe02042b6881b0f6f132c22e854d0a82129c2f2936f0f66216496247b38e3e1ecc3db481b8d36158400f86b31762139440d887f2bb227ca40dc9e5003e1bd496c881b2716278498789e711aa12d49e48725133e1d9c096837513de0b3ca724bb1808e132a32fc3230cbd2a8635886a913452a4e54385b5225e2a82517ca5f0b86296200fc04500fe020400f941915762ac45178a93140a4be42f28a6f8086011c265845d0a9a1504253936f14de1ecc9624ac38996153422e4a93803e26a43b4801f008e26a43588a93280229ba549c01f1562506455d8ac30d3228bc03e807b00fe02042108519288a224c446883f278e2a4c33882a70a052a4e4d486b1008e1b3c36884e50646133c3499934945f01f403d8045008e01fc04085b10b865bac5494a0d8976011c6634a0984de45da00fc047141228342658a2f003e14c4bbc401f8086007c00e941294132824c774aa7808e5002529c61b0e1d28be2a297788a0f189c2834a1386e60652506c047099628247088543299d2826023898d8cfa1a1c26848cf845a1004ac448cb82963f5240cc9a905ae64d233fc0d92dbe5b6232fc2d731e116263108629123110be04980e72a8662f2153c67f011e10bc46588cf0a42008415382ad2ef203641c597590b1228145588a8f131a187440c83ed154e1224b6f863709265064b6c865f157608146a748cf8cfe023c21788cb119e036401080470a421624491898d07da5c1c244860128322824431854d09952826504852514ba297c5328a6b32724d1a504ca41147e291c52685b9268d263689794190bc916261c58045008e1ab42c4858d0436180cb6c49239476149452c42a781b219541c582a70542184c10d970691ab279429289e6919f03641c580210a4258f41f6821b0c19232e465842f0cfe023c29097790f661edc2909574919710bc33f808f0a425de43d9986d14dd206655885b3154d2056549852914251ede51985291419) (q (ReplayFast.packedGroup 6 0x262e07b8de08ef704f408984db0ef658124c1d76d06ca0da4565497da2560e7490e460f8c1e0d7a4bcc3210632047cb8f4973b0b6507c2b8496f86de05da245c5fb0c02122a4b4c05900a6015477c846d2049259e089813d2b25258e7429155088645024b0c1fb0a2d256e31690ec92af0db40bb4953829a052c369494da0e611b483c494980b2014c8ab8f1f08da453249fcad7159e0f84568493b894e513424496272a9d121600e80bd011e073c600434984a20d9c1a4870a890312142408614926f007402c83e927320a52498c1b702710be635882f89253054cb179564924309bcca34919803a2c62489c4db1a0924061fd82ca91db00ec6ea48c181d25f0245dc0e912c51fe67598edb0d9a3b523bdc77b0ff2031c00a83e287930ecc1fa83c89163068409c48a9876659ea440c47d01b90cc6198952090af021c04285e29047164c42b84729033073c0c647e58a522cf23e0c0ef2d1d1eb61fe840525051e4601e803b1ca11d7e19786b105be5fbca9b474f8a525412339c63b1086204c24a88228cbf107c31d84728b13187cbf0448f891e44ec1cd911c891f0e9c91642fb82023772165c03f29e50b2635882dd05f5035e12f80d701590ad61b6930685671f943938757113214242f5870e852b0fa41e183ed0b3612320f4c31b052a0c7203ec01d00aa4fba023c0ed08da032a022c041088600e61fe947a803f14d41f4401d8596220400f8039127e0d9400e82d731e20c8ca05896100fa01144a9874f28290116165807d1102007c01c893f06ca00740228047091e185c3a787911032590203ec01f007201f400e8045008e22ec0f489530592123a0f4c2cb0072007c00e8881127e502c4b082d731e20c8c03e88bb06ea0d94a0d8893107e51ac4ab80438a72561201cc0391102197c48040398cbe007401c940b125100e6021865f115200e2021c2cb003a01140238617091e162201cc2cb0d320ddc1b282550cbe00740218039008a5904c608893111a226440c883f26161fc415a82b306860b3c33982d105a663c419183ab0da21b4c203814d0fa21d7c3ae87850f5a4f7409381e92c1e394a32fc2cb06d2220400e87c10cbe0ddc4e0941b281622544e788432e2a272a32fc7c1055e0b2c1b48881003a22c44e0865f282922c63e0824d055e0b2c1b48629003a2064b20941b281629fa40cc01d111a226498587f106860ea4167832331e11f063e0837710311f060228047003a1ac42c585b11162093415782cb06d218a444086f3139626bc31e89192bca21a4334888f0f823bacae4870e9033007415782cb06d218a440c88c10e16226416b87f11b1a63c2460c01d05961a64a058b6090330114023801d0d62162c2d882af05960da4460407d91020b2c00e86b100fa007c022804712d2276c1b28377126e0abc40c8a8f0b162ac42d888c18c7a2464af288690cda625a40cc07d003e25a444089db06ee0b2c1b288ed103122064b7801c8ed32254387474f803e4b044408920859700743588045281a1da44ea8769003e259c1bb801d05ae63c419187690e9e0d8400f89670d6224c41578aad0c7a0b2c48c83eba25a0ea2165c769003e259c15b8769150e186400f89670c7a0074a0c8ab70d36244c16b98f10646573c35b8a4c81033cec8f28287233101fe7b79281050e46da03dc6bf0e8a4f2a010c6c707065df200ec07d1352230436d8979003a01ec00f80df1182265449d82b700fe0b2c03e89a90042020429c89491e7a5274908847107d647ea4a4c769134601f44d48043008e1d144dc8ac312f2265400f893b056e01ec03f82cb0ed2268c30d8043008e02044b984b1092a47a474e8447195d248e25a850891f71b1c1c193fa91eb475c753827122f5220600f92c1056e23d23c8c01f04aa094447a4769a8321e4403e801f00f6010c03f80810ed21d0c4b48a8f15762ac416585e50c7a0adc2e1975b14de482c752844714091da600f86ab1276007c9fc86ab0f2201fc040899b11f60abc2f28923242501f6a0c807c887f0d8421ec69f0e8e1c6203ec07d087a1da44ca443d910210f4b8b807d0f2210fa21ec881087a60cc35d8a46887b01f421e89cf13360db43a7443d96c2220415b807d0f2229fc00f807b00fe0b2c02280470c32228c421980f31d21f142b08255310a266c3a7892906c21c5421e827880fb01f45568881056e01f44a4940b1345252603e8ab70d6601f455688810c8e5c5cc198a871346228c35888431233011402398050b16185cb8c48d5888a47a240ac6b1260d10fe3b4898a887b1074021804708c2235421f843d102923561b88972910322043a7807d003e259c1b88881803e24ea42cc5c32bc91ece1b2875b86fa279a378c88f31f501f6021803900420114023807f01021bc403e8aa7099650643ad87b325f211742f28493094e15342a098e307d24b148c98ed9201a4a340a292a5045a03bcaaf47b3808e132c27286f100fa2a9c3ad941912b618e402289f90d322784a8285b12dd627aa03ec07d0d461ac4378895b008e132c272875b13361ab4351950510b227aa3adc043008e2354b5487b280fb1ab4351895b008e4c3c26584e51102223403e92d90eb522063588697129263ea378c95b11021bc434b86b10d461ab4c7d9445123225261b08043032605e4a8049198e06246453246f19102256c30d8639008e) (ReplayFast.packedGroup 6 0x1c002806300c21ae4a9594173066220c43a83e30f72081a0b0c03b007e0af413940038de6189c210844d100e09ec31b96c50c4e113440392d90a32202444a89dd10ca1c243338421278e19ac28485030006148440588710eca1e6c5284003800a000c000983302c209643cc479b8e8a01ec9ff944b0b62603c32d849512851d9621085190c4e113440393c710122254384866b0a1221944ee880b10e200140018001103605843cd8765301e16c49ff893484f709ec1b4891e8f8f041c2584769882212c20b9c43f04ee1f1c278959f02e60d841b2876882e713c435194912b3e01c4653887d05c2262445583d102e62ac421a968a8f8f13c43e394b513011f1e4c084f10f8e295c310869d18ba20f4449949b12211f1e2658693065e1a942c082f88f870d941bc91d9113e4bbc447870d0cda4b423b4c8ab096e25b22bac377280910fe13b874d124e239c21f986d14c510fe1b48629007610fc4fb857504ce329c385895f14fa2254bac93790bfe288cc808a448aeb22dc01d8041007a1a5c34e8a7d13320f5c97c84d11cb207dc05d8a7e887f18a428c844d10122254432427b8c4e14643b4844c84ef1d3413b827b124e10fc8768998887f18b45b0884514f909ee13d874728de510448f8917120a18dc4068847109e4b64405891d120e01ec98789351222505c485427b887e22cc31584f10e8e1a7c01d803f31861f0c53a93bd0aea21443e4827b04a20dbc4e44575807e01042ba85b127f91f0e01d803f057a09cc3e187bf0f8e20f4405880d123a4b6431b8a1100f62a3435c963f306626fcc08895091671d1ca37803b007e27c421f82bd04e651043e189e9107a203213bcab509e22ad43a6803b007e22cc03d8ac1261e29a44978a4b0a4a12d455582bd0c3e267c451889f0f8a12e4139827706c6092c2fb89d3316e2682422c80d108a5752406c619101922ce514874d11d6292c45986c312aa1a84373874515822aac9c588a3101224749bc89fa92ab2a142d98aaa923b00ec020841f0c3a125422548eb94521d3401f8041155623ac5428619123a15d2475c74d145222cc35093fd0e8a23aa48ec847103e217c52548b38b6228a43a688b311d72b04525825390be094c9c548b38e8a633c475444d8076010421085190899203601f80410b6615d23a6c74d153e01044068177277a29cc48e8a950e8610f45528a9d0c720af4bad480d8e9a2a7c1b889908e9b30044598a5b13da22543e2891d0c52203450b803b007e09ec128824d138a25544c88caf28ca1d3455248b393da22543e2891d0c5200ec01f88b304f6094412689c5304a25524f6c91d0c5226444f68a5b2b3e22cc385869909e22a724f6c91d0c52333c4e28367194e1c3c3858a730a321a644f68a9d1a0b0f5c9aa4ccf923a26444328caf86d62474020803d0a3227b41b48ca71fb60f5c5394ca78c42506c9f98c5c8ed320243b4480d901a2a5262ec03f00821a742bb48b386c222cc1b384b71389203662e89ed101a4c3c52d4c5d8c36109465389c518ba296c48e803b007e0d9c128827b0f7e1f1498588950692057cb454ca7999e2254653949b1239329e212861b00e21a74539862f143e24744aa8ca710e632ba667c42500e2210c667869d14e618bc6538a1f12a9333e3e2884d084a186c0208071007e15dc539862f143e255448e8caf807600fcc304ca78c7a186c9bc85b130a62472600c3691239203662e89c50c3600ec01f80410a3210842268807101a20249e387c9112a3004a2283610cd614244c8815f05b20d7448e824b04ba09dc158895498bb31741b3891c98bb2a5430d803b007e2474128827b0f8a2254600d41b0e1e29cc28c945713d92ec601a81db2eba0f6259ec36518692c669f399469587540c3d587850f61204635e83e10c82148c21184b5102211ca00ec01d26d52aee00e9904839300740e44ab7803a333a444c01d11112ac600e97a482f700740bd4aad803a5d4a553c01d2629130e00e84c295430074b8844b7803a12da54cc01d2729072e00e81ca82e700740b947e1803a1f8254bc01d293d2a4e00e93ba951f0074a184333803a0cca3aac01d0ea90b9e00e82e6950f00749cc4427803a109a53fc01d273d29de00e932294df00749904037803a00da047c01d011d29ae0a18ca691ab29ac46a91ff088647b246ac44711a929ae7508e9d08823a62532c26d1475297e75c826d2305297600e991b13dd1f4e3e998fa843b194c325821c825f05040974a59828613642368d7e803700f400d4a4d8c4e32ba523c6252e45276e31e89da931701444c543498c520d2214bc0ef052d290607795b4947f1bcc77546758de619d251dc03f270d28ce30c978c945f1a6c9da45058d761412512c6f731ad240602889008cbf125432f4a1f8e02529a2b4c04b0ad128663968a98877718241dd499b8d36266a440c1152c2d10c6080888081af10c406b42b58d620ad2506c3692dc1281611096ac93fb03a475a49f98c7255c24f9c0e731790bde35882f693df1ac4a5249eb8d6256824f3c6b12b610bd635882f483330664afe49e58d6255ba4f0c6b128e9276e30f95c693ab08a4b1d49cf8d925c824e5c6b125ad270637b97d8937305bcbc749af8c3e572a4d4d7c323c1268e34d970a93371accb844019828600624cac6812b79011622183c50eda02cc00480150089)))) (q (q (ReplayFast.packedGroup 6 0x404029815b1231257e2c093368f83046cb8f406d81de3d3c3e0806d27bd255607b844514821e743cf878b27ba552c7a6495182263d3249ac3e9290e12f4267492fab1e57aa48ec6b12955246ea9e865904a5245e97a83ab027e053426f4911a27e111c74044ed880613b2485c0ff011d241e4838e5d01e23f0a483c0f301f23952482c9051cba03dc728490581e603bc7ce48eb8c7261aa473c05500ae0c5a470c0570476023a45bc6390c8e2dda0eec1dd040122ce31e863b0c6e304a457c4ab0952023a456c6010bf6014c02c849091573adc455826b04e23a8a455ca091d1921c6138856f100d219685a90cd0cb2435242ec0d909e9214630185fb326d207e35882d906da5b0a403c85115aa201c5ea881f15aa2f4c405838b16e6201c5ea836529a21d6a3fbc6c3065e1fda405c80b10a32e6456a96c717111d560bc875506bd202e4288bd3100e2f5442e8bc306f22eec35d85250e4a227c4478b8910ca202c5e84865aa6e4cdc3dc485d90a22f4c4038bd512360d9442e8521098600b44328ba30c4e1d6c5b9930f30da5d0c9844865a97e2b5242ec80717aa0de44288bd306ca4bb40af8b890d6212ecb458c6b0866623242cc433086a00da428c80717aa207c56a484f85b607f2403c807179e21445e6874517a216e4422874317a61a64363977d175e213cbde88870bfe217c5dd484f8d8e21144274851908a561429c8ad4909f0c8c5c482d706324cdc17c4847896a138a403c807108b0e3c56a480790f62dcc40386c70e76182c43d8b7306ee2b549d68b98906b0e0ca9f434784aa0df41a3481f977661b45e18525096a2f3c31c9417113e12e40e68b8906e25e5c0c78ba302be2036210850a90170d94a689640900f09fc5e782c72d111f26ad988348f730b5c19782f88da31a6c41e883f0ae61b440f3832305e91e6e31e934c8f33485445147958c72094415e837906c658fc144952f10ce5dda3bbc241048e0be23b2c38b0c262a1c10a96d88a13086c284401bb0fa1332007c1cd0329003631f86392989002e007800d0016002400d95608ea30f6435684cc8e9b00ec07887d08e1303ccb4746eb884218e4a0b970d1145032611195810ef203140088013019119ae23780ca8beb039c9f889f28a131934a8683e701b20e2c155825f04b62ac401b81372f5d14061be94f688d308f417a43458cf20d12144c2510c720af4c21973884af148412b828908d2148c695932f0e860e3c3558b0488d30a2412b86c70a4211a49978743071e4d6c59a446996be1b6c68842898a02095c29085090512148cc0d860b2ef2306c693861b0d3211342fa42898a121484c0d860b0db60e3c12b874d1a1a0a2450d84690beb4eb44e244698c360ddc23445098a42560c36d82570a12148c3a28d0e8a131d14694450184ae14045ae807b0a11140612b85010a132cd42918b40889b0ddc226450184ae14843638b5b0c362384bbc8aef0e9a1944b2195f506ea2714234c365318213f413b42578a4211a4280866b096a527432595f5303614243a28b1d0d6e5de432595f530362b8ca4e8b1b056e18f430d8745163a1a64232958506ea1b1c37b86eb161e511428c85e9112a224c526938526a65e1c24e85b10bea095ca7188792a2604643ca87768dd71a642329457302a216458b45098cd65614a4e864b30365de41b284b508ca0dd437b87450a126034579861b0d321adcb208893111a4c2cbfa8879059e0b4c57083650c36590444c87f1112620fc44a87c50d321bac57685c32e36272a375c61b06ca515c5728ac7058e146415e825104f23f1c1d680ef2aa114261b2846506ea192c363850916c21a643758b2b288a17a444c815f0fe21c241d681c5031a605c05782668e130abc56c46eb86ca119421c9457302e2d54157935904ce1d44bfb94148cd756141ba864b2bea606cbbc86c715d22c4c2848b428bd31084a2285192bd11766c6085d78c522ef2280c5212b0a0dd4a4e864b2bea606cbbc86c70e862bd458f8b632eca260c37b8add10ba1f8c3f797ab2fea0eb40af850113b60714c9044698a42192cc0d949d08d21d0c59c8523168d11a6290958506ea527432595f530365de436384690a462b9c5888b370a1309541b2863d056e186cbc387e3112a6254242c66d31f511a65748b3116261d141b28b4516861a6430d8676889b0d9433b443f846a5f221f1c3652f561c9c15988990cd61c32199ca7f0d290a26b6492c684f71a1ca5a42778bd20954379861b0c7a0adc3878895111a22649a9884310964c2c3f896cb0512601cc0797ab075a0ea40768469044e52f20b9c2b12ea9018e37b989c800709dc21f800302e5001e28c94de800b073c04740038e9a00140018a750c421a7462e883d1126526c48f4003800634144f840058e9a000c30d84f1000a211c3df8c5d000e09ec0b0806284f70da4031c4cb07ae2412003c00706d2245a003c161122d00163a68041007a001c002874527fe0184a3684151fdd001696c8637000a505c54688451269001652880050b6628e2003d2d90c6e000c00393ff26f2280ca0b89e2800f207c00185b1000a001c030807b0e8a175c2ec85b109e2010401d806310be22b44ef83d7066602f4762406393c600ec02083d71d8a22bc24240058c6e0012030c6a309e21d1435f86ea800f280ca2b8a5110be28b2002c81f25b2) (ReplayFast.packedGroup 6 0x1e14004886e96bb0514aa3969a96833e4c1cf8fcf0e6632fc0d6842f1dc92cd658f8e571cf20e7cb3e8eab1cd61ccc0d48cbe963f03d40788e7895bb24ac0c389fd223a3f6485d80f52f8127f61b886b10a9a55cca5a868b0d2612f456e82f8925724ac0ca49f18cb20ab4768925f1242219214fc9fd053e051c09587850ede001432c82ad166a2d045ae8ed101e227c40c28b1f10c927c632c89f096bb051c0958789105a1fcc3c2876f0cb22aac2a886931d9a4cd40788185163e43225a0c005053e27f459a865903124cd43498aab13e12cd60a3812b0f1220b43f987850ede154c2a794b50d264cd40c481851daa43440788b1f857a583258ec4010f2d2b9e2e281f093fb0a7c0a3812b0f121fa441687850ede1dfc3c983a7000a08c432c87f313fa454c98e915509e2150cc718ae706e22c4c3a48e8101e220ac262932b227e1d3400496649627061c84a811509fa146c21c80d3153e3c6a573c65915c70e8489249fd853e051c0958789105a00143f987850ede0e9c32c89fd031a2b8ca5a84cb1d061a4c25e841101e20be457383d903ee0af40588091012629fc0298f1c95cf03c421c82bd016d2b8e0a3812b0f0a1dbc118854d1d1603c415e848f0162024400480930e9a3c8c1fd81ad086245424fec12b0f121fa43bf879304621ac44958371030e27f434586930d0e12f417c8add22ca457c84c8541098a0454c71914709fa100428d843901a60c3479180eb2c992b7608380710a9a132c37684552daa1d243b486512da527f635894b509a215342a096b522d2459484c809109fa04540b1492b8d624cd40c78693013a5ad42684927af2e05dc2ea482b80e2279a14fc3a7000a1964358819f2ae61bb43c382c3053d1e1e0cf8f9f200e154c7fd429f8462053c20386cd0fe620ac15e8927053b24ac3e8419f833e153c2a89002833f3e742a68fa68017399472e854d1cbd0016002819f0f0e446c7eb80f5028a04ac3c0879f057a0adc160839f2456002cada905880173f5c0a2812b0f0a1dbc3bf93e101ea387470d800b2172651c4fe8eb11e8603ec04d80d30366036cb13829f053a4674bae90dd009e48c491d83fd1b89002e7eb814502561dfc3d781871d62002c251955d061e081c8ce47d9ac2a3e923c3c22f033e0dc400282bd056e0e6c1d391391f4a051c09587870fb245ac19486cb0e920e341c78ac6833f00140cf911b06670e9490d419f800a5e4a098c0f501d63c82002c19f00ae04c47eb83110312061475890b9248203c408a809502521e143b7960d2d1e5994136844524624c5c91d810b08220012188c2d7266904c60cf80570d6208bc56e814105ae0be499a81d90312061403882bd05860e6c57387b102261e5c3bf878529f21e2c3b7813115c6139c1888b13147258340488dcd06652c4e76d85511da52b9e7318f8b2012403c5738b118a96402a573c1172a690c4e358801b06252b760cf82d705f24cd40ec8235031206140fe8add028e04ac1cd8785057a1dbc571830f15812b8e75f994721812b76358807100ae36ac7c08e6320120c5449781a1033a07248058ef507aa33c4265841720012b067389947202d0c4eb2394b4833f067c18996151fad0c4e0cf812d055a29f40a083130f62044c3bf87870f161ebc3ec82bd056e0b0c1cd83a10f2e2b040988329041a1af41ef84e70c6e164ca8485ff110e1b3c34c82d7063a4cd4363837117c52b068d08189030a3a4c851809514712aae2a894b48627067c09682d7063a4cd436186c706e21d24807419f86263e046d58da905ae067ca908ad51556403a189c2ad14fa2b041898147074204ac15e82b705861dfc3c287870f021ebc3b787d906521b2c56e86fd15aa2b8c038819e95c700f481e9065009e081c0c4875d2aba39c256ec2d7266a0dc40c481850e923b6cb0690d48627386c70e922b20b2067e0cf86b1062624ba560c39b15812b5636382d706312b0615e83970586486c0c481851d6242e4b068115156b321c3b64aab8e920dc40e689eb2bd52a967d28797205d2a7e04c81628ffb1104b1c43b387fa0ecc3fe4a9da232441c1d09126952b013c0258f0e951b014402790ee94fb29f4546823104464672546ca7d232e089c8e44a7d844a08cc117919894eb467c11191ca94e7089c11990ea94d343cc112911a94c7160cb69450d8c2a143465f4a5faa920f2252dc155156d295e11997e694a3471c91c8659248529369649703290e00d4b9640c985020322525c4710ef5291609f813d1f2128e665b80b0945b051cb264a299fa63f741d08fc2937f11c44df4a1b943628a476b84411d8928a622184452515288e0f28a7e94374a2476884472565285e79e846d23f52846c84846f08d63d6a504c22b045e45ea501c3fd008923d647a8e9114bd27deabd920493e30e8492f42a99dee3fe480684711fb23bdc7c682a91f051e6e12a879a93db0f3c01b458b87a2162a4f4c0e91e8d278e1b382510c52612c1a149df8d62159c36495ae93bb15642aa8157021624624edc4230c7619d24e4c62930e90076029801c937f039c3bd41ef8f621e143b787ab03e207bc033993c89d7101c11986cd09d526860ed81fa93231a0c34984c8931305240a6814f1f252606015813701b51ffe077967d1f79128e01e959887cb13640a18051007603ccac684eb09461ffc2dc83e492db)) (q (ReplayFast.packedGroup 6 0x3c9c84e964f22d912a623d8b890f0e3e0c7d88e651f6e050c0788a6488f73e048028e631f5e3ed47fb814301e209b41fc8a3a885f0af4403428380963bfa0eace8901e212b2098c13108ca001400782ef095612a414184e50a9a056c53b8a5108f6167c24890d7085e11f416181d4885f10bc2d1c0eb01e2391a217c42f002640c48738e8b2dae1e5a2cfc46509263e9c42280f508fa1d347328f831dee3ec47db813f04da0a043d3447b895212ac0ad84a7017e0cac178442fa062167c7914283826212a425384ab000a003c17482ef0d6252d426584bd07b215b42c3860314a20a0c0c6847b085e00f424885a300ce2f322d1cba302561e143d584ad0462168c3cb84071d0607ac87145a39cce406413681f0885f10bc3c88f8f1ee23e7c7288fa5045a09b40f8804d080e050c078950a88f7014c0518a7f08a60792217cb9901ea1194217847b0e9a08c43fa804d14463bbc7228ef3080e00ec26b85a294472e6407a81c7056e60a43ce47f597323dfc7278edd038e101c01d804b0fe91d3607a8e631f5e3bd45b9826d2a865a1a141c005026212ac25494b514a2003c17786b10996129c25e83d90b0e18042fd856d2ae611940c380bf01a602441418491174604ac3bf878527c21eac3a68231144603ac15f81f11e19288e23280c71e3a3be4b1b8f0c8e9b425c79080eb2a25124607a892a85070a0c7d38f711f0a3e7c7d28547022e101c9a584d71f450a0e25484ab0506597c229c32d14ed0a0e23284910a8e2cd20f7c5c503d504c6002800f05de124c3588131050607bc27284170a9a2f5425880e5020e114c49584ad0462329a256d0e5205e3a24114826d2ace1e5a229cfa7108a0c0c25641ef850604c4002800f05de52d426584bd0822521c3b483d901ca041c2b6842f12562e8c095878508a643948178e8904da07ba229cba3007a08c414f914b17864092217c493168208c45c48bcf08a6151c7c190071ff210bc7d8445397322e241188a23009a114c72f874d2d39114e0268453007629ac2d184d71fe9288e7b98f7b12025a72229ce531cb6393c217c03f14d50a0e0988005001e0ba417782ad08a6105c2a684b101ca04040838305144624ac89d8e8b2ede3c8c141842e94473e9c256c39f1fd9114e0a980550d6252d426584bd097e10443b483d90272041c2c38309031a180c0b58a228263001400782ef09261ac421c9379095e12b40988a5108a613942a6815b14ee2f544228c5d03aa03c474541d5a1ae0754653d1512062321e1fd879683ab435c55290e51d1243cc0ea96d698bb03d40a28c5d02560af43c28edb0ede534a422c8451f4d2f56a4383e9077a1342422c0f5201e3fe47c18fb100163edc1fd813f14c9114e00284af095a04c40c68a5126f210e43588071001e0bbc1b5837106c2567cab994b5099624d434584bf08a62114161803d17aa08c462e8ba302561e1414f914b204a58dc86f4c5d846200f40a2812b057a1e14403876f053e1714a6987971cd92f5662e90e5205e453c8ae822917a931760a2812b057a0b043c2876f29a6306e7698ec91ce22f561fc8796908b211407a80f11ca121165a08b89046212bc21c84930d622f3c5cc8bd5108a3fe47328f83200e300601d8a6a908b124c2a388450e912f5625684af0d960cd419b8aa714ee01242d680032d3d211642280a301ba2f4ebd880de979f1e443c38f711f3629ae0268a6a908b08c45e98733197e5ec40e39437108a1e845e78ca700121d825e9c1c1030202440e38bcf8f3e1e8c9ee80b30016394cb1b8e4e96833e947c090051cc63fdc7d780f51732013401d83f909b208a42d14131895a12bc9bc8005001e0ba417786b1030e02ec22a84cb09a23eac2a6815b0a8212f453b83e914a22f4c5f18131061a2f3c07a8b40979f08c45e7814502560af43c297d7100d2f3e9968bce826304c45ea4be380a6037cbe38a7e97ab45acb3e908a97a73e9c07a8ff91f063e34489900c97a3402c7c58f8112263fda422c2bd10892f3e3cb9030979b01a402d8bae9787101c3cb4bbb839600dc0ec98b8975f2e8c09587850fa21d340758e469747052409e9028973304fc0a68f7e9713101c1fd8ff294bb0604aff8a7f14b92dce77a80931cc52d76993915d229e0fe45524b4181d63c8a59acf8d1f06401c7fc951f1ded21be79080eb1549003e002886f163e064c0858157001e153c0cb959f2ae652d42658693097e1044c5c8a77047e0bc4047832103020dfc47bc2bd056e23da58fc10b02ae153ca5a84cb0d261044c5c823f15bb0bc4b5a486f800a21bc3c6815b032a041c20b8a7714a22b7458f8231057a0b0c59a90f520622b0c3cb90e707f608fc55b9150966b0e94b3e9066963f45ac1d2926c95bb21bc7d383a51fc92946195807c90df15343c6c195031e0274b5a84ca853f01446ef40058d6201c414f80050cb20ab4437923d1c323f4c56e81cd155615442a58687246a2944497905509ae1e3256ec0050cb20a7c889943b12563f4a437c6b100e20a7c002886f039a154c2a785491c423f64ab9923f248a24bc203905b0226135cb18486f853e2b7458f886f223a3f64495c1452f7e04aa437c29f000a2b7458f818d12560dc43588071046252bc2a6959f2ae652d426586ed0d161a4c25e874905f25b5415e82b7166a2d045ae911509470524203812b0946) (q (ReplayFast.packedGroup 6 0x12fc1618231053a0f343d887970f0a101c1fd876f1d9a4a4405880592cbe02445dd43cda0ee128c737429d84620a743cb840724b209bc766429d9cde09bc82f4167802608c432c8131032e060c0c2800f055a3f7472e826f0aa2060c72e803b1efa241c0c294b52ae6132c7fd84bd097e101cb73876d01620244254965f13b1004e0988551000a003c098801301f2059c0cb8183030a52d43fa84bd097e1e143b7829d009a044c1e684531da612b6160964a88a703e451c80b70122111424d84a90f2e088c8da43cd81f20aecb258ed304de498a14ec0f920ca39c413787868027059c0c1818502ae1ac4767925d2562065c078826f20f61ec451c87850122004c049876f0f56134c7b080b7231e014c07e8447047e023c94383f300360f343cb84bf1776088c8d641678306061415689071cc640247f1900104de111405b876d0ee620a440e81971f02154426590050286100c274849f09b21194a438ff68263003c09882ad02ce219498f80f5000a0a7432c82312006596c3c287ab08a60bbc8c884ad20fa1e5c2e281f1857a07c2256c39f060a49e2229c00f02624c7c229829da63e03d4495900e8263059c0c681670262003c256829d0f4e19647ce90270f621dfc3c487930fd23e742a1818f31c62c4c8aa47a7853a12b40b38131000a1b8c0079159205e3e943d887890fd21dfc3dd90970a86063c8b1916706e213f43a4851b0e3e1254296429d81ea12b40b38131000a1b8c00786b100e2063c1b882ef05d21d2427785430e3e1bf43d38659046221bc01e814502560af41cf87850f021e7c489872f0b6e5bac40385c50b860a72489d5b520d121be7be8f891ffa3ffc09f84fd1226071c7f8879d17aa1eec232852c8f4f1c7c4958f8120122f448058f8b027e2f5427e81c708ca5ed43ce44ad82ce04c400286e302b61ac4038818f06e20ba43a484ef0a861bf40f7847b037e03ec52844919f123ff427e8ffe88f71bf4aca872f2b1d07be358830506120c2c4bc956482cf04c40078005055a11ec2488167032a0bbc256865904623a047ce902721c203c40f7879682cf0ab4002800f026211ec248816701ea0654177892b0462196407a8e5d1efa3eb401d804d027e09b4520879f0f421ea45738760892313bc248416781ea11ec098800f000a0ab40ca82ef09de12443d3892b02cd1e1e738985f2109059e07a90091f02398c7d784450f0e059c52047a7a00259f483d4491acf2043c528447b800a003c23d84910cb2061c3d387d9a04e58547ce47a7801e19648928005060a0e5c8984491830e12443ec902e8e9b08fcc5c4491a2520c14bc2447b801e1d3432c8491030e11ea175c6b100e2061c397812305d612ecb9f838f30911d3607a818712561e9a256ca23095a3e92229c659074a497a15fc2c30f2d04c6acf800f000a0ab4ab985570aba52d426584bd097e04c432c82310e9a30b415f819506e20dac1778927021e28ec229965f13b200f4437933b151a2eba4eccb8913b128ee11882ad07e610244ec803d10de409c0268bae93b3241c72e8ffb1efa30047f8474da96a12fc265855d0aae063c1b882ef13b2054c3a649d98462276443790272676454c84a87972c6603ac26c8f1b2c464522437c0f5028a0e7c095886f0f0a4614834963724ed27667ce8ffb1f5a2e647be80f52c6e5a7215fc187013a30b4254965f13b20afc11880f5074a49645e1905e93b33e7423dc3a51fb90afe81391492676454c08984d92c6104c6a5a84bf0996003c2ae85572ae6567c00282ad144604c40ca818d06e20dac1778c2d124e043c15f8a3b08a6597c4ec847a94770fcc2048b4105820e7c437879720d9249e0d78ca88263003c51194b5097e12f426585572ae6001409882ef031e0274254965f185a2d743d3803d0fea05143c282c1074a49744c592548f4f0e947f1433785de1a2c038807501060cdc53f89270e9207dc3988bb08953015c5dd4131801e52d4349868b099601c42ae8557000a62e41b88131010e0f541e986332da61cc42544131a96a1a4cc5c818706e2003c51184bf099615742ab9573000a0cb4098874d2cbe27643d34a2381ea03e48ac49d98fea1e143d58b5d057a0e7c43791a52a06461a437c73509511e9e8008fa51f163e048028ff701f265323a6c1390a7212a619787488263001400794b50d2662e40c3832d14ee039407d8309026224ac15fd33b21ca08a443741319f4a3e2c77a8b99056e22ea007c1310a9e003c09894b52ae6132c085800502ae104453b965f14a206140c481c505d20bbc24986b10aa6152437384a9057e21143c2876f058608c42088a772cbe16b452884bd0d62167c3a680530f4e129c1ec85870c06079453f80912af9211609587b1029242023a6c4110e9a1da41ec89d90b0d1d3621c93790e9a09b440385c30b662f623a6cf29232624348c5459f9ce6321c76542bf882229dc52887f50f0a1eac2cf80f1057e3a3ca818e928b3f104452887f50f0a1dbc01e86b114ee597c25e859f00a6023c10f874d0f4e129c1ec85870c06079453f8091016209b48ca47a789622f8c21c809101651d367388ed31d921d34535459f8fea1e143d5877f27c21e9c21c859f07b208a42b681f12c5209b474947f582561ec40a4907e8f4f1dfc3c293e10ede167c3c3822918351e1e13680b68e9b3b4c1fc8ec88b3f) (ReplayFast.packedGroup 6 0x1400786e100de0dc43a482e905de0dac12380132b3e52d4265957309661054974970525f215e41899437079a20640c681d101610f360af82bd056e0cf65bc8b6b16e21a642f443138c96637435880710dfa63bcbbd8cbf14fe20640c682c983a20bc2037c01305760014037800e857715440ca406f8dc2074a007c013000a16c4156831106e209ac20d86df0e9215442a685430dfa01c40c6800f05761a4c17c877700de178c2bd81f731ba192c0558a7e85770c441b8800504d61b7c03889e70e91003e358837100e21d2437e94af0ca6003c349868709760be43bb98ef197e15ec2f2400f86e21d2432986b100e21bf4a57800f09a20be434482dd05b663bc15d82bf197e130c984861328510afe2bc863285771abc9b783cf0bca5b740c0823b014624da14ec1451745029e12f80a7054909ae1888371000a16c41569573296a132c34984bd097e105417c87770b024cdc0fe85df03b601bc32782a508c6588ca43955930de155caf5831c8027001435880130dc2091c135837105de0ba43a480710dfa0a0420d90212a5a056c2a198dd0d8a192c98d80b1258e16dc05c83030b1a29fc30181e485031bf40388189048e52d4265841525d25c14c6e864b316215e4b6980a1020e29fc2ab981f04db14d4a43426b800a07ac0094223810e01cc05c970503ee29fa103c0eb1e3507ae37081d3204254b40f5800f03ee1a1c2a68551031e027453f80730f6a2a3c304945283d71ac4c5c82c925f21a4c16d84d115560f440c7809d006e01cc54741d3a96a132c349956b3171059e16b82f882630b7434980bb152502c62f198dd011d004e002801306e201c416b82f90eee003c34580b10996106c36f87490bca178c32581f70af663740508a7e81631ddc17c85b10b0210540fe85df1762193c037d437139610ba009c005266a0bcc349800f8d6252d426886df2ad500161568005001e004c0378865016204c432c90031da2045407881290f0a1dbc4f8960d05de5282098cedb201e03c408a81290f0a1dbcb06892104da4654177926c8163003c00982ad00de2194002813102ae062408180b10cb208c4801803d022a04a43c287ab02ce41f409e81d303d608fc55b84a3253107ae92f86b13172081c8c841d381621964037800f2006059c83e804d007a08c400982ad10ca4ab420382c30ec5059e058865900de003c8018013055a219408a81290f0a1eac098818924be040c002805502ce074c11f830514b60c4ca60927925321a1c184833d287216b4ca541d3a4be07ac8c8416782ae52d425f88b10aa902c609881030312003c00982ad00de21940028157201e045409487850f561fec0588167257203e4961908b04d608fc55b92a707ee22a43cb928f0446104c0e9426ba4da1ac4c5c9195040f1a4c13595030036074e53b943882cf02c4007806f201e004c1568865022a04a43c287fb0f5604c40818189000a01540b392c303a6081c11f964714b6104c95388a9251d081e936919503d709aca8183092871074e1f98a5082cf003c03792b88163003c037900f00260ab4432811502521e244168131020606240028157296a132c34998b9047e09bc05892b9257a4a9c84581490806362a058c00502620624a5a8693317208fc03784bf0996003c8078013055a219408a81290efe1ebc081807d2bd60c241ea819d2872549c7b782230502074c103406f816201bc09880050026003c0c982ef1556059c2a882310cb20a7415d82bf080e171476681eb23190aee0268231055a241c7c48e5d1ff63eb401d8407028609b458c429d84623df4737903501e209b41e640b18262154409880050162040c0c4806f046219640098157001e52d42658693317208fc137829d057600f409e87b10f0a114c94884a385860a7a229c7b10f1220b409e84070a9613a426c84d725290aee0c48103296a1a4cc5c823f02ae132c1378f891ff62e242a582091ffd0a76002813102ae040c2658189296a1a4cc5c823f04de08c432c8013001e3df480a907720de00f40a484072a8201443c098ec83b318ccb6940b7a7ba0b043ae406f80de02dc09880050026064c1778aab02ce154407c81d90fea1e143b7829d08a61e5c11482bb213a651c74744538806126c7698709219d0a765608e7104da40da0ecc0f91cc640247c08faf200a1114026822904da050c20192dc82cf12fc0e695ea80df04c42a880050262004c05b81d90162040c0c480f902ae52d42658693317208fc137829d08a601bc11184a302ce46c2251c1130a9658c426c84d72545114e089804d0f2e592c1fb929c853b09bc07c901720fe045483a8051095909be02c8409011d07660588f8103b2154480241d99f16100c1048b10816f004c00780052196400408a81290f0a1dbc05b8ecf01e22484b06925d04da0bbc8c740b78586003c0028131016241ec0c4810302ae154480094b52ae6132c9558693317202dc3cb8223235a059e53b81d907aa549a05bc3f307f229dcb2f9296816315440ab94b5097e073409c4013800a04c40ab800f030a060c00980b10cb208c48018ed124be03c4137819720fa1e5c51c83f307f61714049929903d63d8c02c919101fa08fc04740b19db6403c07892b9258649b4222826f016e1db43c187b1032e422a009c1310aa2059c00986590262065c0c18185001e52d4ab984cb097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c16480d30baa07ac2c385fb0c2e0cdc2ab87410376124c1ba83a90fde20243e288430cc217cc2f8973908962b3219bc5470a6a24d4172c1f10502045cb0a8fc51712647c7e042c98bba022c3a484cb07821ac400284550aae14d450c893503e20a04b0a8439267e3f147718fc12a222962140cf752036230477e41f1a11a3e1c85590132a2259f20f5d1091f963cec46090b283a7020ca5a86930d16132c03889fd05f2155c39a873115aa4cdc9bc8a6280df52d434984cb032a063cc5c809d00de07ac0e9808707a62a3a0f5c02700e6549c9bc8a8e83a712f40478a7f017a07dc1ec406f831e065404e94b50d2662e499a878d0996022c19b85568027004c197806e839358a48cd406f802613c43588071296a132cab9868b0d2610543bb82f90b020b9499b802700de0724497831c82bb429485690a11f0e42ac8098e75009e089408998b4819f073c0e8808e80df52d434982f90996160417281db005a009c20a87770bbe4cdc25e9657097e1a2cab9959f295e01c403782c7019e023c55380bd021e155c493818c819f01c400994af2b3e132cab994b50d1612fc25e869305f2595c2c09337082a1ddc2ef82e5005a076c037806102ba54dc09a839281430e74852406f8c9e16bcbae9487031a5d640c040138026033c123815700de1a1c34580a1058e07340e881d306d60b2426584151b6602c41c986e883a7004c067824700de1a2c34380a1058e0b240e940cf819e004c0f582ef050201bc05082c7000a07c481084c50ada442c7e6917b028a04ac3c287ab0ff647c4b1483c9233616848fd41f186d60a0425e82470996157420a958b0bca62c40f840cf8026033c140c2472a5a4ba426540cf83d60dc43a4801305de01bc25f84bd0d0e091c35898dd0c960a0420d902102b613142a68543011e1634963860306065c3ca86803717aa033c49b428183d60dc43a4864b06d60d8403784bb0d0e1a2c0098247064616c43588071000a132c1408415031a17942bc8cbf0a72155cac2849306ea0ea43f78843044719942f3866283d701bc34980a1058e004c123800503a662e40ca841b02b607ac111826b011d01be05082c7002601c400294b5204254b44ad89e713be1d2470a4013814201c4002806f06e20b1c009868b0d261a1c25e84bf0eee0be4ab584cb083617942f1856d0af607dc2cd82c98d6201c400284f3039a07442a28551125e0b222cdc7690e92472c7e691f1028e04ac3c287fb079247ec02c859b0dbd1da6c6e864b0dbf1ed401b468f9d2e3ef487d904123ba03ccb3e459d8c361a649be44aba396442c1ce91e6859329bc0b3426b80a6033679e910b1f9a03a449540a18b621ac4050841b04d61a4c34384bd098a1ddc2f285e312b6193c25182c90b1a62e417c977b25f2180c30b83610646056c53f808f0172033410d9703055622bc1ba838d0e92001450d83a90fde1fb4421888f105e33e4b208cfa85931a1c25186930eee106c2bd81f70fea29fc0ac82c884d7028420d827f0d6201c4268956b00265c14a34856d12b6163c4f389df04361d2470195791be9059e8fd8fcd209e59c490840d79e7a442c7e688c1216901be358933505e61a4c03740a180e252d4265868b0d2612f420a956b0eee17942f1826b0af25dec3278a7f014202ac06b9702800b059c197800481a30af415b8b70801f041c56e4005800a059c12380d10d0e167420d952d02b620a4068859d098a00140b3902102b6106ca9684bd0d0e091c00786ab0b620ab4358868f05de20642c6808f0c065c3c53f80b9031a05ac051810f0a8212aca4e970316fa50dc9a384d28d1f03442ce800502ce40840ad841b2a5a12ec3438693048e003c35585b1317206540c7857b03ee088c0af87f5151e02c453b808f28ae27e41dd945309261b7c34788670cb51b7e30d861f12651a3e34782b11296253cc39896a8d1f243c49c9873122916760688687000a059c12384cb25d216740ab881903a2434a2cec4cb000a059c20a97050af2074cc58836b048e4ba4068800f03e3132c25d868f0d0e1a2c35885590aba07c4039810709560634616859d0a7e192c65f459d8d0e1a4c0b581b114fe086419041f18ed214dc3268cbf2da60632068c2d702ce07c40ab80050d6252d426880d111ee07446d941f1800a52d40b390210ada54b400786b109a255ac4ef8daf1bda37d40a2822902561e143d581f081a300140b3902107a255aca96864f02b6106c15698b90dbe0dac1358db313be086c30882a505460344b81426b80b24b220b3c26b09e2059c34980050eee1a1c135841b0bc616740ac882983a2023c40cc4a311ed16760b3869305f200143bb826b083617940fb857b0bc61a3c343868b0fea23dc53f8819031a028405c859d274a023a40cc41b02d65924055859d06391fd634786870d16193c2518a7f0f6b0284055818c8f4f506c34e95188f0f0af415b8b788d5f0af43574763857a0adc5b646df8d621ddc98d85e280271ac400984d08d5f0adc5b544d3857a2b6a174c0730395059e002826b05d2059a256c13101a5114e15684528947193c3da4453a8660e94189c3a122390ba635884f100df55ac2684013aad6059a007c005055a1ac4009800f0dc2091c037837106d60ba43a48313083654b40ad85510a9a150c98d864b01624b1c1c7818d021e12fc25d8ca88627) (ReplayFast.packedGroup 6 0x17d61ce87ff1d2d07be8e4839d23c9043e81f839d208103fe1ce8fbc819b03340ca8371031a003c009800509de13cc08780532cf2007404780e501fe07bc7e6910b0b3705140958785028a48149098ea7209e10140269589059608cc8bd82ef239507be27784f300a6023c07f80e5003a0634b3c86b10a8609ac49591051cee44048849107203611142028a452cc2599c24f81ef21fd09ae7e58fc71f8639547c88fc91eea10144aa8445148a136c3d28fc103df11945ea410f89e613bc0f7859b021e023c13585430bea3c448828e77220233c488345f58af6177e7e38fc31caa3e447718fc9088a51fa2cdc4f1058e0b3407284a90ab606ac25684eb05de0c34495903122d6456c873813d0a1b044c20293ea89d70c34495903122d6456c88e813d022608cc202964c895b0b1c13f8ef71f4e39947c1813f0be912a62a197790e910fae01e8f131e363be47908147009a1ec4119840529590d260cf83490f621dfc9f089f30cd63a1a1a4ce67205633c4816419f9d02409c4f986d90f61002e272800b033e394476f8fa119e23e8a005c2eb038e1e743cf87a127c24f741a4800900022dcc0058ee514ae3bb2005c0930196002c2378e60869303147228eed2d263bc2175c14b027e3dda140c391038107be2a69645035b3f342bd910a819b0014009800f035a07bc27984ef066e212406641ef89e213cc16b84ef066e212435880710a9a150c1758371030e1d2438f86fd03a60b6c0f781f12c2a0a02175c54309e213cc16b84ef066e2124038818f317202741f587490dfa279c36397792e7e0bac25e84bf09765df4c24958509520d240e043eb85ae62e42a6821d0a8613bc35880710df64b540bb85fb0c02180ca939337091a0a945d88bd5303e0d241e4892b2c2a406a1e4cfc71f863dd47e48fbf1f82198c22084db10010d2635884ef17aa063c2a6821d0a8659240d4834912563c44880910921f6441c87f90e908de0a1c2c88c1286933eec7c883991f7906b600784ef09e60cdc278884900261ac40388005035a0dc40c380d705d315342a182e90e910cde02980fb011d0ba638f81d305920ba216dc2db1f0d0ba60f882812c2a0b6e7e38fc31dc621047e442c98dfa04e423d86c7269106b60c7809d03590a760748f62843b5454a888f3483d3014c25641c981da17c20d6c6b105e64cd434982db09a207f49bc83d105d22a3a007c0130d4a003a054c1c922f5003ea5a8693001e024403784cb000a06b42ae855901520634b7280cc8153061c05441ada96a1a4c007806f06d60dc404284bf2ae6567c00980050e9207a40c6821d01460604c7781ad2efa037a10ec0050026003ca5a869300de0dc43a481e9031a02441b58361043e022425f84bd0d16132cacf8071043a04e40c0829d0aae0cac249815f0e92024417c81f92daa02ac31a87330ca60d24164857b2ee643ea14ec5470a6a521c14e82e59f8e3f0c72a84450b350a762bd933b1e22406ca8a8796843b0634a5a86930122021403b808d2ae6132c358853902d6155c53f81f305f208e4528965f03ca5b7c258843907920a7419b41e9899607a450c809b2d6a155a0f4d4b50d2601bc0c38091011212fc26586b100e207ac0e9813903d2155c19589fc83d3151c29a948705c9074e29c81bb08f606fa048c23d04860be2037c74d2669003e048806f296a12fc265959f000a15642ae878d001e0dac0c69645124e0332048c06f000a02442ee910b1f9a3a9c077892a8123132c0028091030e1774054c55d2d6a026c06b4091827652d434980050f1a4cd4c5c81532dda442c7e69205108a1e0c402406fa96a12fc265959f00260014037837106d61d240e9809103d206340548053124e155c0808411011d02a60028013099652d425f806f06e21d240e9809103d206341b584bd0d261a2cab9959f0d6201c42ef8139030202a410e8557021e1cc428682f107aa0f4c319421d804600b43a483610d62124c2a38411115e2a9c178948707b203942d3821d06460bbc2c397790bf6185c45992c70cc20dd41f5421d8d620be4b6a8cbf043a1ccc164857b007a2a54881901b221243dc8838ba309ae13aa2efc18d296a132c29c816b0aae177c332c38f0381198e7e48ee308e23f022bdc14502564d142bd45df882214e425e86b100aa29fc553826930ce0f620f4c187001e155c29c85350272521c50c82e503d5003e208800e81230dac26583c1296a12fc34995732b3e1ac41639645059a03fc13f98ef0aae021c0728105027214d40c689350302169c016809103d20bbc2ef892b1732071c3ce87a327c2031477a8ee112023ba22efd33b0f22177cb0a902f203240945d185f1825624043c245df9f4a3e3c7cf8f711f3608b453541d3865a074a1a4c61b0cc221a4977888f283663ec40586990692330a2cdcfc51f86241c7ba8ee314b23f021e4c439031a55ccc77853902d6155c253893501be0cdc095877f0f021e2c3cf83c90af7071c225c0ef01d239221e4d10320363e5c87f43379f923954771890d1f81074e009806f03a6063403a808b06e21d241b594b5097e12f4349868b2ae6132cacf807105f20cdc1ec858303ee00dc055816b043a1ccc7ca4337aae64de499b81fd005a641c0c042c99f725cd47de41d38bba020c04583710e920d8426583c12ae6004c00286b1015e061c0e9832305de)) (q (ReplayFast.packedGroup 6 0x6b69019173208e58dc8fe406581e6019485541298016006407e805302b204a4277808e825302a400c80530016001400781cd0aa21514753812909ee064c03781cb05ba0b6426081808253001400980a91f9a002c0c28865022a04a43c2876f0261055e01e813d0f2e126c36c4065812a019407991ff208e47cc162920082634814b48920c8153002c00c80fd0eee0b32051c0a325720fec94c40a3880a0fdc95340198146002c09881090152006454c8411082e132a00cc10b002600142a784cb0822055c0e785530a92033c1378057035a3f147ba8fcb1dc63f047d9866301ce089c00c41ad84121dfc3c59207209e3e5c8fd4157800a154c75340a9801604c408480a30026001435880a903260a7ca5a84cb0d264cd40cb8157035a0ba417282090f0a1e243b7882d066a074413781f30a960aa20f9d6af03e6480c82391fd240247cc20389be85cb0ba42658fc51f863f1c77182e508061114b598409126a1dcc2329748866b3cdc79a8f3b1dfa100c0a487970b9613b20d6ce551d4a3a7474f81ad041210140a485cb27d10a7e05180a90326002c0988109000a0aec0cb8fcd053e3a9a174c0e701e63cd214fc2a90eda1e0c3d8904e83e75acc24a849b209647d43bd92088153002c09881090146004c3588071000a06140e781cd03a202a4a5a84cb2ae61a2c137892f05ca08243c2876f03d207cc7848f351e72111414f41f38efe1e2c07381f3208e47f47cb91f283d33a9c2a581e884131ec40958149209107ce04987850ede02cc3bf93e12d661254a8990ae8263002c0988091011a004c3588071000a07342a9854f0a9252d4ab9868b0d2612f4497820905f208d40f940cd9f8a3e1c7ba8fcb019a3f22104c08d047207ce1e1816683d339d47528e9f1d4639a4066c407041102460668090826304c416b806e8263087c051800b00261ac4038800506e2061409894b5099655cc3458693097a02440e6892f035a07cc0f488651f9a045409487850ede0aa20f4c21f012206b4046854b0e921c7c16d81e9022a04a43c2876f053e10e41ec81f906560be20f9c6b1066a1bb20d6c1f31ca904c600581850146004c00281cd0aa2151409881ac85533cf490296b3241904c610f86b100e20b1c11e8243046e024413f868d0d121a4c49784d12cbe04c477b8e6501ce0aa2098c2e902620454094877f27c227cc7838f5b2ce23db2174ced11c9a3b6c076859e835b21947e692051e7a3a9c9068115156a5aca098d09f2176431c86a813103590a7eb5787091e6907ce7248ea51d3a39a4076834883d33c248599013215639d40738348835b051c2f8413181ce03cc78540a3801606240518b1f266a03362a786932969028e007800b0206062400981cf019a52d426586930145033600581cf0212040c00280a98aa215142778ab7011e01540b340a3808e0f541e995912a4d011e04782f1004e02fc9bc9526801f002c08181830312004c00286b1011a01dc0378693026213442ea856d03f20bcc11c8243155621947e6811502521e143d580a88017004c00286b1001e0334046821f03d206540c683710016028cb3c81ad008e5b942a681f305d20a7c7ba8fcb1caa3f04522803b01de59ac3d08a40853f00f40a2812b0efe1e143c583b701de59f4826829f20890ede7348ea31d36136c4a842e988fa2f520f9c0052215011e00980cd03d206541b8800b031a028c0d6800f2cf2087c046800504b6011c0f98fcc808f096c0c696790d62150c023425b84b603bc07b8e9c84b739dc0799100835b01dc3588071058e08f4048868d0d260b7454981cb09a2162c1db86330535002e0f480cd001e001400587770a9a06b2005c1e9031a003c00581ab032a0dc40668085011a13c42ad964914a21d2416b86c70f1a641a005c1e9001e0014005854d0ef206b20cfc44b1e22039c73b400b83d206540668013000a002c0cf84ad1f99067e065821f033e07ce2cd866a833f032c12184ea819707cc174825a801707a4066821f011a003c00980050d62150c0058243043a011e135892b0cd5002e007854303d2004c0028047120a177cca2800a808f07a4066821f00260014023821d0af619aa023c1e9001e150c066808d00261ac4163827f019607cc02382e9033d011e02383ea833f067c78d42e981e603b4723425b9d02039c78d41f381de03dc0748e4a83d303340428077011a1ac4174809b03d2096c30896b509a229fc52881f305f1184612d80cd05d207a404886df030e003c00980050c2221947e6811502521e0c8859205028a2012308c6df06e201c4278874906561ac4044847b05f208d456a40ff81fe3ee228dd1c1073a477217dc4fd0a35096e06682e903d20244069809b0dbe061c0428077001e1ac403880050f2207cc17c83350472079430186110c16184c12d80a52c161fbc17d847f0a9a059a3f7c37100e2116c2db987f0f6b1d24397872d03791e4653f84d1024a27b2174c0cd0dbe061c0078779000a035c1b880890d6201c4278832b05d11e3611a82f88ef303343bbc2d701211d363a68f9c8ed3127424c8b208e9b3b7c7d08fa310823e1236fc08500ee01bc0988a8e8db3480c14f91f28cd74404884901b069310143cb40cb92560d241f54047833e19ac3d8877f27c2032c4f9804708ca2f5473f466b809600f4733902f203a27cc0a38a570ef1) (q (ReplayFast.packedGroup 6 0x77c2db83538e565d721a5c29b058d08069b780bd000a5844a98834b031e5cfcc248983006208040e4c853224a44a478a90db224604c40e4434b8e3e00140c381f90e9a05742cf866a83c7116405d80710dfa1ccc397834b2eba1a540c7835303c632fc1c8826482bb081c10e40b981720b0c10e40b98b3e0572048c4c70826131427880b90a9a150c048435581ee03a47a041218f62044c3bf95510f1603dc3b591f309b64802048c74300e200142b781212b0a4bac0488355155a13ee08783a7073e443a048c2db06aa2ab454780e5038e1e7c3c087b10122112e1d3839f1f9d0d56ac280d30e3e00140c381f90912070417583a7057a0e7c49f922085d708740f84121800a01c43a1856f05b61bf4397834b0d2a063c5568a8f02420d5404e808500e60394a4682eb030263bc0e3879f0f02112c0958f751ef25404a1b444b85b62a3c072818f013a04840428073000a52341758181038e1e7c3c098ef155a1d0c3d88091286e0344a8083cd1fbe13ec7f042eba61e2aec98495a703c218041dd973685b7051417541f185b65f040f840b9898e104c26284f1089613cc2a68543017113b68138f9d31c659c48a440b98e8601c4002856f09da172c04280730172215c2f2857b2635172e06980bf013a074c2dec2bd159115beab186c729b20dcc54744ed81a6081c1568071267a16f40428073017213b4ac292eb0b3d13b63a180710dfa0014399872f0d2a0d2c0c78355291a01c437e812309da161c1ec84c1303632fa276c2070c0218cc984848d07a20604a43803731de13b40f094370ade0da4892434b8e860d2c1b945bd855a4cf406982070e86001405f8a8f005e0dcc1a5958507da13b4aef434b8dfa1cbc1a586948b3f13b48a490271f3a321c8ac459b8e5616da2bdc3d1156113b632c84ec840f03e4103444b882613c4002844b043e13cc2a68339003204142bd90f72ad608ac86c4019843e02c400c457b80ce44240ae96532649112e26384f1000a112c2a687430af63e4480d91010cd61ec43cb956b0f0a0fdc86c87ab21fe173c975856d0b4258a4874457b820a15ea2c5c2450161112e2a684c70e86112c07280050af708d4547456fa04e3e748708ac321e110461188229045e10448bf44099d86196476041e98cb23ac2020c6592461005602087610eda111cb32801528f50026009804d001239a4823904d03d2410a009c40900250f160a588d50ade01041e2947b0f421db400a829301663a722b7ce9911da42a2066ce7721fa406c8a280cd220115ae7c890fd20362c74884450d88220faa276caa507ee453a199c333066913ae24980f30cd512b60ee82010ad61a52225c0d30439104610f960314f910261fe840523dd0fae115823322f10f561d0912087a70e847ed43cba45e415491d840104621e5a1dbcf910cb23e921a4c493154a1964335433381ee59f481f431f866a04c417c80f7063e061c1a4865906650d2681f916f2392013428643359f7219647eb431f85f203dc098831f0cb259f482c431f81ee40fc8b791c9214a013411684051b890be687b865922350bbe1d183a7239d0ba6880933d204e3e748ac90e12df21e1416182bd0f562b9c18f42e5af260e8c8ea42dda0aa485c91d922f22fa3abc91b804d027e09c4200822d01de64aa165d0551fa648ec917917d119e3aba11ac23503f10b168a28797204d0aa62e783b526650a7e028804f20710a76027804b1df50a4e0a5994084df050413741d1809a0742137c49308ba40ac733902f2032408c222856f1899097602b8237011d08d603886fd030e0b1c06983730ca60a4ca74975d282108261048fd7045a3ea2104c22b04663eba094c34d06e5006610f8019025107e6163884906e6194c11b825d070e0aaa0f9c27d216907a62219695008a1db42e383ca83a3012c77c41ad9312232a0aecf9121d24424113866a82af03dc14e4131828e051409e901c825329cc53440db9dfa3cec7988f251e66100418f400f9f86480c8f491c1001e411a066c141008902a62e585c70b7a351a048cfb907463eea035c3a31fb50196029890a808f0bc405f401980ae023a009d203080247a2007c2331639002e88591d70746472a002c00f0016006402986b100e2001400994b5099655cc34584bd082255642a981cd0a92033c497809102cd004e007854f0015003e005801901fa014c00986b100e2001405481292b3e52d426595730d1612fc02386ab039e07342aa800f125e58b4753806b011e0f541e9863300ca06649548a1f124d01967e682090f0a1dbc0328ea680d700140098fcd04121e143b794b50d2601bc0c2806582622192023c129296a12fc349868b2ae6132cacf80a90016006407e805300261ac40388005039e07342a5892f001e011c047826f07e60f5403284f70326036c0c0837f14b901960c281e9019a019410487850ede055c17781f32d1e06b40e8844500be01ac90582cb22e9055e10487850ede0be499b8a7d02ba1e5c0fc968e808f1ac403894b50d1655cc0e6892f097a1a4c2658013000a087c037818503d2033410487850ede011c11c823f2cbe01940f9968f02ae07e60e8904683e7426c85990132c6e42b20e8c157088a412a023c2090f0a1dbc04682f9046a07e4b2f815d07b20194b52400f825252d434984cb0016006407e80130312034c00783d3008d) (ReplayFast.packedGroup 6 0xe7c2cf4121840209ac090810e8493092434742eb89520b1a162c743050300141b94249849203d414086591fce59f483442819fd659f48364249a27219648984201a67a080488084eb1ced08de46a8afa82531d0c00c8005057604a40c641c183822d5c2dc8b5283e30fdc3d641e38b8a17242dd8d4683a3584c29e960a8383170cc6940fb8d06504206dc031030102e625f84bb3091027e30198ea812304fc0a590548033150c04884f1000a0064a1a815b2ac629dc9d3969906725e0c10f87430a9a026c15583ef01b6061c04e80b9000a19949d381dd2ac62a3c9b7973f2ac650d40c0811113060704aa8813f1ef1026ebbc86c7013e026a06dc743000a5eec035c373031d006604884f109ca01ac05e80db131a13cc2a684ef0032026cb21977928e500660c380bb017a001400c978101f60a0416381dd03a2023c05888f7066503eeb79978105b64dbc07d81dd03c6023c0e8c2db038e1e7c3c081d1025628a20e8c21f05b6071c3cf87810f460744470833302560c7c0e441d1843e0b6c0e3879f0f021e8c14e96ab039304ac7df83d31fa107060e387a30302260c08896692aa2087c7ee8ee70ad23f6a07dd6ed1092091411b82c71f56087cbc1829d279a5f8c1f781811306099408883912aa23f7200cc1872de602f421c800503a2006407d81c1050205b439982c72ebe057416280b104820d2c97c8fab286e5b74a8083e910a6449489083b1026200e207dc1872de6001407d85bd069503ee0c396ed1092091411b82c72f064f34bf183ef1306072206dc0fb0e8613c406d86db01f65de4b0941e1aef20b1a07dc06b26de0014c0c80fb0a9a1d0c0f0818f0e3e00141b981f905b642f40ee82eb038e03443cf87810922596c3d8901483c3638c8aa9577212903eec0c84f109ca00140f0874301f607c20f1c07731ba078c058937883e31c7c002818f06c20dcc85e849305d6195c32c84d3286e1a643858893107e21b20f0c49300d602f404884f10e3e00140e881e107fa13cc2778743003203ec0ae874d02620d2207dc1f9031d01ae069806a813703ec04d8bd32a61010602091bc83bf406c80e83a1203d0766882865922c5036e07d809b2a62037c3da98ee813f1b6cb09406b89de0244278809f09e615340f881d905b6077404e81870e8600140e3879f0f461e041248465261e19442468489085a0aac30986c500d6168415283cb053a0b6c0e3879f0f021e749f087a303be036c7e141dfaaa21ec400880c71df9036e7df8fb91f660894b55406b85b6077cb29812b041228a419a806b063e15a406d4249813a061c0af83c904920f3402b88e10476215c2f286ad09a212cc25d8a7f042e0cf21e6c0bf010b021442b85e50d8a192c2d786ad17a909260c3824907910c7e32c85691de909260ee80050492594c18f4249830e2a3c04282db03ba071c3cf878102be0014bc18a7d07de09241e689a104061ab498284d10bf612cc25d82a506790f3616d8fab0256099451443c983ba001419982db03ba071c3cf8781151e02142f286ad17aa04ac1e4433385b6071c3d18013001e0ccc1e696531f56036c1f598f4879b0b6cbc18a7d07de09241e4803d04c90766048809f0a9a07c40ae82c5030e1d0c27881d9261e194424684890556184c2d082a506960f2e54780850bca1ab426884b3079a50da1a5d01b2c2a3e420ecc18702ba0b140028a8f010a215c0ec864b30350cf615b82bd067a50da162c2c5040107660ae81d90696179457d86ad079e125424d8bd522863c64811913d0ef63e621a5d33d069615aa14ec04d05390c7e1d3831f07963f4a1a5c6592f260be20f8c54d013e0d2c3a181f087db431432c90c283e3606438f8005031e0dcc85e81dd03e20ede15b96ba869760642a6809f01221c7c00281e10696561415583ef15f60edc276434b8696063a1e7c1d9076f125422092cf159d0d4e57e849504390d2e3a1800507060dca1a4d64d0f2e045480842c5a28a4cf41a482c4866f178c2ed8241301107668808ae32225027e0ec809e85571944246829f891210b41f6409f90920b1cbb582370ca6027c15541d981220762132c0f7038e1e843d1876113161eb2124c04d053d08d6074839107463d0210ecb2d16522c9c5178b2283c7238c46888e9119a28bc46f41e1a2863c648a0913f1082424a0efc3c3091210da0ecc733020a5bb437e8849048a5bac3a1807103b102462a1809083bb03d410e409181220f3c05d80bd098e104c26284f1000a07740ad81e100e21bf4397967483bb02449b781df079e116422880bb08aa02f41eb8071098e104c26284f10dfa001427981e32b0a4bac2ed823500a60d2c19b8249037a05a40ee8036846b5614975874328f207041eb958526de0f3c05d8455078208d40c7977911660994aff8171006e23dc474975b11bd09960c780bb00e21bf4c248031024609941a9439181ee27a211ac71f000a0d840c3823506e60bac85e84d3286e10bc30d85c30f4d0926b08953083bf150c0ef4201876e3e720efc091079e02ec05e84c708261314278800526de13cc0f181df03c30ce453b86c7064201dc55841df81220f5c2788005098a131c9b781e32b0a176c975874309e60f3c22c84510176115405e807108261bf400c82012e8e07040de808f02d200dc1a581dd83be09240ee859b1761077e03886fd03c2)))) (q (q (ReplayFast.packedGroup 6 0x14d4a98818f0012510c002806b03f253c41db80d686a715140c6434b827a051c82d431f863e484a1a4c6370c7a2bba0e8c87b03a10cf607a85a2866b04fc0a5905a8667422c827865920f90c7e8cd859123f507762fd988682bb07740ae42c9a40a46bc91e907d05923d8a064c0eb01910b2607582c8808301042a2818e85f31a7c38c42f185324bfa005c45300150b76004957e84cb0994163428b83824b0a132d4f106e507ae7538edb0cb23b42023c2f91f99010616e84f10a82002403885450a6a14e427984ef05e21aa4a20886303de2f54b6e85fb29060a2c002818d27464eac08285d5008e3eac10f8041002600540e0831f04ca07acb4f431f8fb21da4552428b85164bfc14c802f0e761a1cc4642f185ba1514002818d01a607e216ec4f100120b7435494410a8a01c42a080090a6a14e42778bd503de520cb6e818d2a620704178900f0226422a17cd00f0cb2400a16ec00500120b72178c5db05b607740e09551201d0bbe959920d0cb24b0a175d8e924250ba615b96ca85cb1e5c84542dda9ba0dca16dd31f22150b2e21293c48593050406442c58352592215dc09d017d02b621580ac854b4be4a29965307750a5ea4383d729050a0e14b969a84df0e6c87c426ba66a213c179426983964cd200ac04d0029096e32987330ca2608a124c4c1057d08de8e289a9073e489a11ac39f074e3aaa0f7c15503dd02a6975898c80cb09140324019803202a2100c4bb09824dbcc4441f1888649320f7c6fd02721b1cac741eb81d23d820e9ca7f03a5004e16d801283d310341f741e38daa199c36b41e181223182087c10f07360e9c89b410fa3c60e7488340ff821e59f407f41dfaf722e02004c55100110756128836713b5074e35698f9006d0606b3482f1030105ae32982a482630e0ca7a40db857a0adc5b44091b14a170c63d4009800a024400486e3061205549d386fd09de150cab1969906720c0436383052ef24b1cbc1823f2c86182c30283ef03ca16dcb7580db2c92038427281c103d60adc09840dba58e182402a813701b605ac0adc18d013606fa06dc03714fe0efa048c5430121006600c92230732485a048c00500120244399815501b504a6af0851b074e0e7c911409181220014094965301f6263418c412980e200240aa84c7059204a41eb83d102b6063406981d282b7015437e816b0d8e2ac42db41298122001426384c50dfa1b1c256411bae9a483a048c0910e6600240aa800501b71d0caca811b031e57d41b94091812213c4ac280db0bb61ab413541218b86314a06dc091131a1d0432986090c1617ec07d96eb2b0a13c400480050a9a1d0c22d8ceb058e07540af964902da0dcc09080db286e54040ad4121825204820ead919031d056e0ad81de82632bcc5f78be917e228bc5f540918e86024206dc1ef2211024600484f101b65614098809110ae176c97c8a8f050205b40c680d3037d03fe22580fe812304c4b988131000a002427880db2b0a131c975854d03aa0a040c781a704d2161c0ef8129012245620efd217003244920eac4f10012001406d8131098e5de40ea412982524e441b297da824304a409081df112a2234421930b2f562714b7f8c3c83bf506cb208c7e83ab5614163837304d2161c0ad9501286e04a488483a32391056e163815b2252486c1d391d482b7196487c9683239904c60048071098e05541644129999a35646a4412197de170c5fa40db80e2131c0aa847a812308d400c917d1fa648cc91d81450be1002600284f1001202440ad823f0671033601680da8123002400281292ca60c5a036c41b26f50116a2c841b066d00262a180088083078c0f8929707ea4a1a00cc39d0746492200ac0510505004e0988f7102823e4a007c1ef073e0e9c9154009801204a400284f10032003c0ad9563274e1b1cbbc92c72c8617ec30498230a9a11841db8236801f13142638071032a1b1ca6c82ca801304a400a80190a9a048422e81e1049213c4ac285db09ca00140ea825b001205b44c6800f2c860d4a004c01908ba13c4ac285db000a06f4022800903822bec76792b1088e4a1a004c5db0122096c0098008802b00642a6812103c2092427881292b0a176c00282c5002a0334022804105de0b72022c5db00d9010612d804505ca01045018eb0808b096c2028659008a17d427d41d58bb60752090c1e1049213c409495850bb613bc2a68019098e4bac09041d980e2598ca4440cd827e052c735903320a641644389050815344c48898395224901b620880a900da4722048c1d9012101168de80451d2901b6208850c8027004c1fe84970936033403683ec83b304fc0a5903f0cb24162004c009008201140f48e9480130e9c12d8009078903362048e98802b08040669145002a0aec8ac4015a67a077c17c81d90cb2013413783d5002a3a22165c74306e5003e00783a70595096e07a825a8403096c07c80f11d01075610081d50cb20ba4889403f807a00fc01d8e5283ab44240ea8fa4857f00bcbb842bba24a44fc740887121c1033699e825b019a43da155c489081a0aaa124c1290d5a0924135c58d131a5af2124c019031a0aec3a184ef0252561497c86ad0aca13c437e84c507a24bac162926702ea05c41a8834f0d2a1cac12482bf0bc64da430a807703ca2a1c21b424989de153435682eb0243092409082c30582) (ReplayFast.packedGroup 6 0x496c91c83a322ad02a6439865c814f0adc15e8b6e814b03dc0748f5e81471aec390939b09c1006e11e801a813b2164b4540418882111473e8ead073a3aea01fc6190c3e201a00dc26b04050056020929280170b7400a801b0012002c04e803f0a9e11544c6807128861cf40ae82c50d62028a01fc09d0012002ca4e803f01ae00540aa86fd1c260294aca811d0d8e02a2052c009001654fa051c83500d5027600d8009013a105c22f87c6813b0024005855b002a015400d800b0012560cacb953f060a00cc015818904d2117c004800b293a07a4a98819e807f00540aa800900161bf435f94c92892565430296b6802b029c00d803f002a002400580a50ab6113c22b82c7288e0a44a87403f814e0024005801b09e2005401f949d09ca07a405280d70146124c22a84392a6202fc0c39427013a260c9df83b701e23f3205fd49d2bf202fc15e8166817f2b4456b8acf10222b4a052c0090016006c00a80bf014a105c25840f18c4647ec4b3904e814b0054051c00901490056004957f0146153c004800b293a1bf400a952d1c2654fc36382ff01531ce42db9756802b028c01f801b0a9e060c004800b293a13c406b8015293a4d6c054893a8147006c081800901e2028c12193888147002422f80090036056401f800b293a03c4a96854f008e07a4a988193014613c400281670672196407c821f05c903c62a780090016055c078949d024a59ca078c009001600fc00d8157293a07a407881892dda0bcc2a7819f95fa05ae50894713211055e00d800b0012055c2a7949d01a60aaa0abc03f0036040c0ac81830a9e13c4a988009001652740f486fd002a106cc9488e102ae194c0b586032da5005600d803f2a620024005949d03d2011c0c98865022a059c00a8659045e491a0abc167033e0b2200ac03d002a028c1a5819302ae1274b26409da4da3d248958fe520ce49ac92b809d01d2292a0c9c0a31ec64a6483e92b7240a03ac525415794225d44065c0ed01f23cf205fc1070ab5006e00580090dfa006c05f803f2b2e1b1c08e87390c0a16dc0ee40bf803602fc00580090ab6129c01f84af09e2527406b818d28a24de406540bf8012002c00d80bf2aa50496ca482aa81e30bc4a2392fe814f0024005954c8037006c01f8009001600140ca818d014e510435495a906de1a1c124988c814f065441a8372814b002c2ad401b85ba002422f801a810b03c4079920480370024005949d03d2006c278854f007e00140c9964925520214036952d13ee23d40ef408583d60bbc0d78a11088a2c8200dc4f10a9e00fc004800b293a01c4002801b09de4db4052944110c61aa4ad485fb03de0b1c4c6873f05324bac155828b035e28440f08084814b006c0048005030a0992042cf6f2d4e3b6a00dc00b09e2061400280710a9e00fc004949d0dfa006c20d85e310ae176c11d86ad03de02149ad865105561a24343898d024a4bac2bc8487014a029c3098156810b00fc004800b293a07a42de816680370614038854f007e0024005949d010a4d6c32882ab0cfa1a24343898d00a607bc092801b25d6033c24386012cc62a1c0fa8586810b002443d803f29f60024005949d03d2153c023818510ca04540028071039607bca9f8305098e02120e5c2ef03d606bc5088445188d07261c495cd0e7e1a24a6d41af814641f4768900325324adc4df8f6282bb1bf40aa815c833f28443b1415dab1e5652082c61b2d9a63ea072c33d033d02fe2a7954e813b10041fd9284810b021450d923d20064a6494481472b25021650d8a11188d01062388f5c807f002c0049582807309c42219188802711142208e7c8017002401f81d10012010427880e50836151401f81ab001610e406b86c5030e02f400285350a8213cc14b82a5016223840ec95bf2042087c1f483b10b1605740098fab053a27dc04297bf00720722042d12b0626442a005c041007e0274bb584f100120104072841b0a8a00fc04e80bf030e215c29a889b010a0c0c00540ff839662e2072c0ff26f2002427784f30a82151429c8041007e13c40d580e5020a0974bc180ca81ff15042a28041007e02740d5976b001203960ae82db008e59f419940cb83823dbc8b5908b201e03a4b3e403f808200fc0d780090a6a03fa01fc03f09e2010400485390196035c2a2889b032a0d342a080d70d8a192c2b386fd08ba039413681d881cb1174317857d085232fa065c541001213c401f84390a7203942a2845d0a6a521c2d380cb0146070495c8edb1ede17f495340e5a6f200fe2788041007e14c429a8539057e59fc07298a303a6076620d96dc83a7010427885410a6214d429c803f057e0394c5180092cfe169c15f86ab09ca13bc1ec8a1b043a2bf207fc87b28c5039601f854503f100fe2a2853509e2150402081ab001205d40ca817106de0d341a7835106d6226c0f48157007e5b8c6e880e52ac60b6c24780fe82af106c2f196dd00da01dc11d81e503a500fe2a284f10a8214d4004889b03d214e4298804103562bec50d8413098a5d9c01f969926da123c1a9403f8a8a14e457d83911436104c99880cb0dfa16dc26387370ade076430a80130b06071c01f879f02ae1e04095820887233a2c8b2844522b50d4e8278335ac2a3f320fcc0051425055e00a80a3066a055cb4f40d78836178c12096b08083010429c854506a6)) (q (ReplayFast.packedGroup 6 0xd9ea2b84a700f607bcb09845d078219c4578836715e61a642088895109a15c4576467196ee00145b4466b86f62b1a114c42f01b208a2332c52515fd198e5a1852516990c4e36186b10cae0c4a270cb3b09c22cec0fa852516610e160b6838481a30344be74593885e29322bdd35f0b4911ee23d857b0b2513860fa8b3280e301c427043cd80e20f321a6c0710699195e0389684855301c4154465380e224ba325c0711761190e03896d28c8301c4494448180e21202319c0712ac9188e038887c8c2b01c465f40ab80e202aa308c07113dd0a6e038829a824701c4091460f80e259da2dbc0710b6d1816038934889374e34441837509350f4603895e283fb0f440fe45fd85ae0c72268c4d10beb1ad431b985c8be344bc4e245df95a214a4567440f881e4b4a2e5c0710dba24a2108c5250421131e32384c6857f191c15f451b8c8e146a159c36505650b2625e82c88b930d94c22428986c60a2211dc6870475140e28c87cb2762199c2108671305e140a152d45505490f961fb83e48073111401c427786ca09da12dc73104b5011635380448b8b14a42928a0e87a7540462143b7876e5f4a1e7ca7f09990e6e1e98a7486370f3c18d4397a8861aa4a20948082830e6c1cb81412229133e53f84ce8b7b1accae286d28b7716ec0a2814d200916ee8ae81491f49133e1eb86ad099d168e2d09922846b08d474a459f8f0e2d8200ac01508d611bc7aa41ada2061b348844147835a26240a3439b829a0e6a0a3d115028e052c7cf459b8b72170c61040db81b65f422cbc4bb0999164e93084d920c516367b38b608b1701dc03a833911cd161e1bd84ed25b6609a286c2c70a1910c634984b307c21af4410938308610df612886f92f4d0afe1be82bf3129160e37a8647049a4d822bdc4d509b641822b3c1a10acd084625a821087e30ef41f845778aee149c2928cfc8aef340c2948d1a84f3228c3e2827887eb12d41fa40a18142423a2b7cc110a4a149c607456b855e2ef22b3c19d09191596c1988a70fe20dec1d684ed056e2e3228dc37b304e4d44a01450d86f66432284c5630c86018a1f3c24d00c50a8e36497f92cba0f9c15144fb855e093413a449187c2124227acb9b271510de1f08895086e224a276c37b25c913ae278855689c31a8c53f95da8563170c40342798c3e0ac4126827889a7094412a8b7688b30e2cbd9442b8c12184c1c584592e660e2cb89842a89a351dcbde44c9ab721984057841d314d11661c584590855131e12a837d2a5d1306aa7845d25d65132174c25506ee0ba2257c6990d9d12b635986bb196510be364842e89571ad424e44a9894e156a24ec6370b7216542c9820507b619fa24dc2052a6d10be251850887db4b2421794e4868b20e4ae983ec85675bbc1bc82b3113a4d5c1a24491849e0a1ca65448f8fc60a5a23dd25324a2135c82e445983ee5c4a10bc64f042e16ba229d38b1949114615e826a88971af4a9b8597268110de2ff882108610d161a2979e885b18bc2164431afe2093a13bc37704ed0a7e1be829e885b0f5c216442f825a53fa216c6ad2e590f3eba7832082f70e0416f817b079e1b0c9f2442b886a10cc3728036885318743394413892a63220eec3e103b91046a0d870b0c52201a204c5b90b390d1e1be9857068d100637f84bb13bd0fd6211943c87db0de454093c287d71d5c44b8a5287d325f492542db85b62a7214fd82725e20d1a118c3cf0d22183a114c29f27b107960f2823122fe08a48e442db85b648641d391d287ab00f4a56888087a70894117919a83b7076c4f240eb845e03ac51643cf8d46576c132c2df079d08c61188264879f2a5c1af43c3b15e4ea20fdc23f03f502861e1839f01410f0e85383a7216d097e53b83c2815b097c05643cd8d860d321e5c41511c10f26c1f91c322660e9c8ef43a5886200bcb5042db874a0e8c8e3426f85b6447c137910c878b170c4f043bfa7c6544a1cdc14307350eee1dc8abc8737053c80e4397829604fc82b4391a576421c26c92a086a312d421195ee869f1a1c264431784360c5a1a6c6b12b5d05060a09028869700349e142118c720844285433d865e535499b93da86270b5c19794d50d86615217fc37916350bf630d863931f90bc631498fc85df227c172d2ef111e278a16ec6810d0e1b9a16dc2db072e0e5487b42dba21e0e8487d42c98d4652c2162c69d2bd908de2bb880681bf26a411b9116805b00b4b8980de857f1c9cb6042ab80a6016424442a3843200da14ec4211aa50a661bb8af0852f0ddcc4a42918e961c3444693c725b22212145c37906f6300a136c6192b9d09ae30d96cd14a509a6c4d8b6684cb08b41198a7d05fa45ba12ec0e9038d09260798a02847b18e43e9423b8d2625e20e9c14503a5072629c81c8835b05140d6417d8dee05f210ec6210f4d082612282cc840f1d1c98841738c3e05ca0fcc61d0f2907d629387e483df14d4bc041318d8e04c20f2c22f07d5078607a820683bf1a9ca5d41dd8c82208a0ecc0ef11d9074e0778d1283a327142d98cc48397123c25541afa0e642242c8903a833f03dcaa84193af6e50b4289416781e61df20aec6ad2b3505661c584f482af043c8e39229073e4462092c551031904768ed9373105d004e009896281e317ec30182a28027004c48840d781ae03dc07a920081af441c07c9156817f) (q (ReplayFast.packedGroup 6 0x4d9c27080390696003444f85bd09721a6c674880d1a7100e667a8d4d2b4a355a00cc4f100262d8428787430aa2150c2728bbd17c200e40bb9879100e2f1c34d84b50a4a006201cc37117190066b798ba5084200645ce837929ce20c40c74019b056604416388b70cd60b6c19185bc8027143c3a185430a9a13c42728005008a004c5bf836f25aa61e45c986030c0217ec4b7880706de18e400c848707b600e4b7e837525ed00e65e480a9177d00661b7982b05be177c1ae950502be2f245df84c11769004e02280050a1e1d0c2a885430a9a13cc278804d188a0af4002836f12de5bcc96a98790c06315c0098c65092a00649bb84e0803348049d380be802718042fd9367090e034c2e78191002623546eb93a7274600647548041007207c2026c045000a143c2a1854d09e2139402683db00f60dbc4b796f325aa61e42fd86010146121c35d8217114260ccc2c981117d9085e41f86bb0c7205fcaec8c7118b631345cd941680f701341ed8045000a143c2a1854d09e21394256821726de028c03d82291146210c3db85b126f2310461b874f187908a6c2c845280f75bcc1b0936f28f224ecbac82cb045201ec0578278842f13c402284ad009a0f6c31c82bd000a143c3a185430a9a139410b930f0912028c11488a30f8a210c6208671186a30ec61e842128fa05dc1b082a8845360ccc2c8bfd01b22c5210bc005187230dc27a8c34809b0114002850f0a86153435484ef09e21394026936f11e651840bc8bd5187230dc61a8529092a4a52026c639057a187c00280a30d7602a410b8c3b06de25bcb798c71009a312a10bccbb30562d3a054c6bb282e149425a934e8147028c659982b1689028e31c82bd0c3e00143598c3906de25bcb798c671892013634d85c32dfa0e241ca95ce808b001428785510a86153435484ef09e213942f9804506f218e405483630c3e0af4128828903f258fcadc87eb00761efc433809707520eb413a87b70cc208ac077814b01661db43b98a572cd6207402697df08ce108c0518a3481532e3c31c83790d665bf42d28807170e2e1445188a102ee18b429284b526a617fc410836109be137409683db1592085c5c1842330e20d145c5815f149a02a40dd4217891208a4054c0c105d22da2022c0050a1e1d0c5c984f10a1e15342a187430be6011400284e50152325410b8887190631bc35b95d8842f325412882bd06c61f14b9c80af05961942054c4f10a1e15342a187430be6011400284ef28ae02a464a82bd0c3e31e410b87e3108605ccbb08bf9191610bc586421798ae108412883630df2181c1148bf90c7a0ddcbfa972a815316c428b9653192a16e4ab68c8a808b00143548b9306c6187c15e82510d1a1a1c25e84c52cfe116c316972d008a602ca2d821703ce16c44fc80a904e9116e0028b9304a20d8c37c8c950ca2320c318845b0ac2170c20e8c650c765caa346c00517261a3464a82bd000a331c1e08c832ff65d6a328c65119051a36128861f0df200140ae8c7918de315c6328421092a524c291863b1c725ca22f9c0050a1e1d0c2a1936f09765ea4303450f8d5213c4272944128861aac38c871706c20dbc30086170be64c24987850f292a14843468607162e3114a82817e8d1b2c6c5b2868186f231445c6983718bd17ce35487170e320dbc1b086ab2886510427885f3319e185c3408c3f0d17324414ec37918a231cc5c6829d0842094464284c72a5e2fcc21788ea8d031394340868b02fe19441bc96fc8ca31394328468b8ce205fa340cc3d0d12201a2f9c5f30d022c1a344cc4d03f2320a340c60715f119c661a8c3b188a1bac61c465198ae2e4c63786b70711181e57d8ac903f22c322f9c00b160d0e262e182bd2bb20e2444385f32bcd1306211821083bf26bc0f381de87135764b93888686cf17ec31687152f9a62e2154c61f0cc2077c22298b28347032c07996131d4d06660cc853700f6510c57a81990a6e068ca2b930f0c0d06660cc807b09520734b0982a88347066403d86510a6a07bc39f84a90346584a0ccc07b06ce510c0cc8c2f000a2fda1b3c4a70a6a570c2604199894e5dd430b958700f60b1c1b39457261e19c41c4852109524d9c0e6819915d62bc415e920d09fa42d21c4c68106d20e22340c68118610e261c48c03183e308c60e8bf32836519c446815f30e50e2631c80052c0263dc5f5407b80f60e24345868915e91a2e1b38c0700421d221c4c36728ae4c3ca3792cd0e860f044308c0318122ff45fd852517fe25cc602407ba8ae4c3c1c4807b0d12181e3038ac68d13129c339c537039a13aa303caeb15e20da43148aed15ee2ba434e8672884b148427543898e060d9ca2b84a7084a1d2429a81ef19960e24381874925d61b1429a95850c0e0dd45638af1001600142ab9601038a1a0e1b4949b057a4eda303c5350ca2068c96585570012300a1c4c1ef0a6a19441b384a7013e1174b0981cd0aae0024601838902da60c2154d457094e109449d848d26ce4ca4303860b05525d5a2cdc59b327230a42e18c2a86cf0d9ca218743094e0b2c057979716d22fe41448bf28ce718e435d85252bd90d9e1b386db0ce5166e612859b184519ce25383670a6e07342ad84eb0e910d9e1b38af5158e129c1659443015e1d0c57b828915e10d9e57883670ce62bda340c00517f119ce31c82f1158d) (ReplayFast.packedGroup 6 0x9d475380f70ab6544c79e82b50f4a10e406940b3809e481c033c5452422153c9028335209e483402a8197216a13f47e6811500ce57ac01884c3066a413c08f9205241a38540598ea703122c04358863313d5019e0ce8f3d0196026423795f1018d013e7e684e5066a413c0ff8153009e442c2ac82a92aa204540f9404f83fe139419a904f00aa013c908855513ba484c203810b241a0cd48278197216a550408a84fd2c661dfc26a879323f6102c033819d04e1019e0a995eb00660c2c12f404f866a413c0ff803d1c2a15240d08641240a100c10e90b52a8204543bf8781066e1ebc75383052bd600c4184919b009e019cb26993f0442484c4f2917a80cf466c70a80670346032c13f80f12a620694502820d090245ec0ed831e843b0cd482781a10f8207fe09584e5066a413c3c0879f03fe442c2ac82a9038d07fe8e5821d1d4e1e2441687f324261e143d58335209e054408181ff05f6106454c88e1043e09048cd917b009e58a4b10856d23e211542ea42fb83fe0cd482791cb043a3a9c3c4882d0fe6484c3c28803007a139470a92050aaa100c0d081972bd642d401982fb061a1f441cd8a09061e15fc18a860485f70cd482781a1241a54c40d2846523f6127c02887fd07aa10e48f89657141107fe8e5821d1d4e040c19a904f02a248343c4882d0fe6484c3f4877f0f5e1e4c2728197216a045417d92050aaa032c0d281a12c2647ecaf5818904fe1ff4018831123e207fc1e5917b140a466a17dd20d0a92484427e82fb0872034c138ca9f1e7908763c4882d0fe61e043cf87e90f0a1eac3b78335209e0cdc10e806901de039c274910b1e7a15240ce83a5242213548fd421da426106490680af066a413c0e3910b02a215240858a99067a23849088241216a466c27e917b05f6583428e9629088e09c410e433d883205440858a9911c209048cd917b2a06061447a43378f0a1dbc272920d066a413c902855d0aaa11140a8870903e50c4e07780e91d4e034c79e4307aab65aca059c085012a1114a9980b285b7136425042d385a603a479e81a706a50b4e20b8335209e0c140d391e71e7a0b4c3ce93e10612466cb2a828701263a9c083807d043e0312169c1c7059705147e642b587ee0ff48fd962323e10aa607b80ef01d248147538f2f1e79091e3e887850bc1091621c8245048e472c0a58fcd2df21e043cf80d31d4e03bc0e342a3929a3c1214ec00516c10a5e38f827f0e92143214ac0f72fd509e67fa8e611ffe653c7794275888a3d3a062d3e10f5e36f4062422992a60c9c1d542178c520064b7d827482b307e40ac4201a6164b641b2852731bd07c61b28255089a19a433689c1091d077e1a0850a83b3187c15e81918f8a210c0ef41718c3a5e72097c0e901ee11d2090c637081102fe01c86bb017e04bc0b891db114625bc1b78843000a2e04626843d02421eda0b8c12f017e00e4628896f19d2158435d89f511123394292836f0e4a228437a84b5087a2d8434d8879059e227c25c891d103e185c0af817502e2278428585b10b6a33741518cec825f03340978371017e00e435d86fb0322076410b90ed12b6180430b81f104021c920f8cba504a20d8c67488a1113e4bbca54834302be0b3c17b85150a261b4434381f116c1085e0ec812f06e202fc01c86bb19ca149439288a31142227c42692ef21da256c30b8ce9174a0d8c12883430cda0b3c2b986d103ce53545b042018a42144c0b78b2a83e30cf418941d9825e1aac3a390ed12b62d8467480130b6a55cc9e7836719d906460668005025f02fc01c86bb18a2476c4518843025e00e405f8c510d76476c45387f1113e4bbc45188430f8a25d45c081598c72187c1b1825105120af4a5489af075219841d6822b080a052c0ec412f8f6e2e02066cc35000a327a05fc37906f602fc0668371186903361bc837b017e2c3c01c80cd02be05bc64c852530e6219c21e81771942327c64d85c30c721a6c30c97d52a3503361bc837b017e2c3c0e6818e817f0dbc9e8981115c9028e34c86b32ba100e601c8c4880f74bbc4478485052d0116005931280831d1429c94c88073001467040198c521c2a009c50f0e86004c01c8371192200e41b8836f09e2004c28785510a8615342778041008a006461f404586e21aa49bc945528a60f5c216833717aa1824c0f4019802600e41b88361003231443158681261e0a74583404196c21acc1b8836f06c2139463e869b008230fc1bc8c7318d212d4292867b0e4a0b4c45088a7104220fc3f893c90da6245cb0a812f1ffe3e8c3c7880480831aa41004039803213c4009850f0e8615442a1854d09ca5bcc96a98790c2e010401c8c3f06c6011201cc4f109de1bec287854d0a8615443a1801300325bcc0bb987925aa17ec300861709ca010401c8b61031e0b5ca93806f266a065455698b902be00d4066864b2db60c8c0698159266e26349b38295051616ac2bb834b001a227c2de92ef0d3652a4660403996c2334c1b1804505ae549c0379335032a62e401a864b2db60c8c06981e7266e263414a85ab007101163458b0680834b54301987902ee5bccc15981105be0b1c1ae8041008a01363318b64808b0b6caf99563057622aa020d2d50c060b7c1ae815f25ee0dd4c08982b0bf661e40bb96f316c21aa437d94af032a0ad419183070c1e034c0f397cd0966))))) (q (q (q (ReplayFast.packedGroup 6 0x41dc781846d20e101760028986802b0054c6e805d014b2a6c002899280bb014c02c8489002a09e403a807300ee01e43a280b1014a097c02e8557039a23942dc88e880bb014c02c8489002a09e403a807300ee01e43a280b1014a097c1389295080a3d5c0768057234e089c02e80490aa2002c8a688b5027e5a7a052c07500e601dc00a80790e8a02c40298059091209e402e80a508e211bc122811700b2148c26b81bb2521029603a807300ee005403c87450162014c02c848904f20174052846b035e148c26b8f530377002c47282cb14c106be02980590912005413c807500e601dc03c8745016202942358f59022f290c2dc8a48814b016402b8053048a3cac2c88f5080bb016402b805300aa06bc02e847108d63c0202ec05900a60154837846f1dfd005610e805d03760aa400a8a550a4e1d4c01c80a51292155c27584e514921a64359989f1142227c41f888f0da61b3c2d89379147a0e8ca0d40a5839a234200ac21d00ba06ec15484230dee016402b805300aa148c25a82a3002a146415a864527161aec44f84b92bee045c05285511eca13647ab8e2f234e083404c847b0e0a1c1c1b2836910ee4b840eb82d5050a0962052c05300b201541518949014a58d215acab3000a26b20ddc2a9158a149c211805300aa293c9c584b5113e23bc25c81cd30f6142a02ec21d00ba29b4c3688ee80bb0aa402e8a71146e14a446c805300aa07340dd815f02da17244de405d855201d4039807700f20b2c02e888d25b223c49c588d080bb23cc0bc82d300ba13c49b782b5140e633455f42b591e60b4c165805900a6122434282b485a712ec9b7802900f252ca165c05300aa0734c4c42b582be05e42e4805c8553014c02c848904f3288413bc00512f509c602b80530b223cb423691aa84bf016402992a31ed611b495a42578d82128a122c05900a64a5c2388f6081f7009c014807906e2256c08580fb2a4d088647f82bd132d08763a387430026014c02c848900ea01cc03b80790aae073410e868511e1087646888e500a6016424488cd00e60164029805500ee01e400a8f650546136494a8495041a05dc2f292a30cb20b348fb420d80b24a540298f570286062413c8ec702260c1a105c32f0bf907fe32282f083e744bc5824015802a4aba0edc2c716fa005a0ecc56b1839072ea9c936c83930d942ba83a90cda1bc43f641b78d36001464041b38b3e068e1638016833b12749c1886b01b20674bb0824b31b106762b186370b72127442a938325c221ac20e936283272cf462a4183934e0d944b8417fa26a060c75e404f809e054c649817f10c5054e0278153192a633c584415383262fd438181531882013c1b2837916120e2c1b9924a8327054c62089c9171d054e027817f0326054c64a8b8f161205b41c094eb052e2fd20c9c36f0e3505960b681c882b30f8493a404f9612056402793d1188105660278c4106de1d240a9d73d161105263f188a32a2d013e0278c9302a605246294153809e324c3a18c9502b22d82027c3650326059463a8b09039a013c64a815318a610843a98627098e3184bc58bf4809f2c240e6816518ea26644ce853916c200242ab8493033a314c28c94df04ee22545fa880931de013c224419382be064c29085c9192a14e4584419382be059463a8b0903262d840e680090aae0674629851907c65eb20cec4930c36059463a86f7094e2e3c6308251057a108c31d81050cc219a4b94419382ca31d464a8153056614646294165b0da2c22027c3c1009d05660fc8b8e82a71c7c3a48149971e05fc3a18b61192a049c4308c40824f18e430f82bd04a258fc1b1828910ce1322085d6f302ee0f62080c22f04661972078c24d03b10376041945081974bc405dc63906f205642af40b38a12095a056c0bb0159019e2108210809f19f41a7402d9dee0154b0a8f06805715b452f8126803b100cac64017802e007490381491f99007600b80670596442a00bc335209e013c90380b32216005c85a81ab0ab600740d482d30395007619a904f009e481c00b96492169005e059910b066a413c0279207241a032c2a0921109fa005c06e8f3d003a06cc8f3802d0056071c3ce87930f7605941bc852c805b0074059910b002e03740168f3c8057442c2538312803b013c9038335209e055406580b322161504908801701ba3cf400e821f0202483427e815f0056064c253847d11a6235c59291fb048a484c1fd83132d3d037607483bf04b9005e906804f240e032c2a0921109fa02cc8858335209e119400b802b1e7a026412e879d0f26565c08881628057040406e802b2b2d005e2328017005b0cd4827804f240e02cc0af80cb0a82484490684fd01e2055400e81010366015470a813702160c04184830b123208fc2d6831f005a02742db96eb05d634da085c0b3039503c60d9967f005e58944b681ca802f1194906804f240e032c2a0921109fa057c059910b066a413c79e81bf01320974238879d23f61e4c3d781e902c6163c1878305002e466c1cd820a819702cc885804f240e483419a904f240a156c07b827532823a9c3ce879f0f464f843de88030196119407881b7036a479c79e8a171d6a59fca43827f050e00d41d891f1233611042b483fd078e168c25285c7242503c62328155027254c4019967f142d032e059910b241a4814ca0879d27c2) (ReplayFast.packedGroup 6 0x23649e088ef0a322324253853e8093012402c853301490166024815f005a016446c853702da283c4de8a3706f25ff40dd4059802a01242a0854700b2005402485470a6e06c40b6802d02f600b41bc927c814b14840af802d02f2231c1bc80a50e4e229cc6888e4814b52a445c4055a61e28da024c0150092071406480550336153c2a98059814a234202ac05900a601540bf8fe924f641ac9378f4b0126039c089813d09b611c4a8e80c6819301240c2802d019205bc0b683750e3e016402b837b06f2050c4de867f02f726dcb4689ba81930dec1bc88bd2d7e231a024c02d00e6015c0298077009203241ba837b0c1a22f2064c049005a1c7c03a807300b2015c029805500ee01e40bd88d902f206bc1c992c9054e238c8d990831ed24a7c8b08591027e032495f8209241106be02c805524f641ac848926e82f701240af88d1005a141431c88e48093057c016974702de05b41ba8049137a26ec2828639139901260b7815f2e8e0dd40d7817b0e4e2264016804914da29841b28a5280934b8c024417b8e4e229c01681e10e8e078c0bd8a430b4a29220f1ca670b4a29820f0c0130ab106beba38375035e06eea548914835f00b40bd94a9121d05ee35d94a280930acc5274041802a153403a805700aa01dc3a380fb067255cc9e7831c805b0ad401680150a8e5de4039802d0092005402a85470aa61d143a198dd0926010412d981a80832394463834911de23a445e83650d320adc082402d805a01cc03b82cd10f6633c02088e4822f1b0c08b416b915a12c20acc05900ae00a403b8079317651041cb85fb08c60b72052c05900aa0e42016cab300e601dc1668939057a005a00ac015005a0294002812b80e601dc1668221002d02960528aaf0d56265a058c16d02f502960528a21055614dc47240a580a62acc02c816b0a4201fc5b0989f113e223c506892480ff1b0c08b8996805b0054016807f071e239203fc00b26260014462402d825600b4c6e805900fe23440ac88e280ff029446640498d8e0e0c024402d86ea00b403f86e91056162a03fc3750d7e0122020c8f7002d00b6c6e805900a601dc03c81af00821b2c2f1807f12ba25642dc802d254e4ae423688bd0db6251a03fc07731ba01e402086cb0bc6014c0dd807f005a0a1c05841bb86ee2732020c1af06ea06ec45e804112c906ee1bb837513a2532429c88c680ff637403f85b9143a06ec471407f86ea015c029807e837714f415541af86ea01cc02b805300ee18320a1c96b06f22502099d27908da49d2095c539039a156a08bc05700aa082a058c053005a016402b91a908da46ba052c5350555012616f93e4802b005405281af022e08345b081bb041a005402c8053009214dc24588ef21da265a024c20d1442087400a854300920c8c02b805505ae09ec18e4049814a005429081af133e228441f8117114617fc2c7854b00a601dc03c804910ea217c0f183dd0162053427488270f0204ac68e80e90bc63bd2058c245028613a4412878b026501260528015041a22d42a5854300b2014c2e085bf03c20124122961528450126024969f027e053405841e1814a005429081af133e229c3f888a3102618fc2a5854300ae014c0f080f701d211dc2c88f2a83c3014c0f083af06ea1ba4a5a424580aa25a4813421d932e08360dd8015014a06bc08b8521133e228c421820d0b7200143db88fe841b2ae4027895b125a575454141bb802a02940d781170e061c7c3a441178a42267c44f858f004a008c01380290d961d1c0018117155e06ec6a5820d14c214cc472420d8d96267c4508821114617fc409863f0d7201242118a4304a612d41f0824f2a7a02a42718479044e10140a180ed270106ee44784b90a4214bc5308a4327ea27d4a2a8a7b193a249208bc521133e228c421811703761edc49941bb8b6216cc54586a1037628040028a4f041a104c515420d80b2009c029807709165d020ddc5b32b562a2a08bc61b0a42267c45188430c7e045c32e80050441045e02c80530b6216cc08b8277091600140138077131e1a84ba041178a42045c2d985b1133e228c40983e10cbe00144c7937912ed06be0d78745056906be00a81af03762b1407d89ac83771d0c29c88ee835f029400a854b27aa1cd429a853911d201dc2c780790bc6239434c80590c6e16e40d788cd07c213448a7839d24e506beaf2890e814b029400a8521035e1d143a381bb041a287429b88e2841b016402b82570d8216bc2d6864d0b622884515894706f62d249b998d08377016402b8a3115521934a6341af814a005402c8057035e63740dd821d146106ee00a805900ae06ec1228a2715722d843268639041a16aa122c05900ae009401180270052091410e8d4a848b1484c2d88a31086009c03b8245145609642d885c3142a256c4b042598f6e2422122c05900ae0876326950c835f01640298a1d0a6a122c0d793d5154506be8768992814b029402c80572a1a005403b8521035e63743a4821d00f217940bb836100ea256c19c896f00ae01543278599063a0b3c4d68971057e24f210ec05900ae5e82106cb6100ee01e42d885e512de24b44e881d7ac7e219c3db41bbb1ba4f520d7d8dd00b2015c3a382570d8216b42d886e1056a015c02a88e7063a0dd416b93b91146210c4d38997169224f208bc00512fd02c602c805300aa)) (q (ReplayFast.packedGroup 6 0x69409c8f49006603b4122402b8056493c01e8031243a03f485f8fe524ca49a40a787fd031500ae01e81a10062487407e801b217e3f9408a92650056475caa08789105a05442a4925f01da1fcc7a4926d082a0192015cfe500b601a407580f91e92497c27b847f308d006e93280531d7203f485f8fe5022a00c490e814f00be495c02883f92c9a08bc115823123ae460c927802b0035017e07e90bf022a00f40818031243a053c0a881a5041a0c34b26821f046629bc936405380624874932814f01fa42fc01e81510342014c92b820d027200cc0888fe52aaa497c0b38443249e0884118964c80a700c490e9265029e0fe401d805100a61f443c280fd217e555c7f2405381fa42fc04a8031243a00f40a8822f046608c48eb926d00be014c92f40318612468c182924b00623d2407e90bf050e00f40d5814d1fca03143bf95410a8a49920d5c0ed0317152492f414d807a068471486410d620544113926d0b9659ba07ec197007900c601e81a101fa38a432086b1032e42fcaf5803113023f94184827f2346151493295410efe1ebc50281fb2305017e1d9924e807b44ac1239257007a30b418290bf2496017c12c8f49029a05560a28fe4829b22ec143821c80bf44ac01e8c2d217e0c14925824724ae095c932814d038e1e749f0805f1e920264b2a821c80bf120c0da9531031500f612392572256095c90e814b02aa499410681ab090606d4b1183a52a62493c92f8eb9007a017c12441ab848e495c0aa9265041a44ac12b830d00790556895921d0296091c92b825702aa06ac12790bf038e1e743d093e104b20c347a480992a2611940f4967f006624c492596550a82468c92f85a114ae49b212cc40d036a58ac0199596848f091c0d590bf1fca045489582572aa1091e93283f92256014412b8fe5007a30b4be090be807b3f9401e9264846348741158230807b44ac01e814d048e487411291a3061e0fa2118c2312305095e07b80ef01d2497c75c8f2f1e91093e01e8fe4841b100c1068245aaaa497a118d21d044a08cc8d1895f24d90886028830d2c46495a10ec309234508361fc83ff24ae0ed4927416782ce555a0fec03503f9082e3058642841318e431d8d1883c71624439817283c320fc41e86b131021a4c36841dd8b66077209fd69f029a04fc9e441d793be44bc964842f081d06ee1bc825106c661020d8c14b0ee106bea4384ca833744bc3649799062e10bcbc8979b0c0a04e20c1c5c30b3902761c1809d07a106063328b0082ff001461b417b899a2654265416b8b6a16e466041538d320a740a94159857a068a0a1cbe5000a300a09ec30305e50246048804e82570b5c35896970cad03c61b080f0824f18e40eb407b86ca01ea08bc6c72ef9042e30d869930e20f8442a938309a2223c43598fb07425d8207fc66d0cce0d8cadb40fb89e60092073c6c10851033e15b8016802b00543b240c9802a133a052c015079d01c600a8070813b0054132408f802a08c203fc015013901e600a80fe80ef00540674075802a1d52039c015115d019e00a888880bb00545584059802a2a9a02bc0151541015600a84b680a700543f04049802a2a5a020c01505cd00de00a8a86805b00542134029802a00da012c015011d008eaee9640802b01044cb802900822abc0168023002a01cc03c8a43022e2d8434c802513ea12c4a4297b714c10096020802500522abc0168015094e28840ff8924808300b4014802506f20cec0118015092618e400281830082186c3ee80a30f6617dc027893d04ae25fc4c986bb2a7a1f0c4bd84a72f6e25dc28c8986808300144d34025804601cc03b82cd004a00140168639002a124c020897f27ae61649c580490a4226f464689b68093015c02986bb23b64ec4c2c983306ea148415095fb21622baa020c8a3108645c447f402580fe00b438f80290e92008c0398077059a005c012812b000a53ac4e64029804600b400a8493002603ec02080290b160dd4024890313a2273415e861f0c721e642d2404981f601042c58375005a005424988ff0442265c1b182510c3e18e4391939c80531aa4014807906de5b0c08589908083004c3a38158804f18c4093402591ee2494157895c8047008c02c8041002a004c03980790ab2061438d942702d5008e02c8049004600940af802d004e282c29380a502da2342013c02502be00b451b82cb02f21a140524025802a129c52780550a3200e2011c04902be00b400a805d02f205b401184a7004a29b455780671401009646c851913ea00144bb402380ba05b40bc815f005a1c7c0128023004e00a4270807504ee352a03ac02d2716228c44f8843097201d4afb88d880eb00b43228015092617ac2118a610cc20af448a405d80b20174165807511de0164165802d0d0a057c2e488c680eb0164987805d805a1aec0af801500ea01cc03b807903020734ba383750192129c02e8525096a1c9444f84b90a16108450085c91361017602e8a6081931714073405982be00b429080590a6e05bc0b680c9014a039e09e83790b9229b40738a2a827b26f41a889b6819301640b681b102de14dc00a85470a42057c01686ab12fe03241bd837912822144c5d858a8193261c97180c9136e039e1fa9868819352a447f405980b20122052c9bb0b92293a02cc0150a8e00b438f807500e601dc03c80a50302) (q (ReplayFast.packedGroup 6 0x606c31a86c731de186c00585570926008434c80230b72007432d886b107e5ef41ca83a3001e072c89c40238d325b3c30d89c531822dd2010c005009d007e21183e10a461f24afb401d8c36008a00dc1cd071e14e40ad4009ae7a0e0c00d832311f61d143a180210012561410d85430a960b1ca5780db009e0f24366800f160e00742ce8b0a803b18f431d8be8801f0c8c1b083a304dd002600f83830e8a008400d832302620024398801d058e52bc014854b0a8600bc2ed8323035a0244007402f80360c8ca578745009d007616f94e92fca0072014c01f00360c8c47d82df070604c400494af2ca6152c2a385210e8a1b1c37e92f90d5a0f4432b9369013a12cc02485dd0c2e057c1ab8361009e0e0c00d8323295e1d0c0108029191e318c62a8495025100a61c180750e8a008416f86c702a61c2c44a888d10864f1c014802f006a04847068d00806b0e0c03a8c72805f00e466c803319c500a6283850b084633740908cda803f008400d83230262002439882ad003a52bc06d401d85be53a4a1580dd04f9002600d832311f61d14bbc95f5087e17ec00486ad26d10026bdd973f06d657d42fd9779058e1d1400d83230262042c47d843f0042176c004401b8036152cbdd81852e7d006e00e838300365614017803502da007c014808101be055c0c383b701ca3a5487b8f311f72074c2388145050611948df84472de246f2014c2c7003f006cbbc401daf76006e00d94eb005e1cc41c1801b0eb2177401a80aa80371cc42a38543005e00d41c1874500a60074055808b0112020c09d94ed01be04a41aa853511f600a40e3801b0f3e0e7c9ee8e952d663cc200ec745070600d401785430a8e1cc402985351e26444c00e801f04fa022c0448083005223ea00fc0350a86151c8898f93222a100c29a901d02264d2c26c81af2221007688b8e79088a44540a38f93003a585487b901d29da09f200dcf3f244e488c91291bb08063aac222994f0036488490f83b5003d00a616f8187016e57fcc268a8f0052027a029c539005e00d40b3402f806a0e0c064811b0a86151c29c85351432216ca3180e301c24bfc0a0802f010e58ac09480df0142014c03e411baf7600d4098810b834e062a064d779006a53ac29a96e3010602ae13e8130810309bc8878399073e46e203ed08f203a444499c82db2229014e13a8234806b05f43a2956305be008403e8539006a0384a2894e8806b05f43a293ab00fa1cc42a3802105be558ca1a83830dfa1d6401a835f04c2098c040818d00a6027ca43842d290502063a293ab0a72150c3639563286a1bf4a34831b2e9e190434b818d015e014c0558745076e03240e090b3010244242dd88bb1e7502ae3a18ad915e2099c5b1403582fa1d141c1807d0e6214e42a1802105be1b1ca1a8f95099602ac01a8b0681570864014c6c70dfa521ca4185a70af215f405583d102460ee4014403582fa1d1436382df070601f461685391f2a08e4102815f27561cc43ac85310a8e150c2908743004250d4c26946907de0c6c4598361006a061c08d84cb0ea2042c25983b7032e09a45af8b39168e0f848fc419782a617a408284951665046e22e83d70235042e01c8b29165e2cb40858b2082370f0401f804f02365cec0cb870b16bd065e44a888d109a4f1c2b88d371a0e5d8c68f411b82a606da03ec17d0e8a5eec1c186c700420b7cab1943502da514408d9653047e01f4190411b8e8a4eac96385fb286a5614a34977900130edc58387450012132cc6396f115fa070408d418baef20084a31417d82fa0dac40a417d85b20e0c358817d26360124a66417d8706600ca32843f02fa1cb411d861082fb533430595f482cf0b1c1db90a521ee3ee44608f3082ab1b84b3741518b6244bcc09414f82fa228c4cf414d976614ec5e3413982be172208fc295318904560028c3c816f0d7c0c38356816b090c234402586560cb401240938b8609b2025c01527b100eea5c82ba803b012c201803b055e0ae400e89f28077024c01d80ed009602d405b94e082231aaca1a810da882510c1e141038a96152437787f903d62d8207ec3bb099503e669e804c812302442c6401da7c2007203ac2df00e903d696192b32542421c95d83e51dad03ae56f8ad30a4a2b42069c6250589031e35d84b52932223438785e70bd651f2062c2b73069029e1b983d3002102562d797010b5101a6358860f0621019637c879a80bf029c0ec405b856e0722029c603041500f60e6838480671af421b40318d0e10c2015c523092100467f280112c2a419a00dc44501de0924b36881705821292008c033005644ac018803d038e3f943cf87810f3a4f8400d802b22565544b2d8011217e031cb3c8f48807b00ac0aa912a806303dc92f80ef01d200c475c810d1e91006e015801b0ab200ac01e9649031d00f6015912b1fca0514232801b24d600f40d481a724963d24074846f08e2497c92b840b07de09743ce93e10ab2554400881952caa041c8d1821314b500f6015912b1fca119485f8115007a3f9485f8115005644ac0cf925e807b00c4aa840338056006c2ac40319c5203d407780e923ae3ae47a480d32c16113c22b829a80570734934801b24d6065c85f84fd02a238a4af5812b023e1444580401b807a151401e801b00563ae4079818a8057006c018802b24ad00c601e81510342) (ReplayFast.packedGroup 6 0x245c45188430bfe0e2c04580912b3a0eb44038593171616e42fa976110be088c1ef861d0f490246192832311fa23e415682c3074e5f0c08783c905da14dc366875d17061f540b8851e8117149447e88f90b4a229c3f888a11042228c2ff86b3133615ec1d5880705860b042c9813f17160f7c2fa408186de01ae0068b7e804f16c42dc81f2802b2b24006c027002a1d1c0358647001a2fcc36482d706ce43b2035c06b004e0054145808106c617bc26986b323b2228c44f92ef2952057c0438bf321da5e5c30b8c0b0376018c60a97b7183d021e1b186b323b2227c977834305a252a408c88a326a61facb1f887f01fe08a43df85ef055e541c448858701320c9407481c70f3a1e7c9f087930f52544c0b181bb13823d3c31281ed04e502060358027002a1acc3a381433066146c61f88a3040a0b5c04090ed06e2256c30b8cc113c216c4c9c956d13890206323824d0dea32ac4ad979719825da464f4015804e0054007801500d6009c17f80810d6600243a380f929ce0b5c876837112b6185c66089e10b6264e42f8401581020b5c035802707160054043853701b243b41b8885d26ce02d4b2240878df6075c4e28cab1abe267c45185ff1962217c4ad816a80630354056401581021bec0eb80270062005468681bb2f2e33b200ac3790a6e349c00a815f02de52a49718d3a80630de40408027271a227c97794a902be00c41c58521002a07340de8577026e10ac28940158716195406c972f0386154c09b80150acd00c61bc938d113e4bbca54815f07160204c6d8379271a009c3598031312606ec67e403191420b5c01886250b6a0dc44f0403192b6342400980312969020603580270102021c1c581cd187e0de49c688a3113e17fc97794a902be5cbc6348c5f10be06ec2d898a526f202fa043c06b004e021a040c06b004e02040078b1a810f003c61f4081990a1b2432792c9043610bc04a9487077a331a035c0270e8e01acc08808130562bc2040c0810d66146c1b78c850d92081416f8177010e5e440aa831907022c1a043c6c90b52182c9bb8b0681030b7c3598957123a0db49a180330bf6185c31880810ac2021c45189e10b620224676800d1852093403180671a75022636485a92f9a04f2043c6b330662bc2040cc231a8a146c36482052f9a16bc2d4972505e901ae16f80270d661d1c2b1863f302201ac4ab891d06da4d0c30b863106ea47644518067010e27840408c22810f158c2c799390b36020667483e71a7101aec158b06804f009c0bb836f004e05dc30f82bd0c721acc04085a5023a228c2d885b900d603c412880838be2050a040c0270d4e18b430f82bd06ea0de41bd81430102020c4e2859315f1020e2dc976110d6219c9c192d930b62be429084ab186e094c61c408192b6009a03ec1d713be086c11d4027800a0024040807d004e0af431c86b32e2e1a6c2e1809300ea049c19189b902850206c08982b16065c5c570407d8012009c31c85c30f6e049c4338c3b25b2505c61c4027987a009c34440758b86049c57c406b8c3e0d840c8405f83362f72029c527029d010ebac8198806b0d6c876403387024d0a017cd41000a31e2014d35f0e49008e5e382b11791007e0048748803b0da4228401b80be005a007c0090d961d2419d8b43160e2b641b180130df6256c1b894b52f2e132c2e782f7017204ac2a5847a8013006cbbc800f00121d0c3a2801d003e2b840118377056e18f40278b0b06ca186c34c807b00b604142ce87ed10d222fc4618101064e047a011cb6105322fcc5b18b8d0d3218a4133935906e6630405781c5311d007e00e801b2ef2003c00282990052007c3a2800516c220ac00e801b2ef2003c25d8af100461a6459b83650cee2d32014c0051056003c25d8b4d0e8a00145b0801f0d3200741b2801b2ef2003c5a18af104aa00a40af80232c8222540178b2b01661c42017c00f00365de457886c72efa0dd43a28b610d3207bc2538ad9013604942ab81c526b100a6c6080238c522b6200fc005001e1d0c5b1401d8012003c57c8009001e001458d401b803600243a185310e6214d400787451306007c00e8b0a803f057c29086c70dfa007c35886150c2e054c002870b169a2cdc5a1888d08464f1cafb401f809e2c1c34c98fb111a4f1c5808afd2ec62bfa00dc0090e86152c035800f003a152cc90801a803b1d0c0028b62803720ac25982d70a6a1cd4290800f0d8e1d140a9800516c22cdc5a18ad9141a099c0198af1139e2d6a00cc019178d003e3a2800f0036057c1c780430db6002400e8b61039a0e3c2c286c731de14e4c0d8023092600bc014863500a600d44e2801f1955014e60a801f185100d61b284b5318209541bb85eb0c521f9c2919816805f307c65c98c10c522f1a011cb610a72606c30486c731de155c27280231a76346c60f8d03197228bcc608d390c4e514c672402396c20e3c0118cab182a6304314981680472d8434c8023005332c42ec8c1c8047108c35b84b50a46142c4198821107e137c369812d2b82043a00ec00f0036057c0e6838f0b0a14e4c0d86350d8e63bc3a180430db600246688d551a2a34fc61783771a620f8400f852324e2124c0f48556801f006c0af81cd071e161429c981b0c6a1d0c3a280430db60024007800b0aae124c0028c6d18c631dc00f8c88801f057c0e6838f0a72)))) (q (q (ReplayFast.packedGroup 6 0x344e940ef801a32f2074c00d16c5039e0068d3481cb003466b40e3801a356a070c00d1a61037e0068d1481bb003461740db801a346206ac00d1ac103460068cd0819f003469f40cb801a3552064c00d06e503160068c96817f003458540b9801a31b205bc00d18ed02d60068b908167003464440af801a337a056c00d19e502ae0068c0c814f003467340a1801a315204fc00d19dd027600689fa813700345d44099801a2dea04bc00d1795024e0068bc0812300345db408d801a2e7a045c00d17b502260068bde810b001403fc00d014d01f6163803a80370b1c00d402390f6008a03ac5f703bd01c693f9169073e005a023c047100d01760b7805c80bf00145ce405d8c460b8c170807e808f011c02e812700be0454b5f807480bf0af430f805d105e219c96c8127001a017c038983280bb003415e86390b6201741bd824d00fa0bc4144963f06c61fac5428a890f7e219c2c484ed075245c411580ef02965faa03ec00d0b620174023805f198a4f445ac405f822a011c1b4837b27a2015446e88db169600d402f405d801a011c02e8c2705fa050c03ad3d115d9017602396bf225e0454006863905e20de4128963f06c61fac5448d49271a1efc43380ca808f003402e804706c218e45428a89006a4764038c6bb1a45017602e804706f600341b98b590fbe309a02ec37100ba011c1bc836b19890176023863900ba476435d83711a45017645387f1113e4bbc45188430f8a011c1b8836b151202ec6624047808e0d8415e861f0c720bf402e807100ea0414af28217080a08b403e80a32b5a4e3c34185cd029620ec3ed832880fb0dd41bd8b1715da1c0403e875f038101d61b0804700e2017417e869900ea0dd458b875f004101d634c86690cce0af430f86390dea476408e88a3114e1f14421884b0fe25ce44d79171012e10ec1d483ad01e608b40d8407180ba2c0a02fd859167d0176381800506e605b49d7838129d609840ac8071003d011e006828104964eb41b58b02807f017431140138dea4b64a5b8766801b004c006803f002e633c43d83b6807f004c006957e80770edc00b4013810a01d4044803f00be13e401d800d0df6004c9de86a9288615742aa84cb0b9e0444ab9810d039a062405f8653011a0fcc20a853f040604240f2810308ca03d4023844516c248f495686cd2571021603a8089007e00ec0068013277a1aa4a21855d0aaa13340e781cd031258bc25e84cb021a0444add808d07e6080c08481e502062d94023c047066602143cb40758d520034a03803b002603f4266406786f20dec0a1405f801a4f0401d805f00ce022400686ab16a22d2c0278c7300ea2b22044c03b28de1a7c006801302f5019e00986a90b2d017e006944f00be00343558c7880bf60ac00686ab00ce00ec044805f18e231cc5c385c3024d0226006944f001a013c17c836128de003405f89c30bf607341bc82073196148429b849301122f1c5dc8bad029263240738bc4811307e46394067807e019a041c5b10105019e61d805f801a513a01fc00d0d5500ee006944080470b1c0688016801f0b1c067400d8012003402f800f12b63242007c00d00be0024648800d00be008c01f800919a6003c0e6801306e25e5ca5a84cb031e12f401d819480bf008c00480890df2019c00687470df6004c354800530da2e4c01782510122320c2b085c300be18f4062972b078210842118c57259a319202fcc830ac22fe41c5805f0116322a048c067001a008c0048089000a2e4c128986d005e1aa437c862d0122024c5fc85931916158c045409386c6094430f86f90c7a0ddc0f1817303ce21a497c983d0842315a048c62d0b6216e4c6397a328b1022e31b972b0842108c62b804318c902260068009007e01ae0028c4480cf00240068063800a2c3201fc023001a00243a3836f12de004c96a8617007e001416c94af099652d46a6832307821a1c53c83671aad00fe1b796f312de019c5c98c9118ae5afc5fc8c79190618f412686f7084215842e1972a806b0af431c88a3114e210c3f891710f6e0eb41d4840501ee08ccbee40338cc2052c0808294801b0034011c747002b00845b0400d806600540bb800d0d661d1c4038023173a00d45bb983311422e3448e934305b217ec30b86d10b620224c094035ad7e2e72011c00d006600540bb88070d661d1c37d8379001e2e3416b86b12dd21c745d28617004605440eb89e117ae4762011c6b10e3a185c16b8177100e158435988b716ee134c8ec88a313c2622c0318023029a00d2019c01502ee0034359803306f2169445188a1114e21342ff883f0fe2201c01f869b2e2e170c4d1959d27da5bf44cd857304520b0c201832303ce27542ca806b05e62da2035c3790b4a228c42688070ae20f04b7e84e50b861a6c01f88a1107e1acc0f0899115925c745c54033802a05dc00686b30dea1bec403803f2e2e170c045806b0d625ba438e85fb05ae00cc1e286d102862e54c2d886b03ae0e2c2908a33138a06745cb406b811600549e8806a811700540bb800d100e5c5c040cac72d7e2b2a00ac371001a0d843898081171a23f447c83790b4a229c3f888a11042228c9a98015039a1c543598703002661b45c28b870a4a12d40458b6901b60d1c1748565075203a4192813f2c6a139c26f408b8b4a228441088a70fe22e143598525096a) (q (ReplayFast.packedGroup 6 0x108c35d862906f66084334858280b3008c13f82c716fa02f402c80b119a5018628c803e80b3002c31481f10031008e13f82c700460abc05e405584fe0b1c00580190846119427c8b43076e148c02a807d16c90156314871f0d7614fc7058582809b002c06094d0807f33d40148d4c804713c409d4019807e01640af800b004a346c639801909e20cbc35280610b62350435d94af19720de42e4829f00aa01342bb8c1f10aa227c217849b1a750066005802516c2007c34c801100322234011836b1971006600c800a80b300fc68d800b004a0164446941b1a7200a467292df16c213c463986a50f7216042654059a5b2008c65c814529d601646a04023a5b2008c6a086bb271660cc1bc8b4d1a06307c9c6806c80ab002c1728bc6807f002c02a8025019e002c63580390c4e4c3c479968b019633f42908435086634cc01f864525362d82067d86d001612ec0af80cb1a66048c2e4817919610156c3680cb00aa2d9400584bb0dfe1aec17f8b0708020f345ad81530c7e608456c4055801600945b282df0c462d8419d80f90976002c98081791656530ca7597b700aa613c60a40cb8d8e00242988d2e8187002c3858411018300a4a6140ad807200a4690408f983a10bc67e4089804a002a043c5d70015004e96c86bb00164c0c009899f06ea0b3c1f68b5a80db10bc69d40598d7660cc60f402980524be49bc824107ae263426584f109e601b402c82a4805b15dcba28d1680534be40fb937904820f5c317815d099612fc20d802d28a6118408380fa801700a4005815101a9002e04480cf010e0344005815f01c20de497180c08113002c0b780e8810f03a40b6800a8053002c0af80e101be021c06a852900520d440674029805205e40054087828a00a606f800b02be038406880e90052033c29184232bee1d5c452808702620352043c6bb0c8a0de4394402982de002e01480d500160e3c0744029810e03840148525019e271c0744029810e5edc04380eb01c21aec37a80cf011e03a429b838b0702037406881cd0c8e63cc12a889f25de03040618029015a063c1b080890c5660f2014c0dd0c8e03842538089058e046c06b8028818713fc163811b24110306a548088811f021c07580e10d7603a429b81cd037e5cbc06080dd3066191c45193530bf20222043c0eb01c21aec06f86450a5203a439488a31142204c410808701ba032c1c5815508f203040e681b9029e04b442380ce810f037c04780d101d6191407085290d761ca413f88a326a6022408d85f9018600a612a86bb0e52227c97798630cf2222c1b188a70fe2228441084ed0052245c04381c7044a1f5a047c0e9070253ac06e8089011e049a075c71f06f203aa0aac41f084602b463580ce819703841ed83e12592032a0a7c533029d054636d80e8829f05bc0df40698d4613c403484cc81d703aca7580d08247013497d97c516c9045e091814306f60392075c0d506f6037205ec01f002d015632286270a52015494d40a5804a4a6a040c081001204aa040c38d001501de074802501d22d340a3829116c9005600280bf005618ec05280630102001405e8aff27ae1aec45188a1113e210c41f888f01d6005403b861b25362c0c5238ac880ef1a6430d86ad28be4de431783d7230214fc2d885d300ee6192075c5d1004a506c58140bd8a424dbc0fa40818102018c052802b017a4de42d88253000a2c1205ec06300564e2c44f888f017a001458140bd804a506a052c063010200ac9c588a3108618ec052849522e20122052c00515f502060028afe805700ac59b407980f22f840028b9280f304c4024406fa836201a034d4eb06fe05d411d82150149017e44c88a725e5012656c80051591008e0048022804b053c1b4802500be0d849e88ad2804b017c1b093d1004a0da4024800b15bd012602f802506d20e0c56f402582a2017c01286bb0d66045a012c05f009205b41b4836506c20094c198080804b017c024816d06d22b2402f804902be05b40ba8151029e0da41b096bf0cd60b64450883f1146213438f8361295e01bc40a832301d61f2c9d987070e0a01a427284ef0da6009403b8ba7017a0652034c1e70d62132c05283c103fa01e411b404980be0d8416f835d06b20d8402f93d106d22b2402f83610e020124034415186c251740a883691591054602f836127a1053e02f805586c2015202fc12106d20d9402f4045801201120a6c00908bd04ce35e81dc822f006c3ef8b4480770e1c005402b800a2bf2005c00910f60024c67800b005600ec5a6402b8016002444d81170dfa03a45788b5b166e2d0c32485630846148c1f08b07029a203c42a847908e600ac249813307e21b1c1a6414d8846192451f8ad8828f2d3428c8b2a80170b1c005403b801214c439e873f0d0e62a2005c00900164c4c004803a828b1b1c0048e1102ca01f6004807c8283007c0d9401b803e006a09ec4210a320fac491413b80124c4a098c009319d04ae08d81a280f307dc03c400d801a064a094c00d0411049e0068296824b0034c3b4123801a30ca090c00d07a5047e00681d082370034a1b4119801a509208ac00d27ed044e0068d428223003467f410f801a269200fc00d003d04360068d50821700344ff4109801a2fda081c00d195903fe0068c6281fb003467b40f7801a335207ac00d196903ce00689d681e3) (ReplayFast.packedGroup 6 0x52c20281c72d3e1e740008774802701140354011804a186c03380a30282006c008875b0026124c3398b97136a26cc651803530b1004600d802530da019c16380110063010c00185190062474200dc639056e0af43b180430006206c5b740138c72186cc03801310ce199cad14011807218e4012861b0fba250c4a28c0f0ade1aec41c814900be004442187f1003500e60118142806f6144b6c8169009600b6107813500e500ae00280810189009e058801e8007000c0138007000a315a006d2c92e061a8c7204003800e000c004800d000602c4004400d803e1f7c163800c802f0dec011400d8d5e005a001c0070006033401b861b000a00943ad8be68007000c01680390a4a0034003400380060022006c0051895000e001986d019a00dc0068cd903fe2e82006c38b039a0334006803680070e2c0e680cd006e000c006c1392e5d000e001802b188d000e1c58003259200e4a4384b50d764b241ed8645271602a445084e5104226441f64003884661b406680370e3e0124365800300721aec9c580071146227c453861b000a00ec108884309721fc46278053001a246c19f8011003501260158645006e00a401280390d7657b43148b80806f002404d986d014e0134055804901420e2c01c986d014e12d429282d726821164a9b9421026e083c10d809f0c7e112c1f080af0a6e036432a8073006e1232024d86d014e0124066836306f200e4292810b013a03f4a738035000d013602480cd0072149435d810b0a02228c44f88a70f8a210c97787f10176001a024c0092d8e0282020c01f025500fe156982c807726144ba810f0a0626aa019c0b907c202ca016d86d0011009e0988008804301fc0ac87df0011006e31c85ed075a0ea4019811c802b007c0424009800e00ac0048145161a00541bd801b001200ac0348ae0802b0054015802d004a634446188bf006a012200ac009028a00ac00a8180803718e4004802d0c3600ac012802101464d1c94d837b004e006a004c02b15f200240244031800a0322004c33b006200240428006806300b400382fd00c500b605f802b800a001a00ad30f002900a634c804e804705140158023005100ae1c097ff0211008eb638beb07025b1c0b6826100ae0094003861b0c721aec01595ed004614945b8402bac022fb440d842d17cd008e0038159003e1aec0e680250c3618e4b6795ed0926109200dc14515ee051400d8af70a4a2ba200dcaeb15d214a46ae802a803300c4020400f84fe003a009c0250209004633c807480170ddc02d4007800e004c3ef82c7039a0e040058023004a004400c80b1009a2d8400f801b0a4a01c4c2785371829008e003802300261f7c014c0b1058e2df405e40078052008c003801f00162d8434c8013039a00640168537095200fc6998cf5096a17a401d81da807f007c00981cd005a14dc2548b6100161a640088019007e021c01c83790f6614649cb808f1a4d00fe0058b610d3200642929485174a0de417794e68053008c003801f00162d8434c8013039a004400c8cd3195632c4a4285370952327a003c00b0026008c0e680110032001c6698cab196214dc2788525004a155c06384a70a320332003c4f10026008c0e6802d0a6e002c2ab84a7092600640128029000e33d444a880908920f04265402989e2004c0e6802d0a6e002c2ab84a7003200a404380390f66146460e82b30077057cbc5402986f2002c01280190a4a00a2016c0230022006427c800b1a2e00b467e802506f200a606393030a32227c44782e50051008e0988013802200ac0a68b43001600945b280110056006427c84b50a4a1aec063814728ae2b645aa869d01a6506c3238893111a2bc441080128023004456c80110076148429c805109e2002c01f80250162008c669403f816200fa028c00b02a62d8403c989f113e223c01280c2807700440e6803b0ab213c42ad84930016054c03c8b610076156427280110032108c00585270c8a627c359916911462284409883f08e604bc25786d312a6014411983fb123e5a7a01dc03b003e02c40088ad88077004401f803a805300a4005403f8032002c3a9803f113e223c014cba5004a00a4037403f8c8a0064a0b98d506f232c201dc00919a6002c00f84f1004a008e003888d278e2254232801909f2002c699802d27ea00fc2b08621144a008c61840078032002ca0d8007007d008e232801909f200b4699842300164f1c9fa95f7007e33d4310869d28360b244499703106e355a008c0190846119400586290046022402a80110012007c5b28c3100c21a8c278888d0162334c1be8d570d82193c10d92c91c820252008c0550046004402c803a80c3006400594fd2836018201dcaf100762d9202cc1650fbe30c2008c02300aa01b40088cd33156050a008c02300aa01645b0806d00162834449883f111a054c0448011019218a400c842306fa633c16b8d331862355c35b971c80db2bc443d8b6480b3022400887f70191015604480550016006429386450ea60bc402c405580da0064293864500aa2d840588b0680db006429386450e3e022400584f903fe1d4c02c96c7168601dc35d802901a62d5202cc00b1962327c35d802901a6330202ac00b0c520292011c24d0c920064211800b00aa016401180252a5219d4056402380aa0164232801909f2008c01686490016))) (q (ReplayFast.packedGroup 5 0x401c81f9013100860008040803700040154017938e00140008017039a14dc00cc4a7095213ac00f40178006108405b4013b0da000c000802b001a00040028131002204a408a87211146204c421801322e20244019847280270004002849501fd004608880db01ce148c017400d8022004c00f84f10019004e00887df010900460008011000a0422008c0050002004c022801100560ddc15b863d022a0494451889f114e1f149a9884325de1fc414780bb0169004e002800101fe0114008801306760052009c04500220ddc12a86f90c7a000402e802b0026228c42197891992011c2e88002802704449dc401184fe0004007810304fe0014000800f01ca045c07a938b01e603c404681210069003e00080b100810006002800f004a004cc7d888d25b20004022986d002200bc9c58bb9004a63ec44a88430c760af4af294930b62000c9bc8047030602c40274011801e05b4012801331f6223496c8001002e6354a758010802f01e4010801f001e05b4012801331f6225442180010c7613c40e680792d9e5794a4984930b62000c2ab93790a42005c00c87ce802f0004009863b2d9e126424b802531f622543e281612bca0af421188931042011430d86f300460b1c97e84fb31c2374c337822d152204fc692400f80fe007c0228013000261b400b802f001e30ea00bc02531f6223444a88430c761bcc21180170006341400d802703aa6384af295d50105009e03c820116fd004e00080450d3a004c0028029002e006c00ecd050005006e0238c82802f18ec24a85190ea600745c94013808a61b4017800502a6004c0588c3a80270014007c2fd170d0006c368001001e001462c400f839a61b40228001005e186c29b800b0022003c33391db114600140a9884317da13c4bf99806801f003c008c01700cd003e01298fb11321fc444a88430c72186ca47823d0d7614ac60c87bb056e601cc62879d05260ea2005c0d9007a14dc0e680050716003c21798510c265b7c09a93d900fe4bac039802d0a9a007c4c88330800300040058011004a011430d975900061464387888d08420734379800f2f1610bc125815f2d8a04f46964011801601140028c64801f0e2c0e68537006e5e2a005c00f0002004c0af81690c720734012838b002214dcc28804b005a00fc005401180220bf40bf4011972e172429280108027003c00081cd2f1605fc17e8005170500465d582fd1945003e3ef80018002008c00780270001002e24984a704d614640014001808a00940088001182e5d2c16380308003004400982b70c7a009430d825500f60ddc00587cd0fda21a4080828f051a0eb4330865d01da) (q (ReplayFast.packedGroup 3 0x24c211800d1236022a00bc00b0002001407f4013884602da008c00130da001405b80010016001407f80010016003c0228129039a61b40028423001a005c00f84f10aae004c2498d050232004400c81152a56228c00ed8830169006607180e70266043200bc045039a61b400580050002156400881e900664a92007c0170fbe003a00bd86d0016000408180ef084604c400680e5138a149c4cf88a30bfe03d442f953d30e2047c24a801d01ed002e00581cd0a6e0064001861d002e1b6c4e381130002006c31c802109e2155c2498023300e21a443392d9306619bc03292e1049a003c04640238a6e073400c801b0006) (ReplayFast.packedGroup 2 0x3800900160014000986d002e004c006800f0676007400880031a0a0052008c0010016004400d800f002e0de429c81290a424f0c45188430032383200ec001000a61b400b801300020464008801b001614e40948521001e0de49e188a3000a007200cc01730da002c00082bd012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h32 h64 h74 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7161 u74 74),(R u1 Z4 1)⟩,⟨(R Z915 u86 86),Z4508,Z7675,(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),Z5230,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6442,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3859,(R Z7286 u64 64),(R u68 Z167 68)⟩,⟨Z1135,Z4683,(R Z7796 u64 64),Z1135⟩,⟨Z2018,(R Z5406 u26 26),Z2018,Z2018⟩,⟨(R u121 Z2933 121),Z6787,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4134 u86 86),Z7428,(R u68 Z367 68)⟩,⟨(R u91 Z1370 91),(R (R Z4944 u15 15) u26 26),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2310,Z5727,Z2310,Z2310⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6911,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z651,(R Z4281 u26 26),Z7528,Z651⟩,⟨(R u91 Z1591 91),(R (R Z5076 u26 26) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2602,Z6046,Z2602,Z2602⟩,⟨Z3413,(R Z7051 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,Z7193,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4540 u120 120),Z7698,(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5298,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6532 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,Z7320,(R u65 Z208 65)⟩,⟨Z1176,Z4702,(R (R Z7829 u64 64) u110 110),Z1176⟩,⟨Z2053,Z5529,Z2053,Z2053⟩,⟨(R u121 Z2974 121),(R Z6825 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4174 u86 86) u120 120),Z7445,(R u65 Z430 65)⟩,⟨(R u91 Z1393 91),(R Z4991 u15 15),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R (R Z5803 u107 107) u120 120),Z2401,Z2401⟩,⟨(R Z3232 u64 64),Z6944,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z738,(R Z4305 u26 26),Z7595,Z738⟩,⟨(R u32 Z1617 32),(R Z5130 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,(R Z6142 u74 74),Z2649,Z2649⟩,⟨Z3471,(R (R Z7078 u74 74) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3754,Z7229,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4606 u107 107) u120 120),(R Z7728 u110 110),(R u68 Z1012 68)⟩,⟨Z1935,(R Z5337 u26 26),Z1935,Z1935⟩,⟨(R u53 Z2818 53),(R Z6705 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,(R (R Z4058 u15 15) u26 26),Z7368,Z281⟩,⟨(R u32 Z1200 32),Z4729,(R (R Z7850 u64 64) u110 110),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),(R Z5573 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3027 121),Z6857,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4200,(R Z7464 u110 110),(R u4 Z554 4)⟩,⟨Z1464,(R (R Z5024 u15 15) u107 107),Z1464,Z1464⟩,⟨(R u112 Z2485 112),(R Z5834 u120 120),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3263,Z6986,Z3263,Z3263⟩⟩,⟨⟨Z756,Z4398,Z7637,Z756⟩,⟨Z1712,(R (R Z5163 u86 86) u107 107),Z1712,Z1712⟩,⟨Z2675,Z6246,Z2675,Z2675⟩,⟨Z3528,(R Z7111 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3803,Z7252,(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),(R Z4636 u120 120),Z7760,(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),(R Z5370 u26 26),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),(R Z6745 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z332,(R Z4103 u15 15),Z7405,Z332⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4921 u15 15) u26 26),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2214,(R (R Z5676 u107 107) u120 120),Z2214,Z2214⟩,⟨Z3096,(R Z6887 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4242,(R Z7483 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,(R (R Z5051 u15 15) u120 120),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,Z7025,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),Z4470,(R Z7656 u110 110),(R u65 Z851 65)⟩,⟨Z1782,(R (R Z5189 u86 86) u120 120),Z1782,Z1782⟩,⟨Z2716,Z6326,Z2716,Z2716⟩,⟨Z3593,(R Z7134 u74 74),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R (R Z7168 u74 74) u110 110),(R u1 Z8 1)⟩,⟨Z940,(R Z4518 u107 107),(R Z7682 u110 110),Z940⟩,⟨(R u68 Z1848 68),Z5234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6470,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3866,Z7290,(R u68 Z171 68)⟩,⟨Z1151,Z4687,(R Z7807 u64 64),Z1151⟩,⟨Z2025,(R Z5410 u26 26),Z2025,Z2025⟩,⟨(R u121 Z2938 121),Z6791,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4148 u86 86),Z7432,(R u68 Z377 68)⟩,⟨(R u91 Z1375 91),(R (R Z4949 u15 15) u26 26),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2320,(R Z5739 u120 120),Z2320,Z2320⟩,⟨(R Z3179 u64 64),Z6920,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4289 u26 26),(R Z7542 u110 110),(R u78 Z692 78)⟩,⟨Z1595,(R (R Z5082 u26 26) u86 86),Z1595,Z1595⟩,⟨Z2609,Z6094,Z2609,Z2609⟩,⟨Z3420,(R Z7062 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3727,Z7197,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4545,Z7702,(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5303 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),(R Z6568 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3903 u86 86),Z7335,(R u65 Z218 65)⟩,⟨Z1180,Z4708,Z7834,Z1180⟩,⟨(R u112 Z2061 112),Z5537,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6829,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4178 u86 86),Z7451,(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z4997 u15 15),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2418,(R Z5808 u107 107),Z2418,Z2418⟩,⟨Z3237,(R Z6958 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z743,(R Z4310 u26 26),(R Z7617 u64 64),Z743⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5136 u86 86),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,(R Z6162 u74 74),Z2661,Z2661⟩,⟨Z3489,(R Z7084 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3776,Z7233,Z88⟩,⟨Z1018,(R Z4612 u107 107),Z7735,Z1018⟩,⟨Z1945,(R (R Z5354 u26 26) u107 107),Z1945,Z1945⟩,⟨(R u53 Z2822 53),Z6719,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,(R Z4076 u15 15),Z7383,Z304⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z4905 u15 15) u26 26) u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5578,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6867,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4218 u107 107),Z7468,(R u4 Z561 4)⟩,⟨Z1472,(R (R Z5028 u15 15) u107 107),Z1472,Z1472⟩,⟨(R u112 Z2489 112),Z5855,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7000 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4405 u120 120),Z7641,(R u78 Z785 78)⟩,⟨(R Z1736 u42 42),(R Z5169 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,Z6270,Z2683,Z2683⟩,⟨Z3534,(R Z7115 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,Z7259,(R u4 Z154 4)⟩,⟨Z1081,Z4641,(R (R Z7765 u64 64) u110 110),Z1081⟩,⟨Z1981,(R (R (R Z5386 u26 26) u107 107) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2916 57),Z6752,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4112 u15 15),Z7411,(R u4 Z339 4)⟩,⟨Z1315,(R (R Z4928 u15 15) u107 107),Z1315,Z1315⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5694 u120 120),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3100,(R Z6893 u74 74),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z626 78),Z4250,(R Z7487 u64 64),(R u78 Z626 78)⟩,⟨(R u32 Z1515 32),(R (R Z5057 u26 26) u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5970,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z7031 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z885 u26 26),Z4489,Z7661,(R Z885 u26 26)⟩,⟨(R Z1813 u107 107),(R Z5197 u26 26),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2722 53),Z6342,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,(R (R Z7141 u74 74) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7173,(R u1 Z12 1)⟩,⟨Z950,Z4529,(R Z7686 u64 64),Z950⟩,⟨(R u68 Z1857 68),Z5260,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z6487,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z175,Z3875,Z7298,Z175⟩,⟨Z1157,Z4691,Z7818,Z1157⟩,⟨Z2029,(R (R Z5414 u26 26) u120 120),Z2029,Z2029⟩,⟨(R u121 Z2943 121),(R Z6805 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,(R Z4157 u86 86),Z7437,Z387⟩,⟨(R u91 Z1385 91),(R Z4968 u15 15),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2344 u110 110),Z5745,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3183,Z6934,Z3183,Z3183⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4293 u26 26),(R Z7556 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1599,(R (R Z5086 u26 26) u86 86),Z1599,Z1599⟩,⟨Z2623,(R Z6106 u74 74),Z2623,Z2623⟩,⟨Z3427,(R Z7070 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7201 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4552,Z7710,(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R Z5309 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),Z6642,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3951,Z7340,(R Z249 u14 14)⟩,⟨Z1186,(R Z4718 u120 120),(R Z7838 u110 110),Z1186⟩,⟨(R Z2079 u120 120),(R (R Z5555 u107 107) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6837,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4182 u86 86),Z7455,(R Z515 u15 15)⟩,⟨(R u91 Z1429 91),(R (R Z5003 u15 15) u107 107),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u112 Z2430 112),(R (R Z5812 u107 107) u120 120),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3245,Z6971,Z3245,Z3245⟩⟩,⟨⟨Z747,Z4376,Z7625,Z747⟩,⟨Z1659,(R Z5143 u86 86),Z1659,Z1659⟩,⟨Z2666,Z6170,Z2666,Z2666⟩,⟨Z3500,(R (R Z7094 u64 64) u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,Z7238,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4617 u107 107),Z7749,(R u53 Z1032 53)⟩,⟨Z1957,(R (R Z5359 u26 26) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2846 117),(R Z6733 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z316,(R (R Z4088 u15 15) u107 107),(R Z7391 u64 64),Z316⟩,⟨(R u57 Z1253 57),(R (R (R Z4912 u15 15) u86 86) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5582 u120 120),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R Z3074 u64 64),(R Z6873 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4229,(R Z7473 u64 64),(R u68 Z577 68)⟩,⟨Z1481,(R Z5035 u15 15),Z1481,Z1481⟩,⟨(R u112 Z2499 112),Z5862,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3331,Z7016,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4412,(R Z7648 u110 110),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u106 Z1746 106),(R Z5180 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2694,Z6298,Z2694,Z2694⟩,⟨Z3540,(R Z7120 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3831,Z7273,(R u4 Z158 4)⟩,⟨Z1093,Z4648,Z7779,Z1093⟩,⟨Z1995,(R Z5391 u26 26),Z1995,Z1995⟩,⟨(R u57 Z2921 57),Z6762,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4118 u15 15),Z7417,(R u4 Z346 4)⟩,⟨Z1329,(R (R Z4933 u15 15) u120 120),Z1329,Z1329⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z5702 u120 120),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3104,(R (R Z6897 u74 74) u110 110),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z631 78),(R Z4260 u26 26),Z7503,(R u78 Z631 78)⟩,⟨(R u78 Z1545 78),(R Z5065 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2581,Z5994,Z2581,Z2581⟩,⟨Z3378,(R Z7038 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R Z890 u26 26),(R Z4497 u120 120),(R Z7666 u64 64),(R Z890 u26 26)⟩,⟨(R Z1817 u107 107),(R Z5203 u26 26),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2728 53),Z6378,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3619,(R Z7152 u74 74),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7188,(R u1 Z16 1)⟩,⟨(R u91 Z958 91),Z4534,Z7694,(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),(R Z5277 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z6512,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3879,(R Z7306 u64 64),(R u1 Z186 1)⟩,⟨Z1163,(R Z4695 u120 120),(R Z7822 u64 64),Z1163⟩,⟨Z2040,Z5524,Z2040,Z2040⟩,⟨(R u57 Z2947 57),Z6821,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4166 u86 86),Z7441,(R u1 Z404 1)⟩,⟨(R u91 Z1389 91),(R Z4974 u15 15),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2356,Z5752,Z2356,Z2356⟩,⟨(R Z3207 u110 110),Z6938,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z733,(R Z4301 u26 26),Z7576,Z733⟩,⟨(R u32 Z1609 32),(R Z5109 u86 86),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2644,(R Z6122 u74 74),Z2644,Z2644⟩,⟨Z3446,(R Z7074 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7220,Z35⟩,⟨(R u68 Z1004 68),(R Z4597 u107 107),Z7720,(R u68 Z1004 68)⟩,⟨Z1924,(R (R Z5331 u26 26) u107 107),Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6661,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4052 u15 15) u86 86),Z7351,(R u78 Z256 78)⟩,⟨(R u32 Z1193 32),Z4724,(R Z7842 u64 64),(R u32 Z1193 32)⟩,⟨(R u57 Z2102 57),(R Z5562 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R Z6847 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4188 u86 86),Z7459,(R Z541 u107 107)⟩,⟨(R Z1446 u96 96),(R Z5010 u15 15),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2437 112),(R Z5824 u120 120),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3258,(R Z6978 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z752,(R Z4386 u107 107),Z7633,Z752⟩,⟨(R u65 Z1694 65),(R (R Z5157 u86 86) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6210,Z2671,Z2671⟩,⟨Z3506,(R Z7107 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,Z7246,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1044,Z4626,Z7754,Z1044⟩,⟨Z1969,(R Z5365 u26 26),Z1969,Z1969⟩,⟨Z2878,(R Z6740 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z327,(R Z4092 u15 15),Z7399,Z327⟩,⟨(R u121 Z1268 121),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z5655,Z2198,Z2198⟩,⟨Z3086,(R Z6882 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z590 68),Z4236,Z7477,(R u68 Z590 68)⟩,⟨Z1496,(R Z5045 u15 15),Z1496,Z1496⟩,⟨(R u112 (R Z2503 u110 110) 112),Z5866,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3339,Z7020,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),Z4416,Z7652,(R u65 Z840 65)⟩,⟨Z1761,(R Z5184 u86 86),Z1761,Z1761⟩,⟨Z2707,Z6310,Z2707,Z2707⟩,⟨Z3586,(R (R Z7127 u64 64) u74 74),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7280,(R u68 Z163 68)⟩,⟨Z1100,(R Z4679 u120 120),(R Z7786 u64 64),Z1100⟩,⟨Z2003,(R Z5396 u26 26),Z2003,Z2003⟩,⟨(R u57 Z2928 57),Z6782,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4125 u26 26) u86 86),Z7424,(R u4 Z353 4)⟩,⟨(R Z1338 u74 74),(R (R Z4938 u15 15) u26 26),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2295,Z5706,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6902,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4270 u26 26),Z7510,(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),(R Z5070 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2598,(R Z6030 u74 74),Z2598,Z2598⟩,⟨Z3385,(R Z7043 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z905,Z4502,Z7671,Z905⟩,⟨(R u4 Z1827 4),(R Z5207 u26 26),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z6406,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3635,(R (R Z7157 u64 64) u74 74),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R (R Z7162 u64 64) u74 74),(R u1 Z5 1)⟩,⟨(R Z916 u86 86),Z4509,Z7676,(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),(R Z5231 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R Z6448 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3860,(R Z7287 u110 110),(R u68 Z168 68)⟩,⟨Z1137,Z4684,Z7801,Z1137⟩,⟨Z2021,(R Z5407 u26 26),Z2021,Z2021⟩,⟨(R u121 Z2934 121),Z6788,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4136 u86 86),Z7429,(R u68 Z371 68)⟩,⟨(R u91 Z1372 91),(R (R Z4946 u15 15) u26 26),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2316,(R Z5728 u120 120),Z2316,Z2316⟩,⟨Z3158,Z6912,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z680 78),(R Z4282 u26 26),(R Z7530 u64 64),(R u78 Z680 78)⟩,⟨(R u91 Z1592 91),(R (R Z5077 u26 26) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2605,Z6058,Z2605,Z2605⟩,⟨Z3415,(R (R Z7052 u64 64) u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3721,Z7194,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z4541,Z7699,(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z5299 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,Z7330,(R u65 Z212 65)⟩,⟨Z1177,Z4704,Z7830,Z1177⟩,⟨(R Z2055 u48 48),(R Z5533 u107 107),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6826,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4175 u86 86) u120 120),Z7446,(R u65 Z431 65)⟩,⟨Z1394,(R (R Z4993 u15 15) u107 107),Z1394,Z1394⟩,⟨Z2412,(R Z5805 u107 107),Z2412,Z2412⟩,⟨(R Z3233 u64 64),(R Z6945 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z739,(R Z4306 u26 26),(R Z7596 u64 64),Z739⟩,⟨(R u32 Z1618 32),(R Z5132 u86 86),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2658,(R Z6146 u74 74),Z2658,Z2658⟩,⟨Z3472,(R Z7079 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,Z7230,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4608 u107 107) u120 120),Z7730,(R u68 Z1013 68)⟩,⟨Z1937,(R Z5338 u26 26),Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z6710 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z291,(R (R Z4059 u15 15) u26 26),Z7371,Z291⟩,⟨(R u32 Z1202 32),Z4730,(R (R Z7851 u64 64) u110 110),(R u32 Z1202 32)⟩,⟨(R u121 Z2128 121),Z5574,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6861,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4209,Z7465,(R u4 Z555 4)⟩,⟨Z1469,(R (R (R Z5025 u15 15) u107 107) u120 120),Z1469,Z1469⟩,⟨(R u112 Z2486 112),Z5837,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨(R u112 Z3293 112),Z6990,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z757,Z4400,Z7638,Z757⟩,⟨Z1724,(R Z5166 u86 86),Z1724,Z1724⟩,⟨Z2677,Z6250,Z2677,Z2677⟩,⟨Z3530,(R Z7112 u74 74),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3806,Z7254,(R u4 Z151 4)⟩,⟨(R u117 Z1069 117),Z4637,Z7761,(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),(R Z5371 u26 26),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2884 u64 64),(R Z6746 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z333,(R Z4104 u15 15),Z7406,Z333⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4923 u15 15),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2215,Z5682,Z2215,Z2215⟩,⟨Z3097,(R Z6889 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4243,(R Z7484 u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),(R (R Z5052 u15 15) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5954,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7026 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),(R Z4477 u107 107),Z7657,(R u65 Z854 65)⟩,⟨Z1787,(R Z5192 u86 86),Z1787,Z1787⟩,⟨(R Z2717 u120 120),Z6330,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3594,(R Z7135 u74 74),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7170 u74 74),(R u1 Z9 1)⟩,⟨(R Z941 u27 27),(R Z4520 u107 107),(R Z7683 u110 110),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5254 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z6481,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3868,(R Z7292 u64 64),(R u68 Z172 68)⟩,⟨Z1152,Z4688,(R (R Z7814 u64 64) u110 110),Z1152⟩,⟨Z2026,(R Z5411 u26 26),Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R Z6792 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4153 u86 86) u107 107),(R Z7433 u64 64),(R u68 Z378 68)⟩,⟨(R u91 Z1377 91),(R (R Z4950 u15 15) u26 26),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2321,Z5741,Z2321,Z2321⟩,⟨(R Z3180 u64 64),Z6926,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R Z4290 u26 26),(R Z7551 u64 64),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u91 Z1596 91),(R (R Z5083 u26 26) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2610,(R Z6098 u64 64),Z2610,Z2610⟩,⟨Z3422,(R Z7066 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7198 u110 110),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4548,Z7703,(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5304,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6578,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3910 u26 26),Z7337,(R u65 Z219 65)⟩,⟨Z1181,(R Z4713 u120 120),Z7835,Z1181⟩,⟨(R u112 Z2065 112),(R Z5538 u120 120),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2979 121),Z6830,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4179 u86 86),(R Z7452 u64 64),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u91 Z1422 91),(R (R Z4998 u15 15) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z5809 u107 107),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3242,Z6965,Z3242,Z3242⟩⟩,⟨⟨Z744,(R Z4311 u26 26),Z7620,Z744⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5139 u86 86) u107 107),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2662,(R Z6164 u74 74),Z2662,Z2662⟩,⟨Z3493,(R Z7087 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R Z7234 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R Z4613 u107 107),(R Z7740 u64 64),Z1023⟩,⟨Z1947,(R Z5355 u26 26),Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z6725,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4078 u15 15),Z7386,(R Z306 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4907 u15 15) u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5579,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z3052,(R Z6868 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),(R Z4220 u107 107),Z7469,(R u4 Z563 4)⟩,⟨Z1474,(R Z5030 u15 15),Z1474,Z1474⟩,⟨(R u112 Z2490 112),(R Z5857 u120 120),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3317,(R Z7005 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z786 78),(R Z4406 u120 120),(R Z7642 u64 64),(R u78 Z786 78)⟩,⟨(R Z1738 u42 42),(R Z5170 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,Z6286,Z2684,Z2684⟩,⟨Z3536,(R Z7116 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3828,(R Z7261 u110 110),(R u4 Z155 4)⟩,⟨Z1087,Z4642,(R Z7767 u64 64),Z1087⟩,⟨Z1982,(R (R Z5387 u26 26) u107 107),Z1982,Z1982⟩,⟨(R u57 Z2917 57),Z6753,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4113 u15 15),Z7412,(R u4 Z340 4)⟩,⟨Z1316,(R Z4929 u15 15),Z1316,Z1316⟩,⟨(R Z2266 u42 42),Z5696,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3101,(R Z6894 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z627 78),Z4252,(R Z7488 u64 64),(R u78 Z627 78)⟩,⟨(R u78 Z1532 78),(R Z5061 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7034,Z3373,Z3373⟩⟩,⟨⟨Z887,Z4490,Z7662,Z887⟩,⟨Z1814,(R (R Z5199 u26 26) u107 107),Z1814,Z1814⟩,⟨(R u53 Z2724 53),(R Z6346 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3614,(R Z7143 u74 74),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,Z7176,(R u1 Z13 1)⟩,⟨(R u91 Z952 91),Z4530,(R Z7687 u64 64),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),Z5263,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z6490 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,Z7299,(R u1 Z176 1)⟩,⟨Z1158,Z4692,(R Z7819 u110 110),Z1158⟩,⟨Z2030,(R Z5415 u26 26),Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z6816,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4158 u86 86),Z7438,(R u1 Z389 1)⟩,⟨(R u91 Z1386 91),(R (R Z4970 u15 15) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2345 u110 110),(R Z5747 u120 120),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,Z6935,Z3197,Z3197⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4296 u26 26),(R Z7565 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1603 u96 96),(R (R Z5087 u26 26) u86 86),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2634,(R Z6110 u74 74),Z2634,Z2634⟩,⟨Z3441,(R Z7071 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,Z7204,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z4590 u107 107),Z7712,(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z5312,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6646,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3954,Z7341,(R Z250 u14 14)⟩,⟨(R u32 Z1187 32),(R Z4720 u120 120),(R (R Z7839 u64 64) u110 110),(R u32 Z1187 32)⟩,⟨Z2083,(R Z5556 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3000 57),(R Z6838 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4184 u86 86),Z7456,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1430 91),(R Z5004 u15 15),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2431 112),(R (R Z5813 u107 107) u120 120),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3246,Z6974,Z3246,Z3246⟩⟩,⟨⟨Z748,Z4377,(R Z7627 u110 110),Z748⟩,⟨(R u1 Z1663 1),(R (R Z5144 u86 86) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6174,Z2667,Z2667⟩,⟨Z3501,(R Z7095 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,Z7240,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4618 u107 107),Z7751,(R u53 Z1033 53)⟩,⟨Z1962,(R Z5360 u26 26),Z1962,Z1962⟩,⟨(R u117 Z2847 117),(R Z6734 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z317,(R Z4089 u15 15),(R Z7396 u64 64),Z317⟩,⟨(R u57 Z1254 57),(R (R Z4913 u15 15) u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R Z5583 u120 120),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R Z3075 u64 64),Z6876,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4230,Z7474,(R u68 Z580 68)⟩,⟨Z1484,(R Z5042 u15 15),Z1484,Z1484⟩,⟨(R u112 Z2500 112),(R Z5863 u120 120),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨Z811,Z4413,Z7649,Z811⟩,⟨(R u106 Z1749 106),(R Z5181 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2695,Z6301,Z2695,Z2695⟩,⟨Z3543,(R Z7122 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3832,Z7275,(R u68 Z160 68)⟩,⟨Z1097,Z4673,Z7780,Z1097⟩,⟨Z1998,(R (R Z5393 u26 26) u120 120),Z1998,Z1998⟩,⟨(R u57 Z2922 57),(R Z6763 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4120 u15 15),Z7421,(R u4 Z347 4)⟩,⟨(R Z1335 u74 74),(R Z4934 u15 15),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5703 u120 120),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6898 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4266 u26 26),Z7506,(R u78 Z632 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5067 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2582,Z6002,Z2582,Z2582⟩,⟨Z3380,(R Z7039 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z892,(R Z4498 u120 120),Z7667,Z892⟩,⟨Z1818,(R (R Z5204 u26 26) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z6394,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3620,(R Z7153 u74 74),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,Z7190,(R u1 Z18 1)⟩,⟨(R u91 Z961 91),Z4535,Z7695,(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),(R Z5280 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6526,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,Z7308,(R u65 Z202 65)⟩,⟨Z1165,(R Z4696 u120 120),Z7824,Z1165⟩,⟨Z2042,Z5526,Z2042,Z2042⟩,⟨(R u57 Z2948 57),Z6822,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4168 u86 86),Z7442,(R u65 Z424 65)⟩,⟨(R u91 Z1390 91),(R (R Z4975 u15 15) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z5792 u107 107) u120 120),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨(R Z3208 u110 110),Z6940,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z734,(R Z4302 u26 26),(R Z7577 u64 64),Z734⟩,⟨(R u32 Z1611 32),(R Z5110 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2645,(R Z6126 u74 74),Z2645,Z2645⟩,⟨Z3447,(R Z7075 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3743,Z7224,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4598 u107 107),Z7721,(R u68 Z1006 68)⟩,⟨Z1928,(R Z5332 u26 26),Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z6662,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4054 u15 15),(R Z7352 u64 64),(R u78 Z263 78)⟩,⟨Z1195,Z4726,(R (R Z7845 u64 64) u110 110),Z1195⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5563,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3011 57),Z6848,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,(R Z4190 u26 26),(R Z7460 u64 64),Z546⟩,⟨Z1447,(R Z5011 u15 15),Z1447,Z1447⟩,⟨Z2442,(R Z5828 u120 120),Z2442,Z2442⟩,⟨Z3259,Z6980,Z3259,Z3259⟩⟩,⟨⟨Z753,(R Z4388 u107 107),Z7634,Z753⟩,⟨(R u65 Z1698 65),(R (R Z5159 u86 86) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6226,Z2672,Z2672⟩,⟨Z3522,(R Z7108 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3799,(R Z7247 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4629,Z7756,(R u117 Z1062 117)⟩,⟨(R Z1971 u110 110),(R Z5367 u26 26),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2880 u64 64),(R Z6741 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z328,(R Z4097 u15 15),Z7401,Z328⟩,⟨(R u121 Z1270 121),(R (R Z4918 u15 15) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5658,Z2207,Z2207⟩,⟨Z3088,(R Z6883 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z592 68),(R Z4238 u120 120),(R Z7478 u64 64),(R u68 Z592 68)⟩,⟨Z1497,(R (R Z5047 u15 15) u120 120),Z1497,Z1497⟩,⟨(R u112 (R Z2504 u110 110) 112),Z5868,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3341,(R Z7021 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4418,Z7653,(R u65 Z843 65)⟩,⟨Z1765,(R Z5185 u86 86),Z1765,Z1765⟩,⟨(R Z2713 u120 120),Z6314,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3587,(R Z7129 u74 74),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3841,Z7281,(R u68 Z164 68)⟩,⟨Z1101,(R Z4680 u120 120),(R Z7791 u110 110),Z1101⟩,⟨Z2008,(R Z5403 u26 26),Z2008,Z2008⟩,⟨(R u57 Z2929 57),Z6784,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4126 u26 26) u86 86),Z7425,(R u68 Z361 68)⟩,⟨(R Z1339 u74 74),(R (R Z4940 u15 15) u26 26),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2296,Z5707,Z2296,Z2296⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6904,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z637,(R Z4272 u26 26),(R Z7511 u64 64),Z637⟩,⟨(R u32 Z1562 32),(R Z5071 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2599,Z6034,Z2599,Z2599⟩,⟨Z3386,(R Z7046 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R Z911 u86 86),Z4505,(R Z7672 u64 64),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),(R Z5226 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3637,(R Z7158 u74 74),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7165 u74 74),(R u1 Z6 1)⟩,⟨Z917,Z4510,(R Z7677 u64 64),Z917⟩,⟨(R u4 Z1837 4),Z5232,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z6450,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3861,(R Z7288 u110 110),(R u68 Z169 68)⟩,⟨Z1141,Z4685,(R Z7802 u64 64),Z1141⟩,⟨Z2023,(R (R Z5408 u26 26) u120 120),Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R Z6789 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4141 u86 86),(R Z7430 u110 110),(R u68 Z372 68)⟩,⟨(R u91 Z1373 91),(R (R Z4947 u15 15) u26 26),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2318,Z5730,Z2318,Z2318⟩,⟨Z3177,Z6914,Z3177,Z3177⟩⟩,⟨⟨(R u78 Z681 78),(R Z4283 u26 26),Z7533,(R u78 Z681 78)⟩,⟨Z1593,(R (R (R Z5079 u26 26) u86 86) u107 107),Z1593,Z1593⟩,⟨Z2607,Z6074,Z2607,Z2607⟩,⟨Z3417,(R Z7053 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3725,Z7195,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z4542,Z7700,(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z5300,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),Z6546,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,Z7332,(R u65 Z213 65)⟩,⟨Z1178,Z4705,(R Z7831 u64 64),Z1178⟩,⟨(R Z2056 u48 48),Z5534,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2976 121),Z6827,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4176 u86 86) u120 120),Z7447,(R Z436 u74 74)⟩,⟨(R u32 Z1412 32),(R Z4994 u15 15),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2413,(R Z5806 u107 107),Z2413,Z2413⟩,⟨(R Z3234 u64 64),Z6947,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z740,(R Z4307 u26 26),Z7603,Z740⟩,⟨(R u32 Z1620 32),(R (R Z5134 u86 86) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2659,(R (R Z6154 u74 74) u110 110),Z2659,Z2659⟩,⟨Z3475,(R Z7080 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,Z7231,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4609 u107 107),(R Z7731 u64 64),(R u68 Z1015 68)⟩,⟨Z1939,(R Z5339 u26 26),Z1939,Z1939⟩,⟨(R u53 Z2820 53),(R Z6713 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4060 u15 15) u26 26),Z7375,(R Z302 u15 15)⟩,⟨(R (R Z1229 u86 86) u96 96),Z4732,(R Z7852 u64 64),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u106 Z2164 106),Z5575,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3036 121),(R Z6862 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4211,Z7466,(R u4 Z557 4)⟩,⟨Z1470,(R (R Z5026 u15 15) u107 107),Z1470,Z1470⟩,⟨(R u112 Z2487 112),(R Z5853 u120 120),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨(R u112 Z3296 112),(R Z6991 u64 64),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z758,Z4402,(R Z7639 u110 110),Z758⟩,⟨(R Z1734 u42 42),(R Z5167 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z6254,Z2678,Z2678⟩,⟨Z3531,(R Z7113 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,Z7255,(R u4 Z152 4)⟩,⟨(R Z1070 u86 86),Z4638,(R Z7762 u64 64),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5372 u26 26),Z1977,Z1977⟩,⟨(R Z2885 u64 64),(R (R Z6747 u64 64) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4108 u15 15) u120 120),Z7409,Z334⟩,⟨(R u121 Z1279 121),(R Z4925 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z5683 u120 120),Z2242,Z2242⟩,⟨Z3098,(R Z6890 u74 74),Z3098,Z3098⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4244,(R (R Z7485 u64 64) u110 110),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),(R (R Z5053 u15 15) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5958 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,Z7028,Z3357,Z3357⟩⟩,⟨⟨Z859,(R Z4478 u107 107),Z7658,Z859⟩,⟨Z1790,(R Z5194 u26 26),Z1790,Z1790⟩,⟨(R Z2718 u120 120),(R Z6334 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3595,(R (R Z7136 u64 64) u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3679,(R (R Z7171 u64 64) u74 74),(R u1 Z10 1)⟩,⟨(R Z942 u27 27),Z4522,(R (R Z7684 u64 64) u110 110),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),Z5256,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6482,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3873,Z7295,(R u68 Z173 68)⟩,⟨Z1153,Z4689,(R Z7816 u64 64),Z1153⟩,⟨Z2027,(R (R Z5412 u26 26) u120 120),Z2027,Z2027⟩,⟨(R u121 Z2941 121),Z6803,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4154 u86 86) u107 107),Z7434,(R u68 Z379 68)⟩,⟨(R u91 Z1381 91),(R (R Z4951 u15 15) u26 26),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2336,(R Z5743 u120 120),Z2336,Z2336⟩,⟨(R Z3181 u64 64),Z6932,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4291 u26 26),Z7552,(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u91 Z1597 91),(R (R (R Z5084 u26 26) u86 86) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2611,(R Z6100 u64 64),Z2611,Z2611⟩,⟨Z3424,(R (R Z7067 u64 64) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7199,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4549,(R Z7704 u64 64),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z5307 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6630,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,Z3930,Z7338,Z225⟩,⟨Z1182,(R Z4714 u120 120),(R Z7836 u64 64),Z1182⟩,⟨(R u112 Z2067 112),Z5540,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6831,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z493,(R Z4180 u86 86),Z7453,Z493⟩,⟨(R u91 Z1423 91),(R Z4999 u15 15),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z5810 u107 107),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3243,Z6968,Z3243,Z3243⟩⟩,⟨⟨Z745,(R Z4312 u26 26),Z7621,Z745⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5140 u86 86),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2663,(R (R Z6166 u64 64) u74 74),Z2663,Z2663⟩,⟨Z3495,(R Z7089 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,Z7236,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4614 u107 107),(R Z7744 u110 110),(R u53 Z1027 53)⟩,⟨Z1949,(R Z5357 u26 26),Z1949,Z1949⟩,⟨(R u117 Z2844 117),(R Z6730 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z310,(R Z4080 u15 15),(R Z7387 u64 64),Z310⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z4909 u15 15) u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5580,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3072,Z6869,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),Z4222,Z7471,(R u4 Z564 4)⟩,⟨Z1476,(R (R Z5032 u15 15) u120 120),Z1476,Z1476⟩,⟨(R u112 Z2497 112),(R Z5859 u120 120),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3318,(R Z7008 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4408 u120 120),Z7643,(R u112 (R u78 Z788 78) 112)⟩,⟨(R u106 Z1740 106),(R Z5178 u86 86),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2690,Z6288,Z2690,Z2690⟩,⟨Z3538,(R (R Z7117 u64 64) u74 74),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3829,Z7263,(R u4 Z156 4)⟩,⟨Z1088,Z4644,(R Z7768 u64 64),Z1088⟩,⟨Z1984,(R (R Z5388 u26 26) u107 107),Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z6757,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4114 u15 15),Z7414,(R u4 Z341 4)⟩,⟨Z1319,(R Z4931 u15 15),Z1319,Z1319⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5698 u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3102,(R Z6895 u74 74),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z628 78),(R Z4257 u26 26),Z7499,(R u78 Z628 78)⟩,⟨Z1533,(R Z5062 u86 86),Z1533,Z1533⟩,⟨Z2560,Z5982,Z2560,Z2560⟩,⟨Z3375,(R Z7035 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z888 u26 26),Z4493,(R Z7663 u110 110),(R Z888 u26 26)⟩,⟨(R Z1815 u107 107),(R Z5200 u26 26),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2725 53),(R Z6348 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3615,(R (R Z7144 u64 64) u74 74),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,Z7182,(R u1 Z14 1)⟩,⟨(R u91 Z954 91),Z4532,Z7688,(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),(R Z5264 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R Z6492 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3877,Z7301,(R u1 Z180 1)⟩,⟨Z1160,(R Z4693 u120 120),Z7820,Z1160⟩,⟨Z2033,(R Z5416 u26 26),Z2033,Z2033⟩,⟨(R u121 Z2945 121),Z6818,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4160 u86 86),Z7439,(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),(R Z4971 u15 15),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2346 u110 110),(R Z5748 u120 120),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3199,Z6936,Z3199,Z3199⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4298 u26 26) u120 120),(R Z7566 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u32 Z1607 32),(R Z5103 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,(R Z6114 u74 74),Z2635,Z2635⟩,⟨Z3443,(R Z7072 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,Z7209,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z4591 u107 107),Z7718,(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z5328 u26 26),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z6650 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z251,(R Z3958 u120 120),(R Z7342 u64 64),Z251⟩,⟨(R u32 Z1190 32),Z4721,Z7840,(R u32 Z1190 32)⟩,⟨(R u57 Z2095 57),(R Z5557 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3001 57),Z6839,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4185 u86 86),(R Z7457 u110 110),(R u91 Z525 91)⟩,⟨Z1435,(R Z5007 u15 15),Z1435,Z1435⟩,⟨(R u112 Z2435 112),(R Z5816 u107 107),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3247,Z6976,Z3247,Z3247⟩⟩,⟨⟨Z749,Z4379,(R Z7628 u110 110),Z749⟩,⟨(R u65 Z1689 65),(R Z5145 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6186,Z2668,Z2668⟩,⟨Z3503,(R Z7105 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,Z7242,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4620 u107 107),Z7752,(R u53 Z1038 53)⟩,⟨Z1963,(R Z5361 u26 26),Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R Z6736 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z321,(R Z4090 u15 15),(R Z7397 u64 64),Z321⟩,⟨(R (R Z1256 u26 26) u27 27),(R (R Z4915 u15 15) u86 86),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2194,Z5584,Z2194,Z2194⟩,⟨(R Z3077 u64 64),(R Z6877 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4233,(R Z7475 u110 110),(R u68 Z581 68)⟩,⟨Z1485,(R (R Z5043 u15 15) u120 120),Z1485,Z1485⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z5864 u120 120),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3335,(R Z7018 u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z814 1),Z4414,Z7650,(R u1 Z814 1)⟩,⟨(R u106 Z1752 106),(R Z5182 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2696,Z6302,Z2696,Z2696⟩,⟨Z3559,(R Z7123 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,Z7276,(R u68 Z161 68)⟩,⟨Z1098,(R Z4677 u120 120),(R Z7781 u64 64),Z1098⟩,⟨Z2001,(R Z5394 u26 26),Z2001,Z2001⟩,⟨(R u57 Z2926 57),Z6767,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4122 u86 86),(R Z7422 u64 64),(R u4 Z351 4)⟩,⟨Z1336,(R Z4935 u15 15),Z1336,Z1336⟩,⟨(R u106 Z2282 106),(R Z5704 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6899 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4267 u26 26),(R Z7508 u110 110),(R u78 Z633 78)⟩,⟨Z1553,(R Z5068 u86 86),Z1553,Z1553⟩,⟨Z2583,Z6006,Z2583,Z2583⟩,⟨Z3382,(R Z7041 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z894,(R Z4500 u120 120),(R Z7669 u110 110),Z894⟩,⟨(R u4 Z1822 4),(R Z5205 u26 26),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R Z6400 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3632,(R Z7155 u74 74),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7191,(R u65 Z20 65)⟩,⟨Z966,Z4536,(R Z7696 u64 64),Z966⟩,⟨Z1871,(R (R Z5281 u107 107) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6528,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,Z7318,(R u65 Z206 65)⟩,⟨Z1169,Z4697,Z7825,Z1169⟩,⟨Z2046,Z5527,Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z6823,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4169 u86 86),(R Z7443 u64 64),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),(R Z4976 u15 15),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z5794 u107 107),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R Z3209 u110 110),Z6941,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z736,(R Z4303 u26 26),Z7586,Z736⟩,⟨(R u32 Z1612 32),(R (R Z5111 u86 86) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2646,(R Z6130 u74 74),Z2646,Z2646⟩,⟨Z3469,(R Z7076 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3749,Z7225,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4600 u107 107),(R Z7722 u64 64),(R u68 Z1008 68)⟩,⟨Z1931,(R Z5334 u26 26),Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z6666,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4056 u15 15),Z7359,(R u78 Z269 78)⟩,⟨(R u32 Z1197 32),Z4727,(R Z7848 u64 64),(R u32 Z1197 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5564,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),(R Z6852 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4192 u26 26),Z7461,(R u4 Z548 4)⟩,⟨Z1450,(R (R Z5021 u15 15) u107 107),Z1450,Z1450⟩,⟨Z2447,(R Z5832 u120 120),Z2447,Z2447⟩,⟨Z3260,(R Z6981 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z754,Z4392,Z7635,Z754⟩,⟨(R u65 Z1700 65),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z6234,Z2673,Z2673⟩,⟨Z3524,(R Z7109 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3800,Z7250,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4630,Z7757,(R u117 Z1064 117)⟩,⟨(R Z1972 u110 110),(R Z5368 u26 26),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2881 u64 64),(R Z6742 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z329,(R Z4099 u15 15),Z7402,Z329⟩,⟨(R u121 Z1271 121),(R (R Z4919 u15 15) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,(R Z5659 u120 120),Z2210,Z2210⟩,⟨Z3093,(R Z6884 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z595 u74 74),(R Z4240 u120 120),Z7481,(R Z595 u74 74)⟩,⟨Z1498,(R Z5048 u15 15),Z1498,Z1498⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z5869 u120 120),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3351,(R Z7023 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4420,Z7654,(R u65 Z845 65)⟩,⟨Z1771,(R (R Z5187 u86 86) u120 120),Z1771,Z1771⟩,⟨(R Z2714 u120 120),Z6316,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3589,(R Z7131 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,(R Z7282 u64 64),(R u68 Z165 68)⟩,⟨Z1102,Z4681,(R (R Z7793 u64 64) u110 110),Z1102⟩,⟨Z2010,(R (R Z5404 u26 26) u120 120),Z2010,Z2010⟩,⟨(R u121 Z2930 121),Z6785,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4127 u26 26) u86 86),Z7426,(R u68 Z365 68)⟩,⟨(R Z1340 u74 74),(R (R Z4941 u15 15) u26 26),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2299,(R (R Z5721 u107 107) u120 120),Z2299,Z2299⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6905,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z639,(R (R Z4278 u26 26) u107 107),Z7516,Z639⟩,⟨Z1568,(R Z5072 u86 86),Z1568,Z1568⟩,⟨Z2600,Z6038,Z2600,Z2600⟩,⟨Z3390,(R Z7047 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R Z913 u86 86),Z4506,Z7673,(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),Z5227,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R (R Z7159 u74 74) u110 110),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,(R (R Z7166 u64 64) u74 74),(R u1 Z7 1)⟩,⟨(R Z938 u27 27),Z4512,(R Z7681 u64 64),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),Z5233,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6466,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3862,(R (R Z7289 u64 64) u110 110),(R u68 Z170 68)⟩,⟨Z1146,Z4686,Z7806,Z1146⟩,⟨Z2024,(R Z5409 u26 26),Z2024,Z2024⟩,⟨(R u121 Z2937 121),Z6790,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4145 u86 86),Z7431,(R u68 Z373 68)⟩,⟨(R u91 Z1374 91),(R (R (R Z4948 u15 15) u26 26) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2319,Z5738,Z2319,Z2319⟩,⟨Z3178,(R Z6916 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z686 78),(R Z4284 u26 26),Z7537,(R u78 Z686 78)⟩,⟨Z1594,(R (R Z5080 u26 26) u86 86),Z1594,Z1594⟩,⟨Z2608,Z6078,Z2608,Z2608⟩,⟨Z3418,(R Z7056 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3726,Z7196,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z4544,(R Z7701 u110 110),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5301,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R Z6554 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,Z7334,(R u65 Z214 65)⟩,⟨Z1179,Z4706,(R Z7832 u64 64),Z1179⟩,⟨(R u112 Z2058 112),Z5536,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2977 121),(R Z6828 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4177 u86 86),Z7450,(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1413 32),(R Z4996 u15 15),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,(R (R Z5807 u107 107) u120 120),Z2415,Z2415⟩,⟨(R Z3235 u64 64),Z6957,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z742,(R Z4308 u26 26),Z7615,Z742⟩,⟨(R u32 Z1623 32),(R Z5135 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,(R Z6158 u74 74),Z2660,Z2660⟩,⟨Z3488,(R (R Z7081 u64 64) u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,Z7232,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4610 u107 107),(R Z7732 u64 64),(R u68 Z1016 68)⟩,⟨Z1942,(R Z5352 u26 26),Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z6716,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4068 u15 15),(R Z7382 u64 64),(R Z303 u15 15)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z4904 u15 15) u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u106 Z2176 106),(R Z5577 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6866,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4212,(R Z7467 u64 64),(R u4 Z560 4)⟩,⟨Z1471,(R (R Z5027 u15 15) u107 107),Z1471,Z1471⟩,⟨(R u112 Z2488 112),Z5854,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u112 Z3302 112),Z6995,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4404,Z7640,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1735,(R (R Z5168 u86 86) u120 120),Z1735,Z1735⟩,⟨Z2679,Z6266,Z2679,Z2679⟩,⟨Z3533,(R (R Z7114 u74 74) u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R Z7256 u64 64),(R u4 Z153 4)⟩,⟨Z1078,Z4640,(R Z7763 u110 110),Z1078⟩,⟨Z1979,(R (R Z5384 u26 26) u107 107),Z1979,Z1979⟩,⟨(R u57 Z2914 57),Z6749,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4109 u15 15),(R Z7410 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z4926 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z5685,Z2250,Z2250⟩,⟨Z3099,(R Z6891 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4246,Z7486,(R (R Z623 u14 14) u15 15)⟩,⟨Z1509,(R Z5054 u15 15),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5962,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z7030 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z864,Z4482,(R Z7659 u64 64),Z864⟩,⟨Z1803,(R Z5196 u26 26),Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z6338,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,(R Z7139 u74 74),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R (R Z7172 u64 64) u74 74),(R u1 Z11 1)⟩,⟨(R u91 Z948 91),Z4524,Z7685,(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),(R Z5259 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6486,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3874,Z7296,(R u68 Z174 68)⟩,⟨Z1154,Z4690,(R Z7817 u64 64),Z1154⟩,⟨Z2028,(R (R Z5413 u26 26) u120 120),Z2028,Z2028⟩,⟨(R u121 Z2942 121),Z6804,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,(R (R Z4156 u86 86) u107 107),Z7435,Z384⟩,⟨(R u91 Z1384 91),(R Z4967 u15 15),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2342 u110 110),Z5744,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3182 u64 64),Z6933,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4292 u26 26),Z7555,(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R u91 Z1598 91),(R (R Z5085 u26 26) u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2613,(R Z6102 u74 74),Z2613,Z2613⟩,⟨Z3425,(R Z7068 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7200,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z4550,Z7706,(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R Z5308 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z6641,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z3938 u107 107),(R Z7339 u110 110),Z228⟩,⟨(R u32 Z1184 32),(R Z4716 u120 120),(R Z7837 u110 110),(R u32 Z1184 32)⟩,⟨(R u112 Z2071 112),(R Z5554 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2981 121),Z6833,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4181 u86 86),Z7454,(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1424 91),(R Z5000 u15 15),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2429 112),(R (R Z5811 u107 107) u120 120),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3244,(R Z6970 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z746,Z4374,(R Z7622 u64 64),Z746⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5142 u86 86),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2665,(R (R Z6168 u64 64) u74 74),Z2665,Z2665⟩,⟨Z3498,(R Z7093 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R Z7237 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4616 u107 107),(R Z7747 u64 64),(R u53 Z1030 53)⟩,⟨Z1954,(R Z5358 u26 26),Z1954,Z1954⟩,⟨(R u117 Z2845 117),(R Z6731 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z311,(R (R Z4086 u15 15) u107 107),Z7390,Z311⟩,⟨Z1235,(R (R Z4910 u15 15) u86 86),Z1235,Z1235⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5581 u120 120),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z3073 u64 64),Z6872,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4224,Z7472,(R u4 Z566 4)⟩,⟨Z1479,(R Z5033 u15 15),Z1479,Z1479⟩,⟨(R u112 Z2498 112),Z5860,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3321,(R Z7015 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4410,Z7646,(R u112 (R u78 Z797 78) 112)⟩,⟨(R u106 Z1743 106),(R (R Z5179 u86 86) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2691,Z6294,Z2691,Z2691⟩,⟨Z3539,(R Z7119 u74 74),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,Z7272,(R u4 Z157 4)⟩,⟨Z1090,Z4646,(R Z7778 u110 110),Z1090⟩,⟨Z1986,(R (R Z5389 u26 26) u107 107),Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z6758,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4116 u15 15),Z7416,(R u4 Z345 4)⟩,⟨Z1325,(R Z4932 u15 15),Z1325,Z1325⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5700,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3103,(R Z6896 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z629 78),(R Z4258 u26 26),Z7501,(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),(R (R Z5064 u86 86) u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,Z5986,Z2576,Z2576⟩,⟨Z3376,(R Z7036 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z889 u26 26),Z4494,Z7665,(R Z889 u26 26)⟩,⟨(R Z1816 u107 107),(R Z5202 u26 26),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3617,(R (R Z7151 u64 64) u74 74),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,Z7186,(R u1 Z15 1)⟩,⟨Z956,Z4533,Z7691,Z956⟩,⟨(R u68 Z1862 68),Z5267,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6510,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z182 1),Z3878,Z7305,(R u1 Z182 1)⟩,⟨Z1161,(R Z4694 u120 120),Z7821,Z1161⟩,⟨Z2036,(R Z5417 u26 26),Z2036,Z2036⟩,⟨Z2946,Z6820,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z398 1),(R Z4165 u86 86),(R Z7440 u110 110),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),(R Z4973 u15 15),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2347,(R Z5749 u120 120),Z2347,Z2347⟩,⟨(R Z3205 u110 110),Z6937,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z732,(R (R Z4300 u26 26) u120 120),Z7567,Z732⟩,⟨(R u32 Z1608 32),(R Z5104 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,(R Z6118 u74 74),Z2639,Z2639⟩,⟨Z3445,(R Z7073 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z7213,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z4592 u107 107),(R Z7719 u110 110),(R u68 Z1002 68)⟩,⟨Z1919,(R Z5329 u26 26),Z1919,Z1919⟩,⟨(R u53 Z2807 53),Z6654,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3962,Z7344,(R Z254 u14 14)⟩,⟨(R u32 Z1191 32),Z4722,(R Z7841 u64 64),(R u32 Z1191 32)⟩,⟨(R u57 Z2100 57),Z5561,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3002 57),Z6845,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4186 u86 86),Z7458,(R u91 Z531 91)⟩,⟨Z1436,(R (R Z5008 u15 15) u120 120),Z1436,Z1436⟩,⟨(R u112 Z2436 112),Z5823,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3254,Z6977,Z3254,Z3254⟩⟩,⟨⟨Z750,Z4380,(R Z7632 u64 64),Z750⟩,⟨(R u65 Z1692 65),(R Z5146 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6206,Z2669,Z2669⟩,⟨Z3505,(R (R Z7106 u64 64) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,Z7243,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1039 53),Z4625,(R Z7753 u64 64),(R u53 Z1039 53)⟩,⟨Z1966,(R Z5362 u26 26),Z1966,Z1966⟩,⟨Z2875,(R Z6737 u74 74),Z2875,Z2875⟩⟩,⟨⟨Z323,(R Z4091 u15 15),Z7398,Z323⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4916 u15 15) u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,Z5586,Z2196,Z2196⟩,⟨(R Z3078 u64 64),(R (R Z6880 u64 64) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4234,Z7476,(R u68 Z589 68)⟩,⟨Z1495,(R Z5044 u15 15),Z1495,Z1495⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z5865 u120 120),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3337,Z7019,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),Z4415,(R Z7651 u64 64),(R u1 Z825 1)⟩,⟨(R u106 Z1755 106),(R (R Z5183 u86 86) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2706,Z6306,Z2706,Z2706⟩,⟨Z3583,(R Z7126 u74 74),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,Z7278,(R u68 Z162 68)⟩,⟨Z1099,(R Z4678 u120 120),Z7782,Z1099⟩,⟨Z2002,(R Z5395 u26 26),Z2002,Z2002⟩,⟨(R u57 Z2927 57),Z6781,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4124 u86 86),Z7423,(R u4 Z352 4)⟩,⟨(R Z1337 u74 74),(R Z4936 u15 15),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2284 106),Z5705,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6900 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4268 u26 26),Z7509,(R u78 Z634 78)⟩,⟨(R u32 Z1555 32),(R (R Z5069 u86 86) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,Z6022,Z2585,Z2585⟩,⟨Z3384,(R Z7042 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z899,Z4501,Z7670,Z899⟩,⟨(R u4 Z1825 4),(R Z5206 u26 26),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3633,(R Z7156 u74 74),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7192,(R u65 Z21 65)⟩,⟨Z970,(R Z4538 u120 120),Z7697,Z970⟩,⟨(R u53 Z1874 53),(R Z5288 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6530 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R Z7319 u64 64),(R u65 Z207 65)⟩,⟨Z1172,Z4701,(R Z7827 u110 110),Z1172⟩,⟨(R Z2052 u48 48),(R Z5528 u120 120),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2973 121),Z6824,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4173 u86 86) u120 120),Z7444,(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),(R Z4977 u15 15),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z5802 u107 107),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3211,Z6943,Z3211,Z3211⟩⟩,⟨⟨Z737,(R Z4304 u26 26),(R Z7587 u64 64),Z737⟩,⟨(R u32 Z1614 32),(R Z5113 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2647,(R Z6134 u74 74),Z2647,Z2647⟩,⟨Z3470,(R Z7077 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,Z7227,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4602 u107 107),(R Z7726 u64 64),(R u68 Z1010 68)⟩,⟨Z1933,(R (R Z5336 u26 26) u120 120),Z1933,Z1933⟩,⟨(R u53 Z2817 53),(R Z6670 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4057 u15 15) u26 26),(R Z7361 u64 64),(R Z277 u86 86)⟩,⟨Z1198,Z4728,(R Z7849 u110 110),Z1198⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5572,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3026 121),Z6854,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4198,Z7462,(R u4 Z551 4)⟩,⟨Z1461,(R (R Z5023 u15 15) u107 107),Z1461,Z1461⟩,⟨(R Z2453 u107 107),(R Z5833 u120 120),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3261,Z6983,Z3261,Z3261⟩⟩,⟨⟨Z755,Z4397,Z7636,Z755⟩,⟨Z1706,(R (R Z5162 u86 86) u107 107),Z1706,Z1706⟩,⟨Z2674,Z6242,Z2674,Z2674⟩,⟨Z3527,(R Z7110 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3801,Z7251,(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4634 u120 120),(R Z7758 u64 64),(R u117 Z1065 117)⟩,⟨(R Z1974 u110 110),(R (R Z5369 u26 26) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2882,(R Z6743 u74 74),Z2882,Z2882⟩⟩,⟨⟨Z330,(R Z4100 u15 15),Z7404,Z330⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4920 u15 15) u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2212,Z5661,Z2212,Z2212⟩,⟨Z3095,(R Z6886 u74 74),Z3095,Z3095⟩⟩,⟨⟨Z599,Z4241,(R Z7482 u64 64),Z599⟩,⟨Z1499,(R Z5049 u15 15),Z1499,Z1499⟩,⟨Z2507,(R Z5870 u120 120),Z2507,Z2507⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),Z4469,Z7655,(R u65 Z849 65)⟩,⟨Z1773,(R (R Z5188 u86 86) u120 120),Z1773,Z1773⟩,⟨(R Z2715 u120 120),Z6322,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3591,(R (R Z7133 u74 74) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,Z7285,(R u68 Z166 68)⟩,⟨Z1129,Z4682,(R Z7795 u64 64),Z1129⟩,⟨Z2012,(R Z5405 u26 26),Z2012,Z2012⟩,⟨(R u121 Z2932 121),Z6786,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4128 u26 26) u86 86),Z7427,(R u68 Z366 68)⟩,⟨(R u91 Z1368 91),(R (R (R Z4943 u15 15) u26 26) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2304,(R Z5723 u107 107),Z2304,Z2304⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6910,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z641,(R (R Z4280 u26 26) u107 107),Z7520,Z641⟩,⟨(R u91 Z1590 91),(R (R Z5074 u26 26) u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2601,Z6042,Z2601,Z2601⟩,⟨Z3412,(R Z7048 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z914,Z4507,(R Z7674 u110 110),Z914⟩,⟨(R u4 Z1833 4),Z5229,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z6430,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3642,(R Z7160 u74 74),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
