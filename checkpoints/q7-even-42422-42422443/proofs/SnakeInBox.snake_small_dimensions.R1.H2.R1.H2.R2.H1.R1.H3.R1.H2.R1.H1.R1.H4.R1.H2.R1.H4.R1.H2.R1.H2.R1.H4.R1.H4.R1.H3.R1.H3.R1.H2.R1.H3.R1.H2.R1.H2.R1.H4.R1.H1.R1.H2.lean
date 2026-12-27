import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s23610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008871808172037) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 1144046255204073524) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 855766396733489174) (lf 14027399365) (lf 14027399365)) (lf 141303419117745)) (node (node (lf 1384593) (lf 1135009369605242938) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 1144026463994560588) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912656949392) (lf 122056796831776) (lf 114912656949392) (lf 114912656949392)) (lf 1153060609606910172)) (node (node (lf 12013707411) (lf 9297942734051098345516) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 891803993939427366) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072797) (lf 999903582021468198) (lf 2072797) (lf 2072797)) (lf 3227943)) (node (node (lf 120958896783500) (lf 8855274920576303972398) (lf 120958896783500) (lf 120958896783500)) (node (lf 17114325167) (lf 1153003977508569102) (lf 17114325167) (lf 17114325167)) (node (lf 614443) (lf 1153042463503122492) (lf 614443) (lf 614443)) (lf 3440993))) (node (node (node (lf 1204359) (lf 1080959577006932014) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 981884780365398070) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140421) (lf 7674674279463350894614) (lf 51132727140421) (lf 51132727140421)) (lf 111830139851395718072385586)) (node (node (lf 13624254603) (lf 1144026464598868044) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 1080990361923141710) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787653) (lf 122058139172896) (lf 14832787653) (lf 14832787653)) (lf 17249067249)) (node (node (lf 12282175639) (lf 9297978762848117375020) (lf 12282175639) (lf 12282175639)) (node (lf 1405154423445192728) (lf 138003609075782) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15637979301) (lf 999900284157624368) (lf 15637979301) (lf 15637979301)) (lf 3473719)) (node (node (lf 122058542596238) (lf 1135002771931185198) (lf 122058542596238) (lf 122058542596238)) (node (lf 17248526513) (lf 7969930266636251168782) (lf 17248526513) (lf 17248526513)) (node (lf 7584194605) (lf 999907982081310788) (lf 7584194605) (lf 7584194605)) (lf 3285391))) (node (node (node (lf 1351813) (lf 8926183476) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 918836584336949306) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1153035863883120662) (lf 114912724033677) (lf 114912724033677)) (lf 2023607)) (node (node (lf 1171471) (lf 131950455947350) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9298194960918998990938) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419557713788950) (lf 122059078811680) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178765)) (node (node (lf 12416393365) (lf 1080958476085739564) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 1153003977374351372) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805189808295) (lf 999920075367219248) (lf 135805189808295) (lf 135805189808295)) (lf 3547567)) (node (node (lf 11611185315) (lf 1080963973643681844) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 999883789603913748) (lf 13758931139) (lf 13758931139)) (node (lf 8523751535) (lf 140752388227152) (lf 8523751535) (lf 8523751535)) (lf 3441021))) (node (node (node (lf 335877) (lf 1080963975053443126) (lf 335877) (lf 335877)) (node (lf 6936768500368374268044) (lf 8855419042361449857082) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758518798) (lf 999900282681229338) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1024123)) (node (node (lf 5436088337) (lf 1135033558995271782) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 846758100450377748) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610379350171) (lf 1153024869706203172) (lf 122610379350171) (lf 122610379350171)) (lf 3227927)) (node (node (lf 12550627475) (lf 918829986595897390) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 1153022669072302092) (lf 16980091053) (lf 16980091053)) (node (lf 15638257865) (lf 1044957171689521208) (lf 15638257865) (lf 15638257865)) (lf 3211601)) (node (node (lf 127005875298467) (lf 1135019264605519924) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457193447558) (lf 1153024868632461332) (lf 126457193447558) (lf 126457193447558)) (lf 1974385) (lf 783720902222528556)))) (node (node (node (node (lf 286727) (lf 819750798753185838) (lf 286727) (lf 286727)) (node (lf 12416524455) (lf 8486340043499488362550) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 140747554947094) (lf 15638077641) (lf 15638077641)) (lf 9445818464107209818288)) (node (node (lf 1646761) (lf 1144016568994218042) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 8855473095452583051340) (lf 105015240155279) (lf 105015240155279)) (node (lf 1080978823225868432) (lf 936839987327189024) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 14093884496544902529086)) (node (node (lf 14161207443) (lf 94563234906156) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 846777891659677752) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241853521) (lf 999907980068044838) (lf 6241853521) (lf 6241853521)) (lf 3375405)) (node (node (lf 14966546583) (lf 918829987267182638) (lf 14966546583) (lf 14966546583)) (node (lf 12819325103) (lf 972855590743441422) (lf 12819325103) (lf 12819325103)) (node (lf 1941707) (lf 7674737351848366751806) (lf 1941707) (lf 1941707)) (lf 3408231))) (node (node (node (lf 1335435) (lf 1135002771930857479) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1144014369366655030) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 999902481436082198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056403)) (node (node (lf 7453250302387237781643) (lf 126450682937351) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 1144046255204073550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832836757) (lf 972880879511109664) (lf 14832836757) (lf 14832836757)) (lf 3162371)) (node (node (lf 2214797335) (lf 837764094462738476) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 138003609256028) (lf 12416639145) (lf 12416639145)) (node (lf 15570862244) (lf 999903582692556848) (lf 15570862244) (lf 15570862244)) (lf 3277113)) (node (node (lf 11208532131) (lf 9298140893534214635566) (lf 11208532131) (lf 11208532131)) (node (lf 140750240579760) (lf 999917874062229518) (lf 140750240579760) (lf 140750240579760)) (node (lf 1974509) (lf 999913479773749318) (lf 1974509) (lf 1974509)) (lf 3457393))) (node (node (node (lf 188423) (lf 126452763508788) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 9298077849736501100602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1153042460952985622) (lf 130305886822541) (lf 130305886822541)) (lf 17249001689)) (node (node (lf 11745239183) (lf 139647037456470) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 9372081016405773746266) (lf 3691421747) (lf 3691421747)) (node (lf 5973401625) (lf 140751447654432) (lf 5973401625) (lf 5973401625)) (lf 3162383)) (node (node (lf 1270046982567772170) (lf 1080958476085805100) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224218816401005428890) (lf 936825693675978764) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108013067185733798) (lf 1153024871048380472) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3260741)) (node (node (lf 30239724216359) (lf 102259816349748) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646789) (lf 846758097832902676) (lf 1646789) (lf 1646789)) (node (lf 7449927759) (lf 140752388292696) (lf 7449927759) (lf 7449927759)) (lf 3359103))) (node (node (node (lf 598041) (lf 1144014369366392839) (lf 598041) (lf 598041)) (node (lf 8707709974640019669132) (lf 9298194943326812946490) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465229) (lf 1153025968546758682) (lf 5436465229) (lf 5436465229)) (lf 2072827)) (node (node (lf 14026940559) (lf 1144046255673950320) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 846761398985261082) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224362949183415074970) (lf 999917875538624548) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195163)) (node (node (lf 12684845205) (lf 1080959575597154350) (lf 12684845205) (lf 12684845205)) (node (lf 69823216705583) (lf 999906878811570188) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908905) (lf 1153029269363392572) (lf 1908905) (lf 1908905)) (lf 3227993)) (node (node (lf 8486322021408760414342) (lf 139646433083444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 7674728321559367811092) (lf 5973286983) (lf 5973286983)) (lf 111225344864161882050265136) (lf 837764097616855084)))) (node (node (node (node (lf 286739) (lf 918829990555516974) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 918834384776822838) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1153011674626949142) (lf 6107537483) (lf 6107537483)) (lf 958563)) (node (node (lf 1812045835) (lf 981896878013235276) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 9372026965513663807564) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794259) (lf 846773490995822624) (lf 1794259) (lf 1794259)) (lf 9445881521099734106302)) (node (node (lf 1243022086067363844) (lf 1135001672419278892) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 7010591510958326464662) (lf 891816086956720188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520221225040) (lf 999913477626265638) (lf 193520221225040) (lf 193520221225040)) (lf 3178801)) (node (node (lf 12819030159) (lf 981880382318821422) (lf 12819030159) (lf 12819030159)) (node (lf 12819341497) (lf 999890386271125518) (lf 12819341497) (lf 12819341497)) (node (lf 1958059) (lf 8117504245614475083838) (lf 1958059) (lf 1958059)) (lf 3228009))) (node (node (node (lf 1597603) (lf 1144009971924451374) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 9371927874227233570870) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939107644646129676) (lf 999903580947726358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523800679)) (node (node (lf 9887797121270329483268) (lf 138546787237893) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 1135026961187029078) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960776290452) (lf 936853181466918944) (lf 120960776290452) (lf 120960776290452)) (lf 3514795)) (node (node (lf 3825410069) (lf 9371783753541599313964) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 7674485122781442850828) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 1153030368069730352) (lf 61029808136231) (lf 61029808136231)) (lf 3440955)) (node (node (lf 12013854883) (lf 9371981913024715604014) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1044957168870948878) (lf 4765294659) (lf 4765294659)) (node (lf 2072813) (lf 1153042464174211142) (lf 2072813) (lf 2072813)) (lf 3506547))) (node (node (node (lf 1237127) (lf 837769590141796359) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1135009369000886330) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 122056125710362) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248886969)) (node (node (lf 1140973581) (lf 1135026961925505114) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 9372081028500401651824) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 140752253059104) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 1269907) (lf 9298140892434703007788) (lf 1269907) (lf 1269907)) (node (lf 68723570860085) (lf 7231862344203410636812) (lf 68723570860085) (lf 68723570860085)) (node (lf 1621353597059530792) (lf 999907981276004408) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3457357)) (node (node (lf 88859811120682653817520134) (lf 1080966172666970164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 1153011674492731412) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449731119) (lf 140753059430504) (lf 7449731119) (lf 7449731119)) (lf 3473791))) (node (node (node (lf 1253511) (lf 102263507566650) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 9372080998813587701818) (lf 34637904994343) (lf 34637904994343)) (node (lf 7583965261) (lf 8117504225823265783834) (lf 7583965261) (lf 7583965261)) (lf 2072701)) (node (node (lf 936845489248256140) (lf 1144052852743716988) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638441930775) (lf 14898978848) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389369947) (lf 1153018272770555942) (lf 8389369947) (lf 8389369947)) (lf 3244321)) (node (node (lf 14832607387) (lf 819750794927980590) (lf 14832607387) (lf 14832607387)) (node (lf 12819325111) (lf 1153035863212032012) (lf 12819325111) (lf 12819325111)) (node (lf 893027) (lf 7969930291925018607676) (lf 893027) (lf 893027)) (lf 3391835)) (node (node (lf 2751782949) (lf 139646433148980) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1153035863748902932) (lf 7047028805) (lf 7047028805)) (lf 132507192074449) (lf 918828887084204039)))) (node (node (node (node (lf 1204357) (lf 95663283355655) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9371864823832450269238) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1153012774138593302) (lf 13758980235) (lf 13758980235)) (lf 974931)) (node (node (lf 2885804043) (lf 1135019265344110668) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 139646433149006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 122057602236448) (lf 14698569875) (lf 14698569875)) (lf 17249067261)) (node (node (lf 10256632912558071889926) (lf 819749695416352812) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 122058407960636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 811075) (lf 1044957170481561638) (lf 811075) (lf 811075)) (lf 3424565)) (node (node (lf 104463940632718) (lf 1144009971320078382) (lf 104463940632718) (lf 104463940632718)) (node (lf 17248542905) (lf 1153024868229808142) (lf 17248542905) (lf 17248542905)) (node (lf 1126030764565676202) (lf 1153040264614051902) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3391851))) (node (node (node (lf 303109) (lf 112159112134708) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 9298239977124063477814) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 999907978994302998) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 11611021453) (lf 139647037456462) (lf 11611021453) (lf 11611021453)) (node (lf 16174686383) (lf 1135039055815114838) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 140750239547424) (lf 48934106488855) (lf 48934106488855)) (lf 3227913)) (node (node (lf 5973155865) (lf 8486421102795223040044) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 999880490532110348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108203214782563297027211302) (lf 1153035865627951152) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244349)) (node (node (lf 10773096719422698307588) (lf 837769590141796404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 945866985711370435) (lf 6789077440436839301140) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16980484269) (lf 1153040265822011472) (lf 16980484269) (lf 16980484269)) (lf 3219847))) (node (node (node (lf 139271) (lf 100064484311094) (lf 139271) (lf 139271)) (node (lf 130304812916909) (lf 1080966172667199546) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523139599) (lf 999890387076431898) (lf 44535523139599) (lf 44535523139599)) (lf 140753999036600)) (node (node (lf 2214731789) (lf 1144034161180262490) (lf 2214731789) (lf 2214731789)) (node (lf 837769598262853778) (lf 846754801915494414) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696388745191374874) (lf 999890387747520548) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293461)) (node (node (lf 14698111123) (lf 9298239971626505338924) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 1153012773467504652) (lf 12685107373) (lf 12685107373)) (node (lf 1908967) (lf 1153035866164822072) (lf 1908967) (lf 1908967)) (lf 3440975)) (node (node (lf 127005338443943) (lf 112155958018100) (lf 127005338443943) (lf 127005338443943)) (node (lf 109964519030918) (lf 1153018271562596372) (lf 109964519030918) (lf 109964519030918)) (lf 17114718439) (lf 100064618266629))) (node (node (node (lf 1253509) (lf 1035930175722176519) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 981896874993303628) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553901283135817486237712) (lf 1153042461221421082) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 14020088513050675347516)) (node (node (lf 1812127763) (lf 6715398563727063498796) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 846766896543399972) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 999902482509824038) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 14832607373) (lf 837765193437495342) (lf 14832607373) (lf 14832607373)) (node (lf 12819292335) (lf 140752387670028) (lf 12819292335) (lf 12819292335)) (node (lf 909387) (lf 8117540273311982485564) (lf 909387) (lf 909387)) (lf 3539291)) (node (node (lf 3288670245) (lf 1080990361923141684) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 999883789738131478) (lf 13490512069) (lf 13490512069)) (lf 132507057856689) (lf 1035922479140667399))))) (node (node (node (node (node (lf 155653) (lf 1144008872278605868) (lf 155653) (lf 155653)) (node (lf 7046897705) (lf 1144052852273938484) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 936831191234117654) (lf 14564270277) (lf 14564270277)) (lf 9445818464107210014928)) (node (node (lf 1646737) (lf 1135009369739460666) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 8855419052257054507084) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823225868432) (lf 140748494503968) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1139548160517701820)) (node (node (lf 14161191059) (lf 9371729710346070769708) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 140754334040102) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980353229) (lf 1153025969352065062) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 120958896734348) (lf 9297996778346138517550) (lf 120958896734348) (lf 120958896734348)) (node (lf 2089151) (lf 1153006176531857422) (lf 2089151) (lf 2089151)) (node (lf 109412288176133264657432618) (lf 140752388063292) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490145))) (node (node (node (lf 1335431) (lf 1080959575597105159) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1035927976699150390) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 8117396137233185439766) (lf 44535388872717) (lf 44535388872717)) (lf 2056439)) (node (node (lf 10403045515) (lf 9060401230) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 1135033558256894030) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832787605) (lf 140749836845088) (lf 14832787605) (lf 14832787605)) (lf 17249050865)) (node (node (lf 12282159251) (lf 9371765739143089799212) (lf 12282159251) (lf 12282159251)) (node (lf 1405154423310975000) (lf 990906273875329104) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15839592644) (lf 1153022671488221232) (lf 15839592644) (lf 15839592644)) (lf 3178809)) (node (node (lf 158331889188880) (lf 1144009971320143918) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248493745) (lf 8117504219226196017166) (lf 17248493745) (lf 17248493745)) (node (lf 8389501005) (lf 999913479639531588) (lf 8389501005) (lf 8389501005)) (lf 3375473))) (node (node (node (lf 1613957) (lf 119852807651333) (lf 1613957) (lf 1613957)) (node (lf 59926672416781) (lf 8043699252721969889338) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 999917874599100438) (lf 121510062301325) (lf 121510062301325)) (lf 17114783975)) (node (node (lf 43433863553039) (lf 138547391594582) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 9371981937213971415130) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419007622332438) (lf 140750776483872) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195149)) (node (node (lf 14563877013) (lf 1135001672419491884) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 999883789067042828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108016365787996358) (lf 1153042462697816112) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3178821)) (node (node (lf 11611218085) (lf 1135007169977434164) (lf 11611218085) (lf 11611218085)) (node (lf 13758931139) (lf 1153006176934510612) (lf 13758931139) (lf 13758931139)) (node (lf 7584211023) (lf 999920078051573848) (lf 7584211023) (lf 7584211023)) (lf 3473789))) (node (node (node (lf 335889) (lf 1080963973643681799) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 9298140900131284402234) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 1153022670011826202) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1040507)) (node (node (lf 5436219409) (lf 1144040758250029158) (lf 5436219409) (lf 5436219409)) (node (lf 64325255864341) (lf 846759199962005526) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610245066955) (lf 999903581887250468) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 12550627467) (lf 95662746533934) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1153024868095590412) (lf 1564735) (lf 1564735)) (node (lf 15638257833) (lf 140752388030520) (lf 15638257833) (lf 15638257833)) (lf 3244369)) (node (node (lf 127005875364007) (lf 1144026463994478644) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7674701299961603538964) (lf 1646665) (lf 1646665)) (lf 62129454063665) (lf 94566925893676)))) (node (node (node (node (lf 548871) (lf 837765192095219717) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 8855274924974350483510) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 6789140491931134230550) (lf 15638143177) (lf 15638143177)) (lf 9445818464106941382832)) (node (node (lf 7379454317793767374980) (lf 112159246368844) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 9298194953222417596492) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 972868784883023904) (lf 1728595) (lf 1728595)) (lf 1720444884832141374)) (node (node (lf 1220629) (lf 94563771777068) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 138003608961080) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241853473) (lf 1153030367398641702) (lf 6241853473) (lf 6241853473)) (lf 3457325)) (node (node (lf 12819062927) (lf 9298077843139431333934) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 990869989521358862) (lf 17114325179) (lf 17114325179)) (node (lf 1941675) (lf 999907981678657598) (lf 1941675) (lf 1941675)) (lf 3424615))) (node (node (node (lf 1597579) (lf 1135002772669693998) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 8486484158687564480566) (lf 11745452195) (lf 11745452195)) (node (lf 100344237589254090412032012) (lf 1153024868766679062) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1728691)) (node (node (lf 1155085) (lf 126452897726542) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 1144052852273938510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564237461) (lf 990895278289027104) (lf 14564237461) (lf 14564237461)) (lf 3195139)) (node (node (lf 3825410071) (lf 8043618180232095678508) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 17181925598) (lf 12416639129) (lf 12416639129)) (node (lf 15839297700) (lf 1153025970023153712) (lf 15839297700) (lf 15839297700)) (lf 3309881)) (node (node (lf 11476967587) (lf 9371927869829187059758) (lf 11476967587) (lf 11476967587)) (node (lf 140750240546992) (lf 1153040261392826382) (lf 140750240546992) (lf 140750240546992)) (node (lf 16980517101) (lf 1153035867104346182) (lf 16980517101) (lf 16980517101)) (lf 3482023))) (node (node (node (lf 319495) (lf 131950321729588) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 9371864826031473524794) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629901) (lf 1044957169407819798) (lf 130306960629901) (lf 130306960629901)) (lf 17249001657)) (node (node (lf 11745222795) (lf 1035947770123173978) (lf 11745222795) (lf 11745222795)) (node (lf 3959857203) (lf 9298240003512342544486) (lf 3959857203) (lf 3959857203)) (node (lf 1549287205854838808) (lf 122060286918688) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211535)) (node (node (lf 1270064574753816586) (lf 1135001672419557420) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 990868890009731084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108016365720617126) (lf 7674701319752812838968) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3293509)) (node (node (lf 56628540203047) (lf 102260353220660) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679557) (lf 936830091722489876) (lf 1679557) (lf 1679557)) (node (lf 7449927727) (lf 1044957174105440348) (lf 7449927727) (lf 7449927727)) (lf 3383707))) (node (node (node (lf 598057) (lf 1144014369970962486) (lf 598057) (lf 598057)) (node (lf 8707709976289488437388) (lf 9371981919621785370682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 7674737332057157451802) (lf 62127843434573) (lf 62127843434573)) (lf 2089211)) (node (node (lf 11879456909) (lf 1144046255204073479) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 140754333941786) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956382669815962) (lf 999920074561912868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315)) (node (node (lf 14832328853) (lf 1135002771930906670) (lf 14832328853) (lf 14832328853)) (node (lf 69823216672815) (lf 999907978323214348) (lf 69823216672815) (lf 69823216672815)) (node (lf 16175145161) (lf 7674737350748855124028) (lf 16175145161) (lf 16175145161)) (lf 3277145)) (node (node (lf 8486322024707362447494) (lf 119852807929908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 1153029266679037972) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510795824) (lf 837764092583575559)))) (node (node (node (node (lf 548899) (lf 95662746484743) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 918834385313693750) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 7674593214670058078230) (lf 6107553867) (lf 6107553867)) (lf 958547)) (node (node (lf 2885787659) (lf 1080976069681348684) (lf 2885787659) (lf 2885787659)) (node (lf 7010555477762724118670) (lf 9372081008709192351820) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 936845484885409824) (lf 1728707) (lf 1728707)) (lf 9445881521099733975230)) (node (node (lf 1220755) (lf 1144008871808237612) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 936852083230507068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520221159456) (lf 1153035864956862502) (lf 193520221159456) (lf 193520221159456)) (lf 3211569)) (node (node (lf 14966513807) (lf 1035923578652573742) (lf 14966513807) (lf 14966513807)) (node (lf 12819341489) (lf 1153012773601722382) (lf 12819341489) (lf 12819341489)) (node (lf 2056395) (lf 1153035866567475262) (lf 2056395) (lf 2056395)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 100064618266676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 8855473083357955145782) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114897932) (lf 1153025968278323222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523800663)) (node (node (lf 11610988683) (lf 138546787237895) (lf 11610988683) (lf 11610988683)) (node (lf 11879702697) (lf 1144034160575987798) (lf 11879702697) (lf 11879702697)) (node (lf 118761350267028) (lf 972881979022753824) (lf 118761350267028) (lf 118761350267028)) (lf 3383707)) (node (node (lf 5972893717) (lf 918828887218683948) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 1152999579327774732) (lf 34638710399003) (lf 34638710399003)) (node (lf 65427854647335) (lf 7969930285327948841008) (lf 65427854647335) (lf 65427854647335)) (lf 3473723)) (node (node (lf 12013887651) (lf 9298239972726016966702) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 140752387686414) (lf 13356277955) (lf 13356277955)) (node (lf 1941709) (lf 1044957172629045318) (lf 1941709) (lf 1941709)) (lf 3252619))) (node (node (node (lf 1368199) (lf 837769595309211702) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 1144016568389845050) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 140747823382554) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248755897)) (node (node (lf 2214731791) (lf 1144034160575987717) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 138001326563388) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278171) (lf 127558247841824) (lf 51133398278171) (lf 51133398278171)) (lf 3195157)) (node (node (lf 1269899) (lf 9371927868729675431980) (lf 1269899) (lf 1269899)) (node (lf 68723570860077) (lf 7305649320498383061004) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282160193960348811304) (lf 1153030368606601272) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490125)) (node (node (lf 88859811120685952352403462) (lf 1135009369000722484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834057990211) (lf 999890386673778708) (lf 47834057990211) (lf 47834057990211)) (lf 16175194343) (lf 3506559))) (node (node (node (lf 1384583) (lf 102263641784378) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 112155958034508) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1153035864151556122) (lf 62127843418129) (lf 62127843418129)) (lf 68727329366109)) (node (node (lf 1204243) (lf 1144052852273938439) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 16846143520) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605901) (lf 7674674288259443916838) (lf 68725718605901) (lf 68725718605901)) (lf 3277089)) (node (node (lf 12684796045) (lf 819750795464851502) (lf 12684796045) (lf 12684796045)) (node (lf 12819325103) (lf 999917873928011788) (lf 12819325103) (lf 12819325103)) (node (lf 893003) (lf 8117504244514963456060) (lf 893003) (lf 893003)) (lf 3440987)) (node (node (lf 3288670247) (lf 1080983764853276724) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 999917874464882708) (lf 5973352521) (lf 5973352521)) (lf 132507192074417) (lf 94566926172204)))) (node (node (node (node (lf 1335429) (lf 95666572017710) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 100061330128950) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 999895884366217238) (lf 14698504387) (lf 14698504387)) (lf 974899)) (node (node (lf 9597722763) (lf 1144026463994478597) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 1080983764853276750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836819) (lf 140749299908640) (lf 14832836819) (lf 14832836819)) (lf 17249067261)) (node (node (lf 10256777027746147745798) (lf 819749695953223724) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515577) (lf 1044938474623098940) (lf 1515577) (lf 1515577)) (node (lf 811043) (lf 140752387883046) (lf 811043) (lf 811043)) (lf 3473717)) (node (node (lf 122056126677134) (lf 981880382318886958) (lf 122056126677134) (lf 122056126677134)) (node (lf 17248542897) (lf 1153025967741452302) (lf 17248542897) (lf 17248542897)) (node (lf 1941613) (lf 999920076306743358) (lf 1941613) (lf 1941613)) (lf 3441003))) (node (node (node (lf 565253) (lf 112159246352436) (lf 565253) (lf 565253)) (node (lf 33538124898317) (lf 9372026953419035902006) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 1153030366324899862) (lf 121509793849485) (lf 121509793849485)) (lf 7986667575)) (node (node (lf 13758505101) (lf 119855693643862) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849681) (lf 1144046255204073558) (lf 132503030849681) (lf 132503030849681)) (node (lf 47834326425623) (lf 972885277557686304) (lf 47834326425623) (lf 47834326425623)) (lf 3260681)) (node (node (lf 10268893333) (lf 8855355984270085161004) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1153002877862707212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131407277777095) (lf 8117540266714912718896) (lf 131407277777095) (lf 131407277777095)) (lf 3309885)) (node (node (lf 10773132748219717271556) (lf 918834384642424884) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 7674521155976508391444) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 999920077514702928) (lf 15906480301) (lf 15906480301)) (lf 3375485))) (node (node (node (lf 204807) (lf 100064618528822) (lf 204807) (lf 204807)) (node (lf 130304007577741) (lf 1135009369000951866) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1153012774407028762) (lf 44535523106831) (lf 44535523106831)) (lf 140753998905528)) (node (node (lf 3288473613) (lf 1080990363332509798) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579221) (lf 140747018625038) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388745191309338) (lf 1153012775078117412) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326229)) (node (node (lf 12550627467) (lf 9372026947921477763116) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 8117360102938608271372) (lf 1548475) (lf 1548475)) (node (lf 15638257865) (lf 8117540271112959230008) (lf 15638257865) (lf 15638257865)) (lf 3457359)) (node (node (lf 127005875314855) (lf 981896874993221684) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035937878814244998) (lf 1153022669609173012) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911023) (lf 131950455947269))) (node (node (node (lf 1384581) (lf 1080966174076698682) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1035940071327055948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178579145) (lf 1153049058291286042) (lf 132505178579145) (lf 132505178579145)) (lf 14020088513050675216444)) (node (node (lf 3422740499) (lf 6862972516317008347180) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 855774095798157348) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 1153024869840420902) (lf 1810651) (lf 1810651)) (lf 3309861)) (node (node (lf 103364428988556) (lf 837765193974366254) (lf 103364428988556) (lf 103364428988556)) (node (lf 1564855) (lf 1153049057351761932) (lf 1564855) (lf 1564855)) (node (lf 909355) (lf 999917877149237308) (lf 909355) (lf 909355)) (lf 3318163)) (node (node (lf 3825541157) (lf 1135033558256894004) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1153006177068728342) (lf 14027399367) (lf 14027399367)) (lf 132507057660081) (lf 1080958477495304236))))) (node (node (node (node (node (lf 90119) (lf 1144008871808172039) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 7527109351664846848054) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 990874387567869974) (lf 15638012101) (lf 15638012101)) (lf 9445818464107210014896)) (node (node (lf 1384601) (lf 1144016568389681157) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 9298140910026889052236) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757008) (lf 828753594659684384) (lf 131955422757008) (lf 131955422757008)) (lf 2089087)) (node (node (lf 10403111059) (lf 819749693805723692) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 846773493613166640) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587355) (lf 999906880556400678) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 10403111055) (lf 9371783754641110941742) (lf 10403111055) (lf 10403111055)) (node (lf 105015911309487) (lf 792711602964267022) (lf 105015911309487) (lf 105015911309487)) (node (lf 1958125) (lf 1153049060572987452) (lf 1958125) (lf 1958125)) (lf 3514795))) (node (node (node (lf 1597575) (lf 1080959577141149742) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1080963973643943990) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 999900282412793878) (lf 51132727140365) (lf 51132727140365)) (lf 2023635)) (node (node (lf 11476787339) (lf 119855827861582) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 1144040757645852750) (lf 62125695672361) (lf 62125695672361)) (node (lf 14161584277) (lf 855787287454646304) (lf 14161584277) (lf 14161584277)) (lf 17249050865)) (node (node (lf 819738705199775878) (lf 7527109346167288709164) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639145) (lf 122059750137936) (lf 12416639145) (lf 12416639145)) (node (lf 15839592612) (lf 7010609521500759752752) (lf 15839592612) (lf 15839592612)) (lf 3211577)) (node (node (lf 1335331) (lf 8486484154289517969454) (lf 1335331) (lf 1335331)) (node (lf 104466222612656) (lf 1153035863346249742) (lf 104466222612656) (lf 104466222612656)) (node (lf 8389500973) (lf 999917877686108228) (lf 8389500973) (lf 8389500973)) (lf 3408241))) (node (node (node (lf 1105927) (lf 119855693643828) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 8486421110491804434490) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 1153040261929697302) (lf 130306155323533) (lf 130306155323533)) (lf 17114783927)) (node (node (lf 9961448974183116652550) (lf 138547525812310) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 9298239996915272777818) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 990906273405468704) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 14564139161) (lf 1144008871808450604) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 1153006176397639692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365787996326) (lf 140752387964976) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3195205)) (node (node (lf 774711505958748292) (lf 1144014369366392884) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1614019) (lf 738671705165398036) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 1153042465382170712) (lf 7584210991) (lf 7584210991)) (lf 3506557))) (node (node (node (lf 598033) (lf 1080963975187660854) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 9371927876426256826426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 1153024869035114522) (lf 1712209) (lf 1712209)) (lf 1007707)) (node (node (lf 9731956877) (lf 1135039056419192944) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 138003608682518) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029675210) (lf 1153025969217847332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293463)) (node (node (lf 14698373275) (lf 95663283404846) (lf 14698373275) (lf 14698373275)) (node (lf 34638576148527) (lf 999903580276637708) (lf 34638576148527) (lf 34638576148527)) (node (lf 1974505) (lf 999903583497863228) (lf 1974505) (lf 1974505)) (lf 3424599)) (node (node (lf 6715398561535624495238) (lf 131948912164916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 999903580813508628) (lf 4899528773) (lf 4899528773)) (lf 13577312605488510992464) (lf 819749693805658117)))) (node (node (node (node (lf 155659) (lf 837765192095219719) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 9297996782744185028662) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 6936714444521079078934) (lf 1663051) (lf 1663051)) (lf 9445818463007429755056)) (node (node (lf 1138699) (lf 112159112216652) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9371981929517390020684) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 122056931065888) (lf 6107619411) (lf 6107619411)) (lf 1720444884832075838)) (node (node (lf 1243006692703223812) (lf 981879282806980652) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135802505322647) (lf 855787289937690684) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241787937) (lf 7969930279830390702118) (lf 6241787937) (lf 6241787937)) (lf 3522861)) (node (node (lf 14966546575) (lf 9371864819434403758126) (lf 14966546575) (lf 14966546575)) (node (lf 12819292335) (lf 140747018076174) (lf 12819292335) (lf 12819292335)) (node (lf 2056431) (lf 1153030369009254462) (lf 2056431) (lf 2056431)) (lf 3457383))) (node (node (node (lf 1335443) (lf 1144009971790233646) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 8855419040162426601526) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 7674701301061115166742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 137455463973042)) (node (node (lf 9887652990688889487364) (lf 131950321729614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 1035947767908483158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14832672917) (lf 122058407641120) (lf 14832672917) (lf 14832672917)) (lf 3260675)) (node (node (lf 5972893719) (lf 8855274919476792344620) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 639588115048153100) (lf 1515689) (lf 1515689)) (node (lf 1892455) (lf 1153029268558086192) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 12013838499) (lf 8855473078959908634670) (lf 12013838499) (lf 12013838499)) (node (lf 140750106329264) (lf 999920073085517838) (lf 140750106329264) (lf 140750106329264)) (node (lf 16175177933) (lf 999917877820325958) (lf 16175177933) (lf 16175177933)) (lf 3424627))) (node (node (node (lf 581639) (lf 139646903238708) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1035930175722340410) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 140752387751958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577667257)) (node (node (lf 783705509597364358) (lf 1135026961187028997) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959873587) (lf 9372026979807314968678) (lf 3959873587) (lf 3959873587)) (node (lf 1777865) (lf 140751984590880) (lf 1777865) (lf 1777865)) (lf 3244303)) (node (node (lf 1270064576834265106) (lf 1144008871808516140) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1548349) (lf 122055186186252) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 8117423177522647384120) (lf 1908841) (lf 1908841)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 981886979388424244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 140747420729364) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 140752388325468) (lf 8523735119) (lf 8523735119)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 918836587625283642) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 9298239979323086733370) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 999907979262738458) (lf 7583965263) (lf 7583965263)) (lf 2056411)) (node (node (lf 14026940557) (lf 1144046255808168048) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 103360737280032) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 140752387866660) (lf 1810525) (lf 1810525)) (lf 3178785)) (node (node (lf 12684845197) (lf 1144009971319865390) (lf 12684845197) (lf 12684845197)) (node (lf 1432213954964701238) (lf 1153030365653811212) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 16175145129) (lf 999907981544439868) (lf 16175145129) (lf 16175145129)) (lf 3293529)) (node (node (lf 8486322024707295297670) (lf 131948912230452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 999907978860085268) (lf 5436416069) (lf 5436416069)) (lf 13577312605488242360368) (lf 837764097751072812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666571952174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 8855355989767643299894) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 8117315072439892623382) (lf 13758980291) (lf 13758980291)) (lf 958515)) (node (node (lf 5033271307) (lf 1080976068271767559) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 131948912230478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 972874282441244704) (lf 1728659) (lf 1728659)) (lf 9445881521099197104318)) (node (node (lf 1253525) (lf 6863008545114027376684) (lf 1253525) (lf 1253525)) (node (lf 9076653869361651925142) (lf 972880880249536572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193519952724000) (lf 1153040263003439142) (lf 193519952724000) (lf 193519952724000)) (lf 3244337)) (node (node (lf 14966841495) (lf 1080959575597367342) (lf 14966841495) (lf 14966841495)) (node (lf 17248542909) (lf 1153018271159943182) (lf 17248542909) (lf 17248542909)) (node (lf 2056363) (lf 8117540274411494113342) (lf 2056363) (lf 2056363)) (lf 3342697))) (node (node (node (lf 106501) (lf 102263507337268) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 9298194941127789690934) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 999906879482658838) (lf 114912724082885) (lf 114912724082885)) (lf 8523800631)) (node (node (lf 13758472331) (lf 138547525812302) (lf 13758472331) (lf 13758472331)) (node (lf 132503030849705) (lf 1080990361923141718) (lf 132503030849705) (lf 132503030849705)) (node (lf 120960373522580) (lf 990896377800671264) (lf 120960373522580) (lf 120960373522580)) (lf 3178761)) (node (node (lf 3825475609) (lf 918828887755554860) (lf 3825475609) (lf 3825475609)) (node (lf 33539064422427) (lf 6051198665889813790732) (lf 33539064422427) (lf 33539064422427)) (node (lf 108203214782563847118798918) (lf 8117504237917893689392) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 1351717) (lf 9372026949020989390894) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1153049057485979662) (lf 13624729795) (lf 13624729795)) (node (lf 1941677) (lf 140752388145222) (lf 1941677) (lf 1941677)) (lf 3449251))) (node (node (node (lf 1630343) (lf 918834388467810358) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 981886979388653626) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 999889287564787738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15638143161)) (node (node (lf 3288473615) (lf 1144034161046044762) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 846753702403866636) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 17181687840) (lf 51133398212635) (lf 51133398212635)) (lf 3227925)) (node (node (lf 1532059) (lf 8855473077860397006892) (lf 1532059) (lf 1532059)) (node (lf 68723570810925) (lf 1153011673955860492) (lf 68723570810925) (lf 68723570810925)) (node (lf 1621357445551554600) (lf 8117504242315940200504) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359055)) (node (node (lf 100616656707747) (lf 1144016568389681204) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687948871) (lf 1153012774004375572) (lf 56630687948871) (lf 56630687948871)) (lf 17114734831) (lf 3539327))) (node (node (node (lf 1646727) (lf 981886982408585274) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 1135019264605536332) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583965257) (lf 999917874867535898) (lf 7583965257) (lf 7583965257)) (lf 68727329235005)) (node (node (lf 1543675923) (lf 1144052852877934716) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 17180680224) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369933) (lf 8117396146029278461990) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 14832279693) (lf 9297978763947629002798) (lf 14832279693) (lf 14832279693)) (node (lf 1564859) (lf 1153040261258608652) (lf 1564859) (lf 1564859)) (node (lf 892971) (lf 999913479102660668) (lf 892971) (lf 892971)) (lf 3473755)) (node (node (lf 3825541159) (lf 1135026961187029044) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 999920073488171028) (lf 7047094345) (lf 7047094345)) (lf 132507191877809) (lf 981879285692973100)))) (node (node (node (node (lf 1597573) (lf 981880385338818606) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 1080963973643878454) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1153018271696814102) (lf 14698504331) (lf 14698504331)) (lf 811091)) (node (node (lf 10403029131) (lf 1144026464464650316) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1135026961187029070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 846777889042399264) (lf 14564352197) (lf 14564352197)) (lf 17249067249)) (node (node (lf 84023517546404981246148614) (lf 8043600165833586163756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 140750105632828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15906709701) (lf 1153049059096592422) (lf 15906709701) (lf 15906709701)) (lf 3522869)) (node (node (lf 122058542629014) (lf 1035923578652639278) (lf 122058542629014) (lf 122058542629014)) (node (lf 12685090993) (lf 1153029266276384782) (lf 12685090993) (lf 12685090993)) (node (lf 8389533805) (lf 1153042463637340222) (lf 8389533805) (lf 8389533805)) (lf 3457387))) (node (node (node (lf 1155205) (lf 8926117940) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 9372080996614564446262) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 8117504223624242528278) (lf 121510062301381) (lf 121510062301381)) (lf 2089207)) (node (node (lf 13758734477) (lf 119855827861590) (lf 13758734477) (lf 13758734477)) (node (lf 11879686313) (lf 1144052852273938518) (lf 11879686313) (lf 11879686313)) (node (lf 65426780905495) (lf 122058944577568) (lf 65426780905495) (lf 65426780905495)) (lf 3293449)) (node (node (lf 12416393367) (lf 9298077842039919706156) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 6051207673089068548108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 128108608413863) (lf 999917876343930928) (lf 128108608413863) (lf 128108608413863)) (lf 3162431)) (node (node (lf 10773132750418941878276) (lf 100060793061428) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 11953832472922519257092) (lf 999881590580625428) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 1153042464845299792) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 335879) (lf 981884783385329718) (lf 335879) (lf 335879)) (node (lf 103915460010125) (lf 1144016568389910586) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 999895884634652698) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 135255501242552)) (node (node (lf 5435957261) (lf 1135033558861054054) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 140747018821646) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584816600607743361050) (lf 1153018272636338212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162391)) (node (node (lf 14698111115) (lf 9372080991117006307372) (lf 14698111115) (lf 14698111115)) (node (lf 1548461) (lf 1153018271025725452) (lf 1548461) (lf 1548461)) (node (lf 16175145191) (lf 999917876880801848) (lf 16175145191) (lf 16175145191)) (lf 3490127)) (node (node (lf 100617059360931) (lf 1035940071326974004) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035937878814244998) (lf 7010609506107596963860) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114718383) (lf 131950321729543))) (node (node (node (lf 1646725) (lf 1080966172666970119) (lf 1646725) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 1080976068271849548) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132505178579089) (lf 828752495148040224) (lf 132505178579089) (lf 132505178579089)) (lf 14020088513050138345532)) (node (node (lf 10134659219) (lf 783720898934194220) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 140754334023716) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 7674701309857208188966) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 120956615032972) (lf 8043618181331607306286) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325175) (lf 1153002877996924942) (lf 17114325175) (lf 17114325175)) (node (lf 811083) (lf 1153040264479834172) (lf 811083) (lf 811083)) (lf 3375457)) (node (node (lf 7046766629) (lf 1144040757645852724) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 747680004065984534) (lf 14564270279) (lf 14564270279)) (lf 141303419314385) (lf 1080958476085460999))))) (node (node (node (node (node (lf 155655) (lf 819750793317302279) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 837769591484006454) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 122055857274902) (lf 14564335817) (lf 14564335817)) (lf 8892402629997261095088)) (node (node (lf 1646745) (lf 1144016568389681159) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9371927886321861476428) (lf 97318524477583) (lf 97318524477583)) (node (lf 131955422724240) (lf 855775192826560544) (lf 131955422724240) (lf 131955422724240)) (lf 1720444884832141422)) (node (node (lf 12013723795) (lf 918828887084269612) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 140754334122032) (lf 100617327796375) (lf 100617327796375)) (node (lf 17047478490) (lf 1153029267886997542) (lf 17047478490) (lf 17047478490)) (lf 3326247)) (node (node (lf 12819062935) (lf 918829986730311726) (lf 12819062935) (lf 12819062935)) (node (lf 12819325111) (lf 936826793187606542) (lf 12819325111) (lf 12819325111)) (node (lf 2056429) (lf 1153029269497610302) (lf 2056429) (lf 2056429)) (lf 3359079))) (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1135007169977696310) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1153022669743390742) (lf 51132458639373) (lf 51132458639373)) (lf 2023603)) (node (node (lf 13624270987) (lf 126452763508814) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 1135039055815114830) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836805) (lf 936852081955274784) (lf 14832836805) (lf 14832836805)) (lf 2105585)) (node (node (lf 1677910037) (lf 837764093925867564) (lf 1677910037) (lf 1677910037)) (node (lf 1515703) (lf 138003609223256) (lf 1515703) (lf 1515703)) (node (lf 129757942939812) (lf 1153024870511509552) (lf 129757942939812) (lf 129757942939812)) (lf 3227961)) (node (node (lf 2617548835) (lf 8855419035764380090414) (lf 2617548835) (lf 2617548835)) (node (lf 140750240579768) (lf 8117540248023215046670) (lf 140750240579768) (lf 140750240579768)) (node (lf 7315497005) (lf 999920076709396548) (lf 7315497005) (lf 7315497005)) (lf 3441009))) (node (node (node (lf 122887) (lf 119855827861556) (lf 122887) (lf 122887)) (node (lf 59927477723173) (lf 8855355991966666555450) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 999920073622388758) (lf 121509793800333) (lf 121509793800333)) (lf 16577781943)) (node (node (lf 9961593089371192508422) (lf 139646903238742) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8855234388183685070992) (lf 9372026973210245202010) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401673) (lf 122059749982240) (lf 5973401673) (lf 5973401673)) (lf 3326221)) (node (node (lf 1269787) (lf 1035922479141011500) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 792710503452639244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1071984270166769830) (lf 1153049059767681072) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3227973)) (node (node (lf 1368103) (lf 918836583665713204) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 828743699054985236) (lf 13758963909) (lf 13758963909)) (node (lf 8523735143) (lf 1044957173837004888) (lf 8523735143) (lf 8523735143)) (lf 3539325))) (node (node (node (lf 335897) (lf 1135007170716205110) (lf 335897) (lf 335897)) (node (lf 8707709976289488486540) (lf 8855473085556978401338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523156041) (lf 999903581216161818) (lf 44535523156041) (lf 44535523156041)) (lf 1007675)) (node (node (lf 11879456911) (lf 1135039056553410672) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 140754333909014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 999907979933827108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 10403094669) (lf 1035923578652360750) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 1153025967607234572) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908937) (lf 1153025970828460092) (lf 1908937) (lf 1908937)) (lf 3490135)) (node (node (lf 8486285992611741450374) (lf 138546787237940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1153025968144105492) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510992432) (lf 819749693805658119)))) (node (node (node (node (lf 286731) (lf 837765197262700590) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 9371783759039157452854) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 999889287296352278) (lf 5302231115) (lf 5302231115)) (lf 974965)) (node (node (lf 1006739467) (lf 981896877879017548) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 9298239989218691383372) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 140748628738080) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902529086)) (node (node (lf 10182836929063844724740) (lf 1080958476085526572) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 882808887701962812) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973352481) (lf 8117504232420335550502) (lf 5973352481) (lf 5973352481)) (lf 3457327)) (node (node (lf 14966841499) (lf 95663283617838) (lf 14966841499) (lf 14966841499)) (node (lf 140200551833775) (lf 1153011674090078222) (lf 140200551833775) (lf 140200551833775)) (node (lf 1958091) (lf 7969930293024530235454) (lf 1958091) (lf 1958091)) (lf 3211625))) (node (node (node (lf 1597587) (lf 1144009971319816199) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9298140897932261146678) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 8117423158830949711894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389566517)) (node (node (lf 9887797105876965343236) (lf 131950455947342) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 1080983764853276758) (lf 11879702701) (lf 11879702701)) (node (lf 120960776290500) (lf 140750105313312) (lf 120960776290500) (lf 120960776290500)) (lf 3416479)) (node (node (lf 2214797333) (lf 9297996777246626889772) (lf 2214797333) (lf 2214797333)) (node (lf 1515673) (lf 6493893502061884063756) (lf 1515673) (lf 1515673)) (node (lf 57731273252903) (lf 999907980739133488) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 11476983971) (lf 9298194936729743179822) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1153042460416114702) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 999920076843614278) (lf 16175177901) (lf 16175177901)) (lf 3473779))) (node (node (node (lf 1171591) (lf 139647037456436) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 1080966172667134010) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1153049058022850582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248887001)) (node (node (lf 1187857) (lf 1135026961187028999) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 9372081023002843512934) (lf 12550856883) (lf 12550856883)) (node (lf 1777817) (lf 122060555386912) (lf 1777817) (lf 1777817)) (lf 3293455)) (node (node (lf 1270064576834265098) (lf 8855419034664868462636) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064504365) (lf 140746883858444) (lf 33539064504365) (lf 33539064504365)) (node (lf 13282160193960348811304) (lf 999903583229427768) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375437)) (node (node (lf 88859811084653856798556166) (lf 1035930175722176564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 999889287162134548) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735087) (lf 1153049062720471132) (lf 8523735087) (lf 8523735087)) (lf 3441023))) (node (node (node (lf 1187975) (lf 102263641718842) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 9372026955618059157562) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465169) (lf 1153030366593335322) (lf 5436465169) (lf 5436465169)) (lf 2056379)) (node (node (lf 14027202705) (lf 1144052852273938437) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 114355853721632) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241869901) (lf 999895885439959078) (lf 6241869901) (lf 6241869901)) (lf 3211553)) (node (node (lf 14832328845) (lf 7527091332868290822190) (lf 14832328845) (lf 14832328845)) (node (lf 1432213954964668462) (lf 999913475881435148) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 909421) (lf 1153030368875036732) (lf 909421) (lf 909421)) (lf 3359067)) (node (node (lf 1384489) (lf 138546787303476) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1153030366190682132) (lf 5973286981) (lf 5973286981)) (lf 13577312604388730732592) (lf 918828890909671468)))) (node (node (node (node (lf 1138821) (lf 95666437799982) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 9298077847537477845046) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 999890386807996438) (lf 14698520779) (lf 14698520779)) (lf 974947)) (node (node (lf 1812062219) (lf 1080976069815566412) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 138546787303502) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 990888681219162144) (lf 14698569923) (lf 14698569923)) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 7527091331768779194412) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 990895278759051324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843875) (lf 999920074696130598) (lf 843875) (lf 843875)) (lf 3260721)) (node (node (lf 14966841487) (lf 1135002771931119662) (lf 14966841487) (lf 14966841487)) (node (lf 12819308721) (lf 1153022669206519822) (lf 12819308721) (lf 12819308721)) (node (lf 1663147) (lf 999917877283455038) (lf 1663147) (lf 1663147)) (lf 3359083))) (node (node (node (lf 172037) (lf 102258474123271) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 9371981917422762115126) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1153029266813255702) (lf 114912724082829) (lf 114912724082829)) (lf 7986798679)) (node (node (lf 112711552835723) (lf 139646903238734) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 1135033558256894038) (lf 11879702673) (lf 11879702673)) (node (lf 120960776175764) (lf 122058541875232) (lf 120960776175764) (lf 120960776175764)) (lf 3211529)) (node (node (lf 5972959257) (lf 8043699245025388494892) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 7674512144379207122956) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798886) (lf 999913478297354288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 88253503491431971867082756) (lf 9372080992216517935150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 675621310113693716) (lf 14161600707) (lf 14161600707)) (node (lf 16980484301) (lf 999917878491414608) (lf 16980484301) (lf 16980484301)) (lf 3187075))) (node (node (node (lf 57349) (lf 100064618463286) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 1035930175722405946) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1153011674895384602) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753999036632)) (node (node (lf 5435957263) (lf 1144034160575987719) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 140754333827084) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374922) (lf 140753058463776) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3277077)) (node (node (lf 1794203) (lf 9298194935630231552044) (lf 1794203) (lf 1794203)) (node (lf 1423171021246464044) (lf 999890386136907788) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16175145191) (lf 999913478834225208) (lf 16175145191) (lf 16175145191)) (lf 3408207)) (node (node (lf 100617059377319) (lf 112155421147188) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007083520195) (lf 999895884231999508) (lf 127007083520195) (lf 127007083520195)) (lf 16175194287) (lf 9060122629))) (node (node (node (lf 1187973) (lf 1035930175722176517) (lf 1187973) (lf 1187973)) (node (lf 34637770743823) (lf 1144026463994495052) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965201) (lf 1153040262198132762) (lf 7583965201) (lf 7583965201)) (lf 14020088513050675347548)) (node (node (lf 1812111379) (lf 783720896652492844) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 17181925408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 999900283486535718) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 14832607381) (lf 7527109347266800336942) (lf 14832607381) (lf 14832607381)) (node (lf 17114325179) (lf 999920072951300108) (lf 17114325179) (lf 17114325179)) (node (lf 909411) (lf 1153035866433257532) (lf 909411) (lf 909411)) (lf 3490139)) (node (node (lf 7046766631) (lf 1144034160575987764) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1153049057888632852) (lf 7047159881) (lf 7047159881)) (lf 132507057856721) (lf 1035922481221517356)))) (node (node (node (node (lf 1138823) (lf 1035923580867362862) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1135007169977630774) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 6936804516513626652694) (lf 1679437) (lf 1679437)) (lf 811059)) (node (node (lf 11476770955) (lf 1144026463994478599) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1144034160575987790) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 855785088431357984) (lf 14564352149) (lf 14564352149)) (lf 2105599)) (node (node (lf 10256777044238889312262) (lf 8855256905078282829868) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511025036863824265240) (lf 140754334220348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15906709669) (lf 6936804530807277813808) (lf 15906709669) (lf 15906709669)) (lf 3424567)) (node (node (lf 122058542629006) (lf 1080959575597432878) (lf 122058542629006) (lf 122058542629006)) (node (lf 17248526521) (lf 1153030365788028942) (lf 17248526521) (lf 17248526521)) (node (lf 7584194637) (lf 140752388079678) (lf 7584194637) (lf 7584194637)) (lf 3506539))) (node (node (node (lf 1220741) (lf 9060335668) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 918836583800078394) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 999913476552523798) (lf 130306155323589) (lf 130306155323589)) (lf 2023655)) (node (node (lf 7527046280383705464964) (lf 126452763508822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8855473103149164445786) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788998) (lf 140750642249760) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326217)) (node (node (lf 14563877015) (lf 9371864818334892130348) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 999881590043754508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407143297191) (lf 1153040263674527792) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 95119098552483) (lf 1035927976698888244) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459205866317692932) (lf 1153003977911222292) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7584211047) (lf 1044957173300133968) (lf 7584211047) (lf 7584211047)) (lf 3416479))) (node (node (node (lf 598023) (lf 1035927978913873974) (lf 598023) (lf 598023)) (node (lf 130304812884109) (lf 8486484160886587736122) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920481182758551566) (lf 1153018271965249562) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 140753059381432)) (node (node (lf 3288604689) (lf 1135033558256893959) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 140754333843470) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 6936804524210208047140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 14698373275) (lf 837765192095268910) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 999900281741705228) (lf 2072765) (lf 2072765)) (node (lf 132506789404841) (lf 999920075904090168) (lf 132506789404841) (lf 132506789404841)) (lf 3178833)) (node (node (lf 127005338427555) (lf 1080976068271767604) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457260597382) (lf 999902481301864468) (lf 126457260597382) (lf 126457260597382)) (lf 1144046262788341934) (lf 783720896249823239))) (node (node (node (lf 1253521) (lf 1080966174210916410) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1135019264605601868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955422757064) (lf 846766893925957664) (lf 131955422757064) (lf 131955422757064)) (lf 114852565098911132447113276)) (node (node (lf 10403094675) (lf 8855220876281263800364) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 846767996055027750) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810637) (lf 8117423167627042734118) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 120958896783508) (lf 8486340039101441851438) (lf 120958896783508) (lf 120958896783508)) (node (lf 1564847) (lf 999881590177972238) (lf 1564847) (lf 1564847)) (node (lf 811051) (lf 999920076172525628) (lf 811051) (lf 811051)) (lf 3408225)) (node (node (lf 3825606697) (lf 1135039055815114804) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 828744798566613014) (lf 15638012103) (lf 15638012103)) (lf 132506789224625) (lf 1135001673023848492))))))
set_option maxRecDepth 524288 in
private def p23610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec1894ef1864e0dec1d54eef8ba61512776c03f008612cc25a84c509da1442775c49109f612d2774c5d7057218123c5c3270c8219623acc78b0f6a1d62773c5650a451ae63d986b900d91d8e3b1806c9dcb04f404546dd8f6e1b72771c78d0ee93b8657382f316051aee35d806c9da33b4437046d38f721b4a76fc91306a224c276ec06d015a3b6e76686b69db303d408d4ed785560c8439387148d87068c0a7c14f0d853b561b589829d9328347648a3c9da70b2c16689c28e3f1ed438f47ad8f6a1eb431046c98f6e1b223b4c7691da31ecc3784ecf86ca28f2766c7b90d853b2e1b38ec986d225d2763c35306a21f8a311cec90c46163476385650c0a180c29186590a4a084c07780430116008c10982c103893b26311858d0ad6180c20386569d8f15943118657028a1962762c6c30f721b7a38dc78d0e351aee35d810d0f421b5a3b1c6b90f661d8a37bc7b30ded3b0e074808a9d8305140454ebf858a0b0c0454ebd8bae0a6275dc3b707b13ae627485990932125c114822500653ade1db83b3095d2afe0aa8abe9d6b19ac32185d90d213ace33383670f053ac633684f90d0137d63348df48ecb1ed43b247578b8611ac2c1875708b93abe3c2875c9d5b03bc04547378e821cda3c6c7ab0f19393633383671c991f263e4872d0d13198c344861b06713aae19287ba9d53179c14f82949d4f123426b47bf8f7e1dfa3aac7cb0ea9394628b8e509d4b18c42e386869d470f5429a4e758cde0b3c1b8834a880b10140454ddd882e124427b84e89bb719bc6ed83491bba0b5416b8e749d4302f40c046e78f6e1b9a74fc6f31c7b38f40364ddb8cde165c11882331bb53a7637887278f661c9a1c3c35b070d1e661ad81551d251d5e3cc87bf0ead1db63b6872b8ef61caa74dc48d09811c26090808a8d671acc3844e998b821a1a3cec79d0b051abe35787bc9d2f11ac2f54e5f8cca10442d18e5e9d2b1acc3dd86789d2719bc1168373068d1dbe1e5844c89b719943b8876f09b50e1e0aa83869d2316ec05e82668edf1dbc34386b30c1e1eec33b4e6b8f961dba26dc66509b613642bc8e6a8d1b198c3464e8f8b9a1a3234ac5d50d291e0e31a868a8ee319843e487cd0d661abc3dd87711d1d1ac635887829d1f136c26c85730c2619da746c5c10c6a1a1a1c3c66f059e0e1c1a24e838b4a3a0c3434e8b892612540194e898b9e198c31a836b0d113a1e33186771cb23a1633186310b8e1a2229cc5170a713a0e72c867c9d030e3c3484de79bce1a1a3cbc6b30f2e160a73fc2b907511dde35887769cfb13c47064e7b8b4613cc706c6631cf219dc3dd86b30ede1f247064e7988261734331860f0c261a1c24284d69cef1efc3b84e75883a39d2730c59d0b8239843434e75883600ca739c419082a00ca242c4850ee139c623685ea9cdf179c2a685249cdb39543e74e6b8c321a1a734c6330d0d1d463d587509ccf179c732c7bd0f7e1e92731cde10f45398620886631cbf1f3435787710f921acc3dd84f30cee184c26b4e5d8b82396e33186889cb3391c3e44e57841608142924e558f6a1e2a729c21b054209ea6f2cde50b0539461ea85389c8b1a3c722827a9c9f160c3ba87ab0f39393616683389c9715d42c085eb04de117a343c6630d0d1d3e26b842f0ede1f2c3a74e498ede391e3e587ba8e1f1eac3874e458e1e1eac3e84e4380a607942ed8e1a9c831904193865c9c7f0c8403687291c7b1e8435d4e3b87660f6a71cc043014210e405f4e3780a6081c14281e49c6b1b4c0a7c7b90ddd05360a7800d0299040e06c81a28203040c080862c80c3018c0308091015938ce0028007029137663238dd89c630fec2414e2f807e05040454e2d8a7a0ffc7114e2b8a7e1662714cdd707be0fe41fd844c9c47014c7114e2780a608240454e25801e00040fd81b69c4707a401883dc9c430fec2434e1f80aa0ffc0454e1d99ae178c66446f58f721bd270cc0531c31386e1028053035207a270cc1e90036022a70bc053040e07aa70ac66b0c7a384e2ee83810d213846196832f0115383e204808a864b1f2c39641d585a20c940ea83129c13198c1668635067e37e43444e079c061442242c6af0f9911fe23f8083090937f6234840f085d37b63378abf844e0d641a3433b8cc60da42e7821f0d1a37e419d4361959a0d843dd86b30f92381a2dcc0c1033d0d86704836115962b3433189f90c5e16e433d8dfd09e22afa2dcc34d06a2299c337815506ea37b21b0ce0906c216e46f9c6691be538264aa8e0f159614044aa8e0f15960d7c7044deb8cd216246f54e0f959a198c70786b30f7637fc4fc4e0f8f92381c5664e0d8cc6173420986870c32135a703c663156a2a843198e069c170d7c2808e098cd216c43414e078b9a1a1a702c4030cad380e6f0877c9c030f2c2954dff8c5e16941aa86789bfb19ec33c84ed09ea166c2d28a8912aa02f41e5841708a937ee331868b0d1a183c2b786789bf31f34397c7bf0e5d37de16583389beb14043404df38a021a0a6f8c4690a2137be331876f0ee21acc35787bb0f9a19dc2b786869bdb089c1a34deb86be1a0a6f4c6630b9e086c3448de78b061f346f2c7bf0f31378e166833c9bc31f2c3e44ddf8d621f4a6eec4e90c560d226edc4e9092e12640194dd98bb6078c2a54dd7876a0f826eac6450d2d374e20783d508b9) (q (ReplayFast.packedGroup 6 0x1dec2aa4fa7992e34ec2878d349f4b087c13f4e3b87f238ea7d1c1a7036d380e70185129f43396433e4f9f821e1b4c36f4f9d8b9e396a174c71905d13e6e2348a7c9f3307f471e437786ee0d6c7cbc345068e189c2c886909f2b38f43b584ca9f270b3c1c28f79845a3de47954f918fa61f147c7c68d0d1615bc7c6c60f0ced3e2e5278469148d3e262628f468f73173c3dc4f8786e20c9c1ad83a686b30d443d0422786b2089a3d4c6450bba1ea27c2c2d103cd3e0e11182669f03088c14c4f7f81b202c249dc5a312753df6193865a9ef7277c23489e49ef305c41a54f778c5e3c227bac6771cb21a2a2bec57d09ad3dae31785a51ed53dce31e86929ee3169433b4f6f8b9e26b27b4c2c90c5e3da27afc2cd1ebd24ee2d2893a9edb39b43e44f6b86aa19fa7b4c5170c721eb23b8c7710d153d9e11983469ecb15ec7884f63817a16ec7b0c223055e099a74fce9f03453d7e16489d09ebb165c1334f5b841207aa6f5c4f91bd53d661e084ae9eaf1b4c35a4f558b6a14aa7a9c21d05960cf2113c22706853d4620b84fd09d11d8e3b184788a07140c3344f4f84623d361198e8a9caf18fc72b4f4b8ab23b626f7cdef09ae15cc2bc86771cb21a1a7a4cde109ae15e43434f478a9a195a7a0c54d079a150a72bc5590a8615242c285db1cae3d040f24f45892212ba7a1ce590cf1376e0d681c482bf057c1ad8dda9e8306a42924f3f87660f6279ec4f51e1211a4751cea30f893cee6648cc308b62e3279cc1b103c93cde73b84d69e6b0ef439f806c9e67333466184b9181138162b38e04878f16cc1e385228c431ddc3104f31899a196a797c299053608ac0f44f2d897e1d943b94f2b845a0d0a794cc3309723662793c74507793c9635586ca8edf16cc3b742b3856e0acc0454f238b6237d227bc4ef08221e72272c4f709221392741c4ef1d053c2627a8edb8b4619da76cc5b30796148a3d7c4690f5d3a1e2d184f31d0e3ae672486769d4f1d6c3ba4ea38d621442743c48d09e63a0e20884d69d0307fc71f4e538826135a725c2bf057a022a722c5a309ea3a1a714c21f067d38263b284be8f1337943c44df7826a38fa6f1c0351db5374e3368eb88eaf103c3ab47cb8ba2392a3dcc6631c891d3e332874e8f6f198474147b58c6e3a8a3d9c0551c511ec61b38e088f5f17246e9475d8a2e1d723d5c66d1e111ea63358e808f43199c6fb479f80923b623cec6651d4d1e6e2e28e528f07198c3c14791880e120229ac5170a6906e601c81b8837700e40dd41b7807206da1dec03b07790efe01d83be815b00d405640af806a02ba058c03501610476024811c8237012408d411f8092047a08cc0490231043e01b810e818b011c06240c7808e031a0e7c04b039d074602581d0839b012c0e641d38096074a088c037022106f601c81bc821b00dc08647878cce378a345c6630d1514de28b85368f0b1f2c3c340158f4200523a4c7a10e911c0e3d087028df31e8437c47178f421c5a3a3c7b30f211d063d987468e031ecc38046e18f661b8236ac7b30da91c763a0871c8e1b1d0438647678f0a1d9a3a9c7850ea51e563d5879c8e9b1eac3d447198f6a1c6239fc73f0e991e4e39f87948ef71dec3c9473b8ef61cea382c77b0e091bee3bd86fa8d571ee435547458f721d12374c7b90dd11aa63db86a88e7b1edc39e46fd8f6e1bf2310c7b10c411afe3d786208b071e7c2c146bd8f36160a036c6bf00d91ade35e806c8d6b1adc03646ad8d6a01b200ac6ad00291aae35580149e2f1f5472d4e8f8cc63a3a19cc66706710cfe333833e867b199c19e46778cc219da33fc6610cfd19f6330867c89bf199426f44d78cca135a26cc66509b1137633284dc9e0b015478b4ef58cd63c1275dc66b1de92afe02a8eba8cdf19bc55f46958cd61a52721c2051c8538ee02a8e3a9c5b17347344e13841638b26ffc66b1c25079602981e483cf014c0f341e980a607a20f6c05303d90f8602a83e087b701541ed43d980aa0f621efc05507bd375e02a8dd68d2719ac34946918cd61a4234bc66b0d2d37563358dd483d7014c0f544e78cda139a1a5c66f069513ae33684ea89cb19b427244e98cda13a2066c04f019904960288124817f00f405f41c5808207121a1c66f06850d163378344868f19bc1a343498cde0d22341c6611bfd19a633486828d0319a43404f138cc23c4a6eec66d1bb93b9e2d48ee69df316bc77c4e158d3e3852790c72b06413c7e120823d16a91aa635480149e3b029c2cc4f1b9a3a178c68943dd87ba0edc3164f19995e35dc2878d7c9bbf060c0bf809d017d1d762e385368d1f198c2e6845f0d1e377c3ae4f17876a0f6a78ac1e31ddd3c4e332866315913c46207846908bd3c3e267865a9e1b18c43198ab69e0f2e6c1398d0286570cac7834e059c0a148a785c13f027a196a784c4910c593c1e194808a9de7133432b4e958cc23a523e4c5170b9618e43e447bf8c823bca3dec7bf0f791f260e585368e5b19843e446b38d661cb233cc6610cf13c1631e8ef48e171eac3854f038dce052233dc6610cf537de10f8df69ddf157431f8eee9e031574723c5d30c091f2633c8e470f911d6e3d5875a9d2b3a543964eff85b218b277ec667043e0d9419c4efb843a0d3c7264ef9807a0104158822304c93bde38787329db701b476d80b09deb17543484ef3864e) (ReplayFast.packedGroup 6 0xce288fcf4320953e0e1588f82a23b1cdc3e3867aa23715bc2ba8fbaa2331594353878a9d83084c7605117841a07123b5c12d076212e41df876b0995445617f8124a2270fcc07186aca2231d143c7510f87f60f7a252c4a50c594436044808703ca00b4092510b809204b435c508b83ee06e60d381b89e3b039c066908b1e3917e62fc8257058d02c603580630d8e02c2884c22f05223c72099c0f702660432883c5af0c0d441600583bca207053c081510185c2044287fcecd21b543f61bf8292a1f709cc84250f9883e120287bc5850b22098a87ac7170de543ce07480cca1bb03b486e4e0f842a383a878c0ef042a17fc16350ef81d21202876c5a3082213cc21450eb881e10a2732ce650bd543a636486dd018e0a6e006811885270a6c2c8829286e315647ef42cf8faa1a32113c2cf06e2089a873c2cf06e2439a795c2cf1e55439e1938314a1cb167480e4ba9975236dc22d8dac8d271414349507d81ea41f2871c1271fa543863508ebaa1bf3b3485f50dd888202fa3bdc77b0aa1436e04790da9c0316cc70050db81a202ba86cc5b30a49435e01d83ed1c7943561fe808aa1a700d407090a182524282868c3f11d3d433e2f0847ea19b00bc1ec426b8c92041a130c2610b1609aa692cd2707323492865c53d03d143261fd83d8a18f0ffc1ec4fff9ffe068a862d0ad021d430e2208480a183037421180aea17f024405750bd89f642ee24884e8a17304ac10190b782320c8439586e4a0fb049c7e4907ca16b023c06880c6a16715942d48604a16303d48574e9d83463a7419050af821a42b636990ab8dde068a77ac69d1de942a61fe83d8a14f10841de44e78922139a852cfd10249428e00c8021011506b60d682d8802f005c00f808aa00b401408850a180923a7a84fc40707b13f2e02683b11e6902860978fca813f027c0508598a13b09e40625057840a415a84dc6f103453ec61848e368d7700dc35d428b888a3ec2141c2830516166284cc4b90235425e0768437014202fa84ac0f705c2043a849c3ff0a7a3c12848c72b06393e6601c812d00920fdc7cc508f87be0f84041802b019942360f881a703753f1e0938fc6a117029414180cca1130fe479f4e0f81de383a843c28703ce00a40665085812e0312841c60108fd420616f8131021d41fe093907d81ea046283dc2e51f4541e636b810c84d3010401e8268a0ef38f43948322a0eb0364839c091015941c604d80cca0df41a4377506d8f2a1ccc19e4fff9ffe1bb2835c1290235136624684d88ef71dec35b50699d9a02b2833c40101da11042444ff181da3fc2832c0ed0901180e2b58602a0c70ac43025061881217fc82cc0ef090d05760ae815900651506024854117011db6190876d0995403e2c2858b0531150656f804d00962e7c5c990590a7a14fc2a08657201e196282cc04b1726014482c830f060e01345cf8e3b00962e4c56f83dd01120ffc294905720b716d4291505980962e4c0268b9f15be416c0f4802d20b2049282fc2e116f9417609f8124a0b701345cf8089010a0f6c01781248ed71d243b55059810e02141ed8e23076e3f3e1878fcea0af06a40e2505585aa08c41a150538a560844291498788e211b44c35051874e18041d2504f8bf617d42cc504d85821812825c6351cb54126319848d0c19411e26f87770fa638b2822cf430d0d410e24690428c1b13c46f7460b8c1a161430547b58a2e1ed2821c4f11c9319dc7248e52a0831a7c34847858f0a1eea81fc7c30e9a179281ec40f08b940ee2a685e4a0731cdc78b471381b60aa40568ecd0e2540de72d857b067140d62ab85d30c051afe3ca86bea067156432e503187aa38b43e8875b08b940be2788e53205b1ddc3e2867ca05717042cf902988e21792813c21d067140961e58ee6a017153476c4f4d835207921a4c62b20163d341a4502387820ee2810c4af203f189432e501d8c5e0d4433c4e639cc61a1a80dc47109ea144280cc3cb09693ce62b18f390a95405e243855d07bd405613c81cca027034c0d1501185c206da807c13d0caa19342a282ff02130494083c109020e18b2806c5db0529115e07a810e889f16142c784508897115c2c4844e8877112c21d8598a0170b541188348a013043c803c31d200b1cac36c4fe187ca0ec40868fe10779400e0e090018b6a14927ffc6dd02313ff601a80dd0d593fee29d83da8bef036401a804901ea1aea2f8c5f70be216627fcc04d009230e27fbc5d90d2d201e417880d06ce201a7fac50f1b911b1e1de873f0d8d3fce07784889fe3110c2444fef81da121a7f6c119002207327f5c63d0cb13fa624884fb1fcf055c2734fe587fe0f7a272c41709c93f8e2c2858f08a53f8639f86da9f6f16747db4fdf8c8e176c0f185449fbb16242cb8262863310dc222859886230c6431383109fb7069c03186fb03753f6631f862c9faf12743164fd581ca3ec27e9c0f502193f4618082fb0c593f3e183862c9f9b1bdc36280ac9f9703dc0864fc98dbe1b4c0864fc781ea043436886dd0f3d3f1637d86d89f7f023c7df4fc39d9a1b2a7dfc0c71f7e1b2a7e0c0f90296046c37086ea9f7f3b3405746c182961b9c3604fbd8c2e187c7ddce5b1f7337e419c4fb79cce19da7dac64106253ece2788770880b010c2024fb1813602fa7d7c61b06713eb607c81189f57025c0634fa98d6e))) (q (ReplayFast.packedGroup 6 0x179410080df0ef5482e9068a6708da29328dbc58314d6295c319920b14ce3a643e986b1236e2932905c58314d6295c319920b241a1442907c1351d3d48365268469204a2912905c77d1bc21a1c2de85cf0d4e42cc15c897e8b07160c53450e188da167428887bd0ced160e31e866114ae0e0c70a869f21c21a444bf869314ce16f452f8a4d08da1674278848d082647f472487750eee18443ad874d0f96160a904c3831de9481e1c18f7286bf29141af85028d4716ac3518680a40b16448594df58b5637d2901c5ab0d4a37d2227c4a7089d0a0610381af05020792900c63d0d2d3fb637087011fd947fe04780c4a2cf1ddc8b351fd891a394a8fdc74d0e6547e607a86baa3ef10443ca51458b664512893c203224d43ee06a90fa8d2b1a8434a51f58c6646ca806c379201914e63188538a0a70dd482951f3882213bc21751f1825e1aea051c0a301ce0682398c2cd0e623bf234ac3830a0a1a5273fc37f1cfd1886310879ca3df0d3c4ae447381be11ca8f6c5c3155547ae2d89164a3d301fc24050eb88d243aa7eec35d03823f728f3c77f0a2147967558efca3c7170c23685e4a3c316fc2f251df86ca25b277ec2cd1df9477610f833889d7167c27551078562441a8edc54d08ca441a831c5af0bae418a8ecc61d1d05475e238859f0bd547562e085e4a3a7036474f51d188da29d28e7c59f12793a5e2e68e96a39b11b4547503d88d240f249bc4f109ea24da87ad0f50345139e27d84e6a39713c47ba515f8bca457c21651c982ae05fa8e3c58f08a9471633385cf043e1e528e1c667043a16843ca51c1898a12ba8dfc47113ad46f606f8e9ea37710042574fbd9f7a46ca8dcc21d1201448689087370faa3aca39ac3f70d7115e639b87d50e6a1ddc2468e5b0af2137a8dbc46d0a2146d62e689e4a367173472d51ad8b9e46b27a1c37f033939361668367223619e47268f42852f088c14b51b18b12163c30251af8bb61512127c24f04ae1662359c6b3049546b62e68996a3570eb471b83a68a8f42242a351a986360a7c1d651a7833606741bf8ff6a34b054c065819e8b2b02d420c84528533165414c43c38b6639cc1e18032a34704ec09243c3878611328d0ce970fa13d0e88d8f429c9b1eec2bd83251c99467e10f917f86723aac33f511f8ba645fa750c5c1223d13f627e8ea0a33b167433b519b842638ba8ccc07f058d465e1788d5ea32b0144027819885d30ba43e05193843a40e2398c1cb0e621c7c17b5191869e40e28c7c40f1e8317947a0845ca31b02040648f2e8afb1f043dd87ad1cd615f28bfc5a922fd462e2048480a313199c10e8e97881e3a5a8c3c20b03d512162428e68a30b0b2c175518386360eaa7ddc3690b9e087c7dd51818b2e0a6214ec0c1053945fe2ab8604a2fb17442078796a2b7104c8ad517b86ba0b041d4517985720a4a768ced1023d382670487cea2ef164413351758b52148a8b9c1dd062545c63dd8de1064a40da8b7c5af04cd451e28b9146a0a70d6c82945398b8e14e27cec3691f3944b627e912ca23b0d4488e500d84460abc8065087840e421a8b6c207058d45ae322837d21c1450e168914284d3165c20d841d04d200ca8b4c5cf1e85459e3e28eda845708ac2744fbd890a394a2bfc57f1f79028e0d0819d0146033288ed11d0f411126282838b02ca112224cc4171ea208ae24b849904561662699c50d1a65453e07a8127229d459602180410a55458e3a884288f8f145c2e484130f291c7638e87c6a2c30fd435c515f8a9a0eec29145438c7e150a8aec6270cb9456e2e88794a2b3014c02a854aa2af165c1324703839a1c0c37151558112079a3cdc1cb0f35454e0d481e688e711cc06c85eb0af210ba8a8c03b006a10ca8a7cf9f0231453607b810ea283145c8a04eff805e00c477f422b845e08ac019514b8f1a1ed2384c19f033a032438451498a2e17243ca51478b921e5a8a2c03107860e228a1c2d30065191e3238548a28318dc3d6513f816606026eac041007a09821c7c5dd071e375289ec0eb017d3a5e2d3879489d7170c74b4449869616442cb86970c4a13aa21cc4390892166289dc5c50bcd44e62ac8f2b8c7e15126efc18301d6377a1c2c3851e5544de2c784eaa01b078c806513580a2013c0d0505382aa0d121c4c52b20a60712116c22d07120d2a79bce69091a3cdc3e65133858244c62d786088e43087c16681cb05ee09ec3878720a25f15342f3512d882e02f42dd8454a0db199c8364ea98bb63f7c0f1854d1d5144ae6ec90c71fbd1c3638687c69e873d0c72d5129a03a3aac1ac502785960d3c813476d82721db288fc59d223d3f2e1f28fcaa01304c48044f398c4e3ce21eec05507b91d5e2cf87568e9f10443a750398c6a40e23b5c3e90ed5449e09c83208bef04a42fb50318b9a40c2892c40109013ef62bb8fbca2430b3489051238b82412a2fcc2150bf144060989100a12b04c484a5099825a426283dc1f120f5421e0739086a19704bc0864fbf81a23efa808c1fb20213df63208f7c8517039414550718416432a7d1c1f11f453fee1ff8ffa8f6b17243da50358b5240d249dc59d12753d8e1ae8f628ebb18c43ae479f824e1e7a7a6c2051e99150602385409fef039483845b78c863fda281c5b70a053c161fd8f048c47161c3114e438352390a81cc36720723932890c21d06ce) (q (ReplayFast.packedGroup 6 0x2dfc1438c1b014a096411f823d167e30a4132c28b02f230fc623850d180d0966116804716fe012c60b828f014a16143fc82592402201212cc04b009a14e2116c0a50b523fe40258c170a7a312c0238b7f0a5a0a1c60d80a5045a178c61f825781d20fec2d98482845b09b402c805f00ba079e15587150e8e154a052c04716fe0294064804716fe02940748c3f01ca2cfc0738c1b0102012c60b8ff903ce07940f58f4d035e14fc29e8c0f04ca312c303823f00121ff20f3c37b1862011c5bf80a501d230fc07380810106012c60b8ff91112079c29f853d0b6e312c3038009104623ac1b4838710f9029e82b823f181d02960238b7f0096305c7fc8ae5045a0292004c0090bc6306a052c0cd005600a405280a71c5645541ed422d808e2dfc0258c171ff22b941468287051e0a448848c1b1862166484983b51896095c11690c90c0d08b67fc83b5008a1f746eb912b03be16dc431803311d60d9c43e816105ae08b212bcff90bc2178c7108c3e8013012c60b804716fe2b947fc92650bc2012c60b804716fe0a1c10380e7058e002461283a31899002612d8b3f008e2dfc11a800500b201747e6804b182e3fe40048ae524ca08d412c82571852303c16e81b6a4cb0a1c843853f1e3940468088fc59f8a4252931c49f0c591c0e3818118a4c30f9c71e525f87d638f292ec2891fed437e86f86b4a4b73fdc1578fd4a4b3085c202525789e2243292ac5fd090d494e20080e9090d494610b8e2ea3f3049c8fc46cf8e0a1b3a927c3530cfd49364e489e706a62422925c5c720893f0e7e180aca1ff43fc3775249926e24f27ffc12901f23ffa76fc6dd1dbd440637786d32201491e04780aca48b03448ff524381be490687a82a8a47f08748bf523d81a648ee8f780c4a473034c84291ef8d923b7e37681a28e433b7c53891ef1405172e31c85cb06ca1c82471c86b11c6072c41851dfa3be275276fcedf06aa0d4c4ea52378416079a91ac177095d0ab60ff80df055948ce2d184f50cf948c62778ac8a45f0b84804522d89e213d454352058b7e170c55242e785960d4417342f785920bda8f3c407090d3efe2c585910c093b0e06c8eb1825e068a6e2c4071d8514e67528e6d0a7109f67df827c9b7333446e2850f1b79222601881e107b521b6286850b1b711fb63d787590f6915b62b5856d01151dfe6dd8bad08b636ba3becdc11b6a116c5d9469988d2190e27885b123cd1136226886e8b6339dc3578e830c263b6a226c4c50b62220c3f686130c1e3ac4439844d0a221e043be87651bc212fc71683d50c85113627a844d10d916c602a8053098a16c44398eb10efe13b4340864f0c921a6476c8549111221b41af9159881e40c23bfc77f0a213ac6236846910fe4094436477f8efe1df473b8de123fa38b443a88890d323ac23f6c4c51e7a21b43f6844d8b6601bc03a84ed09e221d420b90250796121c22647ed898a3cf443687ed0f8a1ac4288846d204a21fa3f6c6771ee216743f6887f0d4e0b049028a088c8722241af85d98bb2190c8ac522b8aba150a866c4f714c221dc5324f258e3a0baa456c3fd219a4172087c10f002206ea34bc8af115a00ca224cf25018d05960b284490c4e18ac34b52298c821eaa852c14301fa127c852522785e6074286ac05521a948961f0803103d93b5e0ff8ed6853b071c14e4ee388261e747718e509bb3376475b912aa4471994817861d22b5488627f818284f7172c13d521f86a608741b4872d8b9e1cb22bcc6330af1487610982c69db713cc76d521b8626061c18b5219882647f475384629ca318dc72847318c721cc27dcc2a109d53a563dd867c88673a5419e442b886615cc215472d8e5a486430a8fb8a433396c307872c9e470d9c891469b8d363c8a90bc59d0cf140de31a9036a42b185419e4ef789e619fa1a5c54b0a8a0ed4863427b86ca3bf40e58ef704f508c616a8231069539462e48e50a42705541bb4def891a18cc6f7521184160c42906c3750cdd482e75591dca26f07e415487150dee1ae400481b68d2f44dc34b4f838b5e3e0a8e0c44d02f21142826c5af209946de1768f4ca297093406d8248a25b44b428980df01b2092a896c0e301ba092a848d0910dc93d267358f48a18b0da410f87b89f5f26847ef8a269f3f0dfc1d24f918d1a1a2c2bd8fae9ea3055c7a84f7581ea049c7cf46898cc6173420787950e661f443444f038df21ca275cc5c10d1939368a587749be703dc09790c49bd70e0c3494a6b8c6a3932534cf030da113e620984f894cf170c2e2899894bf0b042b2860a94af16246f94a4d878244b2522d1c10a2128261ae82c11d21273e2d184ef0c32183c75c8e8292ff13bc72f8f910d161ddc30c8e8290f3116c6204583888212da27cc5cd1e6d0d7e526835f0b06295c23484f914be13dc27787750eee39ac3a687d30efa38b42888a6b098a18f434c86570a9a21e4533859f23c521e652b835f09f2297c27b85830eee1f4c7168a6b0d3237d227cc58309f212440ab8deb09d113e627c858290ef18cc74c435f86be160e534858309ea13c45228a5f0ef7055c6ee458394d2160c5358a570c6621e443b91b7098a131c264920b12fe299c74c87d10fa61d34358877b0a2525fe534858314d6295c31986a71efa28242b290250b52291477485a312fe273c1b5862f1ee91dee2e0859d0bd6) (ReplayFast.packedGroup 6 0x14d43ac845c8fef0c447c283148feb036485f47f386e2395a3f7c5c30e9a1d6c235918e8fd3103c2e1845c8fc70abc7c082931c8643da359c5a104360a84124412d825a04ac6ad411b825a046a2a9c01901163b0410a865886b300640778e0f1d82196203ec169033101e62d485650a4901de00c80511dc9010e82e802f07b50106178907e807f08743598efc807b00646ef83a8803700d406c90a08033006401e801b008601e42288585071100f61c18018803b18bc1a8919e803300742a991eb007e006403b807d105a23c447488b70b8a18bc2ce848708da00f444e8f090f861d342f582a100f2200a01ed1eb007e23c42ce8019105a171401e80410086112c276919d0f861d342f5829f0542200c2dd83588ebb18bc8ce472d97b20b94693464386ca44a2228c63d2081007601f884d0d3e154c425803f109a01dc00e807d10820e0c75a8487107a0f64424846d07aa36aa152cd2716ba091466e427b843e09ea03dc1cb1ca100fe8f58553003201dc03d803f00f20b1a01fc03f0aa62394228864305420a943ff4643807e154c47284510b9e190c3d1804100864594294859b225d190e01f855311ca378443b88c28a6f0b2c7dd4451803200fc8f58826870b0d441134359a2ae1142152c35d1ba909961ae82c6844f0da41c2403f854a089c13287bb1bc200fc43b888c807f13fc01f4265844e00fc27682a5233a18bc27f8838844f0a942e0803f09da099443b84710b3a006440b8e8910b22104317919d0f861eec3a683250bd60d641508871044e1fca132c4710b3a010402187d10e9a190c2f2425989ea11c46de403f84b200fc02184b7098a0a9425a84910a6e21dc13288ba8a6f1f4c358901a84b300fc0218259096a2234248888f209218bc41c4259854a178403b803d008601f412c42a58aa6212c317801910420a9478487bb1bc20c941ac887b00322084744838710c1147e3199044871f174c9154385843e1cb2152c55305490d661b4835886e73a64154ce5923390a961c7889283d31f443a691d4814b17042f340798082010c7aa40198032382c052851f0086230c31982a50fa21d343c6804100f214a429585590b8215342c2858b0b3623742f381e90eb90a9628f8ea50d0e23742e08f1511c90296021803f054a1ff42ce82a906e6124425a84ed0cee19f4317834d014a1f8a1b9c2a50ffa167415282a906e619e433e862f09e221121b9c34d070a029476387e88553147c3e187bb0e9a378475282a906e6170443b8eb90fe60d8c1118ea886e73c5480687fa8553147c3fb88bf1df221dc46d42a58a3e0dc41528ea5117e38b445342a580860dc42d2851f00821f443e6878d0e9a1abc3418841109218cc2e385291dce14ac2a6884b0b0a162c29b85e703d3071c14f8379052900660f491eb003107a6021851f008221642948e011dce153442a88610552170443b87d10e9a40a203cc0431dce239200cc0790032010c092851f00ee0074020807b00fa07a42948ee70a5615342ac88e50b0a162c2cd85b51c320f6c2e087ff054a22041b98295053e218a152c5c11e46464c3e8874d054a179a0f4c1e90ffa147c2e08043008214a4700852b0ab216d43f987ef0fe21fd424887f90fa611c43588eec8ffb01040218ee70a5616d43fd41e983d21ff43e6804300821fe42ac85288ffb010c3578ee70ff907a62d280790032010c092851f003a010403e85c103d220d429485590a9a0f6c152886390c6179a152c03f007a010402182a5054e08f41208b51167a2cd45a983e5111301248fc48358a3e17042d2807900ee0104021807b00fa464c29485590a56153470c85850b16218c2f3829f052a0dcc41a48638f4637843fc41e98a3e169411a804300821a0c1aa862f0f863a843a6836310c614a428f85c10a9a179c14f81e890c7006c02188238b160e220f4c01b00860e2400d807b0b0a0a542ac81e88ffb2394341884a8ff3147c31a86871d4a173445347f1882213cc79b47dd8c323a62388c5cd2089190e2a685288aa7010402185a90a55147e01f80431dd6385446388d5109a0e3c44e84f70eee1f148f58f7711e10e3e0208e008553166c8b2428f891a40ba145c59d0cf90996238864284c331f41728c9c84bf189425a4259890e112a116c5a5247d029e04780d11f8647fa052c2af1ba9002605285b30011015e073916c801302942d4804716fe3fe40048c3f01d238c2004c0571896002412c4057845a029c59f8057014a011c5bf804b182e082c28e851f186a303c21187f1047e306c07382c684b3029c59f88950846109461a8c47094e310c2878c06845b16d405240a780ae011c7fb8b7e80af015c1168b3e80af015c11a804716fe012c60b8287014e306a116c057046a08b40238b7f04ca029202bc22d014a011c5bf8259167e039404d825f00ae02fa12cc04716fe012c60b8287183609b4002805d0e2508b6614822d180d015e0258c1700ae078c1c780a5009a16ec40285390ff108b60258c17008e2dfc1438c1b045a02940238b7f046a090459f85b31fa908b60238b7f0096305c1438c1b04da016402d805d2481015e0238b7f0096305c1478c31050e306c1368057000e001402c805b00be01741168e1b181e096411a828b1852098415491370e220b943738bbd02ce2fe4199814885170d7412cc04b182e08b470d8c0f008e)))) (q (q (ReplayFast.packedGroup 6 0x13fc54984f70eea1d3424d84a1092a39047738559145512561a1850109160d2426e84fb159213fc54984f70d1629c43bc87370eea1d6c47a849b094212542518625147a02cc77e89b706fe1dcc28387868ee713dc3b987650eea1d3408b8125098604f41e687f31dce1974515cacf15a215342cf847123c11e1e0ce81a1028e03043c38f65155502ce1a687210b6a14ac0e088d50166054c0bd48eb8b4640b427b468b8c56414a26ec349068613ec280848b09fe13b45408ab3157a23242d1868b145227c431789a514ba23ac26e87770f8a3b6a26ec41109ba051c73a49a58c5e0b2c1a8857d0cfd1a2e27d8343156613fc5408501157a0d24276868b13e1233e1f783be8d17122c34547f18a8a16d482b468b859218bc2be8eda86930d0c27f850109f60d245408ab3139e2af2306c36500390d2631b863b0686126c2808349147a269456743498686126c27f84fb0c6e18ec1a48a31134a2b0a1a4c6370c76273c50c89a515190d0e27f84fb119e18341a1863313b2273c4f543438c1a233c24d84a10c4a18ac27f84fb09da0d244f589db0b463b9c4f9887708e21f443e6874d0d5e475433e854d069a195c32e85230732162c2da834309b724341a989cc86931284467860d069239843458ee713d90d2624584ed1e921eec25084a309fe20ec77389df0b3a170433e84db069a051c1a489c706a6241c2da817b0a5602cc0e088d48d17233c250860d0c561fc47308e5f0b8e173c34583631dce25a41b08f7906e2274475989c08c1b233c27d85011e26126c250848b09fe183431a86310c6628ac4e78a13134a29ea515ca21155a26962ac8e408c1b18bc276860d14560aa46258f090f821eec6f08ea50d0e15dc2e787ad05920b2c4d28ee7134e0dc45164c4b9dce2a0a154c2a910ed28ae317860d14f23c2477387bb155e378474c49a5934a28ac7c9835e919f128477384fb0a0213fc4678a8509da29fc54785c11e6e104c53a48cf89f61404245849b09da389c4678e830eea1ddc3a687d318fa312c72388771c5a2a9a723cab90b3e11c48ea854d1c81312e6258e8d10ee289a625cc4b1471233e55888cd119e2b14319859f08e2170474c87d10fa61d3435885eb23aa144c2888e4381be08041fb81371d3d389e2508ee69c3f155c8ba4e198252068a708c5c70b823dba707c23f20e9377e8ef836706d6257a6ebc0d91ffd375607b922e9ba7081c17f910d00ed371629e820b01ce0a1c461812103d520e641c909a9b5703d484047578a2e0f543ab457586a215d2363d0c108461b1a6adc0f902951c0e3538fbe801f07cc7f686cd018a0034007870298970dac1b389b30f3229b2416c6a30ece3abc1ea882c8d471f4c34587d30d461a3261fc63f0ab21962351c5cd0c661f4c75c8c3f0d462a5261fc7d30f8a13c47c7478387f643ba351c7d30d1a30fc35187d30b9a1e0c6254c3f987e1a8c3e98e850f0628d261fc7d31d1e1a8c3e98e8515463c5461f46a398fa1a8a670c63f0ac23bca63ec50109da1f4c75c87c518fa3384747868b0d1a183c2b7867718962a9a670c7d30f05327631f838f0aba0f3432b84c5097d31f63e9868d09da1f4c3e2856f18fa3e343454c7d8fa63a142e68aa2989746b478a8a1e98870c9c1bd83a6987f46b43464205840a454a04fc09f017d12262048488839b0e2c36781cc98730a8489d4c358cca47da618c0ef20c20f1c2434c2585e63ffa60dc59d1f4221da215c035007610aa218c5a30861305e31e865a981f2d045ba84b916d9120e2008482885b00d401d840f0b3e11ac2164bf98f6a39b47164bbd81d60b1a45dc36b117510c601a803b082213cc2184b53807200dc1a89184885711c42154b5186f60e9259fc2f3229d1be683d82e50df21b5c22b4b3d85be40221edc03107b5006600c8dc48adb00642b64b35803243521e1c01907852b9600c914284570064115449980321262384c0190e11299e00c8ec082bf00640af415d80320572478c0191c1d23ae00c8f4e8567006415948e98032392a195c0190655239600c8dd291bb006475f48db803239ca46ac0191d15231e00c8e269187006470f4033803200ca045c019011522ee0e588ba917f2d8c11f8ce09177394473691f48ee307ac7ad820b0cbd0d2600c8f4f0c560d241a1814706c61dc245bc019080e3ab2453c12b023111ce2cf847290c7013443148458b4a2112420c8411e9920e617a8838803b0b2c00e47e988d61fa2173c62f05cd22762d2924e8697163c1a5473186ca1cc222bc12708ad225607b908080870ff40214057850e015a1c5c0d3210905961c58164912717045334009809200222bec6650af9223e3318e96911b18bc88e42698b1209a2440c66522b521ee204901690e300ec7e543dd8a7a0f72431c0e124c1218621187f48aeb1abc39782cb203a15d419c4859855e3e7a05bc019079612547458e73016e115242ac0f5024e3f82426cc3908b630fa425c509198d212627b8ea70f5d211610e8353242a19e2420ce1b0aba418c82b483d834e404241cc27103e63fb241ac64b020d114e22a925308a520b62e6848d08263ef425f850908b9157e2af8e46904f0064708482188063cfa40bc03521bd200e09882e106391ffe1d883e5077d1ff61f6803b01c204d435a47fb8762429a3fcc03501a21ab2194c3291f691d66320865c8a6b) (q (ReplayFast.packedGroup 6 0x18f434f8eb51bfe133c3358081019e3e840f5810903323fdc0738c7d02fa19542538d0f127238d45ec8f1b17ee07dc59b4fa18c7a1a442c2866b064e0eac075817d1f27126c2538b470a553e3e2b1808a9c3b133c26691950aa60eaa054d195033202a4083c10715ca0492687ce1d19352cde2f18b36987b30f46aa8d0f1746003e095800e817f027405f4419883202a275fd05502c23afa7c6c0fd23453e2e23889c6801f0bcc0074f85827e041212dc21516610946128825b0b313d762c48f5c977316148bb49879772261a7c0c3fd07bd3de610e906c9eef17049024f7189e217427b7c4ab20b53a764f084f113b52f2627789f4978f133482d90010382070c7eb90a305b12f1601b826f825e3a7a11bc23704de029a130c261178a2f1c16e8bc89c6b3ac471a80a09a970d7447483a4924f0d441aa892699fb16742d091ce99e7167481f8c2d8c5e485a5dbc1351d392d1e10682531bb618b24d2c35d0749261e5a38bb702562f1a2f3cc21134a261c16585c5043e179c8fd833c984311b48df4c139826352c61682f319f9304e6798c2105de304a679c2f105ea33ca67ac2f105ea33d2642c2f105ea32127b6cc3d05e23ffa5f1cbe320fa30b23fbc6450fed3d9e04b80c69e6b416c82b4111a1c60442605c07315c92ff61778bfc8223302c0884ed19dbe41aa5dcc12f1771300e0948ed103452f2e601907d17951b0e36190da98ff023c081923b0dde0a848344c1f9e9e438a5ddc1ff05be2eea606c053040e022a605cc0d18160b9460f426184c20b7c1708c7e981b0b7c1708c0c9dfb034c77e4f1588e211b44454e1f8a1e34f206ec0dd01a22e92699c2031e292e1601d90a09693038469946c787da1b1a5a3c131025e049c5ff4b31809e387a430cc5f16ba21846964017802e02fa18fc2f3063d17b62f68b8501a22d1a596cb311692037406b8b2c96932d240688b869663036407080d316612ee609a8129177134ee02780e5011534ce0698ba4965f2cbc6998d3a965f143c2858d348bdf100479a45ed81b2034c597456f8bde15bc2f64f658a1a34e279ac0ed1e692fa623890ec977704c4802832287f301541fc808a966f2cdc5dd8be9006a012409490d09e9f04bc8564f49827a445241cc12910713d0e06a80db1659047607a811c9e7f0fac44444b5a1120f641db84b4818f47bc0634f35802e4372796c04d24bd041608281249e3f00ec19187250e521d148828e3c9e2b0fdc83b4f138bc2121a77ec12f215a044277cc131200e0442774cee90572403a776c12f0d853bae07a8fc89dcb00ec79a4edb84aa44f271bc1a91c6d2cd609f8b349d8f080c8b0473b850e079610381e48db3453419986d90e760d5a760c12705e242440204ebf9ece00ca6b0cd211aae178c6b0400f84e6003a35dc1310d752fbe5ca845b1a6122fe5be845b17dd0a961528f1f117d0d0e10f83429d670f0401945d18b4a086c33084130ba23acc3ca87750f86394c3098f709d6718743088e488f4f1e9c8f1488f8b9a168c1a9821d0f6e19f430b888f0f850a4e0c282b305253abe2468f2d23f93ab6075921c88c30f543da91db08c139163178e449d53088c2da85989d4f0c946f082cd06ce40da750c5a5243d3a5e10e835320713a2e7b68e889d0b199423884110bd61e9473b91d91bc9006602780189ceb10047f94e7383560712087c13105c2043a736c0ed0802430a2ffc40924a9122607785ff09111ef63de892c9cc340c42f18bf89cb302148cc47bd91fe247c39889548f2f1e5c3de4c89970e32241398c929c970b2c16689c49c8f141c0ce4c738a1e31ca713c9bb059a271a50cc36506d228623dec7bd1261387e073808a9c0717048da4c7d81ce0eaa63dc05100a60c42625c3cd1cad2d4e029820b01152b0e1c184509567381c75c4a8d8b8a170c2df899294d73fd46e04a2b810602241634a239f162696238846d147d24e662f8c730bc631ea499cd6d066631b23dec8fb06d624523cbc7970f7923e649989390f6a24d2475c19b1e860332427c81d10ba1cc446547f38b9a396c8fa8e850c6a288a3f8ca0f059227523dec92306ca240a3cbc36906ce23e23c3c827075519ce2b986130ce6135a3b9c4711c051a2e35187771d051886317835114d515de20d841d006515c682f8b8e8a0314147f443458a261ef433e416185ae05841a244dd947611c450c4495914211c447643498b3e11c42f743438b8a1e5a059c68b09ba0d241a184fb0a023c4c2508625091613fc276849501662a1c53285a313ee18bc1a882cb0cfe1f0c3e0874d22821eb456185771c3e2b1c23885e50a9a148c29485850fe102ce05984950d1613741a4834309f61404789849b091613fc276857113c6168c27b87750e9a3df472086a70a9a280423885590bca16fc4fe45718c5e1dcc52589a5059615c42b986208ee718bc74340b3892a1a2c1a48343091613fc27d84ed01662a1c50c8a4b13c60b3431783510afa19ea059c4950d1613741a184fb016618bc3b98e8714c91dce27d834309ba1254059862f0b460d242808f130942122c27682cb06a219fc3e187c10f761f143a6871922821eb473586b116a615dc27b88d71586387c56384710bd6179410085110a26037c26484c71d3d02ce24a868b09ba0d0c25084a30a0213ec27689f7109e02cc475449589ba14041a184fb1592) (ReplayFast.packedGroup 6 0xcfc4974cb183c60c4204accb3196a14242858cb08127025404987949d173a2c20b8ecf82ae42ea745c5e708fd031e06980c69b8f35746658dc71b4a2dcc10181350076474a725ccfd23a934ce09c8d32817f03b405f4ddb9c221a326c7d06702ce12da659ccb51b1e14346594ca794fe2a2c8188a748cd336ec65345e78cd2055c2f381809b9b11a48184d95920224847458956996b36546c8850f196936ee27a884b138e0d54492484b86a20d4c483433f859638a48dc833e8cd30b040ab91c9217609a60898fdd04d112162e0848509bd16ae4258dba8a0719a42d5850308fd36e60ab84e89ae7329c6b94d979bb635fa6bcccb71b2e142c6cd4c059bba063c272486d90da36e2303ce4b1b99179e3039097217504b62f3812d180935ce6bc8cab0a1e35ca760c6250cad36ee6dd8cce9c7311f423d808a9ae3021c8f446079e8a42ec71c85890b1e03ac2b28606835706ac88b4ca7994e142c2868d709cf308940194dbb9b76143c6e14db79b32142c65c47599f1a3f443ac486d90da33342848cc8909736dc4258cca9b6f142c2868db69ccf034c7b34e6581da027a731ce792091392e66a850b1b9137fe27b87770d45329e6548509194d376e656850b1af537462c4858f0c11373e4db8ecf14e102a61be8eb501520c4410383aa9433263450c8a4a9b8336d46e8852f1a35368e52184f514c50ab687a82ac992f169410e843296b727fc27889f296972d6c64b80db16952d6e06f80d916b50b3e20390ee85771cdc16742b5856a0aec04546738cfa19cc33d4d5b8ab2416a344c5cd0b4e087481386890e6e185c78b4d0f94c20d9c5164553809e154a63fc47108da29da61cc0d31ffd30562ce8e670515302e2ce8e6505152f8e783827104ea2e4a5e7cd23183a2f647608d2a9797084412e8dda978f04a407c8ed096df3b343fa4b6981f241aa572cd0f02051f1e1508930862b2b9418a46658cca1f1a3f8ce4b0fe1297e3538a5e9673168461c485986ba2162596c59d23c51fe602387f8900707ec40147fb87ca1fea08ec127023906e60f881b8882b105481141658a0a0592384c59f22bd0d662038358871b0e3438445358b9214d240bc0d9102d12663368498951b2f3c11f8b38930f06441d545f78bee3732444c1870755213e6958c1d05e2348a3fbc0e923cd1e2e3768eb08d77025c6ad42ef85e20bbc60a468183fe2eda2fbccd50a1a3702115d181045517b66058dda884b10945b4842116dd109621284271b450c4e82b8ddb062517a66698c990bc6331a2f3c1350252308a03ec07d175a35045bb8d5f199e04d463f41b386aa0d3c52441ad835a0b640d982628aef083482b8ddb0f7d149e2bb90ba889f398c2f5444d888611fa1bbc0f717f50db606b80e317290d0644486bb184d0cf60fd81f519b5041e21e818280fb041c2f6403d807a1a7c903403d80fa063c1a0833d007a127c255863d0d3e19ac34885850c5a15a46ed852a86831a7c01e863d0cb219ac255849f06ed0cf601e807d0d3e0cf403e803d093e12ac31e80ff0cd618b47aa834106fa06b219ecf6f0caa127c31e81890cd60cf431684ab01fe3d540aa81ac81e3034c06c8b32807b01f401e869f06da1954078436d807a178476c847e82db17dc5c040f1831e41841d5403d81e200f432a807d0d3e063c0b683a6867b3ad490880a881e31a7c03e818f1d6a00f432a81890c7a37fc1d582150fee07ac14f83a7069a1a440788e0b151a063459689870a9a051c342844d18260d745f18cfd0bd21e9439786af1796068c376873d06da0dbc10f833d0c2a485c769444d899e1a7c03e818f007a195431e8dff07560a7c1d3834d0d2203c4705840b0a9a051c226844f1e2a23a2227ccfd0bcd11360aa807c807b18f403e869f0bc2063c6ff8691007a03c40b68dce81e3113c7f1403d80fa03c40b7807d01e218f434f818f0cd6133c3c5815502da0ea401e80eb178d03c631e869f0cd61964078849b094e0dda078c69f0c7a196418d8ef300fa063c34885851d6a06346ff850503121a040aa8183069a0cb41ce83b90a4e03c44138939089a13c44274e1d994630241798c8e9b9f02f41d48ead074d343e0a787f48b2b16546a34c43895605f261ecc3d06a2495a61ec4f11255041e06f8f4280fb01f434f85e1099a13fc08383c1090e310c2558c3d089531f60948135184d310e2f0807d09fe1a7c083817e8b2b33c42978d30878302ec0c04107899e133431e8c43090e0e0c27f8dff0cd61a442c2858f1fc647042ca8ff71fae0f048ca81070331310e27f863d017605f42558c4307061a42621c585238d0ee6193837d015101f61dc84a900fa1a7c266817b187b0e0c8ca83a9074e03ac5334bf7974634d406a8c3c9273226427788d08f5313bc4a843b9870618f434f807d1bfe133c335818102fe3fdc0808199188604921bbc62d20b614a41078dda81531ea43fb407d92721a7c1bb84ab02e6127c0a1863d0cd60e0c3488eb500fa16442c78f810326498c1dc80a880fb13340a191950aa601f2293cdbd1a86178c6e743779272127c08983830cd618f4316863d0d3e1a442c284ab1de20ddc1d581ad0caa149a59bc2111bb5154e073855292730e0c2f0869f08fe18f426784cd12722cdc027808b065a387259bc5e10d3e11fc49c863d099e133433591950332154c77881089273))) (q (ReplayFast.packedGroup 6 0x2eb46a08c47001e345a177ccf505de308a603cc071af532d60748e20995b0fcc1f68cba83db07b40f580290102033226eca1909ba11c453783651369329e5ff8f2a992b15642914bff8ac23e3a5fecbfd17fd177e10881c48a7714ec2ef4c939af612e46144c8b98423dea644c439096d31ce75283608f4f39542b987a68ee71dcc43b4c3d987a29cc2388a94987b11b47cd4c31843a199c8a34c079aea143c65642bb86d20aec8ee47878ad61a9c3c34bf58542302a3b1c46923990f867c083e08afb12342be456787ce1d8a1e3c567078d2f262b3905b08061972242c5670792416a231c48d09090f8675b83e0853b0f543ad878d08c60a747284bbb8bb6150a5dcc5a10542086c1254ba79d96373a082c1a1020a067a5d1cf8d02122e2e31284b28ac707642b18f2a96ef04f40844b718ab224dc72b40b78b7602da597c5b3165d189e313865a9697104c72791fc965f0f2c1c447ef8b3e1fba29ac3d50a692ca60da8e00964f462c8314a6b8bae0ae452bc6a72165208e1e28822926f422482d48f98c7e40ca149cc7b1962078c090829291cb175c1589130912b0ea432983a48f533e746fc8b2e8edb133c26682b2801f035400747598c8218fc021471d8c4e1962389c6250cb10c5663d83148cd300dc7ab88948c0303c40688b8c80ff021c03f44838c02120a325cc7318a517f65a7850f16e116ae0ff87128b0729ac66a4503800a001c0a544198122025c599422f845e1062219c7a91a810cfe3538bb921650ca66c985091b390bc601590c8855b0984128cedb04aa00a488b40ff8bea03fa120c0eb04a2027a112cf5d17723aa20f4c2eb0e3a19e20d6c64121cd054631782cb086504b605e847e80ff01fc243407d844a16ac281807d044a181c2d5812d07360e8c0bf8151030104b6096807d02fe3e341bd815b864e0e920a8d05102a102fe05f8ba682a3419c08a8668825b01f40c082250b5603b4096809b11d504b603e8225033504060d681e90a1a14245c48273191503fe2fd82c11cc902fe5d1850f171501f60a8807d083e08946cb85ab017e03fc6678dc3026e04040b38b77030a040c87f8bac8203060c0c380bb212e11142c18101074a0ca45fa8ccf1652357c14182df1dfa2eb2080c13d064e041207fcd970c0e107c07f816716ee04046bc815b074604b46678c471abe036417888f9176e09140fa8ceb20ae345a0adcd97083e35041208ccf1b8604dc47c410196ee181c1cc839b025a350412088f9199d03fe2d58607030602ec22080ff1af217fc5fa8da70012370c62383ef0c9641f41d1919681ff365c3038399073617f205fc2250b56365c303807d02a2040405f818302b63e341bd80ff055a295c12087a90746418480f875882b702fc0c182250b56365c303807d02a2040419f8d7914ae002407f82410f5218041d1906120b20f8c20083fb1b8e142c6508c071982334c17884b904061db207fc0ff028e056c3908c3d12a2252c4a1848d0826411a0adc15b20aa15e601988d51eb10cfe05f82251b2e181c0a8814702020d8c1cd8a5706ea0dfc3d482410e4230f44a8894b0af20cfa3d4cd3d0a1632622c1d05108f604f41958104865339641948104817f089405f807c855b2c9c2858af2817f16ac0b3858280fb055411281510b5602fc3d48b771b2e181c03e818b030a1e0c6bc82ad0482420c6a042ad999e370c6238daf01b212e44a6892906ce300a03ec22502a216ac05f87a916ee060c6cb860700fa061c09d82ad048235041d188e4855b333c6e18bad01b204dc047906f034501f65bb860703420e641cd812d00fa09046a0407d9696333c6af8d4100fa0ab23d4c151044a365c08087a902aa24da52bcb4d0a162dca49bcdbb126e0d3c5e489e0926f368c2778a4891cb414447247a9926e1ea492448f9a2063dfa325cd41199e372c5fa8c4701be080407a91f08bfb35046af8bbb17e90896080850682a3040432581510202363c0c180ff14ae23e411283a30bf92cbe1b48e2894af05446c78183022a03fc47c822511e223a480f91ba844b16ec7ae8e9108aa08a41128eb291f3054423f48e59cea19a6478902082a304040a8864b8a0e16aa0a8c10102a117f6283860682a3141c30385fd20b640041e281c102a6054401945e78206053c83a41ad965e3e9c0d68c92865303bc87882c722ba081c19444e3882e11fa134cc3108fd07a66448b2f0a1634341398ba0835b142464a414183d23ae2080c1570202295c85d410182ae06040bf8e8b0b5621b40af866d04d20e8c1cc81410c960c9c85d81010212162420b84e3033218b40d68fd484d3055c0c082691f3e21646ee913d083a42ea134c157030205fc2f38ddd04d1179e7fb8199074a04ec07585e7042a10147a245e79f1a4574914426982ae3a2c43685e71ae6057c1b1839b0cd215342ac8269217610343908ddb0fa21d6c3c6874d196a40ac72588f9194e0d5461042698bbe05fc2da826911c919a6745886d0bce16ac0ca837b07360d8c0ab81811fee02ac0bf8d7302be407c32e84e90c7e162420685251e9a09a43908e111bb61f443e687510eb61d343578cb51da2329c334884b0eba3e2c5fb4ca7a3a2329a768c40d0b1211c4384434b8c7e0d2a65ac361196a3b447228351148d3b464f289df0f5e27b265acaa7151e1ebc55c4cb3925a0d544e8433f9222) (q (ReplayFast.packedGroup 6 0x10a137c26f18be111e0c78d44854b05a4520426f99360a9420f8043026a09bc5728b5c84df0a9413780430636022427f893509690a961528d44868302845ec42a586820a945ae8c9b04de07bc3c181931a7230744ec90d28683326c1528b5d01b200d4021813503de150474f8b951936020404481031cce1bbc766848106821fd2152cc9b00860c6c0f78d45054a05d4223817917b2349c16f8df3179e034c0cb8b94854b326c044906505490d062338d3884df326c0f780431a620d045ae826f009a157c06c8035241d09be137808101121ecc2408d38888f04d40bc81751a4e2f6416f8df301a629ec5ca823503221b64695434180860d0462f8d31026a0c6c0f783ad02e62f6401b80a10dae1d244318d391cda1ffc69643418682111a2afc3e907ca34fc2538d2c8683010c18d888884df34c4021831b04de0d042af888918bd157e64d8043026a350c20f831b03de157c2858d3f10e238d469684ab17b1157e64d80d3130e2e521a0c26f1a623514021831b083e350c60e812b1936111c62f8341172a065c1d54341983a07bc069834116d21b7c7b28ecd10e21fd46968e6d16b90d0660e80f9009a07bc25c8d3f10e234b453c84ab0da22f643648341079e3eaa223cc9b00860c6c0f78d45031a063c5ca884f01a62eda137cc9b088e2d7401a841f1a62013402181ef026a03642af8d39087a34b41f2881718be05ac1378bd88abf34c402683e7102e3ff462f86c90abe42d439a8b948abf1cd45f74447883e34c40218443088e34e46968c9b026a03840f78870854b3d946a140439a46326c2af8d3901c2085c02182a5041e337401c8081011202144638cf1009607bc2ca86b50dea1ecc66e908d02f205d439647b38a1a350a2cac08100e602240948137025e307469f8bd901fa0cac82e455f9a46085c02182a50102022404288c703de39b469690651fde2f8c20f84450bc2157c3d98d471a6216541d8854f22220ef24c4c16718bd0a966a383f507e234e47368d2c8087348c64d8081011202144638cf10096085c6a38b5d00860a946a28195031e307462f8b7f07ee0fc41f5898896ff07bc040808921a6205c87c8d38854b326c094812f183a2f6417e8f8c8087326c5ae820f19ba00e40408089010a231c67881a7042e07bc6958043172a0a9460e86e383263512152c1ef0102022404288c7042e083c66e8cf1034e00e464d8b5d1a56010c5ca80d91a8e04a41528d3f1f321b8c35f8a8198be1cd60c68d44854b04a46958b5d01b2085c6a38081011202144638cf1041e07bc15290b117b10a9666e8039009612ac69683f11c7a1ad437186f50d7e422c62f81690549010e06c8cf10096351c0478279213a1b343809015039e0bb417a852d0b2a30740218d3f026e1cd253fc2fb0602498a53ec40916a529ee06c80d316ba3f545ca4a798956438c5ec46c18d8202ba539c50b1a85290660f8bd894271b4c87149d987e60f9c1f689899a7e34c44108d2c926b05cc1d647fb975e2e743fd8ba4909b21345bf488d8a1e35720afc4fb02bd1c3631a91ca8bbb177434846bf81f20bd408c427584ea48f2350c5db1c751a565c982f31701136e7878f3111b9134e26984db06aa0d4449544d394c625441a789f484931694314870d049111fe2e485170826199c2d2821d1ef230c435f87bb09a62272173c35d10b20abc11185b50636098c0da82e682cb382c53f89d902ca290423f8a811b5e1a5453e859d21ca0e143e187bb13121d346f08a73165a3a942a68a7a8d2b0594520847f150244646d7447f94fe0e0c35089d902ca29041a8901d0f861d3434a916b14e630f423f8a7d0b8617ac01e8e151312087c91182a114f224d4282835d180d1a564ec8a130d2a38544c446a18b3a169453e89350d4245ea34ac64306ca22342ce84f114fa1a5453c416594fe2764317815506ea0d6c1c3866f1d26284c49a89890b4a0d546dd8a8102ca29e47b88a729b770dac31a916894f73f7c53d4daf9426382c53f862113b1369e88d8ea71d29368e2ce904285d30b2c317835105d24392526c62f06a243941658f248d9f1b3c92246298b4a19e221fc6331cd2123470442298c5212c20accddd02b229341148e78886b10fc21a85989adb0f547574689869e1a2254dce2d15352fd62e28bf49927324c6b645358c6e14d26ccc5a50b4624fa6cbc60f2339363e2eb91069aeb3c0c4014d739c9a47f20b1d05502c5345e3178fb682a30d440a842bb8b9e0aea219c4c5086534362788e628a873ce42a1448381de120a132c08904c90c7e095831e9073037c41c45638bb6158a67ac4f31cbe3a6430784110c32459c26b44618b921182115d00f045533ae2cf8e8487bb0ffc1ee468181be1a021dcc69f077109960418264911f13d4447431f83ea0c7a087c1fb021d337e0fd8dd4905b18dc4164a6780de01d4243466981de101c5334131826219a249cc93909e213d4448422d86a608b265dc63724952e9e7648ba71da920461fb910a82030404408456788b6159a64fcd930a1e3662643c12b026a302263bc8d509610e262d48388988f311c64f464b8c9631da623c2f3190d2f8e221906486530ca46cc41639d7e058c019460181e218045a747c78f8e261213fc5cf04fd2eb65d68d5e96eb2f8c6958cf104f22e522fec5fd16e907f610181fd19bd308e29e9236975b) (ReplayFast.packedGroup 6 0x22e4457883f114618bc82482a9114a13d4272888a8703014c027852f1722116c688436d80aa013c6d98bb108b636fa18fc4b90a1236a218bc37b23290b8e8b585d50bb2013c03982b907023cba16dcea30cf90a962e18e7084ef479433d425389e215f2117ca6d13fe0d3c4ac41cd8b86103c235845e82db168c2e6866109ea3c243e187bb0ea21d6c6f08dfd1e223a3c34380a704ee185c8be41699f023f9432b414d920a0d4c4e140b58e661f447c840b18eea1f443ee84d680c3482c33c4043816a08ba020c033078a0e2200cc01900862e6200ccb8d00aa2e7c0298b93004601cc00c8b8f038a08d40a68b3301e201845be8041173a0ec40b481f703e602c45da8013083e108c2448ba482d301545cf8b9d07ca01440b6404180a62e4c2908bb503ee0102030c0730046071411a8051170204a403081691739018602a8b9f039a00d42a083b10ffe1d143a086b50d8a01840588b83084e05ac5d7414d80322e3c0398023038a01545cf8053172601445c08255002607cc06f825316fa05340e68b851739094e0288b81025201545cf8541006e01045ce83e51d3d010602a8b9f00a22e042908f3f176900660288b81025201545cf8053172601c4039803903e201045ce8253029a2df437c8019046a1b5c2f78863174905360ba814c84a701045ce8053172601445c08b33048a1be45be8169895a05362558baf0a162eaa020c053172607c401c8051170204a402a8b9f0a820f940208b3301e209146f186b50df2109c7668b7d175e41d40b58b82808305345be816700aa2e7c1f2805100a62e4c0f8803900822e5c5c090a101be004c1cb9194829b014c5c98051170201545cf807100de01cc03a86f9046a005c20f885481bb1bac0a64043971a01045cb8053172601445c08391073a2e6c41c80128083014c0288b810d2a010406e816900862df20b4c0dd0082014c0288695172607d45c0812b02d2059c5c68b8321222da20e6c3e507d22e742558baa81bb0c6c011807301ba2e3c0e2816904ba09541d64169971a010402980510d2a2e040788c0281bb01040288b8102560b8416e8b7d173205cc0b48177171a2ccc5c18baf08322da47e086df09de2dba020c051170201545cf84b9175603740208b7d095601d40378ee7090d010606e8051170201545cf84b900a61a5402084650fb2073425d84bd02560c6c011807315b62b742a082e105be0b8c16d8b8f17321eb40e28781187e094c12e851510be004c07883d11d01037602083170dae01445c080dd21c62df206ecba500a22e0402a8b9f09722eac0298b9303ea150425584a9173a1fec3a287fd1719010602081cd00a22e0402a8b9f09722eac18d86410cb203745ce84ab0a4215c20e6c1cd05490c5e02a8b9f174a0f9c02980510d2a1f645c08b9303ea04ac2a08e3d08de215a152c05300a21a5441941cd80822e9402a8b9f00a2014c5c08b9303ea04ac18f87290fae073206ecba500a2014c5c08055173e2e4c0fa812b0076037418f8729039b218c5c640dd807601545cf8ba507ce01445c0831b00a60c5c34a8b9303ea04ac00f80250a82073416e8b8f1c7e17b406e836d04aa2cca0e6c055173e0ec401d83e70c56014c5c981f500a22e040958adf0a822e640e68b8f168e2f2c1b68b330d6a108c79341cd80a22e0402a8b9f09722eac1708b7d09522ebc2868b8c808301445c08055173e12e45d5831b0c821964037879100aa2e7c0288b8100a62e4c20f8041172e04ac0fa869507962e741f283b1077a3c843a5411d8e4a0c72021cf750239010625c86551755006617284568027004c5ca8a8100262e540e68d391936010c5ae80d900823b3400c8d3f054a307409480f90fea107c3c18d3106833b7c84c41cd803234fc2878c9a8087006469f8c9b0682004c5ca80431faa039400c8d3f1936142c6a18ff7164e1132021c0191a7e326c2878d39088629ca020c2a5183a326c36f804100861e7c5b4898917b1010e36f84471a560a9460e804305ea33c402080191a7e326c0098b95160e12e46988ff7051a0a440e683418a1e34e20e6c3190f05010e64d82a5183a004c5ca83db1501010664d8b5d01b21bbc15281cc8033326c00c8d39054a307409480410dde03840d14041993600647b28d43008205d40208ecd00262e5464d80191a7235140c684ab10c101063698013172a326c6a2818d0682317a00ccc9b054a30740948013172a010c00c8143028a2f6469184471a563bac020444780262e540cb8d44854b004c3718b948027004c62f84470026317c1528c1d03123512152cc9b0026317c06982a507510ffe07a90ca80cf1ba485540139936019c60e8129028e03040cd801301a60e0c1c5c1a30a0e1bb426886e70d75019e00981951a89004e0338013028e0304695819904f233c42af83aa80cf326c0698bd91e9e2f640508c9a8027326c1c58013183a04a436486ed2025004e1ff801319360e2c36486ed01a6019c2afc0fd1e910ffe64d838b0d921bb406983fe896b0bcc1ed40139936034c1c58013096a0bb436486ed1936068c0948f8d183912d636486ed19360ffe7588bd8839b386460e40679a4604d40d1401399e2326c1c586c90dda034c0d18c9b07161b343a0806700d204dc09781cd1a7e2f6400984ab077e34b21edc1291f5909be1ff8c230a7a0f6a021c26f2306))))) (q (q (q (ReplayFast.packedGroup 6 0xf434f8e0b0cae260c4af854d0b3a13c481f875c809f013c6504479a09a1024899424986a60874124446f827e0c5a22bc34f0a6d113e31f87ee889b0f14019444790ee1f443a686330b8213d423887732056475c721801886730b3419c4421843e054220cc1371f29005e00b84da82bf005c0af4041802e01020acc01702b1058e00b8162880b005c33443c3802e31da1dcc017194d0e6600b8bfe871b005c3c34389802e1db21c0c01723350d6600b857880fb005c03e434b802e38e215ac01705690cae00b85268457005c1154329802e352a18fc01724b102de00b80b6862f005c45b42e3802e0d6216cc01724a10b2600b856c8567005c1e1429b802e1262110c0170719057600b815c83e3005c478419b802e1012080c017056503ee00b88e881af005c1954099802e2372045c01711b501d600b88d480e7005c7174033802e00ca038c017011501be00b882680ab142c2848b8680a7014c6428c4680a72ff460040519c3e34da027c88d1aad01166228c090a1e3102012c5c1089d008e70c81291e5a1bca010cc191a1612e468a401f859211fa00cce070d0d005e00b806f00ea299c8128480802f011400b804f11da008400f8023004a1a5c2e68018809f01442e1801982020e641a58045009e006402a831f1e762d2409481a30dda1b2436e805307120dec1bf807305e601c41cb801304e643ec0628831101e02643d840738252068c37686dd1ffe300c08c886b10a6202431980fb0f51014e17a829b213901460808045009e006402888b90b820c7c4378053232a051c0398857064e31ea039c3670f6230cc65c82210252031a029c31f10de0dec1bf8857102a382c45a859d0c8620fa022c0170202014c4578045007a015402888a30706327c79940538202005c0228055009e00641c18388808b0c7c02285d900a201cc029887f104a0d941dc886480a7014c022836301ae18f440a85d9103e1a4c40d819b1039035e022805303e2087c1b285c50b3a0d8c2ec805100e618f434982d9062e0ca428b82e30772035a194c5d900a201cc1dc885e862f1764028807307722172171c66109e22d2a16cc5d900a201cc1dc885a83e30d8c2ec835f1ee621bc2828875033621ca029c0531c16220a029c0450bb20144039869b10560d941dc8866808b0d8c31e85dc802f040400b82d9008a014c75d8645063e0b8c06bc857102a0d9443740539172014c1c0881480a70da418f886e808b005c77a82d91172005c0808d9300aa36341f3804f0032035c0298d0300a230cc18b82d90bc201140118073206a0ca45f38037024e106423c85670ec207cc0f88ecd0026339486d81c504aa2d9a20cc04f0032035c6cf84190d9a3eac63484f512fe367427088cb1c8a211a20cc05118661b548714329802e04046c980551b1a0f9c027801905b2178421084191b0e12ac25683288843035c23c875f0ec21b247668fab21b631a40b38b66883310842118d9d02ea2d9a18bc2d9240622d216cc1010696013c00c8055002e0e2413c82d907020c5c4154399809e006402a805107310b6600b810105b10e6643c8c3a85b30d2c027801900aa0e2413c838110360b6418f881d22f646544078413091a1f840a384df0ef21ddc39b87c510890e266c9845b1b19005e904801711720dfc080834b00aa0e3c1bd88e28697013c00c805500a6342c22d8d12862f04046fa40719ab2116c6a9401782020154029804f071e005c3be88ab0aca370200bc68506da1a14080807100de01cc03a8507062e13b4248818f09d2163c6e891330726005a18bc1010d0a141c027801900aa01440c784fb18f236c46248cd11b7a025c094845b018d066e1ea86370b92104c02284f11dc647f475787750992131c3ad878d08ba1ed4236846f03ee1f6c7d441018d3e0d2c3538053009e0144080819b0ef60b6424a88a107360e6427a84fb17ed066e283819a8203066c1a586a707120db418f841902023ae41b182d982ae4652080c0530042008c027844709da0c5c0ab919507360dfc16c87ab0c9213d408044478f9a1abc3ae8053009e01440ab919507360e6427d8c2117ed10662e084190f9a21dc3438165139e22f220cc671127239dc357919d0eba184c41d8e83108d0e2634f805500a60e241b0863f0ab215221c4c8ed1d4a1f443ad80250046007c01086970a0e23040ab87af232a301444b438180a6013c8bc431f86ea0c7a18bc157062d0d2e70583810d3e239c0cd88f5118a21dc3e887cd0eb639dc1a5836d11310d2e462805309ee234427d8157116a42ec3d7834b11c10e060cd80550d4a1a741c788f511c23a943e8875b118a0db444c87af11690db63bd8506863f05548ca4017802e06020cdc19b070644d20cdce0b009e01441c4831f08260db41c0819b009e0154028884d091a13c4729877f0eea1d4427f88a10b4611a487586990ed636a21c0c8c91c160c7c1b683891cf60154027816509e213fc3bf436d8712231447a8413009e01440cdce2d091a1f3473b84df028e066a18fce0b0712015402784190efe0e24027805500a23fa446c88bd109a38b431987d10f9e1e343b2831f009e0154028884d117a014c5d486490c9e194c2a4836d11960e0472884bf1aa2123c17990b88833013c02a805109da3fa427f88d9117a22444268e2d08d21f4c6d486b1097237c21c4c6a7116a) (q (ReplayFast.packedGroup 6 0x2c540628ae10286038c06f80e1093a02345828b1315fe2ba420284b51611038e57687450dde000470c8ae2818b1cfc36d800115c612ec7e940a183fe0804584865516350056576873f0db60004571801507fe2b82046c0d902ce2b5200ac03b0e861cfc576801515d22bb40b580478a162c5a00ac6dd00022b8c02484bb0a3614645b480f9097204643548b1916220bb4046809701222b6456a80e5019a065c58686bf15fe0a1c7098b051636037c100806c80030004587803b0a361464576801515c22c640c9818915b22ba402380d3012e03dc354878a802b02847c64001802a2c5400081d2802b038c57480150189038e0508f84802b00dc5768403027e005458280011626038c25d810f000a025c0488ad915aa34ec0f78e9f07ce2084588410f95da0b8400a8b05097609d458c8195161900060008b15027e0284569810f024904ce2538b16818b12ac5704001880203140008037006a2b8456a813b01da01c2000c00116360fdc00a8b0504022bb40fb813280032bb400a8b0501422b4c0cd800115fe06bc58881bb03ee07e40dc41f7809a037c05084bb1c7a1bcc7c68eb115c106ee01c81b98a422be20d7c3b31ff614740d7400183e600020d7d0710a7a06bc7828598818b00545828aed010202140f780c5163629f457f800103370fa4099cb1107664322062c1ef01be12ec1fb800115fe082458483dd0e8e426a000c0df09760b84025851b0a2e09cc0e786fd0e021ab436680010189005600a8aec821f09ac58e4015802a04cc58480a11f1a2b840cd8b1508de3e140f7820d15d2043c57c419b802a142c58b8b1d087a120a099c21305f900565768b13002a143c58a40f3a1122c4200ac3a316122c4c05084bb0a36146409f840302662c6c10a825b03362b64075804715aa00d404781251f1a03cc00a8ae0826704fc05084bb0a36146410183f502662be41068071166203ac56c8ad5008e00d47fe808f0d5203cc0924133840602847c28f8d15d22b84087cfc5037502860508b15021e2bfc099813d037207dc0f98b1b160a07c40e9cb130a1e2bb20dcc2fb15c200dc0e98b0f0266043c57f804b01422c5417684bb0a36145c0e887050372083c10b8b0505fa2c4c1f986b701c22bb217ec40101de01da10bc1330372083c176851b0a2e043c57f81d10dfa1bb417d8ae1006e074c587804b01422c5425d91131626100403b8aed01da3b0c56a41b985da146c28b810f15fe074437f86f503a62c3c099813d01422c5457c81b9046a0bf41f983f716262c6c0f88217160a17bc11f8ad485fb0bb428d8517021e2bfc0e886ff0dea2be40dc813305f61c1c3c9870515c200dc0e98b0f027a012c25d86b7019e0c7c58d854f054e138217dc1d3161e04cc18082fb15a612920e9c13305fa2c340878aff01422c54176851b0a32145c1f783bf0e961c140e9827905c32b640c98b188267043c57f80a1162a0bb428d8517161207d40e886ff0e8a04cc24d8b0e82672c240878aff03ea0bb428d851703a21bfc37a813315c206ec57c80a1162a1c1c3c983dd09b506ee28d82e1037504ce0508b151612043c57f81f509422c3c256813289430bb428d8517021e2bfc0e886ff0e8a028458a849b8a32233a087c0a1162a2b4c183830f021e18b42518133962e142c576410f85fe2c24187830701422c541768ae102661c943c7810f161e0f7458d852110062be21eec51704060fdc2a8410f81420bfc183830f15c200dc5848b1515a6146c28c83bb07de0efc3a587430e7e1bec36d810f15f206a479a862d00ea0f740468b11009a1aa407b849a82672b845848b1515a6146436986f50e8a043c57c81a90c5a01d409988cf161d04ce5708b15094204cc574809d0305127607080df16262c14190c207062d028625e8ae105da2b4c5768321093a3f4458484c71df20b8457c80a109be136e2908b1a81431bfc36980a109372ba40c48b1886432c3c2728b09161e126c26382ed15a6146c28b84db09761bf43918320898f2b4c0fa84c689372bb409f849b162e139458484e903de07fc58283170a1a2c4a274c49315da12f457080370976146427483bf0e8a1cfc36d80a121962ba400381850d6a034c56c44e987da0f9458990c91621139657684bd15c20bb428d85190a2e0bf417f8b0d15fe13940e886ff0e021b4c3a286cd0142432c1df8ae9001a01940c2909d15b113960f984e1960a0e8e1d18b1c89bf0bb4569851b0a2e12747e88b090406136e0e884c79f9e2bfa25ec4bd09b62bb225ec4bd16122b4c0fa84c715fd136e17684bb15a6146c28c851709562c3c2638aff03a21bfc37e87450dda0efc03281a2898f0c1c1879262897b2b4c53f44bb95a62bb40978137026a04a45708b1516122b8c53f8aed02522b8c0978f8d15c112663c28628892b173422f448f8b8247b2244c4f50032183c79e44878f861f446cb8e98846f1dd40b1c40f0b86167c3a8875b0e9a1e542178f11046e0a920b0c16102c5005600a907888ff104c53b405580aa2e842868b88853b17248a482190539111e278867282b325ec23f898512be05643dd8de11c5a25e20acc447130211fc4c28e0b130618bc34190491e1223ec4be897702b22822223c47f130a382c4c18633101a202c74c84470f9a25dc357877b12be25f4278875c88ff25e4904850112fa260423685c30c7a) (ReplayFast.packedGroup 6 0x36c76e42d18d3e194c16840e58fc6039408d42d189f601f2167c66d092e3bfa161c5890a49037635c80dc82a70a4c48d8e0b12462484161815312450b0e48e8d0d12310a4e9048293123d054e48c8e0b1242173471687d10fa61d443ad86b109221dec27d891709ea168c875903d1e2237f41e981528533131455942939232382c490829309ea13c448b877b12390a4e7058921120a18bc3f287e7042e246a141c4f1233a1f0c3a6875b0b3a11b472487cb0c3a220213ac5d705920ad4302407b9c1626dc51e807b159d054e0478152821b03dc534810c84d7051c7234267809a012426140d78cb23bcc06b425b95221ebc566422b88d21734244422989f648a416982d1065508960ab90bc8267167c09940d19c024514068415387761b1c522404382a6032c02142238c6e35b210bc59d0cee1f1435887c30e9a11b415291e321c2144c109c20107ee13248de420984aa2ef20ffc0fb227907e602384b083ef054c89f41f3828603ea0d5c255041a425c5de81ab209d07be31f854883bf04bc76f907e83a7158404380830bb62eec1dc83d703be00ca028c0511931073e28b91a0839319943e88ea48377163414c41b98d02357a0d7c88f02d9066e2d38de8806f00dc038416b8592182a0a6c59d0826170c596846d054a47f422f845d0a22144c10080d507d61062099c41109de11c48b180b0824f0b448b9411b8446099c2c38224823348b49188a928133050c1628053806e026200ac0531826143400a410f824600ca083c16514ea2a4c50b898b11762a2a05fced9079616cc3b7845508123fba02ac055017d034682b80d081e70d9c16686351b4d038e2e683d5087d03462a590c70a89005e9048016818b2e9c6e740178d4e0b141618017008e159432f40a18cce0d0a04dc229191102361bf829280ef0b0419f406d8cda08aa035c695172d011e26684cf00e1005e35382c500de13341ce801700fa13ec2838582802f0b14037856b065e0e5c1ce80170d4e188c16182b9062e17ec2fa84011e3a01f47798ba3171605ac0cc4017864e1a9c32080168077011c338803b06aa0d4448a4047924228341a789c2807705344dc403787920b248ba401585de005200dc69f1fd5005667f82ef185e0bcc6a6400f806e30ac00a8be101ea049c657800f215d005600d8caf008e35f425584a91ad236042868d7701da00541f883e51b0a21ec6b74015808e35f40a1801b195e12a46c0850d1aee03b4203807103de12ac6b4803b001e00dc6158129009201b439f806b083e00541de8d6f075e427a035c0471afa32bc2548d810a1a35dc20390650035011e00d8047195d006e01b8c2b195e04a45b180d900ee12a42568d7d1ad20fbc78c808d18ca03e4035801b068235ba00dc013221e006c10081f31b0a14f467d401b806e006c615406b80ee12a478c8d7d095a35a41f78caf16c6036401b8c2b02520124077806b097235bc1fd906107b20e042408d85075e352420f82031dc901ae5b1808d18ca01ac657408d82d601de6578d8100ee142c6be40779b0612ac6b48d8116c6109c0c08caf01b200dc6158129031a1b0c5cc406b81b200dc5e38c2a806f00dc6c1400f81b2003c5b14037995e00dc6be8f1900d606240ca8c651ace064c09b8b99012e09d4693821301de01dc91e826d04f2026c67d406b832a0e9a01bc193031231946578b99012e00dc6b7808d17c204bc03581951ace09d469384051aee116c733406b806e35bc0c48c65173204fc03581951acd00de58f80a11a9246a469387590312319409f8caf006e0b8c6bb850d1b0238d42548be081430ff43268b77157e3f4204dc2ff221902360c48c65027e2c7c0ca81931ace2e64852806b812e32bc6a481351cce48f413a845b04f2349c6bb832119f5011e0ba850b1b0100de06981931731003e06f80d31a4e2e6492d80d31732026c06f8d2701c235dc0678b1f086e1114007401587620f941de400f85060332000c00115c6011c57080f5001e2c5400a811b0dbe0004571804714262b82007c047011a00dc56c80c5001e2c3c08382ce806f146428d800115c6011c57080f5006e01240628ad5011e1aac36f86cb0d52038c588808d097601ac3cf907f248a0f3c176826d0ff2072457f8f4d15f202840fd8b05080a2c22035c00115c6011c57080f5006e01240628ad5011e034403540e3801e2c3c1d9909f011903160078b0f1cda0232023c00f008e2c3a01bc00f161e00dc570804795da12ac58a84ad008d02365768b130a1a003c58781d302662c52035c51b0a32112200ac00f161e000457184b901e5003e0078b150a320054467400f801e2c243298b1c801f003c570801500022b8c28c83bf0ffe41f41f88b1105da0bcc58d8e1315fd003e00a8519001e2c6c1f883be801f005428c83bf00d60fb41f28b131622003c56c80e90bfe2c72007c14303e22c14205800115c6023416c8b531612003c57f408d8a36145c0768ad5011a2bfc13986cf039d023629e8f80802b1d2c3a187450e0a1b243778aed002a0f8c035806507de0fb41f883e5162a2c4c58d8b11011a2c147588ae1018a03a40768ad915aa4914136827304de2bfa062c00115c6146c28b814305b22d4c584922715fd023600a83f116360fb458983ef162a1cfc36d800115c612ec0f881431fa62b8200acaed0e861b740008ae3002a))) (q (ReplayFast.packedGroup 6 0x10641c48f7c82e30e8405481a11f0e00541ce8393069a0d742bb822913a2243c7508969056e05c44fc86310b8e1edc0f7858684533e1c114825b125908a63178229056e05c41b086310b8e4114700893a84530dcc1b4825b11fd06861ad81a1002a0e841ce834d06ba08a40a989c104b71a0c3dd8de1187e31ca114c63503e224b44e885a50c5e41142e38c3f06c107c68908621121d068621b834d06ba0d6c169912107f905c63208fdf19623c2c1cc40a987420e7461f801501520d842018a0106ba0d6c4ad8a6f0d0608743e181710eb62b1c55d8aa90ef6096a0b8c4030b4a13c47b587c30cca2aa2054c015015216742d0835d07fd02a614f80a9002a009c7bb85eb06da31fa054c0150f4a1e8c3aa80a9088a05c422d87af081105c600a840506da009a054c6af002a0d341148c2d051613d44fb877b13c5005600b8014803713c42d2828f0ba225ca00ac3a106ba0e4c3358027073a114470a863d0b0a006c2a68215182e3e4c01e8bbd1456416472c85851d6a19ac7f180a91c2e042400a8170815302a41898189188614aa0b8ca33143a28943f68a1481af189491a8b8a80ff10e489e40278726009c03f82b9014501fe03f8393004e06740d083a102e21fdc2fb407f8726009c0ce83a101ad009e1d0802700fe035e0b886068113328c6668d3319ad01fe7c2807f02e217da03fc13f01de07c432080d6804f0e841c9819f004e04fc2c1807f057217d42fd8b2b1e39009e1c9819f04ca049401680270e760e4c0cf83a1073a0ac404483e3062d0ac607383a1073a0e4c15880cc84cb005c1c9819f01ce0e841ce8265181a110a132c393033e0e841ce808907c6099414383179ac6335468d8317026a012c0fa817916f200d48e943178c0e0c5c2fb44438f7e19047be84430aa5175653284f1089115d6177892906a2242a1a7c4c705de0d3c1dc4555888a126c24185cb0891151e1a98c968a87044c1e144f389fe02fa221c62708161c72086c4f50af1025e04b810c841f05ec221817e81c303840d186ef1d9a023c063846921b501ce10783c700e5122e12285e688c30fc42aa44558c6a3eca223c46d18150f1619383a686e715d43e683511f223aac6fd432b8c3a18646f34321843a169461a84f30e661f0c8ee86151139058e30e8162856304041d5425d84ba05f214bc08b08a907e60fc8a470282446450242299cee1abc22341f9828228142ff8a4b064216740f78a431cfa28fa0f7c1570451070e00b8a5682bb13c41b941418bfe292c19089c70c5e050427684fb148637bc0b241418bfe292c51f814106be0c8475287cd0d5e271c34189250a8607040e185b50f9e1754245862f0fa21d342a38523078a0a5c523859d054a07bc73e829f069a290c0ae90bd06563d7408980b903f10a5e51f85ff149605041af83211d4a1f443e686af0d0624942a182ed1c361e343ad8165117605642eb82b1052e03042304547864215342b28b2d148d150e2ff8a4b147e05041af83211d4a1f343578683124a1f443a690010a9a2cb403c8a46828328fc0a08321138e18bc0f78a470bfe292c2e68635208a1694492855720b642241c741ef8bfe292c31a83210b3a1c420a0c1ef148e050419089c706aa0ae449285af059f1a9c78041ef828217fc5258a3f05da0c842ce8e8d1cfa1f44521874d23c6153431f8bbb0bde0b3c85441418bfe292c176815906d6151c52391230fa21f343a686af0c2e0d3431f85ff14960c84523859d147e271c1aa89251446050473e82a50a9a290c14f87ab059e17bc26683d903de150c7a690f68c2f0c8461689c68c0b0e3c31f8eff2151151e2ae82ed0ba616a48ba85251e9a151a2ffc5ff2412291a2ffc69f0bfe290c70a81590642271c3178283147d17fe31e8dea8bdf19741688656880f253c27882d280f7116c03d840881db03b4203806e8bdb050c18b43dd87ba0e0421e842710920f5a2ecc50500f917563308f688b33054c1ff82ef05b222ec17141079c16041a247ce0b091d00ee705803a845f382c11744d39c16134a2cace0b0ec5031670580c48b1b382c6ca45879c162d6a0d9ce0b0365046670581188afb382c67e45799c163a722b8ce0b249915b670587208ad7382c7d745679c1646b22b0ce0b1e19157e70588b28aa3382c46f454f9c1622c22a5ce0b11e5152670588cc8a8b382c477453d9c1620a2297ce0b1469149e7058a0c8a3b382c517451b9c16289a28cce0b1351145670589ae89d3382c4b544e59c162682270ce0b14a1137e7058a9689b7382c4f344c79c16296a261ce0b13a512f67058a628977382c55844b19c162b02251ce0b13fd12867058974893b382c50f449b9c1628f224bce0b1545122670589968907382c4db446f9c162ada22dce0b157911267058a70888b382c567443d9c162ae221bce0b1471109e7058aa68833382c4d944099c162aaa202ce0b1525100e7058ad087ff382c4ae43fd9c1629b21f3ce0b15390f967058ac887bb382c56243d79c162b2a1e9ce0b13850f3e7058a028773382c4f743b39c1627d21d8ce0b12210ebe70589fa8747382c53a43819c162a3a1a1ce0b15090d067058a16867f382c4f043219c16292218fce0b15150c06705893c85fb382c48042fb9c162542177ce0b12950b8e705894285c3382c49742d99c16255a169ce0b12b10b461cf82d081b7) (q (ReplayFast.packedGroup 6 0x136530828f149d00ae0188327028a0c6c01e801500123bd414f8053001e133407d9213007608bc2e58cb2802b0054015865500630e9c02983aa8057005475a8ef5007a2a841eb84c513f218bc79e8ed91511005631e86570a9a196c00580090d2216f42ee8ef51d6a19ac7be802116ee0054138801320c221b402284ed05ea28cc2978d17137d00861938b770ee20082005c63d1d6a05a2004c009007a18f434885bd0bba3ad49098159001600ac7a38026805711b428a896706a23d1c679402788da14d43d387b4801718f42ee921302b200247b98eb51326002c4b140159e523632005c63709120b2c872862f04a614144c840098c7a17747b98ef51d6a26b44ca85050832269c27882231f1235ca003c3c5002a3bc2002c007009e00c40048191004e0014015826d030a016402d805d0346490c11a9057001601344568c7519d22fcc6f982e5220235ec6ae839f1b9101360268c6d1b162fb46738067220224cc6a8839f1b69002e0038009000a013407e800b20ba36b2005c009027600c4013826d00b600ac027805d000a490c11a905700b2068c3778745000e0324005805f115a01446748da5047e0ef45b9841f0151001e00480051f1a00240c8800717ca06145e084c5009e00c4013802b05220a34136805b00ba490c03382350666415c5ef8a8d015205e404d40078056001c02c805b215d014671d81d907f1013e01880090322009c1438005005603240c28059009a34bc62e88ad1a7a013c1d2805102ee10ca028ce3517ad013e09e88c707f60142015c005009a33040188027050e3264136805900be01740158087010a388c709852d19a6079c002802b010a01346608031010e388c013828d15e60f641da8e2b1c260a1c2f082570bd100ae0268cc10062009c1438c99019209b402c805d009e29f46699089197a00ac2f08cb48057016402e802a809f3264136808303b2082c71d804e8107326446183f9009f334c2f48cbd00570aac38a874708c1001601380c900620a1c136800900b2016c02682ed05fe04840eb81e3000a330464c8ca11186443c2f48ed6800b00240188027050e0bfc0f181d70242032413680051186443c176805900b601740d186f30e2e00ac5db8d208057016402e82ab01ae3582002c005001200c4013828703ba048c0658291051a09b40268b211a5e02a421d8319056500160188027050e09b402d805d009a00145b58d2f248608d411f905719cd001600481850322009c176803105fe00ac0f1826d2112443c0278c61000a2d7a027c2ed00b201745db4005800a016402d804b009a040c37686ef0dce1cf4766850306de1fd405685390b4e10944548e0d0aa100ae02c805d0105009e004804f030a06447fb802b006207b42db8f4d000a016402d81a30dde3b340138b4318ce3154056809f047e08c439d8c5c804f016402d81a30dde3b3437686e7000e00140a48331013e2d94671848b1c1e35940138d28809f00ac7fb8009030a00c402d804d009e423c102908718da2dac6738d2f0206053c707404f801200c417f82ed0056064402c805d009e020e5db8d4e809f00c40ed8009061e0bfc18382ed00563fdc0c881850016016c02f804d009e2c846368b6b00ce040c49986ef06ba1d1418980a5094a0efc6d0404f806200ac027808307b20edc00482ff060e0bb402c805d1fb22edc585404f801200c417f80cd03b604840158b3500e20fec027805101af0bb434040cd84de076c0738b351c8100ae7fb8009030a00c402c804d198231445a680d7040e039c6e28dd3019a2cd46698ca1005600a4665873b05da048489383f921921c9465e8cc71d9a108c85f40d7801200c40268cc1032232dc7fb8b4d030a326406b92251e9a16dc640809f047e37b43ef880506d6054a06bc009193200c40268cc1032232dc7fb8b4d15e2016402d805f00ba0bfc1d28ca12112423c1a6835d197a14fc0ed85b703c20d6c06b853d02b22064409882f0fbe38b431985cd04861f4482291890c5e3c7a06bcc9901ae201411f81c51901035e64c83690fd60a8452b887c8063012c646805900b6068c3778ecd009600c47fb8b57009a342400290891a0a430468882f121e500c6026804b1a12422400481911a0232340c28c5900ce0ccc67c802719de00c43ac80d68063012c1368009030a31640c88d01191a019c1998cf900b2016c0d186f30e2e05c467b835d0dde1b4c0268d0900ba490c15581a1218e00c40b985df19b105ce11f909516ae05cc5e941a19a32178c68891af221d05c6025839f1a3502a602d805d1faa08d492140a598da35445f68cdf19cd019e02c805b00ce38ca04fc807013e21441b48868813f201c1b58365110d01061ba815506b60d1c119905305ae0b54906804080a70e4c0138015014a141c0ab866d0b520b1415c82c1204a13ec85e858f1e3a027c0cc817d0276014a052c39d0742009c00a80a902e20d740d0835b069a0a7c283877b0afa02942a68229004a096e238846d074508a630d86350c66158426382bb0ad502962e080a50f4637843438c3f0ac1068614f834d0b3a0684616828b242e183c74c80250fa21d34052854d0e2608a47a88c8a84530db408641a18b3a170414f87c30f761d346f080a50bd621dc2a68713034211c40b241a19ea2141a0b8c0a9034205c41d08f8707fa0d3425182cb0576) (ReplayFast.packedGroup 6 0x7c0078375007500f664181fb001e0b7401e805880430dec00d83930736003c0158c8305ba2bd400f8383072e0d8c14f80510762244c4828021002e243c2e0859d1e461f44387874d0bd60dfc47b91c51f4a1164484405180a2006c1c9839b001e00ac64182dd07060f3c1e98635048e2bd400f8363053e0dd41bf84c309d23e742e78de90fa2005c387874d045e3e942f5845909b50146015839b19060e4c007823900360b7400f838306c60a7c1a9805106ea0dfc2b6803b02b23a243e8870f04fe030c2b8405187260e6c00783530056320c1228b4f00360b740fd8039003e0dd441b805119a2015c26991c902ae3e346298c8701b9015e1c9839b001e19d41c1801f0ada00ec31a802b1906091c1b191ca80a305bc0ba8c5302622f32015c01b07260e6c007802b05ba01440fd813503461bc4393832280a3015c144818b019e0dec0c8819700a2079401488ea80a3015c0c8818b01b2006c01583930736003c16e806716822d640288b4480cf497402bc0d306f6006c1c9839b001e00ac16e801f072e18045a48adf06fe01745c98057170201ac59f8fdb16fa1b940b383db1705017684b82070502413c5de4057873606545d94051896a3f6c372404f841e05fc07f8a2b1fe100f637a8ecd05ba091471280ac80570dec1cd805106ea0e6c0158cdb003e006c1c9800f18220bcc01d402b86ea0e4c142802b003604d400f839b001e0e0c1b1856d007618d400b8207038e0a7c02b8bbd171e2d54047823b0f7248f2015c39b15fa007c01e8207050a0dec0f281eb0362005c0158057177a2f440788eed009d00f61bd839b19b6006c00f815305e60144608402b87360e5c31f92630cb500860078c8305ba0d5c39c86f700ce3e8c0d291ab191d007e11a801b07260e6c007802b026a007c01082dd03f600f40d186ef0dea06f201ec01f00560e6c06c803d00b7065c5bc403d855e3fdc00f4021832e33b200fc05b003600ac09a82bf057a08d41c9839b001e00f401082ed00ba2e3c00f80d302ce068c0a7804e80bb150409a803905ba07ec18e87230e4a1cac08a86dd0dea01c403383e300221adc06988a71701008601e839b0a82016c00d802b026a08d41c9800f072e017419e808300720b74010806b01a63a7c1f1811501f5020e6088cdb05e6007c0c78cec80bb0abc15e805d03d5019e16e81fb036d017601e82bf057a0e6c08a8ce100e100f602d801b005604d416082af046a0e4c1cd800f072e00f402e86ef034603c40968b4880bb0bb400786d30dea04445df8bd105e60b740fd81b717aa06940f2405b803600ac1c9839b0322065402e8ced00b6069c68d405d832a06447d881a519da016e09a8235001e0b740fd81b70dea1bbc0d180d3176501460ca8cec805708d400d83930736003c1cb8af719060b740fd805100b60bb41828309061a323c01592631f46333437a81390239016e00d8393073608d41cb818718a60174647883d00b501768d581a52022016e7c68bcc80a3006c1cd8c8303f60e4c00782dd046a0e5c604812b00a20bb470e91ab034a06dc37a80598e4a0c8a028c01b073630240958c8303f60e4c00782dd046a0c7439187250dba1bd40db8011114d013e5c7924716a900f609a803d05ba07ec18e87230e4a1b7437a81b7002240244538bbe807b30445c78bd101a6077a015cc83191e2f341308d751f45008618e87230e4a1b7437a81b71f4600444538c18803f320c6088b8f1872315a00dc3970736328c00d8b610042062c0c38b9718fa309c06981a30dde1b4c00f402187360e5c0108c27032a358a010c3970736318c6518383025200840cb8b9701a60e2a010c39b072e045c00d91a716c1007e0b390e317b5006e1cd839719460e0c6b18197032a063c5cb8c7d184e318c047810301f21bb4373814b09a2141a00ac20d0411004e2cb85910b161104120400b886a38c2003ceb51dea18f42ee8009000e00f44cf8ab500620c9c512802b0396340c1b2921314b1001e77a8009001610f431e89ed0c5e17744cf8693155e13c4909800714b228941a88276801718f400485dd1d6a002c0098f7d0d2600c41d4831b069a0d741ad80150542246c4a3873112510056272899d131e266c4b2897311fa056431c862f003d002e31e80090bba3bd414f8053001e0e9c196800b058e3ab407786910b7a1a4c43685fd2426134c2ba823b19d613fc0b2400b80a60e9c197863d0d22161470280fa8013013400d8015001218f42ee8f731d6a1dc400580210396345468184c909720d9460c8f8d0312064c5ea8c5b012e2e4a010c01500160f5400d863d0bba3ad43b88009137a013c007805300422dd2027c49d06a2484c50340219ee6005400583d5004200244de804f00260ea4150835d0525013e24e818d00a6003c7cb8351140d002e00d863d0bba3ad43b8801500123dcc0058d8d1a16072c13c8b9f031a3fdc0c98c6f16da330c6eb8c3a8043006c31e85dd1d6a01343b8801500123bd4335800b009e0f5450e81cb0042196a027cd0b009e072c50e404f8d2216f46c68d0b039609e421b8693145a13c490c404d80363df2015d1871eb6196200dc015001218f42ee8ef51d6a00c4196832703d600ac1d48b751fee0d74348834d00620c6c75a803d0b1e16142ee835b0f7a1a4c00d83dd09fe114a00dc5a5009a1cc450e801b1459)))) (q (q (ReplayFast.packedGroup 6 0xeb400183a6800f1a7c1c18006803f269c70a8ac68037006c00f84ff006b38040e080b72031007e76c9145218e380482b8b370422006c2a683cb003e13cc2c9858f082e00e427f825f096e195432784cf008e02ec225826901d248840be834d24360424561850706c22eb401b8406803f006c00f858f09e5007e1e5801f01a1006e01a81131c02070400d4039801227b44f989f913ca13c46b94035806a380476c8b3720a500de004862f0b4a1a0c68d8db50f861eec29985310f1a37848228abb001200dc5548cbb154100de3da8e2d159900d67a58ed90a9a0024015803506be274452c892d149e1ed43178498806b1dec7a5810b1db2153470081b50012198401a85a5043a00dc4f689f313f2279428b85c90f6a104c3c440378b4a042c70081b50c5e0b2c0f440358012243c4aa8941129218bc16582eb0e361ed2015ccb306a20d4c487401f89fe097a00dc08b09e500262518009080610f4319801b038e00ac20c801f086e0c9c01b83fd08ae4314169829f06f62692016c37d0059006e00f84370036100c1be843d005b1a7c026401b806a10f4319802b0832007c21b84a3006e0ff47ce85370fa208bc3c6802d0792006c82d4037803e0e1c21b4035887a18cc0158419003e10dc1eb84a3070e0ff429b822f005a156c49b8646805b0c9c1bd831102420ca2015c01f086e19041bc8327024e21640f78b2f06e20f7200fc01f00530554906837506b608c41a3882302c1007e0048403087a007c1c082ed07fa0d9c21391f50b9a165420787d10eb61ebc22e8c4b07ad007e0048403087a0ff41b3801f23ea109a00fc7d10f1a3d2c76c83d7003715343da842680131a7c21e83830011004e2ac8e5722722dc484490570a5100462b38e5a801b104423f400b880212ca001c37b0006002c0068255030e0e4c7c6817a801b000c0058011027e00340924011800606541cd818706fe002c10683930b0603bc1638011027600da008c17b041e0942006c02d222d000e014800b003e095416082af046a0e6c00d8c87041a0e4c0078383072e00ac300800315ee004c5a78b8d006a023c05686c50daa1b846d5811f179a003466b80111e6614ec86383b5049d004620581f2801b01241018ec7102233242f68ccc8007012412a8235001e386437686ef0dba1bf43698dab001a2b5c59d80391806229c001801100762d640d48f4d06060c2c5db820316f6308c316849f181d00ee0fa81d11d3e14b41e883e307be2db201cc2ed05e63d345ac400d8dde3b3437686dd015a003404788a705da3d34035402b8016007c12a839b005600e406c805a80730e6c005802b00c6062c014801b190e0e5c0098c5301f242da015c18b0052002c00f8255055e08d400d839b072e00ac0098b4f18a603e48398ec5114d00ae0158b45184a3ffc8db8b58805738643778ecd0dda1b740569075001a229c1bd82f31e9a316a014c00b003e095411a839b0036321c6048b4101b2068c3778ecd015a41d40478bfb03162e0200fc01b073600a40158c1903ea012c604801f1682036401a837f190e068c8e986ef1d9a00e45c0808f018e436c233841f188203bc8788c4f07e2449461b4039832e3132015d057001500a60059057003600ac0fa820300c600a41bf801f00160e6c68e8b5921e2344c01c8b931c32023c3778ecd2182148468340398736006c01581f506fe080c68e8b030016083407382c70bf217cc78e402b80520dfc00f839b0036002c1068393001e00ac72c8a2b058e2cc40778021190e0bb41798f4d16b2344c0708b92805700a4024837f003e0e6c00d8c87001608341c9800f058a00ac17682f31e9a2d6401a80d91c32474c37783e30da601c46d58bd5028634541f983f71a2643c468e402b87260e6c010800e80530e6c0058393001e0e5c009802186ea0dec01d401f86fe007c005801b07260e6c0078397002a3fdc01082ed1e9a01ac0148ee1035500a6069802905e6344c70c86ef0da636ac5ea80990a1e3452014cc41008a143404c8c49177e05bc16f8df317f5008600580151fee0e6c00f801b0726003c0108ae7035640d41028c1903ea3104022850d013231245df816f05be0ddc80440218016005400f801b0736008404e8167005243c486e91748053321c81a8205169201240ef8e1916fa2f545f886ed0de607d486b90e917d638ec45f4021802a00840d58b491ffe00a40ef8099178500a65a48fff0c95008656f8c3915d5007e1cd801b190e002c1cb8c0900260dfc00a802102ce314c07c801b00160e6c00f90b68043002c00a801b07260e6c0078bcd01ea2cf400fc20303ea335c64785570409004e1768e371c39002e00d83930736003c1cb801f00562bdc64182dd03f600840328069007a2d3c0288bcd06f6002c0278c0901ea402470e8207050a079414081eb00ba2ef401485d3199201fc1f68cbe801700ac1cd83970726006c00f802100ca01a401e8b4f01d6017c0078c8305ba00e457b8ccd01120fcc1f783e9199232fc661909721e2004c2f886a10015013e00d8393073600ac028801f00420194034803d169e03ac1f18af7027e061c0808071009e085466483f519ad01461bd802b07360e5c1c9801b003e00840328069007a2d3c07583e315ee3e340288e1d040e0a140f2828103d601746068bbd0052174c664814300fe32b2028c39b0726) (q (ReplayFast.packedGroup 6 0x226c44f8a77042e368c596811900d2153485e81b505850186013836306fe02f200ac027002a13b408c815701fa3b3c8e4811500fa060420e84cd03fd005601481f9004e278c00490e50f8a1ac43dd8e6b0f861d343ad859d1136227c0308089002a10844c682af01fa29dc0a68a86802b00a40fc83510012009c87287c30eb6051c0bd80150af6160419b821f194a2f74097923914ee31fc22f4015805207e41a8800921ca1f0438c82cb0c5e16748bf82e7005207e41a880090c5e1674013889f131a28642e28643064e056c156829f002a3edc60581fd08ea11dc5e28bb705d10226030802903f2009c4f183510012167444d889f02162934174831b03f621641d2898d053e17143218c0b08ea11dc71f8df7027232ac2548ca880c300a40fc802713c60d44004800f21ca1f0c3a6870b059618bc2ce893f043a151c116814700c202240bd810b05d20c6c1d2829f054a29da044c0ab1faa092c0cc829f074a43f40dd88351e910186013898d14321acc59c8bb9036a15340558e410a5212ac0bd400980c200240fc4061804e018416589e280c3009c4f1805100c101a6175824d229603dc04886c080c3033c0138061006201a449f8331002e02240658a18811318bc11681191b6e055c32a8085217901863178351004e0d8c1bf898d0112018205ed12913190226007835d1b3101ae027805106ba031c03580cd20c9009e014808903f202f41b4802701ae038c0b240d7864e035a071c08903de009c07185790c5e033c2e0859d0a3d038e04480271836033a06bc1f906a203d442540bd82ca009c0fc837313ae009c0fc808906e6009c68681ef13b502260fc80270112188405e89db06ce275c2e68e8f1d2e1f44483849109f636e4206858f02ca038c06e89dd20622fe445d84650a9a035c4b040dd892219b431f805701ba17ba071c74d004e16741528e6113ba18fc07d40bd811207e401384d10c4204344eb84f902c9022605e81f91376009c3178351057625bc50885cd01121a1c38887cf0b4a1c641738152811318cc0b240278112009c06740898112040407180290682040c1a186351cba1f3419f872f0682040c0fc902706020d7473b868502ca01f427691fd0745022608083430682059408186a30ece014431a848d01120c7c41683a2820700a41b381f882031a14080801700a2032c033810682030cfc1a0816510ee1f34397849109f6057c07181f906ce3f9c81385d906ba0c02013c0e31c8205942a68559063e009c1d140e3867e1a1426284cf099a059431988770f9e1f343b2872f01c60c9c0f783431d36045c0d681f906f60ca418081b304d63d4a071c16510ee1f34397833f0b820d04081831f01c604041a140e381c60e8a081c16502060d0c625843e82070d0419f810182be07e41b3902700660c0207fca5d14520d944d140fd87520b441d240fb88da170c3ad874d1e8103e68058534817b07e41658e26806b13fc05e85bb006a38041e5811303820a5a07ac85912c103c61ff82a1090503be1dd8be881d718bc10b40e7855e2692070c0a723e501d61e180750226113425740418b463bda004c041001100562f08014802f005c00440dd8c0a002201cc0390011035e6c7800881a709d400440bf8bc202fa068c16b0011033e88c8008819b11e400440cb94d60022063c8e50011030e8b780088177178426e403b8076002205bc1c3001101de03b8008815b178427140a99ba20022052cebd001102761a5800881370ad400440999dd2002204bc5e104d1023e73f8008805700ac004408b94be0022044cc9d0011021e4208008810b46c4004407980f20022041c2c9001101fe1c7800880e31784866406b9f060022034d17b0011019e88f800880cb42cc0044063a04a002202fc60300110176773800880b73bbc00440598aca002202bc55d001101463538008809f175c004404d8b5e0022025c5ad0011012623e8008808f11ec00440458c12002201ec60b001100ee00b838c8073005c167402b802e1c0a00fc4930829006e20885cf0d1a1f3473b84d70c3a18640cd4009800e00ac55d800900362a42004c01f00123a1c3178a008057007c00484f1005637bc01c8e7b152900e600f800909e200ac6f7801b02c900ae004862f007a183c00f80090c5e397c7018686803f00ac0af801e805b0d7401b402b803e055c0168f5f00560024003803b0ef642f4206858f008a27443178038808b002449d802d05da19840228abb14022a44554895b09ea18bc306822d113a26d41b187c3053a004c5664045805a07c4004403b803e00ce1ae815709fa13ec27390bd0bb247240c081f70b12165c20d84cf099a044c05c81ff04c600cc0df8046807300b40048a5914de050431d85a30e22293a015c01f005a00241a6802b000e08d40ab84fd007218bc1a88a6f028205b4527403982ae002450089df09f6139c4f285d9098a08aa00fc009003e00e4530835113e500e601c8008803f001c563801f14c21e644d38375005a00244f9862f0cde253c2d28dba803f007c003803b158d007e198802d05da343c1b2801e807700b41668aaf0c7645c4022402d807628b44f98aaf001200b4563838714c20d4402287bb1bc22a6a022c0092466006c541403d8036277a01dc00903de27040af877b0a0218bc5058a1d142a06bc51d403993e60d54906894e806f) (ReplayFast.packedGroup 6 0x18d474c87cf0e3e1f443a6875b07ce152401785c10cc60024867859f09d600540e6903d20560a7c06080d5079a0fac2a682010062146406287cb04e61e5430f8aef21420be2018c37f177643f48078e1b0a4900be00c846d07ce007e2388110803701f443683950129006600d80190b3a134473e84f119ea0024021801f006200bc1b183750e1a18bc4e4404389fe0bb41c38327006a054c07c81af1afe014c6a04031803233d400484ff09e2167473e801b09a2007c05e802f06d6054c6cd402f8052281a00fc59d066200d407c80f3044e25c200dc0190f32006c00f802f09e233d40048f6301f2306c0798a1a805f006400f801b0f32281c4e486350c5e057200fc59d1cf9006e1bf8019064e00c467a80090c82049c021810f09fe006c06b401980320e1c1bd801f09c211b420984d1098e054c07184630eb6051c2dc8494803f006426880a30032007c030832706f6190409384d109be0bbc0a985a1043a46940e4810f08de00bc2b181d3011a0882030c019003e0184165838709ca03dc15d40618772007e00c837b0c66007c039841300c101ce17181a90911018643b87cf0eca1f443ad84d102a618cc2e08f3708c613b40a3819f033a03047fb811703023a6c1a68509016a1254244401f8032170400f8f3709de00240218019003e0c9c1bd8641024e18cc268887708c61f3c0a38765031e045c74d84c501ad007e193837b0c82049c26880150012010c27f80d7021e00c400dc0e71f02007a00cc019016201cc43b87d10f9a39dc39784f70012018400d841305c6136c77d849c803721dc3e787650fa21d6c26881530c660dfc2e08f3708c613b40a3818f022e3a6c26285091af20d9c00d40618f32138417084130b42033431f806080e70064058879900e6131a058c35d1ec60abc004825b0236167c20884ef015647cc3a880b080e70bbc2e0821d00e6136c8c8849c80e7006428d821d0b4217043318413065611b41bf863506ce3a3481c87b1004a3ef434587d1069a051c14f823d09da00248e1817f1f3e0f040398afa81130b648ac82e28033031400c84a1017a122431a91b309d21f443e687510eb61cbc81382fd006a00242cf846b01c2073200dc49d0a36104c22e83cd07aa395c2974019818a006430c86350c6212742978e8f0f9a39dc74180c6803303142e08e5b0fa21c3c3a6801b0112036c2c6900b0031036e2d082a1054a12743cd8496811308d401a8019801210442cf85c11cb61f4c35887cd1cee1f443a687510cc6006200dc0c50b82396c3e986b10f9a39dc3e8874d0ea2198c00d8235006a00242cf84110033096c27781330d16475c81591510032144c217808907e2187415181370126157c06d401b8b82031472d87d10eb63d2c72b8009079a1fa4277801b05c5031601480c4821f043c18a40e38b821f4407184f1090d02d62e0836905760cec05a857f059613548e183b0835f06e4667413f827e05043218142835b0474150814e835705d40ac8fb902a906a622b84da834f324c5ef8fc7185103fe00b8051007a195443640d789fe035a003c00701fd01c6003807081e3001c07840bb800e02ea006c0070019069600385548347001c2ea407b800e01ea0d0c0070b31066e00387c6818b001c062407d800e01f20ccc00718fd065e0038f76832b001c3cb4191800e1fc20c7c0071c8d02ce00380b2831b001c6ef418b800e15b20c4c0071125027e003809e830b001c46b417d800e234a0bcc007100105d6003893082e7001c2a54171800e15120b7c007138905b60038a3682d7001c4d84169800e29720b3c0071531059600389a282c7001c4f84161800e2a920adc007133105560038a5282a7001c283414f800e25b20a5c007141d05260038a64828b001c4424143800e27da0a0c007135504fe0038a30827b001c54f413b800e126a09cc007090504c6003845a825f001c224412d800e1112095c007081104a600383fe824b001c1e74123800e27a2090c00713f9047e00389d4823b001c4894119800e240a069c0071289026e00389528093001c4a640458096013c04d80d300920112005c00b090101ae7b1806a822b0d3407e84d282270de40ad40e79fbe193c6ec40a3800e039c320832717920d741bd8b510652048428380a281cf0c9c1bc80e682231dec004410b86ba3d82084c1cb05ed041e8058008820711cc0d14101806a009a07dc035001103e6493857081ef0d3c2ba835506a6272a07ad0eb09bd038e73484c681af150c1ac40cd89c2131c1af846d01f1031e7a58008817b00a40ac40a7881a02fa044c47102c6394a03ac4ff0011009e00384490cce009c0f7845b0812433c004847107ca046428384f7164a08da030c5db01f5009e003806108b6009c0ab80090892199c85e84090b1e1d5c009844480c3001c22d802702ae0024224821d07fe42f420e858909f6433c204847116e211141f087ed07aa153463590032002148c19a8075095609746b54027801211c400384490b3e0f9408c84f7091a1d3c3ba875b004e15ec10f821d014e3c4420440278b3e104423884f70eea1d4421483bb091e30d428b84451ab6156464a85290b0a415c89c4015881e10441f34009804e002400384048013001c0b2802903f2009c4f182cb001218bc2ce8061002a0d7449f8547028e087487287c10e321f0c3a6870b06a2))) (q (ReplayFast.packedGroup 6 0x17aa002c029001a00140038015001e046408e862f0506034a007c00f064e001c00a818b001a167400988f9098a13c416d8471018d004e00c8005002a006c0a7816b00261f0c872401b854217140038015031600342788bf5182a11c40834019802a0034002811f02b218bc1418154801f001c00a818b000a00640ba814b023e066c0ac862f001e0d7c00d87c31859006e0e5851704361714006859d0e161c3c61a866504fa092a007c00d0ab23d2c00480410f861d4438586b3036a003a00cc00d09e2001c00a818b001a001400c86110c5e06b40b7814f023a06342e2827b0642031c00d4019802a16740028191000e062c33f87c30f761f143a8875b0e9a39ac19286b1003208b4009801b001a00540028f4b001210c404f8007031602ec0a68bf502b5004e10e800d0b3a145c2df8013186a01d200cc119032a4772009c5bf0a2e00342ce821d238630d420680bf0011003e00690d90a5203bc004400d801a003c3e1400d800e0054006815f031630b4145801309ea0022007c74d0ea200340af8157000a001c2ce80150f761dec11284fb0012433c0cc81890b12103412c84f50356475c6388b230e120b4404891c3014216ac6aa400d802a0034002859d0052008a006c01503de050c3178387000e062c04d800502820a842e281490b3a43940068fb704922fd42a681b508e243640044005800e005400284f109ea0024009800f0ef6026a009c77b0285003e00a859d000e1e6400284f50012062c616877b001b1f0438c87c30e1618bc27a800909e2068c10e82cb02a22ca403440058f32001c00a818b0b3a19f43dd8e6b064a003c0028147002613640a181491ea6026a002c00f06fe001c00a8153033e0304002800d023a05e402480eb01a5003600c800f0f32001c00a818b0b3a19f43e286b10f861c2c10e912d001a11b400e8344801b1eec73587c10cc200540b38123027a12343ce862f059645040068f4b02c100762ce867d0f861d343ad80150b8611b459682a508be0b6c10083f7082604dc0be8e9e80331e6400a8145023e05a40758154801f13ec0ab800f015a42ea007cfe902ae0dfc00780530f32001c00a818b04da167400f8c711a6a33146de8d9105b6037c09b9239073e131402a8d5503263db2009c18b009205a47a98162801f1e6400380150316167400780130a9a19443278f9f00fa0a7c276867d0f861d341a480190011004e3cc8007002a062c00e800909ea11c4012829f181616f40cb8fdf002500961bf8799002a062c07e8895219e054c603401d803a0e2400c401d86fe225400cc4ff00f9001e003832710b206241ae838716a20a7c0128019002a05a40b1816706a2111a003c35d000e0abc7cf837f01ca12140374007a41a009400c859d002a001a00dc59d002a0d7c0b581210c1a05b2003c16302d20594003801c8033009400d859d002a00cc33b87c30f761d4473580191ec6002421584f7030a085c09e40198036167433b87bb1bc239ac019835d002a00bc1c38327006a0024238801909ee01c40a083510b8a302c14f8b50805f006c2ce86770f763784735920d0066167400a8035001213dc09f8070804704fc0a44019806613dc00c401b802a18bc00d80330285006e3178015006a00242da86130b3a16c423884f70f4a1d3c3ba80ab0ea2042c876814f0776171481d905a8033050c00ac5c10032005400d8023004a00bc018863310ee0aa43e887cf0fa6184c3a687650d62099c01a8843001211c43b9902b23ae084c2884031805e006c00c89ea805f0054011802506ba006c2ce80190c5e0aa40148a55070a18844cd8a21055e044a012c4f501f5008e00d801900460094014892a804b009443b87cd0d5e006400d801500461a0c01489cc804b008c00d801900522952011c01b003200542ce833109a61704011862f0a3e089c4cd8c2d0f7637843108a2106e23a94556402380360cc400c84d3002a16742e0866313d6243443b8c1b0a3e08743e684ed021a18440538de480371dec004801b002a13d42e0802301fa0a7c8eb874d090d008e238801509ea0d3460d92330f861f143a8874d0d6240ac2898511026e0fdc26587690205006e1b18471002a13d427d8225015a0a6400d4015802a00cc0128023002a057c26385c1005e146c07b9192805f07bc00a402585de008e00a8157005e00c4011859b0ae616842be82fd05360b8c2ed903105b1008e01888770fa21d6c3a8801502be18cc0178025053e010c3bd84fb044a0024867840d0b1e0184011842d0a9d01860ab84e1017a07341bf80c100d9008e319802f004a0a9c2e088770fa21d342f282010f9e1d94331821d23860cac5778b230a16130401184be8087005417188770fa200bc3bd82250012163c2278088806321dc3e8801500620a843bd822503de00242c782e3089e0682018c8770fa21d3401785c123ae041c2b7401580c2005400c83e7008600c2030c01500c23d8c018406180321e6425e837f002a147425d8633005e17040304015803212ec43b87d10e9a18cc01785c10cc60e1c25e80a305f6168410e85e5004a153415085191fbe12c428b87951db20054004406185f616848c98025053e0452021c0190a32010c00c851d0c6a3a643e8874d0eb600bc28c87cb018a170415287b90ae6072c22e8c4b0961010e00c82a1006a0bea018c0190a3a) (q (ReplayFast.packedGroup 5 0x16000800f0b06003427f8d71002e00140598011019e000c003800b211239b4074810506c6004c1c8807702f6051c0c381a70042062c22a84d28027000402c865e801f000400b800502a500360008017000a054c3034005800208942c780648007000400b800f019e000c027808f06fe0eac19780050036463404180d10f223b040a9860702ee002a001c001019e0314006801300ba01641dd801500063b64004400380061a8c3a985a709de37fc07a400d80020d740168077065e02e4041802b0019004e0008003001e00441f384bd0b9a0ecc067851d0c6a0d9c82587cf0f9a1c7c397902705f60134035802d0072146418d810909610046000801706b60dd41d4400f8002057c00780030cc6033c1e9803309860ec41b3821d01ba1dec26d87f3075e00242e681ce801f00643bd8001019e005c004801100260d8c062804f0036463401d800e8037000400b805700fe00f43c1809880270004234840f000617342d38029019e005c33186890a4e18d4825868f0fa203043ad903d079a01fc1af91490026086405e837f014900460008029019e000c24e863509c20d9c81387370faa004400080ca8033000400180cf00660bbc0af877b044a037400482e3081a373416c40158002033c00b80cb00ce068417e401380021f443c687c90a9a003e0428224800f12cc05984b68007000405b800100ba01e4001800f010e016c00380131c7604c409480090b4e04b428b813b0b7a013c09c807b0256086c0e58e55081e0f5458086bc80270004031400f80020142003c007001b000402e801706ba022c73680c2800f00042c880b6800b0004027804b008a011c02f4003819e000600280150052009c0068005002a00a401383c70a5a0f7c095813107aa0004001812f00a6025c2368d6b1b1236a4199815302ae31aa000c005002a00a40138e01000a0054014802700023d8c0038e7320ae16cc1e3837f21fa0a54064858f00de3e7c78983cb2381001e00a80050052009c2b48ed88003005400281390052009c000834d06ba049409480f1000e003c320801306c6006418981d5165d006600280150052380401340138b42001400a8029025e171401385b30f421ccc385874d0d6606d4737400f800a00541ae80f1069a04e4014812f004e04ec13d800d9e9604b2003c005002a0d740788029004e0c6c1938f4b0349000600280150052000419380c5000e03c40c58d24800f001400a80290201000600280150052009c01a83a506c6001400a8029025e04e410f85c50cce009c20f817302e204a407885a116a204ec0c58339007e00046488d1f0e66024c06c80af026a1d343628b391d8e) (ReplayFast.packedGroup 2 0x80510002005c0038003015200342fb40038002000c040800500c61e42001c00108ca0014267809d0012002c00184f5000a168c1a684c505b500361128152801700040038005006e03fc076818309560172003c001000a129c02e40058002003400284ad00b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23610 : (runProg 6 (evenMask 217) (s23610,get4 s23610 0) p23610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h47 h48 h64 h78 h79 h90 h96 h103 h106 h107 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s23610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4185,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z5414 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z7193 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2905⟩,⟨⟨(R u68 Z169 68),Z4414,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,(R Z5679 u107 107),Z1156,Z1156⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z7408 u47 47) u80 80),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z421 65),Z5071,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z6423,Z1377,Z1377⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7602 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3501⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5231,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1588 96),(R Z6916 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2735 53),(R Z7765 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4238,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z5473 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1935,Z7242,Z1935,Z1935⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z208 65),Z4512,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R Z5743 u103 103),Z1186,Z1186⟩,⟨(R u106 Z2167 106),(R (R Z7441 u47 47) u80 80),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u79 Z525 79),Z5100,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z6644 u47 47),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u114 Z2602 114),(R Z7640 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3577⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z5283 u107 107),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 Z1647 96),Z7022,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 Z2757 53),(R Z7800 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4278 u90 90) u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5523 u107 107),Z1090,Z1090⟩,⟨Z1963,(R Z7282 u64 64),Z1963,Z1963⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z281,(R Z4608 u107 107),Z281,Z281⟩,⟨(R u96 Z1223 96),Z5830,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2212 u47 47),(R (R Z7471 u47 47) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R Z5144 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R Z6763 u64 64),Z1485,Z1485⟩,⟨Z2659,(R Z7682 u47 47),Z2659,Z2659⟩,Z3620⟩,⟨⟨(R u114 Z897 114),(R Z5323 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u106 Z1743 106),(R Z7065 u47 47),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2808 53),(R (R Z7841 u47 47) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4354,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1123,Z5562,Z1123,Z1123⟩,⟨(R Z2002 u47 47),(R Z7350 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z352 4),Z4704,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,Z6129,Z1302,Z1302⟩,⟨Z2325,(R Z7530 u64 64),Z2325,Z2325⟩,Z3425⟩,⟨⟨(R u79 Z637 79),(R Z5196 u90 90),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u78 Z1546 78),(R Z6838 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u124 Z2700 124),(R Z7730 u47 47),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3690⟩,⟨⟨Z958,(R Z5361 u90 90),Z958,Z958⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z7136 u64 64),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2859,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4196,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),Z5426,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),(R (R Z7201 u64 64) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2909⟩,⟨⟨(R u68 Z173 68),Z4420,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,Z5698,Z1163,Z1163⟩,⟨(R Z2082 u112 112),(R Z7417 u80 80),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5077 u90 90) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6493,Z1384,Z1384⟩,⟨(R u48 Z2465 48),(R Z7615 u47 47),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3527⟩,⟨⟨(R u79 Z744 79),(R Z5249 u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u79 Z1593 79),(R Z6941 u80 80),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2740 117),Z7776,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4247,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5480 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,(R Z7254 u47 47),Z1945,Z1945⟩,(R u121 Z2940 121)⟩,⟨⟨Z225,(R Z4535 u103 103),Z225,Z225⟩,⟨(R Z1203 u32 32),(R Z5749 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2175 106),(R Z7448 u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3317⟩,⟨⟨(R u4 Z551 4),(R Z5106 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),(R Z6692 u47 47),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7657 u47 47),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3585⟩,⟨⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z7028 u47 47),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7820 u47 47),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4294 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5530,Z1098,Z1098⟩,⟨Z1969,(R Z7289 u64 64),Z1969,Z1969⟩,(R u124 Z3084 124)⟩,⟨⟨(R u79 Z315 79),(R Z4620 u107 107),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u57 Z1239 57),Z5837,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2249 48),(R (R Z7478 u64 64) u80 80),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3382⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5161 u107 107),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1498,(R Z6787 u80 80),Z1498,Z1498⟩,⟨(R Z2663 u113 113),(R Z7696 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3637⟩,⟨⟨Z922,(R (R Z5329 u90 90) u103 103),Z922,Z922⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z7072 u80 80),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u53 Z2818 53),(R (R Z7847 u47 47) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4367,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1127,Z5579,Z1127,Z1127⟩,⟨(R u48 Z2032 48),(R Z7369 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z367 68),Z4718,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1311,Z6253,Z1311,Z1311⟩,⟨Z2346,(R Z7558 u47 47),Z2346,Z2346⟩,Z3443⟩,⟨⟨(R u78 Z684 78),(R Z5204 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1568,(R Z6860 u47 47),Z1568,Z1568⟩,⟨(R u124 (R u114 Z2707 114) 124),(R Z7747 u64 64),(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩,Z3727⟩,⟨⟨Z967,(R (R Z5372 u90 90) u103 103),Z967,Z967⟩,⟨(R u4 Z1827 4),Z7146,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2882,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5443 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z7214 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u1 Z180 1),Z4484,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,Z5704,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7424 u80 80),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3259⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5086 u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1388,Z6541,Z1388,Z1388⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7620 u47 47),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3545⟩,⟨⟨(R u79 Z748 79),(R Z5260 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 Z1633 96),(R Z6968 u47 47),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u117 Z2745 117),Z7783,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4252,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5487,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1949,(R Z7262 u47 47),Z1949,Z1949⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z254 u14 14),(R Z4545 u103 103),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1212,(R Z5794 u107 107),Z1212,Z1212⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7455 u80 80),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3337⟩,⟨⟨(R u4 Z560 4),Z5114,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6725,Z1447,Z1447⟩,⟨Z2632,(R Z7672 u64 64),Z2632,Z2632⟩,Z3593⟩,⟨⟨(R u65 Z851 65),Z5306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z7034 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7829 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4315,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z5540 u103 103),Z1105,Z1105⟩,⟨Z1973,(R (R Z7304 u47 47) u80 80),Z1973,Z1973⟩,(R u124 Z3096 124)⟩,⟨⟨(R u4 Z335 4),Z4644,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),Z5871,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R (R Z7485 u64 64) u80 80),Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5170,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1507,Z6798,Z1507,Z1507⟩,⟨(R (R Z2690 u50 50) u60 60),(R Z7715 u47 47),(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩,Z3675⟩,⟨⟨Z941,(R Z5336 u90 90),Z941,Z941⟩,⟨Z1773,(R Z7094 u64 64),Z1773,Z1773⟩,⟨(R u53 Z2822 53),(R (R Z7852 u47 47) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4386 u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,Z5586,Z1134,Z1134⟩,⟨(R u48 Z2044 48),Z7384,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3158⟩,⟨⟨(R Z384 u80 80),Z4730,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1347,(R (R Z6337 u47 47) u80 80),Z1347,Z1347⟩,⟨(R u48 Z2351 48),(R Z7577 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3471⟩,⟨⟨(R u78 Z688 78),(R Z5211 u103 103),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1580 96),(R Z6873 u64 64),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u53 Z2722 53),Z7754,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3735⟩,⟨⟨(R u4 Z973 4),(R (R Z5389 u90 90) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z7162 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2891,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4219 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5453,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z7226 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z187 1),Z4508,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1179,(R (R Z5724 u103 103) u107 107),Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R (R Z7431 u47 47) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z514 u15 15),(R Z5091 u103 103),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1392,(R Z6557 u47 47),Z1392,Z1392⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7630 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3566⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z5267 u103 103),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 Z1639 96),(R Z7000 u64 64),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7790 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4266 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,Z5504,Z1081,Z1081⟩,⟨Z1957,(R Z7275 u47 47),Z1957,Z1957⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z268 78),(R Z4552 u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1217 96),(R Z5812 u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,(R (R Z7460 u64 64) u80 80),Z2198,Z2198⟩,Z3353⟩,⟨⟨(R u4 Z566 4),Z5133,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z6745 u47 47),Z1469,Z1469⟩,⟨Z2639,(R Z7677 u64 64),Z2639,Z2639⟩,Z3601⟩,⟨⟨(R Z887 u50 50),(R Z5313 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1706 u113 113),Z7042,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2788 117),(R Z7836 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4334 u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1117,(R Z5555 u107 107),Z1117,Z1117⟩,⟨Z1981,(R Z7329 u47 47),Z1981,Z1981⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u4 Z345 4),Z4648,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1282 u90 90),Z6061,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2318 u47 47),(R Z7498 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3418⟩,⟨⟨(R u78 Z632 78),Z5188,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1528 96),(R Z6817 u64 64),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u124 (R u114 Z2694 114) 124),(R Z7722 u64 64),(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩,Z3683⟩,⟨⟨Z950,(R (R Z5354 u90 90) u107 107),Z950,Z950⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7117 u64 64),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u117 Z2843 117),Z3914⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4403,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R Z5672 u107 107),Z1146,Z1146⟩,⟨Z2053,(R Z7394 u64 64),Z2053,Z2053⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z398 1),Z5058,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,Z6361,Z1367,Z1367⟩,⟨(R u106 Z2380 106),(R Z7594 u47 47),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3493⟩,⟨⟨(R u78 Z698 78),(R Z5224 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1584 96),(R (R Z6882 u47 47) u64 64),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u53 Z2728 53),Z7759,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩,⟨⟨(R u4 Z982 4),(R Z5408 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R Z7185 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2898,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z5417 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),(R Z7196 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2906⟩,⟨⟨(R u68 Z170 68),Z4416,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5683,Z1158,Z1158⟩,⟨(R Z2079 u103 103),(R (R Z7410 u64 64) u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z422 65),Z5072,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z6448 u64 64),Z1378,Z1378⟩,⟨(R u78 Z2394 78),(R Z7604 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3503⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5233,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z6931 u64 64),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u53 Z2736 53),(R (R Z7767 u47 47) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R Z5476 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z7244,Z1937,Z1937⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z4520 u103 103) u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,(R Z5745 u103 103),Z1189,Z1189⟩,⟨(R u106 Z2169 106),(R (R Z7443 u64 64) u80 80),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z531 79),Z5101,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6657,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7642 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3581⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5284 u107 107),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1650 96),Z7023,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 Z2761 53),(R Z7805 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4281 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1092,Z5524,Z1092,Z1092⟩,⟨Z1965,(R Z7284 u47 47),Z1965,Z1965⟩,(R u121 Z3036 121)⟩,⟨⟨Z291,(R Z4614 u107 107),Z291,Z291⟩,⟨(R u96 Z1226 96),Z5831,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2215 u47 47),(R (R Z7473 u64 64) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R Z5146 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z6776 u47 47),Z1495,Z1495⟩,⟨(R Z2660 u113 113),(R Z7684 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3632⟩,⟨⟨(R u114 Z903 114),(R Z5325 u90 90),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u114 Z1744 114),(R Z7067 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2809 53),(R Z7843 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4355,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,Z5564,Z1124,Z1124⟩,⟨(R Z2003 u47 47),(R Z7352 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z353 4),Z4708,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1304,Z6193,Z1304,Z1304⟩,⟨Z2332,(R Z7536 u47 47),Z2332,Z2332⟩,Z3427⟩,⟨⟨(R u79 Z639 79),(R (R Z5197 u90 90) u103 103),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1553,(R Z6847 u64 64),Z1553,Z1553⟩,⟨(R u124 Z2701 124),(R (R Z7731 u47 47) u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3691⟩,⟨⟨Z961,(R Z5362 u90 90),Z961,Z961⟩,⟨Z1818,Z7139,Z1818,Z1818⟩,Z2878,(R Z4126 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4197,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z5427,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z7204,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2910⟩,⟨⟨(R u68 Z174 68),(R Z4472 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,Z5700,Z1165,Z1165⟩,⟨Z2083,(R Z7418 u80 80),Z2083,Z2083⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z440,(R (R Z5079 u90 90) u107 107),Z440,Z440⟩,⟨Z1385,(R Z6524 u47 47),Z1385,Z1385⟩,⟨(R u48 Z2467 48),(R Z7617 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3531⟩,⟨⟨(R u79 Z745 79),Z5256,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),(R Z6942 u80 80),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2741 117),(R Z7779 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z5483,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1946,(R Z7256 u64 64),Z1946,Z1946⟩,(R u121 Z2944 121)⟩,⟨⟨Z228,(R Z4536 u103 103),Z228,Z228⟩,⟨(R Z1207 u32 32),(R Z5752 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2177 106),(R Z7449 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3319⟩,⟨⟨(R u4 Z554 4),Z5107,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R (R Z6708 u47 47) u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7659 u64 64),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3586⟩,⟨⟨(R u65 Z843 65),Z5291,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R Z7030 u64 64),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u117 Z2781 117),(R Z7822 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4298 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z5531,Z1100,Z1100⟩,⟨Z1970,(R Z7290 u47 47),Z1970,Z1970⟩,(R u124 Z3085 124)⟩,⟨⟨(R u79 Z321 79),Z4632,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1242 57),Z5864,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7480 u47 47) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3384⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5163 u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,(R Z6789 u80 80),Z1499,Z1499⟩,⟨(R Z2665 u113 113),Z7699,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3639⟩,⟨⟨Z935,(R (R Z5331 u90 90) u107 107),Z935,Z935⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z7076 u80 80),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u53 Z2819 53),(R Z7849 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4368,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1128,Z5580,Z1128,Z1128⟩,⟨Z2033,Z7377,Z2033,Z2033⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z372 68),Z4719,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R Z6292 u64 64),Z1313,Z1313⟩,⟨Z2347,(R Z7561 u47 47),Z2347,Z2347⟩,Z3445⟩,⟨⟨(R u78 Z685 78),(R Z5206 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1571,(R Z6866 u47 47),Z1571,Z1571⟩,⟨(R u124 Z2709 124),Z7748,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3729⟩,⟨⟨Z968,(R (R Z5382 u90 90) u107 107),Z968,Z968⟩,⟨(R u4 Z1828 4),(R Z7151 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2883 u64 64),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4211 u103 103),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R Z5445 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),Z7221,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z181 1),Z4498,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1176,Z5707,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7428 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3260⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5087 u90 90),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1389,Z6545,Z1389,Z1389⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R Z7622 u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3546⟩,⟨⟨(R u79 Z749 79),(R Z5263 u103 103),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1634 96),(R Z6970 u64 64),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u117 Z2749 117),(R Z7786 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5499,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1950,(R Z7264 u64 64),Z1950,Z1950⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z262 78),(R Z4547 u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1213 96),(R Z5795 u107 107),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7456 u80 80),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3341⟩,⟨⟨(R u4 Z561 4),(R Z5127 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z6730 u64 64),Z1450,Z1450⟩,⟨Z2633,Z7673,Z2633,Z2633⟩,Z3594⟩,⟨⟨(R u65 Z854 65),Z5308,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R (R Z7035 u47 47) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7830 u47 47),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4316,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R Z5541 u103 103),Z1113,Z1113⟩,⟨Z1974,(R (R Z7306 u64 64) u80 80),Z1974,Z1974⟩,(R u124 Z3097 124)⟩,⟨⟨(R u4 Z339 4),Z4645,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),Z5914,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2302,(R (R Z7486 u47 47) u80 80),Z2302,Z2302⟩,Z3413⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5171,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1509,Z6799,Z1509,Z1509⟩,⟨(R Z2691 u60 60),(R Z7717 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3677⟩,⟨⟨Z943,(R Z5338 u90 90),Z943,Z943⟩,⟨Z1776,(R Z7104 u47 47),Z1776,Z1776⟩,(R u117 Z2833 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4388 u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5654 u103 103) u107 107),Z1135,Z1135⟩,⟨Z2046,(R Z7387 u64 64),Z2046,Z2046⟩,Z3175⟩,⟨⟨Z387,Z4731,Z387,Z387⟩,⟨Z1349,(R (R Z6340 u47 47) u80 80),Z1349,Z1349⟩,⟨Z2356,Z7582,Z2356,Z2356⟩,Z3472⟩,⟨⟨(R u78 Z695 78),(R Z5213 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1581 96),(R Z6875 u47 47),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u53 Z2724 53),Z7755,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3737⟩,⟨⟨(R u4 Z976 4),(R Z5393 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z7164 u47 47),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2892,(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4220 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R Z5455 u103 103) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R Z7235 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z202 65),Z4509,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1180,(R Z5728 u103 103),Z1180,Z1180⟩,⟨(R u106 Z2163 106),(R (R Z7433 u64 64) u80 80),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u96 Z3294 96)⟩,⟨⟨(R Z515 u15 15),(R Z5093 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1394,Z6561,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7631 u47 47) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3568⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5277 u107 107),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1641 96),(R Z7008 u64 64),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2753,(R Z7791 u47 47),Z2753,Z2753⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4268 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1084,Z5505,Z1084,Z1084⟩,⟨Z1959,(R Z7277 u64 64),Z1959,Z1959⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z269 78),(R Z4590 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1218,(R Z5813 u107 107),Z1218,Z1218⟩,⟨Z2204,(R Z7463 u80 80),Z2204,Z2204⟩,Z3355⟩,⟨⟨(R u68 Z574 68),Z5134,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,(R Z6747 u64 64),Z1471,Z1471⟩,⟨Z2645,Z7678,Z2645,Z2645⟩,Z3603⟩,⟨⟨(R Z888 u50 50),(R Z5315 u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1712,Z7047,Z1712,Z1712⟩,⟨(R u117 Z2789 117),(R Z7837 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4336 u107 107),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1118,(R Z5557 u107 107),Z1118,Z1118⟩,⟨Z1984,(R Z7331 u64 64),Z1984,Z1984⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u4 Z346 4),Z4694,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1291,(R Z6097 u64 64),Z1291,Z1291⟩,⟨(R Z2319 u47 47),(R Z7500 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3420⟩,⟨⟨(R u78 Z633 78),Z5189,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6825,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u114 Z2695 114),Z7723,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3684⟩,⟨⟨Z952,(R Z5355 u90 90),Z952,Z952⟩,⟨(R Z1814 u103 103),(R Z7127 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2845 117),Z3958⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4406,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R Z5675 u107 107),Z1151,Z1151⟩,⟨Z2068,(R Z7397 u64 64),Z2068,Z2068⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z401 1),Z5059,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1370,Z6365,Z1370,Z1370⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7596 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3495⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5226 u107 107),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z6883 u64 64),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u53 Z2729 53),(R Z7760 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩,⟨⟨(R u4 Z984 4),(R Z5410 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z7187 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2901,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4187,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z5419,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),(R Z7198 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2907⟩,⟨⟨(R u68 Z171 68),Z4417,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z5685,Z1160,Z1160⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z7412 u80 80),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R Z5073 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z6453,Z1379,Z1379⟩,⟨(R u79 Z2443 79),(R Z7609 u47 47),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3505⟩,⟨⟨(R u79 Z742 79),Z5234,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1590,(R Z6934 u80 80),Z1590,Z1590⟩,⟨(R u117 Z2737 117),(R Z7768 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z5477 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,(R Z7245 u47 47),Z1939,Z1939⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z213 65),(R Z4524 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R Z5746 u103 103),Z1195,Z1195⟩,⟨(R u106 Z2171 106),(R Z7444 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u96 Z3305 96)⟩,⟨⟨(R Z543 u107 107),Z5103,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1425 96),(R Z6661 u47 47),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7643,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3582⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z7026 u64 64),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u53 Z2762 53),(R Z7809 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3827⟩⟩,⟨⟨⟨Z88,(R Z4282 u90 90),Z88,Z88⟩,⟨Z1093,Z5527,Z1093,Z1093⟩,⟨Z1966,(R Z7286 u64 64),Z1966,Z1966⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z302 u15 15),(R Z4616 u107 107),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1228 96),Z5833,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,(R Z7475 u80 80),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u68 Z592 68),(R Z5147 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,(R Z6778 u64 64),Z1496,Z1496⟩,⟨(R Z2661 u113 113),(R (R Z7686 u47 47) u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3633⟩,⟨⟨(R Z911 u90 90),(R Z5326 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z7068 u80 80),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u53 Z2810 53),(R Z7845 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4356,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,Z5565,Z1125,Z1125⟩,⟨Z2030,(R Z7361 u64 64),Z2030,Z2030⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z361 68),Z4714,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R Z6224 u47 47),Z1305,Z1305⟩,⟨Z2342,(R Z7538 u64 64),Z2342,Z2342⟩,Z3428⟩,⟨⟨(R u79 Z641 79),(R (R Z5199 u90 90) u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1564,(R Z6853 u47 47),Z1564,Z1564⟩,⟨(R u124 (R u114 Z2703 114) 124),(R Z7738 u47 47),(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩,Z3719⟩,⟨⟨Z964,(R (R Z5369 u90 90) u103 103),Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z7142 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2880 u64 64),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4199,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z5429,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z7205,Z1871,Z1871⟩,Z2911⟩,⟨⟨Z175,(R Z4478 u107 107),Z175,Z175⟩,⟨Z1167,Z5701,Z1167,Z1167⟩,⟨(R u57 Z2095 57),(R (R Z7420 u47 47) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5080 u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1386,Z6533,Z1386,Z1386⟩,⟨(R u48 Z2469 48),Z7618,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3534⟩,⟨⟨(R u79 Z746 79),Z5257,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u79 Z1596 79),(R (R Z6945 u64 64) u80 80),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u117 Z2743 117),(R Z7781 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z5484,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,Z7259,Z1947,Z1947⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z249 u14 14),(R Z4538 u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5791 u107 107),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2180 106),(R (R Z7450 u47 47) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3323⟩,⟨⟨(R u4 Z555 4),Z5111,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z6716 u80 80),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2613,(R Z7666 u64 64),Z2613,Z2613⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5303,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z7031 u47 47),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u117 Z2782 117),(R Z7824 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4310 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R Z5537 u103 103),Z1101,Z1101⟩,⟨Z1971,(R (R Z7291 u47 47) u64 64),Z1971,Z1971⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z330 u103 103),Z4641,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u57 Z1248 57),Z5865,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z7482 u64 64) u80 80),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3385⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5164 u107 107),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1500,(R (R Z6790 u47 47) u80 80),Z1500,Z1500⟩,⟨Z2666,Z7701,Z2666,Z2666⟩,Z3641⟩,⟨⟨Z938,(R Z5332 u90 90),Z938,Z938⟩,⟨Z1765,(R (R Z7081 u64 64) u80 80),Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R (R Z7850 u47 47) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4376,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,Z5582,Z1129,Z1129⟩,⟨(R u48 Z2038 48),(R Z7380 u47 47),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z373 68),Z4720,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,(R Z6309 u80 80),Z1341,Z1341⟩,⟨Z2348,(R (R Z7565 u47 47) u64 64),Z2348,Z2348⟩,Z3469⟩,⟨⟨(R u78 Z686 78),(R Z5207 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6868 u64 64),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u124 Z2710 124),(R Z7751 u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3730⟩,⟨⟨Z969,(R (R Z5386 u90 90) u107 107),Z969,Z969⟩,⟨(R u4 Z1831 4),(R Z7155 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2884 u64 64),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4212 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z5450,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),Z7223,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z182 1),Z4499,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1177,(R (R Z5721 u103 103) u107 107),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7429 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3261⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5088,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1390,Z6549,Z1390,Z1390⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z7626 u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3547⟩,⟨⟨(R u79 Z750 79),(R Z5264 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1636 96),(R Z6981 u64 64),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u117 Z2750 117),Z7787,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4258 u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z5501,Z1076,Z1076⟩,⟨Z1951,(R Z7269 u47 47),Z1951,Z1951⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z263 78),(R Z4548 u103 103),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1215,(R Z5807 u107 107),Z1215,Z1215⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7457 u80 80),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3351⟩,⟨⟨(R u4 Z563 4),(R Z5129 u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1455,Z6734,Z1455,Z1455⟩,⟨Z2634,Z7674,Z2634,Z2634⟩,Z3595⟩,⟨⟨Z864,Z5309,Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z7036 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R (R Z7831 u47 47) u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4322,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R Z5551 u107 107),Z1114,Z1114⟩,⟨Z1975,(R Z7317 u47 47),Z1975,Z1975⟩,(R u124 Z3098 124)⟩,⟨⟨(R u4 Z340 4),Z4646,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),Z5989,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R (R (R Z7487 u47 47) u64 64) u80 80),Z2304,Z2304⟩,Z3415⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5183,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1518,(R Z6805 u64 64),Z1518,Z1518⟩,⟨(R (R Z2692 u50 50) u60 60),Z7719,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩,Z3680⟩,⟨⟨Z945,(R Z5339 u90 90),Z945,Z945⟩,⟨Z1782,(R Z7106 u64 64),Z1782,Z1782⟩,(R u117 Z2834 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4392,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R Z5661 u103 103),Z1137,Z1137⟩,⟨(R u48 Z2047 48),(R Z7389 u47 47),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3177⟩,⟨⟨(R u1 Z389 1),Z4732,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z6345 u64 64) u80 80),Z1358,Z1358⟩,⟨(R u48 Z2362 48),Z7584,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3489⟩,⟨⟨(R u78 Z696 78),Z5220,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z6877 u64 64),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u53 Z2725 53),(R Z7756 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3738⟩,⟨⟨(R u4 Z978 4),(R Z5395 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z7167 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2895,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R Z5460 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z7237 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z206 65),Z4510,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1181,(R Z5730 u103 103),Z1181,Z1181⟩,⟨(R u106 Z2164 106),(R Z7434 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u124 Z3295 124)⟩,⟨⟨Z517,Z5094,Z517,Z517⟩,⟨(R Z1415 u32 32),(R Z6565 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u114 Z2598 114),(R Z7632 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3570⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z5280 u107 107),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 Z1643 96),(R Z7015 u64 64),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 Z2755 53),(R Z7793 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4270 u90 90) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z5508,Z1087,Z1087⟩,⟨Z1961,Z7279,Z1961,Z1961⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u78 Z274 78),(R Z4592 u107 107),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1219 96),(R Z5816 u107 107),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2209,(R (R Z7465 u47 47) u80 80),Z2209,Z2209⟩,Z3357⟩,⟨⟨(R u68 Z580 68),Z5136,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,Z6750,Z1472,Z1472⟩,⟨Z2649,(R Z7679 u47 47),Z2649,Z2649⟩,Z3606⟩,⟨⟨(R Z890 u50 50),(R (R Z5316 u90 90) u103 103),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R Z1734 u42 42),(R Z7050 u47 47),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2806,(R Z7839 u64 64),Z2806,Z2806⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4340,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1119,(R Z5558 u107 107),Z1119,Z1119⟩,⟨(R Z1998 u47 47),(R Z7340 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u4 Z347 4),Z4702,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z6099 u64 64),Z1299,Z1299⟩,⟨Z2320,(R Z7511 u64 64),Z2320,Z2320⟩,Z3422⟩,⟨⟨(R u78 Z634 78),Z5192,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z6828 u64 64),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u124 Z2697 124),(R Z7724 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3686⟩,⟨⟨Z954,(R Z5358 u90 90),Z954,Z954⟩,⟨(R Z1815 u107 107),Z7128,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u117 Z2847 117),Z3959⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4407,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1152,(R Z5676 u107 107),Z1152,Z1152⟩,⟨Z2072,(R Z7400 u80 80),Z2072,Z2072⟩,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5064 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z6400 u64 64),Z1373,Z1373⟩,⟨(R u78 Z2383 78),Z7599,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3498⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5227,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1586 96),(R Z6900 u64 64),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u53 Z2731 53),(R Z7762 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3758⟩,⟨⟨(R u4 Z986 4),(R Z5411 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z7189 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2902,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4195,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R Z5420 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),(R (R Z7199 u47 47) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2908⟩,⟨⟨(R u68 Z172 68),Z4419,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5686,Z1161,Z1161⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z7414 u80 80),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z5076 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z6492 u64 64),Z1381,Z1381⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R Z7611 u64 64),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3506⟩,⟨⟨(R u79 Z743 79),(R Z5247 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1591 79),(R Z6940 u80 80),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u117 Z2739 117),(R Z7775 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5479 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,(R Z7247 u64 64),Z1942,Z1942⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z214 65),(R Z4534 u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,(R Z5748 u103 103),Z1198,Z1198⟩,⟨(R u106 Z2173 106),(R Z7447 u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R u4 Z548 4),(R Z5104 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z6680 u47 47),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7651 u64 64),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3583⟩,⟨⟨(R u1 Z814 1),Z5288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z7027,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u53 Z2763 53),(R Z7812 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4284 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1094,Z5528,Z1094,Z1094⟩,⟨Z1968,(R Z7287 u47 47),Z1968,Z1968⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z303 u15 15),(R Z4618 u107 107),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1231,Z5834,Z1231,Z1231⟩,⟨(R u48 Z2247 48),(R (R Z7476 u47 47) u80 80),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3380⟩,⟨⟨Z599,(R Z5160 u107 107),Z599,Z599⟩,⟨Z1497,(R Z6781 u80 80),Z1497,Z1497⟩,⟨(R Z2662 u113 113),(R Z7687 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3635⟩,⟨⟨Z917,(R Z5328 u90 90),Z917,Z917⟩,⟨(R u114 Z1750 114),(R Z7071 u80 80),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2817 53),(R Z7846 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4364,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1126,Z5577,Z1126,Z1126⟩,⟨Z2031,(R Z7367 u47 47),Z2031,Z2031⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z366 68),Z4716,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1310,(R Z6232 u64 64),Z1310,Z1310⟩,⟨Z2344,(R Z7549 u47 47),Z2344,Z2344⟩,Z3441⟩,⟨⟨(R u78 Z683 78),(R Z5203 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,(R Z6855 u64 64),Z1566,Z1566⟩,⟨(R u124 (R u114 Z2706 114) 124),(R Z7740 u64 64),(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩,Z3722⟩,⟨⟨Z966,(R (R Z5371 u90 90) u103 103),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z7144 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2881 u64 64),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4200,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z5430,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R Z7212 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u1 Z176 1),Z4482,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,Z5703,Z1172,Z1172⟩,⟨(R u57 Z2099 57),(R (R Z7422 u64 64) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z464 u42 42),(R Z5084 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1387,Z6537,Z1387,Z1387⟩,⟨(R u48 Z2472 48),Z7619,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3540⟩,⟨⟨(R u79 Z747 79),(R (R Z5259 u103 103) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1597,(R Z6958 u64 64),Z1597,Z1597⟩,⟨(R u117 Z2744 117),Z7782,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4251,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z5486,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1948,Z7261,Z1948,Z1948⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z250 u14 14),(R Z4540 u103 103),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1210 96),(R Z5792 u107 107),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z7452 u64 64) u80 80),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3331⟩,⟨⟨(R u4 Z557 4),Z5113,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6719,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2623,(R Z7670 u47 47),Z2623,Z2623⟩,Z3591⟩,⟨⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z7033 u64 64),Z1659,Z1659⟩,⟨(R u117 Z2783 117),(R Z7827 u47 47),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4312 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R Z5538 u103 103),Z1103,Z1103⟩,⟨Z1972,(R Z7292 u64 64),Z1972,Z1972⟩,(R u124 Z3095 124)⟩,⟨⟨Z334,Z4643,Z334,Z334⟩,⟨(R u121 Z1274 121),Z5868,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R Z7483 u47 47) u80 80),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3388⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5168,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1505,(R (R Z6792 u64 64) u80 80),Z1505,Z1505⟩,⟨(R Z2689 u50 50),(R Z7702 u47 47),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3671⟩,⟨⟨Z940,(R Z5335 u90 90),Z940,Z940⟩,⟨Z1770,(R Z7092 u47 47),Z1770,Z1770⟩,⟨(R u53 Z2821 53),(R Z7851 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4380 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,Z5583,Z1132,Z1132⟩,⟨(R u48 Z2039 48),(R Z7382 u64 64),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z379 68),Z4729,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z6325 u80 80),Z1346,Z1346⟩,⟨(R u48 Z2350 48),(R Z7575 u47 47),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3470⟩,⟨⟨(R u78 Z687 78),Z5210,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6871 u47 47),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u53 Z2721 53),(R Z7753 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3733⟩,⟨⟨Z970,(R (R Z5388 u90 90) u107 107),Z970,Z970⟩,⟨(R u4 Z1833 4),(R Z7157 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2885 u64 64),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4218 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z5452,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R Z7224 u47 47),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z186 1),Z4500,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,(R (R Z5723 u103 103) u107 107),Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z7430 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3263⟩,⟨⟨Z493,Z5090,Z493,Z493⟩,⟨Z1391,Z6553,Z1391,Z1391⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7627 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3548⟩,⟨⟨(R u79 Z751 79),(R Z5266 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1637 96),(R Z6991 u64 64),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u117 Z2751 117),(R Z7788 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4259 u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,Z5502,Z1079,Z1079⟩,⟨Z1954,(R Z7271 u64 64),Z1954,Z1954⟩,(R u57 Z3013 57)⟩,⟨⟨Z264,(R Z4550 u103 103),Z264,Z264⟩,⟨(R u96 Z1216 96),(R Z5809 u107 107),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z7458 u47 47) u80 80),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3352⟩,⟨⟨(R u4 Z564 4),Z5130,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1461,Z6742,Z1461,Z1461⟩,⟨Z2635,(R Z7675 u47 47),Z2635,Z2635⟩,Z3596⟩,⟨⟨Z885,Z5312,Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z7038 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2787 117),(R Z7834 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4328 u103 103),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1115,(R Z5554 u107 107),Z1115,Z1115⟩,⟨Z1976,(R Z7319 u64 64),Z1976,Z1976⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u4 Z341 4),Z4647,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z6028 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u47 47),(R (R Z7488 u64 64) u80 80),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3417⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5185,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6815 u47 47),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u114 Z2693 114),(R Z7720 u47 47),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3682⟩,⟨⟨Z948,(R (R Z5352 u90 90) u103 103),Z948,Z948⟩,⟨Z1794,(R Z7115 u47 47),Z1794,Z1794⟩,(R u117 Z2836 117),(R Z3910 u90 90)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4401,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1143,(R Z5662 u103 103),Z1143,Z1143⟩,⟨(R u48 Z2050 48),(R Z7391 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5057 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R (R Z6348 u64 64) u80 80),Z1363,Z1363⟩,⟨(R u106 Z2379 106),(R Z7585 u47 47),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3491⟩,⟨⟨(R u78 Z697 78),Z5223,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1583 96),(R Z6878 u47 47),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2726 53),(R Z7758 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3739⟩,⟨⟨(R u4 Z980 4),(R Z5396 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),(R Z7172 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2897,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5462 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z7238,Z1924,Z1924⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z207 65),Z4511,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5731 u103 103),Z1182,Z1182⟩,⟨(R u106 Z2166 106),(R Z7435 u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R Z518 u15 15),Z5098,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1418 u60 60),(R Z6568 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u114 Z2599 114),Z7633,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3575⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z5281 u107 107),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1645 96),(R Z7021 u64 64),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 Z2756 53),(R (R Z7795 u47 47) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4272 u90 90) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5521 u103 103),Z1088,Z1088⟩,⟨Z1962,(R Z7280 u47 47),Z1962,Z1962⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z277,(R Z4602 u107 107),Z277,Z277⟩,⟨(R u96 Z1222 96),Z5828,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2210 u47 47),(R (R Z7467 u64 64) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3359⟩,⟨⟨(R u68 Z581 68),Z5137,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R Z6761 u47 47),Z1473,Z1473⟩,⟨Z2658,(R Z7681 u64 64),Z2658,Z2658⟩,Z3613⟩,⟨⟨Z891,(R Z5322 u90 90),Z891,Z891⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7052 u64 64),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u53 Z2807 53),(R Z7840 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4352,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1122,Z5561,Z1122,Z1122⟩,⟨(R Z2001 u47 47),(R Z7342 u64 64),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u4 Z351 4),Z4703,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R Z6100 u64 64),Z1300,Z1300⟩,⟨(R Z2321 u47 47),Z7512,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3424⟩,⟨⟨(R u78 Z635 78),(R Z5194 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z6836 u47 47),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2699,(R Z7727 u47 47),Z2699,Z2699⟩,Z3689⟩,⟨⟨Z956,(R Z5359 u90 90),Z956,Z956⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z7134 u47 47),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R Z2857 u103 103),Z4123⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4408,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R Z5678 u107 107),Z1153,Z1153⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z7401 u80 80),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3183⟩,⟨⟨(R u65 Z418 65),Z5069,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z6409,Z1375,Z1375⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7601,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3500⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5230,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z6914 u47 47),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u53 Z2732 53),(R Z7763 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3759⟩,⟨⟨(R u4 Z987 4),(R Z5413 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),(R Z7191 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2904,Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23610 ok23610)
