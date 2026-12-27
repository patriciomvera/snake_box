import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s22061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116994970222804999) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 1135009369000722476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 15234859020) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 1138699) (lf 1135043454465704056) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 8412724199592309817390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711884953) (lf 11811971120) (lf 16711884953) (lf 16711884953)) (lf 3227925)) (node (node (lf 12013756563) (lf 1008919572671741980) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1008923970718318646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 7010456380421731205134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 8486529206778466173004) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 118757591285786) (lf 16175177933) (lf 16175177933)) (lf 1116979577932939294))) (node (node (node (lf 1335435) (lf 1008919575154917454) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 123151745499180) (lf 11879653541) (lf 11879653541)) (node (lf 16443449493) (lf 1044959918052671508) (lf 16443449493) (lf 16443449493)) (lf 16712130791)) (node (node (lf 81000833945388945089052676) (lf 3624239132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 794655) (lf 15235334214) (lf 794655) (lf 794655)) (lf 3326245)) (node (node (lf 118208171548823) (lf 1080987063388209180) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307647519) (lf 1135039055815114806) (lf 34638307647519) (lf 34638307647519)) (node (lf 136904835915977) (lf 108861181181966) (lf 136904835915977) (lf 136904835915977)) (lf 3424627)) (node (node (lf 34636696838159) (lf 8486511167091189219358) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663051) (lf 9150666037728258162766) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 91270471270436) (lf 16175194287) (lf 16175194287)) (lf 125353251864620))) (node (node (node (lf 188423) (lf 125353251864666) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 1117024657037197356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311441748119) (lf 1022435873004388378) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521933496)) (node (node (lf 6420178585566483398790) (lf 1135002771930857500) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002839869819446395028) (lf 8855401024664405458996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843416) (lf 5682263784414951669772) (lf 1843416) (lf 1843416)) (lf 3359035)) (node (node (lf 10268893333) (lf 918821190502809630) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 8265105217603160948794) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 107762072190996) (lf 909355) (lf 909355)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 1026916379263352876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713566560397) (lf 1080987063388209242) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506990739632) (lf 11140726822) (lf 132506990739632) (lf 132506990739632)) (lf 98965106933812))) (node (node (node (lf 79791760605869320014184452) (lf 1135030259721961477) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 837765194242801710) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691900403601495359512) (lf 124805576261668) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3547567)) (node (node (lf 11879456909) (lf 136347495350300) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 9150620987438333214772) (lf 12416622761) (lf 12416622761)) (node (lf 9003074085041039229124) (lf 96766418878476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260753)) (node (node (lf 837756402512576650) (lf 9150395795362336374814) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369609413) (lf 9298185936127558189114) (lf 15369609413) (lf 15369609413)) (node (lf 2056363) (lf 107762206408726) (lf 2056363) (lf 2056363)) (lf 125353251864604)) (node (node (lf 88255274414891845003001860) (lf 117653515976748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 113813011087502) (lf 9150666047623862812768) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056371) (lf 12348686392) (lf 2056371) (lf 2056371)) (lf 125353251864630)))) (node (node (node (node (lf 155659) (lf 112159112249420) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 1035940071326973996) (lf 3825541159) (lf 3825541159)) (node (lf 1728659) (lf 124804099473422) (lf 1728659) (lf 1728659)) (lf 16443547829)) (node (node (lf 9597722763) (lf 837756396002066460) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 9298194936729743179822) (lf 16174686383) (lf 16174686383)) (node (lf 6107586587) (lf 1022435875017654328) (lf 6107586587) (lf 6107586587)) (lf 3162391)) (node (node (lf 10182836929063844724740) (lf 1008923970718318620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959791645) (lf 125351037190198) (lf 3959791645) (lf 3959791645)) (node (lf 66528037642343) (lf 855761998686978062) (lf 66528037642343) (lf 66528037642343)) (lf 3359083)) (node (node (lf 2214846491) (lf 9298086841542593069086) (lf 2214846491) (lf 2214846491)) (node (lf 5436416069) (lf 963883575995449422) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 11140382752) (lf 1957999) (lf 1957999)) (lf 98964972404780))) (node (node (node (lf 1597603) (lf 1080977169327194190) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 136347495645228) (lf 15637815465) (lf 15637815465)) (node (lf 990910679371776148) (lf 1022418280549646358) (lf 990910679371776148) (lf 990910679371776148)) (lf 2039929)) (node (node (lf 918813498284261508) (lf 6040158236) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3825639461) (lf 7600977391653600460852) (lf 3825639461) (lf 3825639461)) (node (lf 745503) (lf 811088) (lf 745503) (lf 745503)) (lf 3408175)) (node (node (lf 963853893275631750) (lf 1080989262411497500) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 918836584605384762) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803273) (lf 127552879132686) (lf 136905372803273) (lf 136905372803273)) (lf 3408249)) (node (node (lf 87421577519247) (lf 9298185920734395400222) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893214411) (lf 1026938369496268886) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 7231952429390097743908) (lf 1974385) (lf 1974385)) (lf 131950321729580))) (node (node (node (lf 1237127) (lf 131950321729626) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 6862999539014284247086) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211661586583) (lf 16845586458) (lf 118211661586583) (lf 118211661586583)) (lf 1121530463204868280)) (node (node (lf 1187857) (lf 98962086723612) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 1035926877187555380) (lf 34638441930775) (lf 34638441930775)) (node (lf 811075) (lf 82472767504396) (lf 811075) (lf 811075)) (lf 3547567)) (node (node (lf 14563877013) (lf 1026907583170314270) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 9298122885732774887482) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 127553281785876) (lf 1958125) (lf 1958125)) (lf 123154228576263)) (node (node (lf 2617548835) (lf 98959670804524) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472097464516) (lf 1080989262411497562) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13651122103079349665842) (lf 101166881374256) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1026919680147488820))) (node (node (node (lf 1646727) (lf 1117018059967332357) (lf 1646727) (lf 1646727)) (node (lf 131404458762415) (lf 9297996778346138517550) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384969) (lf 15235055652) (lf 14564384969) (lf 14564384969)) (lf 3227913)) (node (node (lf 1812111379) (lf 102260621656092) (lf 1812111379) (lf 1812111379)) (node (lf 136901614280857) (lf 963872580610506806) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 102264984453258) (lf 86867458834462) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217785703672605851654) (lf 9150666026733141884986) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 14765178902) (lf 7584194661) (lf 7584194661)) (lf 136347495137287)) (node (node (lf 8412526037914533249156) (lf 126450682740780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1071970524325265550) (lf 9298240003512342544486) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056518695862450) (lf 14765506622) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 927843786745823290)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874152804428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1008919572671741996) (lf 7046766629) (lf 7046766629)) (node (lf 14564352197) (lf 15234875406) (lf 14564352197) (lf 14564352197)) (lf 8121147495)) (node (node (lf 10403045515) (lf 86867458637852) (lf 10403045515) (lf 10403045515)) (node (lf 1080961229026295952) (lf 963869282075590708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16980386013) (lf 12751495230) (lf 16980386013) (lf 16980386013)) (lf 3293463)) (node (node (lf 810731505810817156) (lf 123151745499164) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389042221) (lf 138546787336246) (lf 8389042221) (lf 8389042221)) (node (lf 66528037642281) (lf 90169483231246) (lf 66528037642281) (lf 66528037642281)) (lf 3539307)) (node (node (lf 34636831121423) (lf 9150548917749667250206) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047094345) (lf 1026933971449757774) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 120959432949792) (lf 7584210991) (lf 7584210991)) (lf 102263507337260))) (node (node (node (lf 172037) (lf 117656670388310) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1080987063388209196) (lf 3959791659) (lf 3959791659)) (node (lf 1098999269854576788) (lf 16845553686) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 13872496543863466164280)) (node (node (lf 43433863667727) (lf 131948911886364) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 7896134304032744914996) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843297) (lf 15235481688) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 3825410071) (lf 1117019159478976540) (lf 3825410071) (lf 3825410071)) (node (lf 105015844126878) (lf 8855355991966666555450) (lf 105015844126878) (lf 105015844126878)) (node (lf 8855486620552901755048) (lf 972858889278324756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3187075)) (node (node (lf 87421510402190) (lf 9298275992726942973982) (lf 87421510402190) (lf 87421510402190)) (node (lf 13893197963) (lf 8855446079352376918102) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 107763145932836) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666437537838))) (node (node (node (lf 204807) (lf 1026943869269082208) (lf 204807) (lf 204807)) (node (lf 7315234829) (lf 8412526041208705155118) (lf 7315234829) (lf 7315234829)) (node (lf 1108004270019068054) (lf 124809065988128) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 208915598835820)) (node (node (lf 2214731789) (lf 1116991671687872540) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 8855446060660679245876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1859779) (lf 76971182915596) (lf 1859779) (lf 1859779)) (lf 3342661)) (node (node (lf 32437673631771) (lf 783713202621235230) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926681079912863791333380) (lf 1080966172667232314) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 828744798566613014) (lf 1941675) (lf 1941675)) (lf 95666437472284)) (node (node (lf 12013838499) (lf 98962086723628) (lf 12013838499) (lf 12013838499)) (node (lf 1062970472097415308) (lf 1117024657037197402) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 108863462883376) (lf 2007251) (lf 2007251)) (lf 1116991671687872519))) (node (node (node (lf 1646725) (lf 1135032459483644004) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 8486421103894734667822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930391) (lf 1022425978204897318) (lf 136904298930391) (lf 136904298930391)) (lf 3195149)) (node (node (lf 5570224147) (lf 1116994970222805020) (lf 5570224147) (lf 5570224147)) (node (lf 1531963) (lf 1035930175722176566) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 127552744914956) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391835)) (node (node (lf 2214830107) (lf 1134993975837900830) (lf 2214830107) (lf 2214830107)) (node (lf 118211393151171) (lf 963882476483821644) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501029) (lf 10335027226) (lf 8389501029) (lf 8389501029)) (lf 810734803271188510)) (node (node (lf 56628540203047) (lf 918836583665713196) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 1022401787203895308) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131061) (lf 14496235600) (lf 8121131061) (lf 8121131061)) (lf 1008908577555300357)))) (node (node (node (node (lf 1597573) (lf 1135019265209892940) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1008923970718318636) (lf 11342766245) (lf 11342766245)) (node (lf 16443482329) (lf 1022418280415428628) (lf 16443482329) (lf 16443482329)) (lf 974935)) (node (node (lf 7453250302387237781643) (lf 1116979577059786780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959873587) (lf 1080962874132054068) (lf 3959873587) (lf 3959873587)) (node (lf 6510305367) (lf 16845930564) (lf 6510305367) (lf 6510305367)) (lf 3244321)) (node (node (lf 84022336846697872777953286) (lf 136347495645212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1117015860944044086) (lf 1564735) (lf 1564735)) (node (lf 128108608659657) (lf 828740402130911246) (lf 128108608659657) (lf 128108608659657)) (lf 3441009)) (node (node (lf 34636696870935) (lf 1080950779504443422) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012103) (lf 8412724217184495861838) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 655392) (lf 909359) (lf 909359)) (lf 113258623778860))) (node (node (node (lf 1220741) (lf 1080981567239487574) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 1080989262411497516) (lf 12550791339) (lf 12550791339)) (node (lf 65426915254343) (lf 1022418280818081818) (lf 65426915254343) (lf 65426915254343)) (lf 136905641238713)) (node (node (lf 113810124972175) (lf 963865983540641820) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 9298086853637220974644) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287299617) (lf 15571116136) (lf 53332287299617) (lf 53332287299617)) (lf 3211577)) (node (node (lf 5972893717) (lf 1135043453861691420) (lf 5972893717) (lf 5972893717)) (node (lf 1556664) (lf 8265069188806141919290) (lf 1556664) (lf 1556664)) (node (lf 909421) (lf 96766955749396) (lf 909421) (lf 909421)) (lf 3416479)) (node (node (lf 855771350710796430) (lf 918829986595848236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 42336231399437) (lf 9298239994716249522262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587504) (lf 127554355527716) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 837768495663366196))) (node (node (node (lf 335889) (lf 1080987063388209157) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 1008901980485500974) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777753) (lf 2056224) (lf 1777753) (lf 1777753)) (lf 139105000063196)) (node (node (lf 5436088337) (lf 6040240156) (lf 5436088337) (lf 5436088337)) (node (lf 66524279136281) (lf 8855464075059188760628) (lf 66524279136281) (lf 66524279136281)) (node (lf 107598678076773038304280644) (lf 90169349013516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 50031738707987) (lf 810734797969588254) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758931139) (lf 8855446063959214129210) (lf 13758931139) (lf 13758931139)) (node (lf 1958059) (lf 91269531746326) (lf 1958059) (lf 1958059)) (lf 8926216220)) (node (node (lf 1351717) (lf 1135006070465789996) (lf 1351717) (lf 1351717)) (node (lf 44535523106831) (lf 8855464099248444571744) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 127555160834096) (lf 2023635) (lf 2023635)) (lf 117656670355510))) (node (node (node (lf 1384601) (lf 1135033558256893957) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 1026916379263713326) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 15235072038) (lf 15101272265) (lf 15101272265)) (lf 3244303)) (node (node (lf 14161191059) (lf 1080976068271767580) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 1026932871938015286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076870068535266394310) (lf 6789077437138304417806) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457381)) (node (node (lf 18143888187405) (lf 8486340030305348829214) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 1026932871938129996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 101165404979226) (lf 8389500973) (lf 8389500973)) (lf 86870344810526)) (node (node (lf 783718705347707014) (lf 1026922976333217836) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62128917192777) (lf 1022425976460066828) (lf 62128917192777) (lf 62128917192777)) (lf 16980582645) (lf 1035930177802911802))))) (node (node (node (node (node (lf 155653) (lf 1135009369605242938) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 112156226453548) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 16845471756) (lf 6107619411) (lf 6107619411)) (lf 2072821)) (node (node (lf 1006739467) (lf 86864371630108) (lf 1006739467) (lf 1006739467)) (node (lf 11879702697) (lf 8855446057362144362542) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930377) (lf 15235153968) (lf 136904298930377) (lf 136904298930377)) (lf 3277077)) (node (node (lf 14161240211) (lf 1117005965339246620) (lf 14161240211) (lf 14161240211)) (node (lf 3959857197) (lf 1117010363385823286) (lf 3959857197) (lf 3959857197)) (node (lf 1908841) (lf 990876589946519566) (lf 1908841) (lf 1908841)) (lf 3539303)) (node (node (lf 18144022454295) (lf 7896134291938117009438) (lf 18144022454295) (lf 18144022454295)) (node (lf 5436416071) (lf 8855464088253328293964) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 14765211674) (lf 16980484325) (lf 16980484325)) (lf 1134993975837704197))) (node (node (node (lf 1597579) (lf 1026933971449659397) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 125351037190188) (lf 12416524453) (lf 12416524453)) (node (lf 14832672917) (lf 15234924564) (lf 14832672917) (lf 14832672917)) (lf 16712130775)) (node (node (lf 81000834017446539126980612) (lf 102258474057756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 8486340042399976734772) (lf 12550824083) (lf 12550824083)) (node (lf 745559) (lf 16845946950) (lf 745559) (lf 745559)) (lf 3162407)) (node (node (lf 118208171532435) (lf 1117015860944044060) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 1135043453861691446) (lf 4228309039) (lf 4228309039)) (node (lf 136905372803301) (lf 9530114062) (lf 136905372803301) (lf 136905372803301)) (lf 3473779)) (node (node (lf 2080563215) (lf 8855446048566051340318) (lf 2080563215) (lf 2080563215)) (node (lf 5302231115) (lf 9298239990318203011150) (lf 5302231115) (lf 5302231115)) (node (lf 16040911055) (lf 6789194542823244169252) (lf 16040911055) (lf 16040911055)) (lf 125353386082348))) (node (node (node (lf 319495) (lf 125353386082394) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1135039055815114796) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 1130522264061280282) (lf 135804250415303) (lf 135804250415303)) (lf 1121531563521802424)) (node (node (lf 7600842263877932630150) (lf 98959670804508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098977826827436180) (lf 9150548929844295155764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101296856) (lf 81373255860236) (lf 15101296856) (lf 15101296856)) (lf 3391803)) (node (node (lf 12416393367) (lf 963857187447603230) (lf 12416393367) (lf 12416393367)) (node (lf 5570601027) (lf 8486466146488078221370) (lf 5570601027) (lf 5570601027)) (node (lf 811051) (lf 108861583835156) (lf 811051) (lf 811051)) (lf 3408255)) (node (node (lf 10625756950164884619280) (lf 1080959575597105196) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793849485) (lf 1117015860944044122) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 118758396592166) (lf 958563) (lf 958563)) (lf 1008905281503756340))) (node (node (node (lf 1187975) (lf 1135030260326170720) (lf 1187975) (lf 1187975)) (node (lf 105015240155303) (lf 8264979110216524578862) (lf 105015240155303) (lf 105015240155303)) (node (lf 103972048137830297584074776) (lf 1022435873675477028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3383707)) (node (node (lf 96766755192972) (lf 138546787041308) (lf 96766755192972) (lf 96766755192972)) (node (lf 12416622745) (lf 9150666023434607001652) (lf 12416622745) (lf 12416622745)) (node (lf 9003074085041039229092) (lf 7231952416195958210572) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673)) (node (node (lf 86871821664394) (lf 9297969747952281223198) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412634141899923931268) (lf 8855473085556978401338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 108861718052886) (lf 1663147) (lf 1663147)) (lf 126450682527749)) (node (node (lf 125906229436579) (lf 6040240172) (lf 125906229436579) (lf 125906229436579)) (node (lf 1071970524325265550) (lf 9298240000213807661152) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 118759604551736) (lf 1859795) (lf 1859795)) (lf 131950321729590)))) (node (node (node (node (lf 286731) (lf 112156226453511) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 1080976068271767596) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (lf 2007221)) (node (node (lf 10403029131) (lf 918821190502694940) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849681) (lf 9150666020136072118318) (lf 132503030849681) (lf 132503030849681)) (node (lf 50033349713947) (lf 1044959920468590648) (lf 50033349713947) (lf 50033349713947)) (lf 3211543)) (node (node (lf 10182836931263069331460) (lf 1080981565829988380) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389091373) (lf 126450683035702) (lf 8389091373) (lf 8389091373)) (node (lf 66528037642341) (lf 78070694543374) (lf 66528037642341) (lf 66528037642341)) (lf 3391851)) (node (node (lf 18144022421519) (lf 963857187716382750) (lf 18144022421519) (lf 18144022421519)) (node (lf 5973286981) (lf 8265105228598277226574) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 11811553312) (lf 7584211047) (lf 7584211047)) (lf 3624239109))) (node (node (node (lf 7158066364012550996100) (lf 1117005966212005966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 138546787336236) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269854691476) (lf 1022425977131155478) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 66528306077785)) (node (node (lf 112159649513604) (lf 123151745122332) (lf 112159649513604) (lf 112159649513604)) (node (lf 3825639445) (lf 918833286070501428) (lf 3825639445) (lf 3825639445)) (node (lf 712783) (lf 1859664) (lf 712783) (lf 712783)) (lf 3457327)) (node (node (lf 963857191877664902) (lf 1117018059967332380) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325087) (lf 8265060181606887161914) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803241) (lf 675621310113693716) (lf 136905372803241) (lf 136905372803241)) (lf 3424633)) (node (node (lf 105014032031895) (lf 9298194927933650157598) (lf 105014032031895) (lf 105014032031895)) (node (lf 13758980291) (lf 1080981565830021206) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 828752496758816804) (lf 62129454063665) (lf 62129454063665)) (lf 136348368306220))) (node (node (node (lf 1368199) (lf 136348368306266) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 7896017207143898185774) (lf 3288702989) (lf 3288702989)) (node (lf 135804116066455) (lf 124805575901216) (lf 135804116066455) (lf 135804116066455)) (lf 2072827)) (node (node (lf 1140973581) (lf 1008905279020367900) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 1080962874132348980) (lf 31339772698647) (lf 31339772698647)) (node (lf 811043) (lf 693631310576697356) (lf 811043) (lf 811043)) (lf 3178821)) (node (node (lf 14564139161) (lf 1116979577059901470) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 1008908577555562554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 693636808134836246) (lf 1941731) (lf 1941731)) (lf 136348368306183)) (node (node (lf 2886000675) (lf 837768490630152236) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 1117018059967332442) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 104465416306736) (lf 2023669) (lf 2023669)) (lf 1035926879268028468))) (node (node (node (lf 1187973) (lf 1117018060839911524) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 918829987535618094) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711885015) (lf 16845668388) (lf 16711885015) (lf 16711885015)) (lf 3260681)) (node (node (lf 3422724115) (lf 1008908577555300380) (lf 3422724115) (lf 3422724115)) (node (lf 16711622825) (lf 102260621656118) (lf 16711622825) (lf 16711622825)) (node (lf 57731273252903) (lf 9395896332) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 837756402512576650) (lf 1008893184392478750) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98531217821735768226848774) (lf 9298239979323086733370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389533805) (lf 127553416003606) (lf 8389533805) (lf 8389533805)) (lf 138546786828293)) (node (node (lf 1026919682161262724) (lf 131948911968300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523156041) (lf 9298276032309361573990) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 127556100358206) (lf 2007157) (lf 2007157)) (lf 963872583764852794)))) (node (node (node (node (lf 1138821) (lf 1035940073407561804) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1026933971449659436) (lf 3825606697) (lf 3825606697)) (node (lf 14564352149) (lf 16845488142) (lf 14564352149) (lf 14564352149)) (lf 8121147479)) (node (node (lf 11476787339) (lf 1008893184392282140) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 98962086740020) (lf 1466419) (lf 1466419)) (node (lf 139103322218701) (lf 124807723745348) (lf 139103322218701) (lf 139103322218701)) (lf 3326231)) (node (node (lf 1237015) (lf 125351037190172) (lf 1237015) (lf 1237015)) (node (lf 8389042205) (lf 1026943867054456886) (lf 8389042205) (lf 8389042205)) (node (lf 108807456308923179341512744) (lf 7969741115451901263886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3285391)) (node (node (lf 2214846479) (lf 9298122870339612098590) (lf 2214846479) (lf 2214846479)) (node (lf 7047159881) (lf 1080977167783510094) (lf 7047159881) (lf 7047159881)) (node (lf 909415) (lf 13153894432) (lf 909415) (lf 909415)) (lf 112155286667269))) (node (node (node (lf 303109) (lf 1008923973201428566) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 1117015860944044076) (lf 3959808043) (lf 3959808043)) (node (lf 1761367) (lf 124804904779802) (lf 1761367) (lf 1761367)) (lf 13872496543863466033208)) (node (node (lf 81604190059559036492267526) (lf 136347495268380) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 927840485325258804) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288977) (lf 16846094424) (lf 6510288977) (lf 6510288977)) (lf 3424567)) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 12819308721) (lf 9298077849736501100602) (lf 12819308721) (lf 12819308721)) (node (lf 9150634525732254580904) (lf 9932374036) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3219847)) (node (node (lf 104464276209814) (lf 810743593928343596) (lf 104464276209814) (lf 104464276209814)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 132507192074417) (lf 11006509092) (lf 132507192074417) (lf 132507192074417)) (lf 837765197128482862))) (node (node (node (lf 335879) (lf 1026943867054456839) (lf 335879) (lf 335879)) (node (lf 90673421184014633310388236) (lf 8855247898978539700270) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9076770979996205891734) (lf 127558583386144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1139548161054703836)) (node (node (lf 3288473613) (lf 1135006070465789980) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 9150593965840568942644) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 120955674558476) (lf 1859747) (lf 1859747)) (lf 3162439)) (node (node (lf 50029859676187) (lf 8264925058224903012382) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953940559313576148996) (lf 1116994970223067194) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958115) (lf 120956345647126) (lf 1958115) (lf 1958115)) (lf 98964972404764)) (node (node (lf 11476983971) (lf 1008905279020367916) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1135039055815114842) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 11811815472) (lf 2007219) (lf 2007219)) (lf 1135006071070359604))) (node (node (node (lf 1253521) (lf 1117019159478976517) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 927837186790375470) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509721) (lf 124805710479398) (lf 123709622509721) (lf 123709622509721)) (lf 3244301)) (node (node (lf 10134659219) (lf 1135009369000722460) (lf 10134659219) (lf 10134659219)) (node (lf 4228341787) (lf 1135009369000722486) (lf 4228341787) (lf 4228341787)) (node (lf 135805324288199) (lf 666610812324053006) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)) (node (node (lf 15944730714125) (lf 7896044219945569435678) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486173379) (lf 8265105227498765598796) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693645) (lf 90170288537626) (lf 7315693645) (lf 7315693645)) (lf 86865042718725)) (node (node (lf 88858040197222780681601030) (lf 963872580610506796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843418185) (lf 124803965255692) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566565) (lf 1802320) (lf 8389566565) (lf 8389566565)) (lf 1008908580038639674)))) (node (node (node (node (lf 1138823) (lf 963883578881130574) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1026938369496236076) (lf 11879653543) (lf 11879653543)) (node (lf 14832836757) (lf 1022425976996937748) (lf 14832836757) (lf 14832836757)) (lf 974903)) (node (node (lf 1155085) (lf 1134993975837704220) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1135006070465806388) (lf 12550840499) (lf 12550840499)) (node (lf 794715) (lf 124807857963078) (lf 794715) (lf 794715)) (lf 3277089)) (node (node (lf 84023517438318590189256710) (lf 138546787336220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 1135030259721961526) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803303) (lf 101164599672846) (lf 136905372803303) (lf 136905372803303)) (lf 3457393)) (node (node (lf 2080595991) (lf 1116979577060278302) (lf 2080595991) (lf 2080595991)) (node (lf 14564270277) (lf 9150593980134220103758) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 14496235552) (lf 7449731119) (lf 7449731119)) (lf 117656670355500))) (node (node (node (lf 1351813) (lf 1117010364258517078) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1117018059967332396) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 1022425977399590938) (lf 48934106488855) (lf 48934106488855)) (lf 136905641107641)) (node (node (lf 113811198713999) (lf 95663551791132) (lf 113811198713999) (lf 113811198713999)) (node (lf 828761849185206420) (lf 963869282344288308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101296856) (lf 639588115048153100) (lf 15101296856) (lf 15101296856)) (lf 3227961)) (node (node (lf 3825475609) (lf 810734797835304990) (lf 3825475609) (lf 3825475609)) (node (lf 1556656) (lf 8486430117691059191866) (lf 1556656) (lf 1556656)) (node (lf 893027) (lf 8560117993903508357140) (lf 893027) (lf 893027)) (lf 3441021)) (node (node (lf 10625473221738958618640) (lf 963865983540641836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535388872717) (lf 9298276023513268551766) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 96768163708966) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 927840488210939956))) (node (node (node (lf 598033) (lf 1080987064797626464) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 1116988373153005614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769431) (lf 1022408385884373028) (lf 66526963769431) (lf 66526963769431)) (lf 210014640652350)) (node (node (lf 5436219409) (lf 123151745204252) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 9150611980239078457396) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280612) (lf 91268860657676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 50031738707979) (lf 6862999530218191224862) (lf 50031738707979) (lf 50031738707979)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 96767089967126) (lf 1859787) (lf 1859787)) (lf 123151744991237)) (node (node (lf 55528357437477) (lf 102258474139692) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465167) (lf 8855473106447699329120) (lf 5436465167) (lf 5436465167)) (node (lf 2023603) (lf 104465953177656) (lf 2023603) (lf 2023603)) (lf 8926216246))) (node (node (node (lf 1646745) (lf 1117024657909678192) (lf 1646745) (lf 1646745)) (node (lf 62125695688749) (lf 1035923578652672046) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711950553) (lf 16845684774) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 10403111059) (lf 1135019264605519900) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998078618) (lf 1035940071326974006) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266394278) (lf 990874390923231246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359079)) (node (node (lf 2214830101) (lf 9297996769550045495326) (lf 2214830101) (lf 2214830101)) (node (lf 8486430125394151096454) (lf 1035940071327088716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 104463939911706) (lf 7315497005) (lf 7315497005)) (lf 86870479028254)) (node (node (lf 8486285992611741450374) (lf 1035930175722176556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553310987325458780586000) (lf 124803965648908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712114405) (lf 1035930177937129530))))) (node (node (node (node (node (lf 548869) (lf 927853682350473292) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 1008918473160097836) (lf 2751782949) (lf 2751782949)) (node (lf 1761491) (lf 1022398488803180558) (lf 1761491) (lf 1761491)) (lf 16980549813)) (node (node (lf 1812045835) (lf 810734797835190300) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849705) (lf 9150593962542034059310) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930329) (lf 1022425979412856888) (lf 136904298930329) (lf 136904298930329)) (lf 3293461)) (node (node (lf 83417800140907063963435012) (lf 1135020364117164060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857181) (lf 1135024762163740726) (lf 3959857181) (lf 3959857181)) (node (lf 62129454243941) (lf 84671925010446) (lf 62129454243941) (lf 62129454243941)) (lf 3228009)) (node (node (lf 18144022454287) (lf 927828390697353246) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 15906676941) (lf 127553684439066) (lf 15906676941) (lf 15906676941)) (lf 1134993975837704199))) (node (node (node (lf 1335443) (lf 1026933973664432206) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 126450683035692) (lf 15637749925) (lf 15637749925)) (node (lf 16443285653) (lf 16845537300) (lf 16443285653) (lf 16443285653)) (lf 16577781975)) (node (node (lf 112709673787531) (lf 112155286667292) (lf 112709673787531) (lf 112709673787531)) (node (lf 837768498751226002) (lf 8855274923874838855732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619359) (lf 124809065988176) (lf 6107619359) (lf 6107619359)) (lf 3309863)) (node (node (lf 711652314142883974) (lf 1135030259721961500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 7600977394952135344186) (lf 4228309023) (lf 4228309023)) (node (lf 132506789388489) (lf 118756785979406) (lf 132506789388489) (lf 132506789388489)) (lf 3252619)) (node (node (lf 4228112407) (lf 9150593953745941037086) (lf 4228112407) (lf 4228112407)) (node (lf 6107537483) (lf 9298276019115222040654) (lf 6107537483) (lf 6107537483)) (node (lf 16040911023) (lf 8560081973902582349860) (lf 16040911023) (lf 16040911023)) (lf 126450682658821))) (node (node (node (lf 581639) (lf 126450683035653) (lf 581639) (lf 581639)) (node (lf 3020251149) (lf 1135043453861691436) (lf 3020251149) (lf 3020251149)) (node (lf 119311441649815) (lf 1044959918455324698) (lf 119311441649815) (lf 119311441649815)) (lf 9187586568371679461560)) (node (node (lf 7600842271574581174406) (lf 837768490630152220) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098979476296204436) (lf 9298122882434240004148) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 827491) (lf 5682272791614206427148) (lf 827491) (lf 827491)) (lf 3244349)) (node (node (lf 14563877015) (lf 86867458752542) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 8855401027962940342330) (lf 13356277955) (lf 13356277955)) (node (lf 614443) (lf 9932767252) (lf 614443) (lf 614443)) (lf 3441023)) (node (node (lf 10625756950164750401552) (lf 1116988373152940076) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121509793800333) (lf 1135030259721961562) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 127554489745446) (lf 958547) (lf 958547)) (lf 1026919680013271092))) (node (node (node (lf 1253511) (lf 1035953267547095140) (lf 1253511) (lf 1253511)) (node (lf 97318524477583) (lf 8412553062806469427246) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900407449987383320) (lf 1044959919126413348) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178761)) (node (node (lf 1204243) (lf 918836583665713180) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 9298239976024551850036) (lf 16711622837) (lf 16711622837)) (node (lf 9003056068993060733092) (lf 101164465455116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178841)) (node (node (lf 102265185853586) (lf 837756396002263070) (lf 102265185853586) (lf 102265185853586)) (node (lf 1630279) (lf 9150620990736868098106) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 10066984982) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 136347495137285)) (node (node (lf 810740302977712260) (lf 123151745204268) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130855776895118) (lf 9298276029010826690656) (lf 130855776895118) (lf 130855776895118)) (node (lf 1859763) (lf 14765457464) (lf 1859763) (lf 1859763)) (lf 136347495350279)))) (node (node (node (node (lf 548875) (lf 1008918475643289676) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 963883575726948396) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 124804099866638) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 11476770955) (lf 927828389891653660) (lf 11476770955) (lf 11476770955)) (node (lf 16174686377) (lf 9298276001523035996206) (lf 16174686377) (lf 16174686377)) (node (lf 1558295504352788506) (lf 12348842040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 12147925139) (lf 1117010363385823260) (lf 12147925139) (lf 12147925139)) (node (lf 8389091357) (lf 131948912263222) (lf 8389091357) (lf 8389091357)) (node (lf 66527500738633) (lf 120955808776206) (lf 66527500738633) (lf 66527500738633)) (lf 3441003)) (node (node (lf 34636831121431) (lf 8265105202209998159902) (lf 34636831121431) (lf 34636831121431)) (node (lf 7047028805) (lf 9298122896727891165262) (lf 7047028805) (lf 7047028805)) (node (lf 925807) (lf 12348489760) (lf 925807) (lf 925807)) (lf 8925921324))) (node (node (node (lf 1089541) (lf 1117005965339246599) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1026943867054456876) (lf 1400875) (lf 1400875)) (node (lf 1098997070428668052) (lf 1022435872735952918) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 66527500640313)) (node (node (lf 112159850864772) (lf 125351036813340) (lf 112159850864772) (lf 112159850864772)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 712735) (lf 2056272) (lf 712735) (lf 712735)) (lf 3522863)) (node (node (lf 1677910037) (lf 1135032458745249820) (lf 1677910037) (lf 1677910037)) (node (lf 12819226783) (lf 8412634134196832010298) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052579048063176) (lf 82473304375316) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3449251)) (node (node (lf 105014032031887) (lf 9150666011339979096094) (lf 105014032031887) (lf 105014032031887)) (node (lf 13758980235) (lf 1117010363385856086) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992464) (lf 101166076067876) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 138547391594540))) (node (node (node (lf 1630343) (lf 138547391594586) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 810743596478529582) (lf 7315267629) (lf 7315267629)) (node (lf 1108004270019068102) (lf 124807723647008) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056379)) (node (node (lf 2214731791) (lf 1026919677798285340) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 1116991671688183860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876195) (lf 990876589812301836) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 972878684850667668) (lf 1134993975837818910) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1613893) (lf 1026922976333479994) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 990876590483390486) (lf 2056429) (lf 2056429)) (lf 8925839388)) (node (node (lf 11208532131) (lf 927840484519739436) (lf 11208532131) (lf 11208532131)) (node (lf 1062962225558880396) (lf 1080990361923141722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 7969876242132420296752) (lf 2056437) (lf 2056437)) (lf 1080962875541815348))) (node (node (node (lf 1253509) (lf 1117018059967332359) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 8265060175009817395246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564384921) (lf 1022413883576811558) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 1812127763) (lf 1026922976333217820) (lf 1812127763) (lf 1812127763)) (node (lf 16711622809) (lf 1008908577555300406) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798918) (lf 8560262104693537964044) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681)) (node (node (lf 18143888236565) (lf 1080950779504148510) (lf 18143888236565) (lf 18143888236565)) (node (lf 118211393167559) (lf 9298276008120105762874) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194637) (lf 855768595756744730) (lf 7584194637) (lf 7584194637)) (lf 138547391594524)) (node (node (lf 1026919682362613892) (lf 136347495350316) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 53331750412365) (lf 9298276037806919712880) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389599349) (lf 13153992772) (lf 8389599349) (lf 8389599349)) (lf 963872583899070522)))) (node (node (node (node (lf 1204357) (lf 1080976069681348684) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1135020364117164076) (lf 7046832169) (lf 7046832169)) (node (lf 14832787605) (lf 1022401787740766228) (lf 14832787605) (lf 14832787605)) (lf 8121147447)) (node (node (lf 13624270987) (lf 1026907583170199580) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1008905279020384308) (lf 3691421747) (lf 3691421747)) (node (lf 16980353229) (lf 1044959921273897028) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 47832447000599) (lf 126450683035676) (lf 47832447000599) (lf 47832447000599)) (node (lf 8388976669) (lf 1035951066443415606) (lf 8388976669) (lf 8388976669)) (node (lf 108807751456828358694338600) (lf 91268994875406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375473)) (node (node (lf 4228128799) (lf 1008893184392773662) (lf 4228128799) (lf 4228128799)) (node (lf 13490512069) (lf 1117005965339344974) (lf 13490512069) (lf 13490512069)) (node (lf 7449927727) (lf 120959567183904) (lf 7449927727) (lf 7449927727)) (lf 112159112134700))) (node (node (node (lf 565253) (lf 1008923973335646294) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 1135030259721961516) (lf 3959775267) (lf 3959775267)) (node (lf 5973401671) (lf 137999044313114) (lf 5973401671) (lf 5973401671)) (lf 136905775456441)) (node (node (lf 81605370651179753903570950) (lf 138546786959388) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 8265069185507607035956) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288929) (lf 1859804) (lf 6510288929) (lf 6510288929)) (lf 3522871)) (node (node (lf 2214797333) (lf 1117024657037197340) (lf 2214797333) (lf 2214797333)) (node (lf 12752191664) (lf 7896134307331279798330) (lf 12752191664) (lf 12752191664)) (node (lf 9150666052579047833768) (lf 90169885884436) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375485)) (node (node (lf 104464276209806) (lf 95661135872044) (lf 104464276209806) (lf 104464276209806)) (node (lf 44535388921925) (lf 9298167937122211463254) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856689) (lf 118758262374436) (lf 132507057856689) (lf 132507057856689)) (lf 1116988374025961518))) (node (node (node (lf 598023) (lf 1035951066443415557) (lf 598023) (lf 598023)) (node (lf 1433647) (lf 918829986595913774) (lf 1433647) (lf 1433647)) (node (lf 1108004270018969750) (lf 811040) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 139105000128748)) (node (node (lf 5435957261) (lf 102258474139676) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 9298167918430513791028) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 9395503116) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 50031738724379) (lf 9150368773764572102686) (lf 50031738724379) (lf 50031738724379)) (node (lf 112713432342723) (lf 1135009369000984634) (lf 112713432342723) (lf 112713432342723)) (node (lf 2056431) (lf 10066591766) (lf 2056431) (lf 2056431)) (lf 98965106622492)) (node (node (lf 12013854883) (lf 1026919677798285356) (lf 12013854883) (lf 12013854883)) (node (lf 44535523139599) (lf 1135043453861691482) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056439) (lf 118759067680816) (lf 2056439) (lf 2056439)) (lf 113258623778870))) (node (node (node (lf 1384593) (lf 1117019160351539302) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 9298086850338686091310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043081) (lf 1044959919260631078) (lf 136903762043081) (lf 136903762043081)) (lf 3162383)) (node (node (lf 10403094675) (lf 112156226453532) (lf 10403094675) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 112156226453558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108608413863) (lf 81373390077966) (lf 128108608413863) (lf 128108608413863)) (lf 3391845)) (node (node (lf 1946378261) (lf 837756398149779486) (lf 1946378261) (lf 1946378261)) (node (lf 127008023044291) (lf 8412679180088710447180) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 91269800181786) (lf 7315693613) (lf 7315693613)) (lf 927828393717252126)) (node (node (lf 88859811084653856798556166) (lf 102260621656108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192781) (lf 1022407284762116108) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566517) (lf 15570108496) (lf 8389566517) (lf 8389566517)) (lf 1026922978548154426)))) (node (node (node (node (lf 1204359) (lf 963883579015348302) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1117010363385823276) (lf 12416524455) (lf 12416524455)) (node (lf 16443449541) (lf 124804502519828) (lf 16443449541) (lf 16443449541)) (lf 7986798647)) (node (node (lf 42334217805837) (lf 95660598984732) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 837768492777685044) (lf 12148170915) (lf 12148170915)) (node (lf 794711) (lf 1022435875957178438) (lf 794711) (lf 794711)) (lf 3195173)) (node (node (lf 84023517546408279848181766) (lf 1026943867054456860) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341815) (lf 1117019159478976566) (lf 4228341815) (lf 4228341815)) (node (lf 132506789404873) (lf 104463134605326) (lf 132506789404873) (lf 132506789404873)) (lf 3482023)) (node (node (lf 34636696870927) (lf 1134993975838195742) (lf 34636696870927) (lf 34636696870927)) (node (lf 15638012101) (lf 9298167932724164952142) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 1802272) (lf 16175194343) (lf 16175194343)) (lf 8926216236))) (node (node (node (lf 1613957) (lf 1135024762768031830) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1135032458745249836) (lf 12550758563) (lf 12550758563)) (node (lf 5839052823) (lf 124804905173018) (lf 5839052823) (lf 5839052823)) (lf 136904835801273)) (node (node (lf 113810124955787) (lf 1008901980485435420) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098979476296319140) (lf 8265105214304626065460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101296856) (lf 639588118269378572) (lf 15101296856) (lf 15101296856)) (lf 3277113)) (node (node (lf 5972959257) (lf 86865042833438) (lf 5972959257) (lf 5972959257)) (node (lf 12752191664) (lf 8855364999165921312826) (lf 12752191664) (lf 12752191664)) (node (lf 892971) (lf 101165002326036) (lf 892971) (lf 892971)) (lf 3473789)) (node (node (lf 87046200935750735069642768) (lf 95663551791148) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12249124497688531386436) (lf 1026943867054456922) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507124990128) (lf 8560145025396877279270) (lf 132507124990128) (lf 132507124990128)) (lf 963869285229969460))) (node (node (node (lf 598041) (lf 1117015861816655968) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169870) (lf 1135002771930923054) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526963769417) (lf 1022418281489170468) (lf 66526963769417) (lf 66526963769417)) (lf 3162371)) (node (node (lf 9731956877) (lf 125351036895260) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289750265880) (lf 9298185932829023305780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076771388835266596) (lf 6789194529629104635916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 102815008776339) (lf 810734800385507358) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369543875) (lf 9298167921729048674362) (lf 15369543875) (lf 15369543875)) (node (lf 1859755) (lf 101165136543766) (lf 1859755) (lf 1859755)) (lf 123151744991239)) (node (node (lf 55528894341157) (lf 112155286749228) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302181903) (lf 9150621011627589025888) (lf 5302181903) (lf 5302181903)) (node (lf 2056419) (lf 107764488110136) (lf 2056419) (lf 2056419)) (lf 9060433974))) (node (node (node (lf 1646761) (lf 1117024658043895920) (lf 1646761) (lf 1646761)) (node (lf 62125695672361) (lf 1080959575597465646) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272217) (lf 124806381568048) (lf 15101272217) (lf 15101272217)) (lf 3326223)) (node (node (lf 12013723795) (lf 963883575726948380) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 1080976068271767606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8781695141208057757862) (lf 82472901722126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408231)) (node (node (lf 2214830093) (lf 8412634118803669221406) (lf 2214830093) (lf 2214830093)) (node (lf 8486466154191170060422) (lf 1080976068271882316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177957) (lf 107762474844186) (lf 16175177957) (lf 16175177957)) (lf 1008893186875850782)) (node (node (lf 1035920284480454790) (lf 1080966172666970156) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461298454544) (lf 1022435872064864268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2040053) (lf 1080966174076698682))))) (node (node (node (node (node (lf 155655) (lf 963882479369502796) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 1026932871938015276) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 1022401787338113038) (lf 1728707) (lf 1728707)) (lf 2007269)) (node (node (lf 1812062219) (lf 86865042718748) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 9298167915131978907694) (lf 11879702673) (lf 11879702673)) (node (lf 9150593986187843141784) (lf 124806918438968) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326229)) (node (node (lf 10182728842672787832836) (lf 117653784674332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8389091381) (lf 123151745499190) (lf 8389091381) (lf 8389091381)) (node (lf 66527500755045) (lf 828740400520101902) (lf 66527500755045) (lf 66527500755045)) (lf 3260777)) (node (node (lf 34636831121435) (lf 8265069173412979130398) (lf 34636831121435) (lf 34636831121435)) (node (lf 7047028807) (lf 9150621000632472748108) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 11006148640) (lf 16980484301) (lf 16980484301)) (lf 95666437472300))) (node (node (node (lf 1597587) (lf 1080977169192976462) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 131948912263212) (lf 12416589993) (lf 12416589993)) (node (lf 1098999269854691524) (lf 1022401787874983958) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 136356019618006)) (node (node (lf 79174300680324) (lf 117653515894812) (lf 79174300680324) (lf 79174300680324)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 745551) (lf 127558583386192) (lf 745551) (lf 745551)) (lf 3457325)) (node (node (lf 7895918115861830975622) (lf 1035953265466703900) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 7896125300132025040954) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388457) (lf 14765113358) (lf 132506789388457) (lf 132506789388457)) (lf 3375481)) (node (node (lf 4228112399) (lf 9298167906335885885470) (lf 4228112399) (lf 4228112399)) (node (lf 6107553867) (lf 1008923970718351446) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 96768029491236) (lf 16040714415) (lf 16040714415)) (lf 126452763508780))) (node (node (node (lf 1171591) (lf 126452763508826) (lf 1171591) (lf 1171591)) (node (lf 3288703013) (lf 810743594062610478) (lf 3288703013) (lf 3288703013)) (node (lf 135804250415255) (lf 15234973722) (lf 135804250415255) (lf 135804250415255)) (lf 1121531562716496056)) (node (node (lf 7600842271574514024582) (lf 963869282075574300) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638441930791) (lf 1008905279020679220) (lf 34638441930791) (lf 34638441930791)) (node (lf 843875) (lf 675616912067182604) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 12416393365) (lf 1008893184392396830) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 9150548933142830039098) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164704931299370) (lf 14765162516) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3473791)) (node (node (lf 1335331) (lf 1135002771930857516) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 1035953265466703962) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7231952435987167510576) (lf 811091) (lf 811091)) (lf 1026919677798285319))) (node (node (node (lf 1384583) (lf 1080989263820882020) (lf 1384583) (lf 1384583)) (node (lf 105015240155279) (lf 8486340039101441851438) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101272279) (lf 11006664740) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 1543675923) (lf 963872580610506780) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 918836583665713206) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003074083391570215076) (lf 104463000387596) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211609)) (node (node (lf 102265185853578) (lf 963857187447685150) (lf 102265185853578) (lf 102265185853578)) (node (lf 98530627489893313900199942) (lf 9298194943326812946490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 118757322850326) (lf 1941613) (lf 1941613)) (lf 136348368306204)) (node (node (lf 1026913085091496068) (lf 125351036895276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130855776862350) (lf 9150666049822886068324) (lf 130855776862350) (lf 130855776862350)) (node (lf 1728691) (lf 118760007204926) (lf 1728691) (lf 1728691)) (lf 138547391594550)))) (node (node (node (node (lf 548883) (lf 1026932871938015237) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 113255738097708) (lf 3825541157) (lf 3825541157)) (node (lf 14832836819) (lf 1022435872199081998) (lf 14832836819) (lf 14832836819)) (lf 991351)) (node (node (lf 13624254603) (lf 963857187447488540) (lf 13624254603) (lf 13624254603)) (node (lf 16174686353) (lf 837768490630168628) (lf 16174686353) (lf 16174686353)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (lf 3277079)) (node (node (lf 12147957909) (lf 1135024762163740700) (lf 12147957909) (lf 12147957909)) (node (lf 3557138461) (lf 136347495645238) (lf 3557138461) (lf 3557138461)) (node (lf 66528037642313) (lf 9529720846) (lf 66528037642313) (lf 66528037642313)) (lf 3457387)) (node (node (lf 2214846487) (lf 8855401012569777553438) (lf 2214846487) (lf 2214846487)) (node (lf 5973352521) (lf 1008919572671840334) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 12751192096) (lf 7584211023) (lf 7584211023)) (lf 3624239111))) (node (node (node (lf 106501) (lf 1135020364721520718) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 1035951066443415596) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269451923604) (lf 1044959918186889238) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 13872496543863466164312)) (node (node (lf 1171471) (lf 126450682658844) (lf 1171471) (lf 1171471)) (node (lf 3557072917) (lf 8855355988668131672116) (lf 3557072917) (lf 3557072917)) (node (lf 647199) (lf 1044959922616074328) (lf 647199) (lf 647199)) (lf 3211569)) (node (node (lf 2214797335) (lf 1080990361923141660) (lf 2214797335) (lf 2214797335)) (node (lf 105015911243935) (lf 8486421110491804434490) (lf 105015911243935) (lf 105015911243935)) (node (lf 9150666052579048063144) (lf 84672327663636) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473785)) (node (node (lf 105014031999119) (lf 9298239963929923944478) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893198019) (lf 1135024762163773526) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992432) (lf 104464611000356) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 810743599364210734))) (node (node (node (lf 139271) (lf 1026943867054456837) (lf 139271) (lf 139271)) (node (lf 3020201997) (lf 8264952088618760306734) (lf 3020201997) (lf 3020201997)) (node (lf 972895731106496662) (lf 15234367520) (lf 972895731106496662) (lf 972895731106496662)) (lf 2072701)) (node (node (lf 5435957263) (lf 1080962874132037660) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 1135006070466101300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892579) (lf 84671790792716) (lf 1892579) (lf 1892579)) (lf 3293509)) (node (node (lf 1269787) (lf 6641611579735509680158) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 1035930175722438714) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941707) (lf 84672461881366) (lf 1941707) (lf 1941707)) (lf 9060057116)) (node (node (lf 11476967587) (lf 963869282075574316) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472097464460) (lf 1117019159478976602) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 107763951239216) (lf 2007267) (lf 2007267)) (lf 1116991672560844852))) (node (node (node (lf 1384581) (lf 1135032459349426276) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 8412634127599762243630) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509769) (lf 1022424878693253158) (lf 123709622509769) (lf 123709622509769)) (lf 3326217)) (node (node (lf 3422740499) (lf 1080966172666970140) (lf 3422740499) (lf 3422740499)) (node (lf 1116994424494424216) (lf 1026922976333217846) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563847118798886) (lf 14765096972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 18143888236557) (lf 1116979577059983390) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023060679) (lf 927853679464792140) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 120956614082586) (lf 7584194605) (lf 7584194605)) (lf 138546786828295)) (node (node (lf 1368103) (lf 138546787041324) (lf 1368103) (lf 1368103)) (node (lf 62127843434573) (lf 1022398488668962828) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131109) (lf 13288210502) (lf 8121131109) (lf 8121131109)) (lf 102263507599418)))) (node (node (node (node (lf 1335429) (lf 1117004866700378188) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 117653784674348) (lf 7046897705) (lf 7046897705)) (node (lf 14832836805) (lf 1022407285298987028) (lf 14832836805) (lf 14832836805)) (lf 974951)) (node (node (lf 11476885643) (lf 1080950779503951900) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1026919677798301748) (lf 3959857203) (lf 3959857203)) (node (lf 138553499295948) (lf 15235317828) (lf 138553499295948) (lf 138553499295948)) (lf 3211553)) (node (node (lf 47832447049751) (lf 131948912263196) (lf 47832447049751) (lf 47832447049751)) (node (lf 1423169371576303644) (lf 1080987063388209206) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 132506789404901) (lf 96766553096206) (lf 132506789404901) (lf 132506789404901)) (lf 3408241)) (node (node (lf 17044242358287) (lf 1026907583170691102) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270279) (lf 1135020364117262414) (lf 14564270279) (lf 14564270279)) (node (lf 909391) (lf 13288128544) (lf 909391) (lf 909391)) (lf 112155286667271))) (node (node (node (lf 1155205) (lf 1026938371710943318) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 1035953265466703916) (lf 11745452195) (lf 11745452195)) (node (lf 5973401623) (lf 1022407285701640218) (lf 5973401623) (lf 5973401623)) (lf 136905775325369)) (node (node (lf 96216999387275) (lf 95661135872028) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973625493) (lf 8855364995867386429492) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223393) (lf 2056412) (lf 6510223393) (lf 6510223393)) (lf 3178809)) (node (node (lf 3825410069) (lf 1135039055815114780) (lf 3825410069) (lf 3825410069)) (node (lf 12752191664) (lf 927843783860142138) (lf 12752191664) (lf 12752191664)) (node (lf 9150666052578913616040) (lf 91269397528596) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391869)) (node (node (lf 104464276177038) (lf 837765192095219756) (lf 104464276177038) (lf 104464276177038)) (node (lf 44535388921869) (lf 9150666042126304673878) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990184) (lf 14765293604) (lf 132507124990184) (lf 132507124990184)) (lf 98964972421172))) (node (node (node (lf 204817) (lf 1035951068523839584) (lf 204817) (lf 204817)) (node (lf 26941189349415) (lf 95663551856686) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108003719927611542) (lf 1859616) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105000128732)) (node (node (lf 3288604689) (lf 117653515976732) (lf 3288604689) (lf 3288604689)) (node (lf 66524279136297) (lf 8486529193584326639668) (lf 66524279136297) (lf 66524279136297)) (node (lf 57731139018789) (lf 6789140486433576091660) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 50031738740763) (lf 9297942726354516951070) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490495683) (lf 8486511182484352008250) (lf 13490495683) (lf 13490495683)) (node (lf 1958091) (lf 90170020102166) (lf 1958091) (lf 1958091)) (lf 102263507337244)) (node (node (lf 8338730055520019054755) (lf 1080962874132037676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 8486529217773582450784) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 14765391920) (lf 2023651) (lf 2023651)) (lf 113258757996598))) (node (node (node (lf 1646737) (lf 1117019159478976519) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 1008901980485795886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043033) (lf 11140882470) (lf 136903762043033) (lf 136903762043033)) (lf 3211535)) (node (node (lf 12013707411) (lf 1008918473160097820) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1008918473160097846) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805189808295) (lf 675618011578810382) (lf 135805189808295) (lf 135805189808295)) (lf 3424613)) (node (node (lf 1946378253) (lf 8264979101420431556638) (lf 1946378253) (lf 1946378253)) (node (lf 127008023109831) (lf 8486466156383682871372) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 96767358402586) (lf 8389501005) (lf 8389501005)) (lf 963857190602063902)) (node (node (lf 127005338427555) (lf 1008908577555300396) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843418129) (lf 1022418279878557708) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 14765719640) (lf 7852564533) (lf 7852564533)) (lf 1026922978682372154)))) (node (node (node (node (lf 1204363) (lf 113258623877198) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1135024762163740716) (lf 15637749927) (lf 15637749927)) (node (lf 14564237461) (lf 1022435872601735188) (lf 14564237461) (lf 14564237461)) (lf 7986667575)) (node (node (lf 80999653353768227677749252) (lf 98959536521244) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 8264979113515059462196) (lf 12148170899) (lf 12148170899)) (node (lf 794703) (lf 1044959921408114758) (lf 794703) (lf 794703)) (lf 3227941)) (node (node (lf 118207768879251) (lf 1035951066443415580) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 1117024657037197366) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404841) (lf 107761669537806) (lf 132506789404841) (lf 132506789404841)) (lf 3391859)) (node (node (lf 2080595983) (lf 8412724190796216795166) (lf 2080595983) (lf 2080595983)) (node (lf 15638143177) (lf 9298194954321929224270) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 15570108448) (lf 16175194319) (lf 16175194319)) (lf 123154228576300))) (node (node (node (lf 122887) (lf 123154228576346) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1135033558256893996) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748167) (lf 137999044706330) (lf 119311441748167) (lf 119311441748167)) (lf 1121531563521933528)) (node (node (lf 113811198828687) (lf 1116988373152940060) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098979476296319124) (lf 8486466143189543338036) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843420) (lf 78074720927756) (lf 1843420) (lf 1843420)) (lf 3309881)) (node (node (lf 5973155865) (lf 837756396002181150) (lf 5973155865) (lf 5973155865)) (node (lf 1507504) (lf 963872580879171642) (lf 1507504) (lf 1507504)) (node (lf 909411) (lf 104463537258516) (lf 909411) (lf 909411)) (lf 3359103)) (node (node (lf 10625756950164884652056) (lf 1008901980485435436) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 121509793849541) (lf 1035951066443415642) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124957360) (lf 107763280150566) (lf 132507124957360) (lf 132507124957360)) (lf 98964972716084))) (node (node (node (lf 598057) (lf 1117015861950873696) (lf 598057) (lf 598057)) (node (lf 105015240155307) (lf 7896044228741662457902) (lf 105015240155307) (lf 105015240155307)) (node (lf 12691792317210438467608) (lf 1022424878559035428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3416479)) (node (node (lf 11879456911) (lf 131948911968284) (lf 11879456911) (lf 11879456911)) (node (lf 11511308765289616048152) (lf 8855473082258443518004) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 128108474179749) (lf 8560081960708442816524) (lf 128108474179749) (lf 128108474179749)) (lf 3244369)) (node (node (lf 102815008776331) (lf 8264952079822667284510) (lf 102815008776331) (lf 102815008776331)) (node (lf 13758963909) (lf 8486529196882861523002) (lf 13758963909) (lf 13758963909)) (node (lf 2056395) (lf 104463671476246) (lf 2056395) (lf 2056395)) (lf 123154362794012)) (node (node (lf 88253503491431971867082756) (lf 113254932594732) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130855776895174) (lf 9298194964217533874272) (lf 130855776895174) (lf 130855776895174)) (node (lf 2056403) (lf 108863999754296) (lf 2056403) (lf 2056403)) (lf 123154228576310))) (node (node (node (lf 7379454317793767374980) (lf 1135039056419192944) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695672337) (lf 1116988373153300526) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885001) (lf 1044959919931719728) (lf 16711885001) (lf 16711885001)) (lf 3195157)) (node (node (lf 14161207443) (lf 113255738097692) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 113255738097718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076843046387410583718) (lf 693632410088325134) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615)) (node (node (lf 1946329101) (lf 8486421095098641645598) (lf 1946329101) (lf 1946329101)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 10335420442) (lf 16980517101) (lf 16980517101)) (lf 1026907585385365534)) (node (node (lf 1035923583082487942) (lf 1116994970222805036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101553901350691461164236816) (lf 1044959917515800588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16712114357) (lf 1116994971095728186))))))
set_option maxRecDepth 524288 in
private def p22061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa75ac59309dd0d1e1a3837a9d6717ec758c5230c7d2f165e284a1093626725e2cbc50952269a73cc6230b3e133c28d8e789d5f35dc0b78ce09d5b34f40b68d789d57188c22885d10c852a2631185fd08d6190a3eec5990b262a223e4c405085919262fe87c88c8f191c2e586488907120c3ee4ea9828a050c3214ea78b3e0ea41f241979ade354c0cb8d0c9d4b006c00e81629d4717f423f863e8e6f0a2439b4ea1898e165430e81f109dd3a7e01c803d1d3d11062e884410c8521c626788708d4f1c743534e9f88f610a273ec59f07cd21c628d862110e1386613c825a996734cc66a81731ae1328e2cf85bc887f10fc2f446f9807200ec37c4c99854a17a2647c2e5057530962ac85bc9807081463a48718b3a13ea3fbc863093621322dcc5a1051216e237cc2e505811ba6235844c8b9b1c7437c4485890a00e401b803d0bbe157c2e683cd0f921ba43ebc80909362032374c037007a1ba23e4c47b08591ba66568c990776300a334c59309d91776392866900c115861fe8e7d00c1121624285cd0fee21c429585550b7a1f243eb851b09aa17842ee85610b5218a46568c5901b21ba431e828f00fe11dc0a28149184a00c46598ca307060afc14481ed191e38640eb4e9d8dee1cb439d4cb3984a00c406c837d00520d1464c83890512323e6188041191e04ec0fd8c7b0596082472046e9995a316406c862919660e3c09e84b907fa1b7c39286e908c917560a1807e890b0f4c43887d70aaa16f43fb85d50b9a0a3c30f8e150c8611dc2428b889d3711140db481d8dca1a2639886888fbb121403f47d78aaa157c023804d07c61f5c31e87dd1d36207238fc7390e3e172274dccad19460f64609481d8bbe012402685d508a62074659843b19451f760248c308faf157c0238555009a0f8c02487d718621f741658c8e8fbb012c63d47d78fba129c3eb4e859d0a1a3233fc7330cfd3a6618389f69d2f1a640e24e9581ce046a5c4cb891d27126c25184a717152e265c48b8f09562e9a5c4c49d093e2e2271bc145024927564ea8bc48ce338dc3384e919456129c50a4e8f8e8a1ace39686b29d1b17dc390c72d0e421722745c7250dd13a2634a86758e6219d2743c6e91d0b1c9434c4b8d9d0a2e345d74e85894612ac5cb46dd8dba2b76399867093ab128c5da48718aaa16da3e4c5550f92148c2db47c98f921fde2aa85290b6d1f264ea8e870fee21c4326828f0f911fde2aa85bc8f930b943e48e150fea0c1c3e247c98fee0c1c3e449d59d0e17542e686410a522752438c86f10e2187a4eacadd13aa0c0c1838a3c95bb1934742833e93ab17842e689d5057e00e456e88710c3e0cfa56ec30b061a22b24eac9d515b93a1e2f085d50c9a1734743852305da190c6478149057e30941558add1542275618589d49d0f17542e6863f02961902421c843108201fa742c7f70fea187a741c4650cd7018433586ea9cfb39f43344e81871e04f425c846507fe39fe3748e7d8e4a1b7a34fc7250d3d059e0a5807e82cb059c00f8164971b129c5c6461f851e0a3403f44318b4209ca214c4290ba210c21a4c349068a109a08bc61f022d08d6118823503bd39ee26b8db28e031c743804e7986ee13e208bc11705a139de04881628cab15fc32a4e75873a01fa739c69b1ce319ac0304e6f8d321aee39286ba8d7f1bcc35f4e6d8b0216da39bc5a10b791c3e38785468cbf197c39b4e6b8c9a08e419482fc9cd308e42b24e67817e0f92732c3610791398e2e985e708551bbe3a086ee9cc3167c2db4e3f80c238fc16f433585a609e419a4455880e1024015444f88aa17642274e5f8b32186c191865a9cbb0ec41d7802a8d5b19443568e5b8c2e164c32d44f1898e13c2385c4cf0b460ddc31285008e13133c26981fa8cc7198c38485468d53151c12d870b0e721aa2378c7390de125862548960875b0eb41d5802a9cb3009c0b14e578dfe1d1272ac4d109a600aa36dc71d0db5124e24985870cb11cfe331873f0cb5394e2d787370e721c5a728c52f0e29393e2c6865a9c9b363c69f817919cd391e05f8239065e09ca356ce470e7d198633086ac8dff1cb437f4e4b845e09ec12d4dfb9bf6151a722ce4504b53926119829905e9391e3a087348d571c743554e458d561c743a34e4383f216940fe4e4185ba018471fc6bd0cd71c4c3354e3d868a0dea162c03b043207340f442bb8576174c1624e3b8096086c13181f89c7319fc71bc7330d2d03e606881ba81ef03e407b85e89c6b0a6c17c4e338bb6179c2264e318072051c03f4e2f89ea0e647124e2d839a079a715c04d068e0ea41bc4e2580963892714c04b043a01fa005c0f5022100060058001041e077a713c0f5028e0442712c1fd00520df2711c04d073201fa710cd9f0b56366270fc3331b15029e01b80a68d3b1ccc34e4e1b8096386a70ec219009607340fe4e1b83fa005c03f4e198096086c0ff46d38e621b4a70bc64b0b06180432a4e1585d60bb403f4e1388f612f25e6c49b179938462d383e88d831d043604e038532186c17a8e030cb5383e1b8802a9c1b02fc1394e0b8c9a0cac32a855105f1382614d82c289c313342704e0782ae0bd232bc64b0cad3816266836109cd380e3a186c38e721b0a700c64b0ca937fe2cc822f0cb637f62a387431bf71ce43854df9854207f2297c7410e7d14b6296807d0a5d) (q (ReplayFast.packedGroup 6 0x1bcc26d863103b23b524e2c5db057926f67be874693773dec2b5865106260c542f689b3138a26fc23d8f171376128c4de47178dea1c5a7a0cf410e893e1628584db1f0218c27c1c50b09b13e0637a87289eff141426c4f7d8dee16ba7bdcf79062a126c4de4f79893622ea7bbc56b0ca13cd62b585f50ca13cbe24d8a609d730d842174e2b8c9a3ae25e6ce510b591c0e5e68bda8d6b3a840f887030d6a0b4208fc025003e047c79a463b86fa0de47158f2e8c6f050c31d8637025203fe07f80fd0bd13dd604480dd014d0f46073810887970f442a783ca9ee70a8411e82fe9ee3041416d86858d7e1a120fac4eb03e93dbe0a1821d05dd3db634486a3023207cc0c0825501813dae279844306f93da6068802f0082039c333867f1ec53d9e2a88563079d3d96012802102d13d8e0bc81069ec303a40b6810687cf18f47ac857d0a650f861f083e69ebf01e42434f5d80e6121a7adc5cb0bb210aa7acc63d0a693d5e07d8e369ca715ac7294f55896e374a7a9c3870bb93d461078033008204c4738441d84560e7c31e85368823104420e85e88b931c042e44101820217a27a7c0e7020d3d3610c81f89e9711140944f498c7a0bba7a3c08b01513d1604180b501422b7433b4e0f8246383a7a1c22103d1394e72986509ceb00f473a4561871e12e406c85609e831bcc3184f3f8c16115421645398a72196a79ece9d09b13cee07681189e73021c05a4dcd871e0e246e64f37871e329a79aceb708a11c761ca871c9e671bcc3a24f318392077a345c67f0d153cbe2d185649e5b022c0b14f2b81ba02b2794c0fb024d2cf614a82ce96632cf41f68b309e4f182c2f44f258b4618941bb84f89e470e7c29b4f2183ba17dc26d4ab78c0a3802557caaf07da2ada75cc29b1d7238d208bc1f1022d3c7e72e85648e5711ac2fe84050c462a2422885e905da1caa78ec4711e2d3bae1d485a31dd5182630484e09e3715e43284f1986523c1a78bc6230bfd3c5618a8a268bff17fc17286429e2705040924f119cae3a82787c62509f53c3614d82fa9e1708fc17e4f098a0613ea783c2391c693c16362868102093c0e06c8e739ce606ea780c5ed1c913bfe0a2812a95cb3bfc572830516d53bfe189830d15493bf603b83629df70a6c15f4ef98b4e159277bc29b0bd13bd63a1865f0ca13bce2b885f30ca13bc611e8eef847e1152776c08d014d3bae1bb83de9dd30ca47614ee785ca1902152c02105493b9622c862e9dc7169427c4ee1880a109a76fc1831abd02de11d80b704e53b7609284529db7087c0fc40f781ee0acc088496d92da12a45864ed98a92153c1ef46c7869e1b1c0304ed7847209da76ac2d305793a562c18e949da702440604ed18cbe1ca2767cec90c7d3b3607d8ecb82860492764c22b0a613b1e2f785070c6108de1398275046e07f2762c14702213b0e11c82f8818f02440634eb59b3e366c3168d8c9d2b18042704e65875216142478e649d0316147324e4b850e0a0c03f4e498aee1942701c5850c0e0d8427047418b0e125432947399a1e063467e4733844207b2398c5f90c811cb611485308e5703f4092472581f6049222dc45b0c5d1c8e06f80c487c3155c1f0471d868a0df204ac04701291c6e06c8e808e270c747014711898e3ad2220c5d908811c3e0208e948cd3131c3344235806608d2383c5911c950c6e18d8e4889b3131426c410580620412276c4c709d9078601981e083bf00cc0ef4351806a0d421a7c035069d0d4e01a8352814700bc051409f805e027a050c02f0141046e020811a823b010408e411980820462084c031021102ce01f80b2816b00fc05a41f5808607d20f9c04303e5042e018810a820f00c40834369808a0da21b3c04506cd0dae022836a89df131c27746f58e721bd237dc7410df51c1638987068cf71c4c33d46e18e261b8236cc7130db11b5e39287048d1b1c9434646818e4a1a02364c7250dad1ad636486b48e1b1c7438746f78e3a1c6a379c72d0e551b4639686f68d8f1b1c36846ed8d8e1bb2371c6c70dc51a9637986a48d9b1ccc36640118e620042351c7310d45172639185c88a8f1c442a3466f8e1a151a030c66f00c119b633680608ccf199c03046658cca018226dc4c509b5137626284dc868f01341a34e37809238da37cc5ff0df13b062c08ca2890b192c24246558c961952721c04b1c853afe07080a69c7b013471e4e478b4e391a249c64b092538d63268e349c5b08647164e278072389a717c21f1c5d002e01c800a9d7b022c05341f9809607e20fdc04b03f507f602581fc8403012c100437d809a0df21bdc04d06f50de6026837883ff012c0ff41e78076079a6fcc04b1bf10c063268300815700dc05541d789a6075a1a5c4d10695044601c81108187011c06140c7808e031a280c4cf0a01049e024812682530124094412b809204aa062c0470189030602380c0815300dc05440ad806e02b2092c0490249138e26684e289cb133427244ff899e13fa27ec4cf09f913ee26784fa89f3133c27c41e5807607920f6c03b03d907a601d81e883d700ec0f54363807a0d8a17cc64d05f10bee32682fa85fb193417e42ff8c9a0bfa273c4cd09cd196632586588ca7192c329470980961c2232ec24b048e3362008c65d002102560608093012a159275dc4171bad3ae62ae823f047a17a475bc40b081a) (ReplayFast.packedGroup 6 0x1141a086c68e0b063c3824f61826a3d827eec10302d10236046808f0ac9001e01881c50d2e1a6433f85dd000e041a7edc4df06c53f661ed819301693efe10c8fbe9faf0f6405a4f6f80623dba7eac34109d60da27e9c1ad1da53f462488f7c9e53051479446d5911a129c448434f87020d041b3834f0d9a1b52135c57d1cc10986130826b0ac93f3e07482ad02093a1e0de8e8708bd3f3633686bf05b5078610281c903c13f2e202846b0bfa10b27e1c6d91ce200141b34fc1812609840614e25837a38e40834cc182f605c46604bf182fa05c45f84c2f887630ba37ac4db0dea1bf270ec32f02c530f662084b9187932567128c5d055e3062606c0cd1819324e155813702092b6e09680e702312b5e26684cf15ae2b6c2848ad898cb324c64a8389194d300e70e8c0318c93dee09e8135183d3dbe7388683020d3d2e06e808901811af6738862d0d7a0b7a7a1c085013d38be26684d31e852b8624a8362905b20b45704e2585560aa460b4e1d8422082c62d4c9387220e346494c7f98fe199a658c0d101b22fea3e8c7d1124531fe33f810a88970adc2254c6d994e12e46574c0b808600fc6054c4d8112030a10ac21518fe081c63a4215842a082c6364bdb983e12e460e4b8b8d1e046a498cc4f02da30f2494c4f51971249e2b48f7a89eb133426784f48cd7046c40e845e89eb13d433585090a16249a416c50515c501460a08050900319c40de47e58d2a1a2408c444b899a134c22547d1899a133c48f850712391f1e3a98bd70a162f6a3a9c5070a122f623a5c4d718991c16097811a8d0f007c088466b899a133c4978507125118de05c83e48a2b1d4c3aa807e89ef32c465584b918ad112601c844889eb1334267892b126a141449844e98956261a230c4af1715112e11181e8889303d40458e54884b01ec03c853088231634307865a86df128c24d8b4082132cfc24e8b4a809f01040278cfc80a719ac22f404f9826304402280431a42345408484f509ee0dbc027863f0c82111431b404f9822304c0218d15008a348408484f706de03fc02782b31a49013e20884d5009e010c68a8f6f1a36304460980451a42042427b836f01fe13d469484e900aa014c31685150e0a1bac22584610251104602780431a2a3dbc68d8c1118260114690810909ee0dbc07f84f51a520b1468884111a4a18b43e88fc1055a044467a4411808634546088c13008a348408484f706de03fc159436f808a34840218d15021213d469484f7009e304c60885d30bfa181c7b782c51a3634441b78d250822108468f87c719e904260218d15008a34846098c11021207f401281d5084a11247128128884b011469080431a2a04240fe80250566349470e8d11009e17f43038f6f1a360dbc69483990a650dbe30385fd105a18b468f87d1084a0ab467a42b3828a3d2a084c0431a2a387468880451a4201f403c81091a4a11141be8027025104260218d15043a346c10f8d2900f2013c22c862d0c8e1f441568cf500a303cc088404f808634540228d210226304c608860b0566014422284491a4a0a4c0ea829b009e07f410f821d1a52346c31687e5100221dc30d831d05a23a3c72d404f808a3484028860b088a013c6874051808634540228d2100a20dbc0a181451c4a346c69284f50c5a34a2028c2a7000e01441b7810f08c233d4373867f02110dbe1b7860b008634540228d21182630443a5446180a201540a28d0f1a4a12d423242b386de182c15380431a2a0114690800700a2304c6088629056633d408486870dda112c717874b02860514323444b808a34840288055086611142308d24856703cc0a081290c1611241598a8886df0dbc0228d21072e0e5403d860b085a1014204812886df01ec30580451a42304c60880f306de346c159844a86df0114690839700fa01ec03b860b06dd20b631684d710d91f1e15684d70f8d1d2e094802701fe13dc1be436f808634540228d21182630441b781fd004a0754225c44902510dbe69280431a2a011469080491826304427a84f71f8634a407f862d02521d2c1b7807e8893112422585e8809f01146908c111826112c07f84490bd210cc69284b500863454003804f00a20ddc27a8fc31a5220b43168d1b02863dbc09282a70566060467a81c302f61a5c33f8104905b013c028805508c620b474584af1f931a640e14e2580f601e47124fc7843a07f27e2c0f3028204a27e1c4f509ee18fa7e0c141028633d41568d1a9f7f07340f24fbd8c061d027ddc21b045213fa7dcc2a1047a0be276dc5011db613e27dbc4e7044a13827c1c14900153de62f78f82917703841e643558b020d541e648b99ef222e425188ba9ef33de445e8fb588ce13027d9c61b0cb53ec63128e2a9f5f133c3128f269f5b10b41e2842a9f5715fc55b4f27880a3c9a2e0c61f0b7f17042a485be9f5317e432a4ed18ca23b443174fa786ee3c947cd84570a0238dc10f802503f13e961b283de9f47050c0954fa18df61cd27cfc73d0dee16b27cec45908a13e6e1bb862508993a5e2ee8e969f33142c3174f978c063802702c6071c093e567c0862e9f2718c437987189f23145c2ce85b69f1f11cc2604f8d85a60cf27c5c22503d93e262c6856d07ea16b27c3c5031c053dee2c6860f0a163dea7bec6030cad3dee5e6865a9ddf179c7b98eef05fd3b563a387450b9a))) (q (ReplayFast.packedGroup 6 0x3d3e2cc8f4e968b2d442518b44a0af0cb482b43358b160cd259ec2d516790c6e0aa831aa14315b42818509214213841f7834d2025433e0aa8994a16f12a44af509792ee12a45a5508b8b3e098239fc625212d14fe2ce908a8a7742dc29d853f0e7e1942825c50b209543361138e30a19701cc14850c986e20d2a863cf1914ed43161918b8ea187128c50c50c1957a128c56341c18a12185437f86f309de0b1c31841bf817e430202bc1bf00ae070285fc73d0e761c0437990bea1830ddc1f050bfa0ee0b1c277423784da087c11b508b8afa422a85ec58d1f853e562858f951ef12ade71a8551156d34ae11883a31a5542ee10f81fea17307c427750b78e3e1c843a1873b0a7142d628484eca167133c2968cb8a1630c9c32d50af860a0c244e950ad84f626f232cc57f0cb141fe1d3907ea15702fc0db50a99d0a0472853c1d904a542962be84e08a7314e432850a38a0e1c42850c9011e4a247a278c59309e1427e251898ca13b142c5eb43358a1241dc19a85ae95a3086c1484ab5955a2b441f78ab4a13700ec01c82c29f3b044c7ce50478282411a84cc3770c4a168c76d509786ee3b6a2cac4c70b2a07c43544ba7895a2e9a84ac59f0b75424e05f8ea6971f166432d44e988c212b4274446188c2263239fc73f0e69261e4c384af09522e3a061c1b7036602440614e69958e129c55a4987932a129c4c345a18b4239a2848c4a7167109861308ec0a11f129c410508d9b3a351c0bc8ceea117145c2dd4d538b02354a844c3a90799421e01e803b09cd040e1c98102a10b16141e6508387221772840c32f20ad41fe2cd870ca0fb1a7c3398f42a0f7012c0268500a0db162c83650799d961142400c1f10e0d07ee0e681fa89df162c284861109dd021604280d102de200283bc5090c2218c264cc6fb0b5d1c5601380291931194e3298714a0eb00a41ad9054a0e7169c1ef5071820205a238bc7170b5941be35586f704b616bc0f78f08876f0edc2d84d5387520f3a6a8c0e1015134ae2bd870c9a0f34340d18d5299f333e46a881a31a0d33e60c7819319f133ce69581a319e541b628485ae878f26ac4b881f112ad0f061e083c70ac93e162b48f84a0d70e9424650698752399a833c0e1015941961ce8536a0c716442d74e5980463962830c32f1e0d417e03086e307f51bee37d8714a0bb012402381b6a0b70a8481e8300a0b33edc29a84e0a0af02fc0da505589ce3edc0f24e678b4e399a829c239065e0c02828c08b0155413e3318714a09b36bc1278ce6938b172c4e2504b8b9a1bdc26d82470b5d41260a18126817302e41f0504781e6049a2a0c5410cb541162b885f309b5410e81e8f729e83142c7a08410937b16342b484110a1626f2820c5071d4140fe2fb850b1fbd40f6010802502c53e4e7c985aea07315d42fb850b1fbe3e047904f338a163cca37ac5690a0a1bd48194f3386463f7c7998410a0671414750502f865a0cea7efc2d50c2a18c2003c135000d3f0e2b590389ebb06447ae4e25826a38927b8c3811fbd3da60228fc28ac304dc7b8436f827a1582084c36f0211047e036811e9e2704bc7b446b581e63c4a30ec61d0d693ece2c68fb2a057050c8175023845240aa802c39320450ab609b82ac9f9f04dc7e74ffd819e40127ebc0cf1fad3f660678fd89fab0e347ea4f63826a3d8a7a2c0cb1e8907d610581f487cf0e7c1f34f5984563d62763c6111d8d3f6e0a290329e9308947fe41e9844a07a279fc10d1e7d3cc61158f4887570e747ed4205840a3cc21aac3ab06a93de62b48f789ed70e7c7b54f918afa3e427e0c22103cd1c4630b87108e1f04b438746698c2e19a2626c0df1f81013e01f804e8a9b037462644858a9a121271ec3951c7938b601d8e2ca077169c05f82769bfb131c6fe8e5aa0733bd47d9501b853e406a0b3c22702cd40de11081e4a06b08a429b5033888e04a2818c38f01b61992272c60709c93ff61ce8ffca05f0bbc3118128a05b010409985dc8c13079430481e6a05716d414850298b3e16ec813c54f07c907a626f81e8a04b04fc2ee5023827e18b4232502181c23af280fc0df1da540762ac856307d119c633880f8855b0ab4085501b853a00aa80cc02903cd3d360e68f4ca02f167c1d485810ac93bde3268ef684c316041d48ea704c2405606f8094a0270e8c1de45d18ba217643214441889e188c220844c9ebb03347e4427580ee3d72136c2750ab209b2808c59104b9194e263858b0cc5181671a86050aa2194a807c51b0c8d403618588ea89bb1cf42e684dc9eff15a47bf4431851210c21e4c581045239d41e44f4f84661c4a231c12d1e9d040e73886eb08c504060818100a017020c8054e058b0a3812805c0cb01413fce1a08ff2a01300d41c48e70900320040505007872e01fa802c0871fad1d4e3a98702a007011474b50019ce21a6c0de4fff854e0b6a79fc01f003a00540128f3e9ffb137c2994f4982963d227fdc39906f93fe61e280a88fcb1f940dd4105820a38e40dd4ff781aa0eec0504ff5810a02827f9c38306cd0b7608c82dd1fe31afc3484fef8106032c05a4fed837639bc16e4feb8d2e07127f4c0fb02513ca60d48f289fcf08947114fe581e60aca7a9c0451ea50ae600a801d00fd006e009801b00fd0ac615c82b10bd13f8e1c183d707f51a16342810a9fc3188c310837c9fbf) (q (ReplayFast.packedGroup 6 0x2cec2cf81b90cc61d0c32d8e5f0632299c05f8289046e40a2331c27116ce197c7798b5f0cc62d942f68f1b13f5198e303862308d63ac2138cb4f1fa209c22c4cb6316ce15ac2c445c792f212a45a745898b120c645b18b670372171c55185f50cc5171e2c4831916c62d9c0dc85c70cc73f0c57845c796ce17b478e8b648b132d9c2c48a670b8e17b42fa8b651e3a2a8a2e3c1b90ff21fec32887350dde2d3c2538b3b017e169c8349057036e2cbc0a78121074a12342e38663045a09cc725859786da0f822c4cb670b122d9478e8aa30bea194439a852f0b2d16262c485979cbe2bc22c4c5ed1de9074e202846b08a106e60dc858d16c506e60dc859914cd06e60dc8f6503a509c624d8b5683a7074c0fe8597167602fc2c483e50ac60a2413841d38b2e2cec2c481d291832d5c24d8b4e83a70a1405f83e52052158c10f82708373165c59d85890ff21fec05f8289065a09cc13681b903a608ec707901c917b020c059412b8256049431180fe86030a8c18048b18156414411f82fe913f08e477c489da08a3a74779400382b2000c029480b874a1c323b7c4cd2165168632685a08ed7161483a475b847a416a08fc065023d13c630b84f08e9f160484445758aea3c82389c39f1eb11bc6711807f008e0f82361c5ef1da91b0628b8e028187030c06f81b68d431524700466b860e227a2e2c221067d02360468ebe8a8b053c82b45418b06421a29ec0bf1c2114ee1a685031d2914e686985be8637189487242f586362f8a11ac34506c5004611a801105ea126c86844e187e216c2265c3f50ada16c2264c58d0b5912260688e72866b126c48d431b89362f4a17ac30b061a22a424d801085b3126c48b42338e521c9c32f852f0a7108c63038e0306c2140c772842682b7167c78f4011802208d40ad8a35061224920adc01109c10566099866a82ab182c213842b06be43d2008c31d0466122429d831d046610443a186c30e8e163411a829902aa22d4118856f05b21c4c703892d02b60564008870d074a0e9c47d8e651209004611a876b0ede1324265801082ab0c7420887430d8608d414c8309063610443a186c302aa0bd42a2853d0de21d1437987470dee3a4424684a30802171450f84a908ce3e6c4a68a3f065a0cd229dc31d04661504244c5ed21790046008869500ae3152119c48904660c34245c30b11611226119848b0912138618684c3861622aa244c2990c2a0c742f68489061a0c2c30a874d0e9e229424785810e6e227486287450de6130c22c847908fa18bc30f90d6891708cc186830b115108ce11a823317c608d45e989371486055411887130946164c2cb8bb917d243ac5d14233846a15041198925046a28d40aa8f4f150e08c438984a30952164c2cb8bb5134e2f7c0df8b9c8467150411a848b0a8208d418e8615053208c4119853b0e8e1d0c38086c30612381c44d902f09c2230435090f311f63e1c75046a1861208c418e83a50af634ac6fe890521de24ca245c8b502aa3d3c4e3902f09522532119c235063a0a641188233205e122c3a186c30612381c44d448b863a396c25384a30952264c4c490eb135508ce1198309118108ce30a8299218a3d3c18487470e8a24b426285ef0aea1c8424582328a7715f432d8e5b0b2e1384144853a8a8308d4868453b8a7e328c5cf44e194ea43bc3ee44899c9214ec24487350a5e1b042a042d98bde0c7420887470b1a15bc82542338b3208cc386423589c2126c11a84e1063a43ec20887450de63f447de86150eba1d6c47b82d91f32247216cc4e11f7a3f4411a88f7074a43ec2b6831d08221d0c36187470dee1b6c2c686030532160c2518909214216b42d783ef12020b6445545438be23f7a16cc58d046209ec7038dfd117a224c0df891e846b138418e90fb08221d0c3a286f30e8e17342c686150532055424d83090e2614f42a18305101617bc7a0850b124e2aa438f82d905ae136c1c78403046a117c37686a090173f4470b8a2c89c30c7487d84110e8e1bdc36d858d1fa2180c7de880b122223d42b683f50b5a249c2818509122624542c184e1069a404c47f8f25093a241a405c31d21f610443a385cd1f7a43f470b8b79124e3de41fa8035101643e25bcd0fd063a43ec20887470dee16347de8b790ada0fd42d685030a122f1c24f90f6a1fb0c247e88a20a1f73f44301865521f643f424d8920a1fb43ec7e886030caa126c1848a30a1f7180c32a89170612289a87cc31d08221d1c2e687450c2a0a6426285ef137a3d044938f790e42036c16c82d707f20d0c36350f797223c9424e8ba89f3317bc7a089271552128c16c82d707e60fdc0294aa98bde3e62466c3f5155110be18488cc87370e6c21743e784560f9a87ac10f00fd34ae2cb8d2b098a131c49690f39f2224ca18dca2b0636271a25dc4670975275e87989d7060a22c2879c3030612233a878c6030ca909c62d38270975f12b45d750ef8a2e09aa875c40521d509c605f8270a1db15fc65150eb88ce3e6a874c3f5124d439e7928a24a1cb0ddc22b50e38b3e39b2870c57f0b71437e798833c91fb23f425184ab11fd23f648384a711f929d62cc8a74a1bb0cfc86dc07500e60bba86cc17719a929d62cb8a748a83150417a50d78a0616fa86ac33f1c760ce227ec59d09f9434e7c784c108de187a817c289205d434651583091235) (ReplayFast.packedGroup 6 0x325c65a842310d20ab400385d70b9e191462b8c1718b621b465a8c970846315c3168ca5183e2ff406c8e0f10e6199c61e867f1ec118b665a8c970846315c316887709722f6c5fd83c51c1e3cac4988c3d181a2e1e0748f6e90ef32d464b842318ae21cc1d880d9181a123c7958bfa90d3175c2e786450aa613342a584cf00622e1c60f8bb50c5a16ec434486d992e32d415680070bae173c3228553099a152c267803f18ba18b443688770b6e34aa62ecbfd1d22303a439ccb518ae325c33380610cfe1bb48028c1f17fa3d847078c40855b13342698203055a085c10881e718b90ab610184cf09a6322c10481fd18e9001e27b8c5701a2325c65a8c5b055a1f44211800718411f4662b8c9702f2108c61042ad996a315c64b82ad0fa205e42118c188fa3325c65a82ad09ee315c068802f0bae173c3228c1718b61f448018c84855b13dc62b85d70b9e191460b8c97196a316c15688730846307a439cc5701a200bc64b84cd09a218b41d88e5508463a0c0228c1a855b13dc62b80d1005e175c2e78645182e325c65a8c5b02f21f44156862d0ed23a5a156c2ad19391f4626684d1072a0d8c24787d0855b085c62b817901a200bc26684d3008a199c33f810b055a0a9c0f58c6290d321cc695886897eb2fd42258bf69c0f01247034e7f871e0fec73f845e8e37133426789a50a6218a42d4871a98e306147fe4c2f808a010c6384c17827a04ec6444c0d81b230325c3c0310066305a5c2ccaf185e327a56bc4cd099e2e145c3850b1701235e46b801111cd20b62678ad7105a34ac2858ade9d230f147954e31845638c25e1c4cd09a20e745e1482d899e20b456b47c78f8e0ec272ac395178513d672a84f48eab32543aa4e8f87a6127c4c34e6f8aa6156c1f24e57870a40925dbccb9176e32aa72ac5530a9616da715c6430aa613342a584cf0a5a2f8c2de4b9d8be62e72615ce2b086a10dc6154e2b993a10f46164e0f899a134404583c51dfa3fe25d1c04901f62e8a26ec4dd109d1f1e26684cf0f8d381e0798e5498df011c6374ba389a6134401b8ba28e13086c13287089bfb020c04f4df784ce3f4a6f9c1a91da537be0448ebe9b7b093c1024d2b8a0e14141ae42d19d1e0b4263cc2d513fd31ce023804b04ed2ece2eb84cd099e173c5d9864098df00e426984d1012203d40154c618d2a06ea62fc4cd09a6173c7e082bc97a307c45e84c5b98b60e4c1c88ca498b73cdc6574c55994e13ac6394bed97da32e226ec5710be613747794c4b899e134c7e34bed98f213ac650474b8e96314a5f4c0e10036029a5f3c38f07fd2f961cf8be3845226925f0cc6117ea0eec62f4bdf8aa6152c2de4bdd8bae173c3214bd198b6135c6374bc3891e0d8a3a5c74b18952ede2d58c82976b13342698fc09767190c1cf872c97630e7c2984ba18c16426c7154b9b9b3a12dc6f94b7f9b3a37dc25c8df296d3374c6d9824919d52d962a4902696b73004611817918ad2d3e3b6830f0fa52c7e18883150a292c66235863e95c715dc2f685091f3e3922295c5290a5601fa569cd2307ba37ba460c5ed11812a2e2cf804d008e0ea41f14397872e0f7a520c03b1fcd0de61cb82b3088a009c1bc4a33946612742518bc094672ec424d8baa905301240268456904f20a4413802a935b094404f496f809a401a4aac0e11ecd24d649a83250646255249aca5b064e25ba43ec49b0942266a43dc1ab1ead0d761ae89ad09522f421aec93514820d741848b6886bb0d74197823917a221f443d8e6b1d863ee40ae815f094e00ac5d083af1c8e169c05f903b07d20a0c1b98df886bb0d745f6832b06720cec55b8a32950b089c1484a33844e436c148435d97a228cc2f985f5094e2f9c5718ba1053621f443d832b1c6a0bec7dc8563047e3bc40ae84a300562edc1b8835d069528ce5458b1f1cbe1d0c32f8f1b1481248e0608ed31e15165672d8e570e210ec6491859516b60c2451940bd876202f41f449a5899e1334299485f969e1cd242ec31d1f65195611281e68b2b2ed42ca8a3305f60a6c5ef459597862f8c519885f10ba12a425384a3134a2e6c5d9815d12462f947de8b7f0af60e943018405163219541958be11f720c3c72e8ad316ca418471a8bdd150a08b413d859497cb248c519831517c92f8e5f18a8506462c625f1c31914663c1c5efcad3061e248a5dac32b134a12a45e14ba3811600aa4b9c60b0536426c7d8496792e600444b34b9f92ea00444b44613896618ba22dc61308b509060e78240973b15c479e8ef296f30cac19c4b679b9e135c6d34b658b460ddc18d81a907d12d8e1b28b5f8a0e19a2163c73d0e761c0437990a3058e3b1a5abcaff00222cda5a7c52f1cbd2d0e0f88dbc967716648584b2f8b3e0f7a590cb5500222c42578cb6b00222c82577c3270646221a551c2890b7d2a1e09d81c51cde0b6a53ac30913dd299e00888e2947f00444b849fb92f63c644ab49c78936246245fc8bf1cbe23824cbc27904e525e613d9010820b03a409a8104925b168c7d345658b6a1592482c4a1132d23ee1918aee91eb004458448c18c2215ac2848ed08ff715ac2778fa10ca11fe64ab827b1299198e474801111b1171e23d85898bfa190a138c3df046f0e5c1be416b81f602440b541b98b8e2d3c0dc84a3168506e60dc84a7169d06e613881b90b1223020dccaf10c36)))) (q (q (ReplayFast.packedGroup 6 0x20841218e4909461cd4419852f080a3e6c42b8e5b058e1f7a121c039007a128c43188330c061f22051c60b0c061f4a016c281003200dc01d803d005a0ec443588170c0e139c3bd856706ba090c3d5402d8502006401b802d007600f430780a30e92214440685410c0e139c3bd88630a9e216c2f6879f0b1a394c78d827904fa09fc39d8b690de60fbc1f9862f0c62208409f8053095a399c3be40a38c1e0a0400c8037007600f405185410c0e139c3bd8567077220643ca88150bda3c6c2c68e530e7609e4379861316d10ee601b803b007a16e422d887f048716341fa8ceb1b6637b465485ad0772090c827445b8c1e00e401e85ed1e021cec379862f08b6116421684050d63126c41845b98f5a1ea4780858d07ea3e7a051c281003201bc03888110b72028c29986b121e221ba358c60f00da00542f68f010e761bcc317845b093e116441b8825080a18941bb81bf1db916e6408806f00e214dc3e8886685030064036803b007a01bc28184e51022214443580a310ce0fd43f080110fea3c643e282ef05aa3782051c03d00761394428886b0512127c41284a10fc21dfc0088e470fe90066051820d0a0600ec70286b1003216e401d8e050d5d006628180150026005c00c82810a16129c41385b98b0216e2358c20d0a0600ec7028037007a1d3c35784a30d6220dc4338f250a122192358c5030a16141c41c8f250e051abe424850b1081028e0518037007a1d3c3434281894e2092051c0a3041b0ec424d884a814700ec03780711c0a14dc051885b09362122051c03b1b7200e46a4803719e23ef43fb858d0c1e0ecc12a85ed055e3ddc729873b0492034c10682810de61ac435786310d3e2b7400080a28fa30fd46fa477b807600f4303857d09cd1de62628e8c8eef066c67b4775817e407481d471d849e1e2238dc7f50a82200a384c7e10a821f9a372c7e70fa60b5444046df900e128c40446878d0e20fc24f881e8d0f126c847462d807200f423384288c0312a423245418c021502315c4710bf241e432144f58eea129c3bd44658ef2128c3bb443b81be2b421cac0df052108d61ca8234887305741519052886b01d403c8687014d108606790088827060c09787e487f73a140dd436b882610842f4436994ce24e2156c2ad1f6a239c25188e8855b23ac10ac49b11d1050e002834d0bc6173c21640d7996203346088def01ad049e0d78267018103961a0836681af035c6414005992e001420b8cb480c3042c33f8fea800b315c64b84cd09a232d4002839d06c6108c1d983c500c208a409380e50e36307c0bc8bfc824f325c65a8005073a133427b84d115c22f0c281812680c3325c002839d099a133c0308bdf1d91049e48e8b9d1249018664b8005073a0182072cbfb02f23072030c5d70b9e38aa003c4cd09a608547e08c02800b00141018007099a134c0f380608153037c6fb40619896300a002cc97196a108c0028c1f18ae3dec003806106d2325c65a8ca501b2316c3728c410152383c5fe40a9800a315c62d8f7b183e329406c800700c20da401886670cfe32bc64e8f530d3213dc0bc8f131ec606f461680e503023b2a030c4f718ae325c65a8005194a036400382d318b6133426784d11c7a0e541e983630846123c1d983c51ef6307c1fd8bfd06d605e436f875d0bb9001627b8007192e32d462d82ad06d2050c62b813d05a600141d9842300c202a41b58053024e10d460d412786d204f4169836b1d06014c0938179086a2fe2093c62909e902a665a8c9718b6001c15684d1099a00141d9842300c218b41b1807b00ee0da40a18c57027a0b4c2a9855b1c1e3cac05483e3003e020421c80310dca17740298c3b180e19e4219843b1fae309c0c08126887304f42668c1b182a30141ec8c710cf219f474585dd0dc6117c232803310460ff421c862b1f0918b61b48c57027a1c2460e803100a5018662b8c0d1e5632c2002cc97196a315c3168cb5192e316c0a182ad000a018438e842318351c7621183d71839018665a8c9718b6001c0a182ad06d2315c09e803100c2177437186990e3a30041e280531d061c2431483ff0b52142456b471d98ae05e40e2464582de3fd21b5c031006600bc5fa8bee86d3312c617400598ae04f4266836b0c8a1c241fd86df1d16119465086c91ea600141b48507109e123c4074709886a326a372c16d170d191664b8c570c5b03246068cb101123fe21b5c13d08be1b94369862d01b2035c6068c9b18fa0dac3848c548c5b117c3758e7f1ed2326a156cc97196a315c26684cf09a238f41ca871d07a60d8c219842307660f1424784f7196204f422f8e7f0dda2fec60e802f02f21d74030414398ae04f464b84cd099e13446538c6d01b2050c71e83950e3a0f4c1b18433076639fa0a1cc57027a325c65a8c6d055a2ffc3e88ca701b2316c64f8045005e177434c81bd0302199c33f80070846014c6108433170a3d8c0a180e5024d0ab664f804518ae325c65a8ca701b231b409e8c5b084630840188644800f325c65a8c5b18ae13342688c17055a001c3168caf194e2ffc63680d908460f14610836300620e5464f80450c8b014c3338b850cfe2e8c7b08c448c5b325c65a82ad000e315c60b8c5b099a1344211862d1912321c5fb8c19097203641e2803106c60e54642804500a6199c21d867f18523d845d18c388c5b) (q (ReplayFast.packedGroup 6 0xb6035801300de0a442a08039006e219c3d0827b1a7233843b081791b15006600a845b0a82005c201801300da01ac01b803b00de18a401682ef0522006443387a10f8a09ec16a8da3049e337200cc017080617bc00c807104f63ccc3c4407180de01b431482ef006e00ec3e687a903ba0b541258cd6803301ac00b801300de0a442018e5f0e8a1bcc036862905de0c8c30789bd0f9a1ea416a8018805b116c05184030b320054307806f002e01c42a086290a6e00b40358013052209fc3848037007617bc2b4850b1b4a3e4c66f82a90e3909fe00b87e2805b005c3f1827f0805005600b84030b32028c01c803b07720aec16980150c1e00b43f187090f1a17bc2b4850b04f63e4a016c0170806028c19180110ffa1e44856871a802b0ee400a87ab005a1ffa22dc46508b6005c009806b007601bc1488da688cb028c00b887f08ca100a22dc0a3002e21fc201845b08cb09ec3d6445b814600dc22d8ce1049e1eb222dc06b002e004c0378290802f005c22d80b1806e00ec32e4017802e11947d48fab00da01bc24682ef0161123601c803b05520aac69a40b1807200ec6d682af1a79005e2328fa91f561504201845b045e16640098037002e00ec3e287cf091a1ee43db8e5f06461d1c82686ab0e020cac12e90410ee202c43e584ad0f76167439f87bc891b11947d5845b00da01ac037807106121452232c0a3007200ec23287d30c160aec70487e705ca200c008888088cb028c22d82a7169d00662f7803b0032368c26b863088b7028c87887ac8807100c3058013007200ec70487b10f66004400a87b48807004c3d780130f0e004c18787508797004c201878684ff09ec3c640a384fe0f2c05187888807397c3c643cb84fe01b4035806f00e22c7a13fc3b904fe0c2c18a875684ff00e401d82bb0f1a0b9413f43b9807200ec163c60b1c1109fe305803900761eac0088e090f2109f62c683251f85090e3058ee6841b16342d74015807200ec6474013802a01b40358039007a01bc038820d1f96004c2a088370946210a009c03d002a00e47e582c70026005401e80391f961e6c251879c802700f400a80391f960c5418582430c92179c0098756841b083413e827e8503188428d863e84fb005401c803d1f963a7c2488ef3058d083613f820d05a6005401c803d0c9217642e3420d802a00e401e8fcb041a09fc74f8649091e124420085e70e6a005436f827d0502128c426875906261be43df42818dde20c441e83a5091a0c2c0a790530fd509f62328601095a20c2121c24304f909fe1218015007a00e47e5827d8d6220ca121c49d094620fa106c015007a00e47e5820d0fb2128c3ed420d8e6a14bc39d86b3002a186c106831d10ba0a6472d82cd03de1ea443887a6841b1e4430d8015007a00e47e5873b098a3c643cd8789052a17dc39084030f39028e189874c805b0c243b34019806e00ec01e8da919c609246e3401584fa006400a80a30c0e090c43781dd0c1600b43b6809d00da00dc01d806f05de1b9466b4015802a09f400c860b06220c2c3dc40158032174c7744013847200540098ec31c3a0bfa00cc243041a0f2c13f87d30be2090c1e5820d04fe1f4c00c884d050220f420183b90c1e01b403787e70dca0bbc2a182950e52323438f43cb8772006413e820d005a0f2c18887bf06163c643f743cb8bda0a043078039007a129c72484a30e761cd440d86f30dde18bc22c842d080241ac2a2860087730064140820d007600f428184e507722a8c35743b98a06128c41b850b154620e2163c84d094620f2140c039007a1014233842c84fb1e7413e828900321dec0378071094e1e64251879b0b7e43ac299427d803200ec01e806f00e209f427285350f3a129c251879921d61e6a13ec79d00de01c429b87a90f42128c3cd8039007a0064016820d048609f422c8405085a182c285806d00de0bbc3d6878d0f12227416a82af1a7509f6285858d0ae617bc307803715523e54251872f0e521bdc32f85ad1c920eec41e846719d9090e7e88018841b00b400c8039007a0834248884b11020e9425385771056128c41d840508ce43ac21688750b9617ac26385930d5a1134724831906ca1cf4380870d09e208b425481ef20761e02106c0190c5a20ec251884a805b006401b803d005a083440b402d803200ec01e806f00e200b4121881109ca1dec29a88090946129c40390eb1009090e01b803d041900b600c8037007a00b4106c48f079500b601684670dbd00b62f78039007a10a424888091032128c2b88651100e129c39e8405100a1c0421690eb0b96204c5b1844c803300b400c87d6805b083401684d504860a04281827d21c21aba13ec02d041a0a042838503048609f41638019092d0b1e0368039007a01c421484871e4a211a13ec02d04fa0b1c106827d093e1f5478c80110fd10b1e036803b00de0b1c1dc87ad105e07741f682ef0dca36aa1dcc49f06221e62163c49f0f750a06121820d005a1e743ed80110fde3c643df85751f02150a13fc7e700223c64401427d907e090e343806d00e200b4106849b0486121c20284590ae617bc307827d0c5e1cbc39487270b9a1c0432f852f09b63924431860304fe215c26786250fbe00443cf87f303ba3bdc3e1427f9cb619a438884a906320d940f787750ef909f628185071e4a215a121c5ef094e) (ReplayFast.packedGroup 6 0xcac17b89411b02060c6cd424786720cac2508940822f045c3b187670eda1d1435987470d561734153871b03722bec30d8e17048e2e04194832b0aea29c44bf850304f608bc39890111c3e0b4c0c582ce8e371d8c3b687470d56173415386f90e36385c57c8801048e0ca4537471b8ec61d143598b2b15ce127438d8b26822f1d9c3b68623022e2cac24e8b26822f188c2ed87630e8a1acc3a385cd0e3e3ba470b87710df2045c57c477196ee128c5bd476d9f520c3c47c47678ec61d1435987470b9a3ea42fc86211c2e1d9c5c185751c022bf428185490e6213ec16981ef05991d9e2b786210ec61d1c15385f90ece2cb42c68e01048e15241948a6f04f608bc83747678c421d8c3a286b30e8e1aac2e682a70bf207742ba85031c021cc42a482d305d613ec0f681ef0e0e0b345738a55065236ba166c61b0599045e5ba897d022e29ba3b1c7630ece186c24d8af48ecf1d8c7d48e4f09362df23b1c763061e23da3b1ca050936280a3b0d0c314411d6624e849b142d13a627484a1093e12744c147578936129c50842b9930e3a3c24d84a11309006e00d82b902d1124624d88d8880727d425189f287730c7c18e89b484c309841dc908a850b100c4fc828506561d5c4a4440393ce1d640088a3b0922100a3abc4a91445079e14e81e6880722b41868a3c850b0a143ab847b14590a163ac8a2314763f4451e8285140e123c25184bb14350a162f689e70f4615dc2538e491426128c201873b143627048758a370d5a12a40e08949050a28e2248c4911c251d6651687578936288a37cc5050ae90bee0f382e10b890576151815d05f518ce1958ab68c6303d40b144db8bde1b4437984db0c62076416982bc86af0b5430a863284e73b6c27d8235083a10b2025c5f91c02154417c82a30bce0bf47dc854904e6057c025826f04ee011c01583390e223b141ab847f0859012e2fc8e010aa20be42ed804b0df21d5c6fc46f98df21c4419d42738bf238042a885491d4a058c048827304ee0a0c38886f903f91d4631085cd0d5615d478487510eaf087410f86408ea307bc0fc870706323ee23a6c23508591c5e69587171efd0dc62a8832b05fa057c17c82a31f7238d42a78549061e126c3e0802b093e12745598abb06e20f7a3a4c22504560b021cdc39b08551cfe235846707611ce618e832314911cbe526832315251ca615e829d03f11c9e0738c928e430b240e18e8502310ede2b686f7076e1c3238fc5f91c1504760c682c902391c76076843704fd1c6e30d862308d62a2420282d3059e044c22842199c2e17e432582e50bfe1cc4207841b043217a2388c287065e0ce2384caa5061e23ba37cc6210a423a8a10cc2bb053a19520fdc21903f51bc6301842c8ddf09ec83146e9822200940f2434b88aa0d2a372c2cb0825058604581608a470384148447b88f61302135c52304d51b7e2be8e61194614947c786128db311c426046c38c7a0cfa358c8450d6221e47e8849b10a91ac63b183150f491abe15585608027004c703452b802614aa343c01312dd14e600985388b83004c2e041558026055233dc0130de1056e009815a8cd3004c869465d8026406a0b3c01302cd19160098ef08c5b004c777461f8026392a241c0130905184e009861e8c03004c72e43ad80260eb222ac01308a917ae0098e288057004c015407f802601fa145c64d02c90a162cf80711cce02fc2b1827304ee39f4142828b06da386c09081b683431ce40d081911aa904660988118806f0e3c01b41178642045a209c0ed082517560228e568b8f0a6c5d045b98c9a227a210c03f084110ee2f687fa86cf03a41b340e587020392093c0df024d0996132843a8b0f102c8644545819622f22a0c60b1df514f63058ef6857b182c15e42c38c160b0a15fc60b057d145630586c289e3189449644e58bde3e52246c0351ee111967ec84b71d12074222dc1a3025a039c21e800d171500de2598036848f3f441238e1708ae116c54e849b153d116e0ee8daf03da088c19bc221066d115e550830f11d9091e70b8fb903d636bc82682471b96408417d82fd0ba6154470041a788ae363c0d38d0e88af06540c98d1c8807217c72443e3830a33ea1e5c1831ad101be202846b00dd0ee687183a90b3e134426780051ff60d341f18f750e9d098600990e31d8208a42cf83a91d4e0f7c13080df0732388c2e785e30bae269423b8ea908a10d9e0ba8c928583182c160432f8026385213fc1830235003633d86d9016a00341b341d1832606f20b9c0d101b233aa09cc4050c461ba205ec64d05363eba058c07700ea14d2051c0bf0b4e0cbc76b40718026169c31283770a0214f405e81f71cba3adc091845680df17f4215406d81a21912035c40902c5009e31185fd1631008e011802702d100f60d58ecc80770fd41f78b388073004c03f81670452190201bc139086e068c22f881d0e1d00b600980490ba900660b98fce802f182c19982bb057e08840e881e6802b419c19d40138076116c00c806d0f5617e42018017002a00b43d48569002601ac2cc8039006e00f41578e01198635042c384d70f2a0f2c1dd8bcc807701b401c8037007634d466c817f0e9901b6058801280d71f3413d87888027005c00a806b002601bc1488037007601b43c48da7049e3382036c06b002e004c0378291007200ec6d382af1a71))) (q (ReplayFast.packedGroup 6 0x62c68143438eb21d8217ec07b02220e6a179c9090946244214bc5d10859055e25c8d7e822f0a5c08b415381be01fa0a8c1511126433c4bb415182a223ac0a98b4a82a305440ab891085d736346f184b91bc10b3e26f8f8a854b279414ac49b13c5045e14a8aec81b712dc6a2406b893622a200ace17022e0a9400a806b061e244a035c015022e0c3c00a811703ba17dc152806b0bf238042a48fa9122e0c0c4748e6b1172236437a8e5f122a1d443a34015854a3ea45138e17050a036c00a85f91c02159c7e88a2107ea127424f8a17141e278c30d8e4f0e8e1bdc26485030a0a439a152c06b0bf238042a882a505fa0bfc19585db0bce0a8c167849b0952128c4a3862b12850b3e15284a9093617e4700855100d60bf419581171fa20c3c44942a5854a0b3c08b8fd1061e126c47542cf8606045a152c4a30936385c2fc8fa91fa21d5c50c813908d604ac5444117822e0a944e881170936128c4e986d9139d0a9608b82a51fa22b1c46482cf06122a72167c117054a01ac2fc8e010aa20bf419584a112b90a9608b8fd1054a126c4658309153d0a967e8806b022e17e4700855105fa0cac24d90b6820307b47c582eb0c8d036e08b80150bf21d0406d84251555036e08b80150bf21d047e880db09362ab2035cfd10202045c2fc865700d6106c70b8741059d04062fc8e010a920dc40358657022e153c2a5864b1fa2100420e846b081e3a4c12c82f302020f941a1833702ce0ce2080c32b035a008c1f48fe102020a942f444259fa2036a20eca21061e2442152c32b05490dc620e806b093a126c2fc84b11c0211ac4838a1706120dc4084441d89b211ac035436d820217a4152c2a502d10d0e1f281fd81be0cea095c62306ee0db4767406b822e07f4713806b02550cde0d6833a80d717e4700854f0a92385c3a083df07ca08d4048842d0bce01ac38f8fdc85e7153c2a48047009a0fa2167c2731f9608d409c4273a182126c24e8aba84b3136412c8ba713290966254909e82573f4409585f90e82380470b811703fa389c00a855117121c6c0d582191cd2096417c85e70e9a38ca12cc2590eae129c1818b3884b328841818b4a84330fe46c7412b8bf238040fe82ed0a96192c095871a83fb3ea42fc86430c42191c0fe81171c2e109400585d104e507f67d48e170c8e17e432186210e5a0cfa08bc2e50bf2195c700854b0432176c15f841b0c8e188470b89c50caa2a240148ffb1fa2153c2a484fa802b17e4700854b0cae0cdc00a82e5138a0862025c323117100567e88337063217e43a080151c2e3ea402581fd13ae09641798505083a045c1a182cf1cf510761818309063a230a1a1c5f906321d0400a8657022e0b3c6f684170c7e18846cc88af02fa33aa179cdb91bea33c41278117059f0fd418e89e484b30a14181842e83fb012c39885f91c02152418c8e171f5208a40fe85310c4241ec38882ce83fb01ec1cf839d03fa176402585f904b2002c21641fd86323ea43988077073a1484114804b05e217e470085510a961524325825920e2008404881fd04ed09661798337063217e43a0801504b2333c6be8d7f049e0eec08b425985e635ca025c731063217e470085511c2e3ea4025834304b20be42ed85e705461c4419c8ec51d461074139c39d0859096619b83190bf21d0400a825919d636cc6cc817d049e228a12cc73100960a1c2fc8e0104b20bb414187410a92153c7d4803b04e61a1c1ef42739f5217e470083190e6209e412c804b050e0d0c19782730ace385c31f860d0c4206e42c984570e120d943978505193213b2397c8ef13fa0c3c55247098bf23b64700445788ae0a12139c5f91c02153c2a4839907bd096618c833880970c6402582eb0671012e7d485f90e82385c19b870900960964139832311ba0c3c54b427391720c3c528404b9f5217e43a08319002a012c39783231172270c13989be8e5f27944f588a104e70fd4675817d1b3109663988fa9052201cc2fc8e010aa20c6417e800b1f7207e419c80df05f2179c2ed8077066e152470b874104b20bdc39782731d92009c2518abd06e2231a12cc1dd1a223684187825911711c261378739059a1d8c0ee8db30e120c3c1fa88e48ec723ec53247398e722a3a03bc07700fa0a42398c31906751c6e5c481d38c46074a01dc03b16622d6201dc03b16560fc459246f99aee35fc2d58d84859f0ee417882cf06121ce446143378632385c37c81ed05d60cda37cc3190d8f0b9419c44fb87be2e2226cc4a1093a126c4c544018a9e152423a839717110fe625b84b51be10d0e2a8854918e50bde17b8a47064e256217bc323064a253a167c30307710b364db832313b509be1378a6306462bb2137c31f063a2962123cfbf03da0a0c137404b8632045c4f889dd0646012c4dc4117863a277206dc0db06060c1445240db8ec61d1c06d8293052a277457385cd1f5217e47748e011c2e2bf452a854915f21d4437c8afa81b71d8c3a387010e8a3ea408b8a05141627c470b89dd050a186c2fb877901b6176c3108ee9141240cc4dc40db8802277430d85f91c02159c2a585491c2e3ea450582850b1a1d1435987470dee1c042e6864b0bd2091c16982cf059a07bc06d84fb141214148198deb065226e206dc2850f26282c3cb8503083a13642d785ad0686081c06d83f905ee04cc36342f79bce) (q (ReplayFast.packedGroup 6 0x275418a876090ef21bc189831513a521ce4398877062a0c344fb4877946a0c245ae48759656004457b4873924a4034455487191960c44455486f946a24941878ad490db21bc43683111d3121be56a8a9f0616274a436ca3506062d72435c0cd05560412434c8f311a60c0c45a448b91de122c49b486780f60bba432cd9d02fa33ba431cd9d02f6351a42fcaef1171216e18588a690af2b944678937060e23ba38bc58b0e2d02d606680b489cf04fc273443184720ca421845718af215c242ac3151395200e185880290a30c2c18888c4909b21344d842e99696128c5a042e785d20b9a31fc52b0c7d1e260668788906720cc5ae484f8a9e155c2de484d947e25ea3e3c7c70edd023e7ba80ab011e0f92424c84906b9212e24b84170e9d2126477801111bd198e3318918908f2d640088b16908b0c244f24843861e27da420c01112d520fe46d801111d520f619581b29077358c6b584eb1ab120e65908bd4906f0e7c2df483380222c6a418c047009a0f82413c4a1104d20be2c09094905718dc2a78ca285cf0b9c03f45718ae20a12413c49b1331207e40f8d3c8f5b011c3d6480d901a341a412c969093625aa0cfc19f1a11208e531801114b120860438464903f05e467247cd8f9a34e240ec4b70379206e3009072903304bc0dd427f81da09fa3f0ce9b07c11f6e3f087da8e3b03ec79646ef894212a448841d1819a0742232c0d908c918de2cf86368b0f04f438e411d825e04721e8c56f0ddd09fe097827e82d706a40b5412d825a0f42217c225085d0ebe1d785868267164483740038266000a40bc58b15c5205662c81891891204e6ce81891b0520466938d9d030a360a407cd891ab2062c68a480d831e064c67d48099122126c449434f9b2e0d3c6c94807836e417407d802a900b3ef405648039166228c00888a08fff06ac19e42c99b96356c1648dc88ffb111c0db47fb8e1e1a2434a872e8fef1fdc24f849b11fd1fde48084a712211fd62fe864087af0f5c6e847f38c0e3ae2106ce4f1ca20832138c4d1099e156c2a982708fdf280c13d8a6a820f04d4083453b85e6127429d47eb8442079a3f4d021211907b62b4856f0509079e0f381ec8fcf0084053419b9996066c66347d18fa235c40cd8d548fcb0b9419f47e3a04217423f0c193031e33f2074c0e91a9d159e2b38ad28fbf123c25f47d183121f423edcd550346343a069c0d301aa374a3ecc20f041236823ebc1ad018d1f560be817b19851f4e09a813b1a791f460c78d4e8f9f089c3d5472d8e5a367a3e6c17919c11d463a88d988f97366467581791a891f166c68d55059636223e1c899110e004444447b592c624ec185895a8eef1e3437c87b502da1dda3e0c12f027635722d5cd6b1ab616ac6b247bd9b3a05c46c1403981c200e20ccc7bd1ae235540cc8d8e8f7f338467885ab19d51ef63de8d7b031a353a3dec1871dbd1ee669c8d490b5635122e8c5d10f7234140c58d4e8f772d9c6ec47b9830a060c67e47ad81be00e21e5c3cb1b391dde69c85ab1a910f8e3bb8d7687970f2c6c143718f66362a0cbc7ad06e20f8c0cb47b79a8e36740b68d828f6b1be43c6816d1a891ece69c816d1aed1e367108d8a82c740f475281630c021e323d2c29b11611e8e3d181710f491ec60b285e683cf079c15f4359875a0d641a545f79f7205742fb41e783ce0aea3d7cfb900551eb61b88d4c8f57052c17745e78bce32ca3d4c07d1ebd1e9e11481528f4b05f466647a399a605dc6b747a1827638fa3cfcfe9036d1e760e781ea8f3724fc183894c8f33291418389fe86970d2c01547979c723d823cac1451fd11e4e09d8fec8f2316a455a83f111991e3604883e48e2b1c541bd4789810e02d238ac4d10e291e1e06c83911d2d1dee01a80d90ef51e0606c80cd1a311dfe09790a903751df60748e248ef70e2474b468585561a123bccf6d0d6d1dde6c581831ab51dc60d08d1d1b1e062c6af46bd806231fa273c2170d790ac630585490aaa0ac427347318e620ec23b6c0831fb11ce606c87388ecf03646e94153808e054a3b1c6011c21032e3ab80cb01aa033c65d40cb99a2032c685475781a203640668cbc8ea3348c0c58d648e9b011c06e807e8e73033469147318a124272030c13500c11a1609b868505bd1cbe09a81ba8e5b35ac0c58d28816b02d433a8c608d7b0e4c35e4463890e10cc387868b08c51c7e24d849f16ae2e5218ec31d063e295a388ccad096e3162384c7090e3e1ad40c081ab035e35bc68680cf010e0f6c05a86790d923f946ca871107ae3fcc20f8d908e3f106c384471b8a96156c1e6471181e6050421981288e1312cc6cd467381aa19942ee86750ce63fbc1f680a08deb06bc35a46db83561ad2358c4eb0d6107360e68e3a8caf0aac18b40b383763a24059436986d223ca32ac217210518ae10d81f88bf33fc416d45f79e1600aa2f3c17d19810a0e7dc832b208501c67238ee900e2028c1418df88ba317440cf87768ba333fc0d18d4a88b70e0c1eb845a87b3345c1ec8dd08acf0f6c1eb8d208a77126c4834531938e0ec21acc359005514860708a84877b15b437b86db077a14ec2d644d99e22397a22bc0f51e5907960e781e4885f137c80c83aa884b04f4743441d81f64122200c0e70e090fa603c90ca8773129c59a439b894622a2166c3b905990dc608981970306) (ReplayFast.packedGroup 6 0x62c67a45cba042437475e45678fda0c4c18a89cc8a3f0c4c18a893a82af055c6c0417582ea23cc69942ef80f601f4177434f81ea05820b7c16f092d0cde2e5851e84e71154477416f8e9e108c6a9412383a6009c09c8399005900ee2fb815f0055002e139816f0eea00ec091800a84e705bc20d800b0076036c091c01521b6201201dc03b04e611ac0b7403b801605bc13987cf08ce0cdc028803b024606a42f3412380761b1c19b81ab067500ee7ba800b21b63af43de8273066e05bc09182b300a210cc20b84970766159c1a7833b00760cac436433782de0cdc4168774866f1d8c0b7841b066e207a416cf750ec5207e3b18f750bcd1d8e00590db0362389c75e80da82df002c0b78e270ec6036a0b7c2731f6a1d8c139816f0c46207a0b7c7630bce1d8c0058051028e06cc41e82ef066608ac0b785bf07f222c2363c6c703611d8e2608f7504e620b400588671d7a41443b190da90cf09cc41681b50f7a0cac433801511a63f2a433c3f90016436c402886c905b002c0288e271eea06c23b1c4050ec514de11588670a6d207e13987a31072179a3eac031006a35023e5c7cb21b235c23e5c17102fa333a3b7c0d920111bc63789021103e3632378cead1b19110e3b78c95105905d60bd81751ae10c1681080db8faa33540bf8d32807705ec06d400b84e63ed419c827315120cfc462832b00160c140d581ad08563ef43018e1720421bc401d87ca860b179c452844280170cfc19682731512231418283e900150c1619588f51efa106c18248f58f7a106c1fc886c91e705c469748ef86c2181c21648ed893e126c5ca46f1880a113c11a86f091bf28a413d8a7e860b0fe418248c5867243c446248dd809219a2462c32b085522f62a88c249087167c5b285bc9073101446247af8f5e05a23b1c5fd1f59110e436849b117a20e21dcc60f0c36110a119c23307711b1e02885e68c5f033c1ed8f388887185c58e40038082000a21fc443087d0db63b18acc8077192c2028fbd00760f84737844306d9177674585dd08be010c01f8d128aaf3a2c7e4442b8aae18bc363403b807610aa182c305215e210a09bc137027634c223ac47708ea01fa182c3b1152a004454f403b860a00ea469c3c5092d2316028841b08a121561c7805288572ad42588791155d0efe21583bf08591f7e5be83ed17251d8e54e801115250d5e2f8835684e70dcc258827306e60c3c3ac46fb91be2d3233dc67b16a11b1e18688548c8b234c53445578c5e155c553462f861e0c141898a008beb419c2f344ab80421be21b9c6331fa2028a0e0c5090df5028e1be84ab01460cac82e815d1c6a08fc11e802b0d8e158c2ae85590382189c32241c186e60f7a047c59f1eea3a9c04740a3814617d4317830f038118be1878a2a8beb2b142518ace8383128c50f40a38c660df431780a303820c4c56041c189460c4c56540a386fa12ac46e86190fbe17d47bb873b0e6a14bc727831315862a440e08e5f157e028c525462f8656417426084791189186630c862e8beb17b42fa8ac281470cac82e8439017e028c84081f702be201c1b987628fbf128c3ef44ab89562e32467c5ed1eed12ae1be88cf0956128c2538ab106222832255c4ab17190f3e2c083ce89570df425588cf865638d45bc833b05c631343a948c588fa170430990de895723142558abb0622285a462c31315651fb655c830f14291f7e18a831313a10df61be8fd10c651dd68468f830f4519ee0088b0c8c5f183c30d8b0289df0f841cc854e86fb0df427788cf169113be319837d09dd155e182830913b1147e2ec842c89df11ec2778011160a128c58844ef918a2eea1dcc5ed0c5d0df61dc84ef0c6612fc260859f10621f7c23c847d0836023c30985571056213c33d83df0a3e0df401185e689df13bc1868b4489df18cc1dc830d08f613bc57487ed168e17b485e83190646297c82b90ab1eca03ec3008e6689df0c5425189f489db162c28484ef09da07bc1b2877491bf23d45e548dd88f618ca469ca5d00222a322d2c60f171d0ee65c683b90b4a2e32467c4a316a9169618688ce87730c341dc8b3e8a0316940fb8500919f128c2558b36919b1d0c32f89ba918b128c5ea48c38646083245ec313061a2a721b1cfbd06c61bc237dd0b90df60f4237cc5850df1191671a86450a7921e637d85ac90e3380c48e47618bb6190a319c6330a751be61b0860720a918ce37c88790c661d8455e830f14311d863b084a310e115d6285857490e30c3c56346f982121be443883b08df3005437c429985322a52458c847076122b628184d8914b3ef48334871802221c4583487f8f560ce2438c4a316011fd619690aa8f7f168c31347b586563c323cfceaf1b151be64ea830d021105be37c878d02de1efa3a9c79f036902de72180b68aaf167c418854f072e17022a7c54f0aae16da398c5db0fe91c6e1d887310ea5149e002834d0e350fe61fc852682af055c6b843f987f221c2293c3f91b351496293852500fd073e0e78fc08c0b18143da463984ce0cc231ac6390c6a17a2438c4b31b311e6e6a88021206d06766b88d0f033a363a3c4c1850f1118163cd8303062225ea1a1c87104b20d0c29d887f06561814187827290ff14ec1a1887786120422438cb7f10fd21be437887710e1227e3708be6913b0e641f048818a16145243fc2f310f3))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc434429788de11cc30942338982119c0a3c2970466130423d848f0836100c108814720a2036a0a3c21107fe17d418f81470eed100e77f82110fb63cac06d42fb867202a419f429789823bfc23d81650fa2100a119c4c105f611ec23e841b081e11e430985c10aca156c14b81478c32140c22c8f31067a0c640a385ed0465159681e833f1e620b1c27d86271f22040a17dc4c108f60bea2adceff0fa10bee77f855b05f61f0a2adc1650fa112b62ad87d088c317b42818ed0863f118418f898e88c312b42518998863f12a4230427d8096235418f88b683ef363c0c78d5e82f310340fb8178848f091c193827c8227044c281861c8abb00444ac455b9da61f6a2a9c33305f1048e0138a890456048a002c0050ac910fe002843e8563001415843c1800a0f022a5c0050b710dae002836a811b0014046415b800a056a29ec0050b41149e00290148a3f001480b44fb800a14f227bc0051e4d03fe00280fe89d3001431d4095800a025226bc0050bd1134e25484cc89a30014326872a899f04840a6c10f05c60532266c4a713110c7618e8aeb1cbe2982252c67b06b911862568baa8897245c251890a8893183c30d88e0888715442ac85b68807051c4b384a3173d051e0a3899a8323100c0c8894c8807002c28f43ff8f4a179a160c2e50c8e17fc17285db085e0b021e6c3251f6508de18a83cc842308dc10843f790a219ac451403b9f7200ea1e6c30d127d0a5e0028f0d0a7a0a6c7b9862705fe3e4414b437b96da0c2452242fb862a0c342014297820622f419982bc84fb0c9452b424792d20c8c4a842078bda3ddc39d86f30e7a1bdc2b588c10876205c83690770086081c1fb824682bf0cac3da815f0f5d09de18a830d13fd09c613e88d884db174c2ed88390f91091e09f8854828f128c4c840f7800a051c07b8634846f12a4256890684232244251888e83d712a45d7419f933a128c4c940b78b1642d2055c0ad20ce01d479580ab015a09b401080b6830f061c0f5819f1ad907ae0c481931a01076e2e98760800f0e24003412382462a220c3c319030d04160b6810482f320c440d4111825e044209bc13f026d05de01f86728287201c0da40b3819a02ca095c79d048d04460c6872082070bec0f540d78fd21ef206ac17b0cad014e2fe8296803b20fc1d84007877603547fb86dd07fd001665a8005000e154c2a58052800b007406b8007000a175c2a9855b0bc62f8c1cc844d09f5007620d801c80a716dc029401d81ae154c2a581030b6e035c00e8103800a2f940a140d7800e154c2a585bd00a700143e38cab096e315a026c1b9115e0c2c49940078982106c2608007000a2f942a9854b0b6e007600281791251001e00e85530a9616f45ad8006803b130420d84c10a96154c00285e5099a134c00e8fc117ca0b0c2db84430982007426684d31f82179416180050f9d00762a9854b0b7a0cfc00284cf099a14b45db85cf1c0215742f280530586215c2e582fe800f001426684cf0a5a24a2002c0d7000a179462f804d00ca007408880d71c5e001402680070ea90136026848101ae175c2e780050c8201341cf87ec800b32d4026841b01ae133426985e5000a3f0416140058206013406b8227000a0d342ad854b117618f42a9855d0a4e16dc1488c4b06663dd413b410381ae01340a58005069a175c2f185cf0c9211fc3d680d71c5e013431e854b0aa615742db8e6f18960ccc13b8cb9195604ac3c881028257308c1578c68820700141a684cd099e2b6456f8a9917a2294a06bc04d08d6133c268804d046e040c2eb85cf01ae1902081c6c30099035e026863d0aa6152c2db8007099e2edc4978c4b17d901365ee814301ae31bc26784d31f8e302c07a844b0982001c08180cb09ee00141a6855b0a960f342608007099a134c26888f7123a1d7c4558be10056076c127808117e62ff409e804c8207112427b875e81af130427b855d0bca201417f887280a700141a6854b09a6088c304404d809a001c3148005006a199c7418add194a3fdc5fe404d800a0e241c58ca4800f014c00580070bae173c7734007800e013420d8cb4809b001c31e85530bca13342a584cf009a014e003847b08d609c4274404d80161d241608bb1176a16f2009c2250579001e5ee8143103e05dc0a1847b0bae178c0038449174601344148c2b09ee20d2003c5d70b9e190c0958143089611ec3148005069a175c2f184cd099e134c27b80d70c6610cc2288fc70026001c04080891cde014c2ee8c4f0e9630241ed8b9881af15742f282ff000a00d426681511866310461b8c4501ae177410884d7133e214c5de84a5020504ae2e785e30bae11ec2ad84cd099e134411584f708c218cc226812307320dec31b812a88c3050c23d86b50bc6175c22885530ab6133c2688ffb07be30ac230481f85ca389a402c54b0b9e38023f6c61317651dd64c184a31309177609e81711881014e6058005069a319401a805318a2314c6278c09019e040a029cc0b000a00d406b85dd00a619e46528fd9181d05de5f88bf302ee30ca0b0c0fb02c11d8e184831512f505e662b8c2302da05e46239021180109266738daf0492372a345c6b50bcd04b6345812c8acb16cc2b246c7826204ec6aa435f86be10b2187c57d1f81067614785590aa214942db4191861e258a0c3c19d0322061c68245f79a5a) (q (ReplayFast.packedGroup 6 0x1ad409840039ba6000c6ea838f1b1612e40068ce101a201b46ad8181086e0e4c212400d800637546c58dd30972173c0bd800d1a2e3cac07286930dda1a3c0018dd51b1601b46ad812f0082375c04284b500be117a072c00d1a2e03740368d5b1b1609fc75e8d768007362c7aa800281a72b7408e40039ba6362c0368d5b025e003468b8003030203642f18d3901ce034c0d68dcb022237240a580e50e1e1a3c34486e10d2a06f43e680dd08b61772072c5cf02f5034e0368d5b0bc634e40738d8b01b206041b88e2480db01b469c85e31baa374c6c584b500da34e42e7813d0c6610cc2ad406d9b161d9c036800d1a2e06a46bb8d8b02da034a036cd8b001a345c0d487971aed003603684331b1607246eb841b1a7203940668181001a1fec6ad400d839201b42198d8b1bae106c69c80e5019a060422284171ba2373c1ee8381001a1a6c397406d839201b46bb81070f2a356a083c1c91b16375c20d8d3901ce03940668181025a041a0e4cd8b1baa04f407285cf096a074434c8e8b1ba60e3c22f817b886618ca072c06d1aee362c2e780e51ab606ac6e5817b1baa12d431984331ba612d409e838f08be3a2c7ae417b9b16053e0a78dd681cb362c6eb80e51baa053e20d813182f634e2072cd8b1ba604bc06681810b9e12e41c786330866155a036c0af029e06c403680e51b1603346eb80f30282362c0c0841b084637546e78129096a0e2c2198424825b19fc08ec6970e5d039669c8d8b0bca374a069c1810e5d01e6165804480db05c46c54045825e3cea00cc3dd01c9000e03680031a7200646ea80451aee06ac0d68d5b006f345c01b8dd2800700646ea80451aee080c0c0806d035606b46c58d5b1bae345c21b84b5084603346e7838b000501b67c681c8803301e403e81810b9e375c20d8d390032356c036848708c610cc00582a7025901b62358d8b0b9e3d543194019808a35dc00c80fb056501166c580d31a2e013c0e4813b00da01140a782030b9e374c7aa8633086620846eb87b3078a021420d86eb1baa373422f40d39eea01b2042c3c51ba61dbc6e7406d808a0ecc0a781c9030233846c5879f027619c40364045839206040228d171b1604ec0a7820300ea374c04280ad1b1633843cf803e810b0e240424045808a362a042cdcf071e17d2022c0191ba60724101807900ea019c0c084b71e56053c757813b0b9e3384069802f1ba602140de875d07761a6480086551b9e0fcc6ec82350a4a248200ccd8b0302080c0e48dd1023a35dc0fa8ce11d5e375c068802f008a088c6ec82251b4e04c4068802f0276400473884b50d06375400c85d68447072409d8045040606041c38e7283eb07d403a80ac823b375c11181f51ba201d47a3811d1b1504c61c283811baa105c6e7411d99c203440178d5b0392080c0c0843d023a06b468b83dd1fde19e434685d5080217a208ec1c91ab604c416982030302372c164811d0efe1a4400583418d7e3ffa111c1c905a61ffa0facdd71b1607d467083b30392080c09d8dd301a200bc6e8804507060f5c25b905e83eb0ecc6e881c9078a374c6e78d8b02760364101848c839301e403a807d1b9217ac111822b1b76369c6ec81c91b160e342ff8dd30c1237442e583b31bae0f146e787bb06820d4436786cb0d4a1b4c0fa8fd504aa0f4c2a683d88b97374c11585ff0446369c03a807d00f217ac6dd8dd7040601d47a38d770b9604f409a85e88b97036401980430cca19d463885ca8c130e3403a80ad1b92088c115838d1bae376430483c516cd18266e4822b0bfe088c6d3803300ea01f403c85eb1b76010c6c58dd301b2080c30486670d3a06040f082a7001639ca304c12f027a04d46ad8dd51fca34e22ffcdd90722374a1c6c38d072733840be8d8a871b37246c58ce101a2088c6d3803300ea01f403c85eb1b76010c1158dd9040606041c98dd50bfe0e3475d8dce8bff06041018dc900ea01f403c85eb1b76010c1118da70066362c67080d11ce6362c09e81351baa178c69c4393827a0e4c25a90008beb3aec6ea45e99baa175e20d8d388b9f375c2eb8dd508ce173c6ad85d71baa374c20d8d390bd2345c79483710962362c06c81e90efa35da2f4cd8b0b9e356c0a285e51fd235da2f2c13502da20822e7c5cf1ba5178e20d8dd68bbb1a1c6e845cf8b9e375c20d84c08b9f34e40738d8b01b207a42588e2502f6362a22dc45b0b9e3f8a2ebc4590981173e68b83b31e55172e7958d1683d3172c0c78d5a805300a40f445cb830206246bb80fb1d960cfa2e0c12f026a356c35a8d38826708bc13d81328b7316442848879217116860f781f10e162faa046c5810b3e02347604565809217422adc4b901b20e3c35a81810aaf155c22f417780b606f201fc083007e03440178177200110ae68a82cb19f90c7e215831e88fb11f423c861281ff03fc71b45158d6a174217dcd890312064c6ba82fb1a290f3e10d83ce825b04b4387429986720cfc18c8e188527261c84c8258822f0a4c26b864d022e0a6454f424982563cac124447796e2126c5b944038a16183c55b829b0632145420843ff8c4617f420284d687e30b94544437b8fbe0fd41f88b6e84ef09dc1bd43cf9e9a1ca21e6c8cd07990f2624783a9079e123c1d485810b3e2a2c6518e6d01c20f2423e84c087ef182c31182e50bfe190423b852a863f) (ReplayFast.packedGroup 6 0x125c214401d803a24920f6ccc9197e062c66a40ef91ce03bc42d890e8077057401d41638ad22202077c8d7002a243205cc0b91f3501c61d4854a808f3f44038825900e207e470b8fbd21e23f4400a83b90c6603bc0b181ed008e12745d640478c66127423b89071752002c14d850b008e3e220b1c49d175503be7e88071093618ca038d0f11c2e00540fc8fbd1fa2058c151836500e2126c1958fb921e200542968fd10e360d8c10080ef15061c0c58b8323168503be87880151fa21c6c1dc8fbd03da03bc1a68a2f162a09ec461434d89b2279457b83d1045e0e9432940ef9fa216342628fbd137e296453680ef074a293c14d8e3509b608b4337407180e22c1c510871b17822efc81c8ac709b2431a038c0710e062c3428384d914fa4184005891680e30cac0ae803b077207b4285807116f62c2c8748f8906461c6453d86d11e320d62038c5ef093e01c41b883af069a1c5c25984e486e30dec57f85b914e501c60389061001623fa1b2c2a302c607e470b90f11fa20a141b2849b17922c245e381c1093e29e40388b9086cb2f5c5898bd903822a041b1d06100160072151c0151c2e3f441d882a309362f2a151c163002a43c41ae8fd1076207e424d8b0f179e141424f84d9172a01c453f4163802a3f440b1826d90fa0ec20b1cfd11c2e058c10e826c82c70d8c7e882b9043a0d947748e6b0b4e0a8c0b14365848e0d921b1d0f11fa20a8610e8827178109b64828bbc843b126c254810683f3180c1b8821d03f208a410d836283f30874325860306e2101431284d705460a8470b90f1002a09b4195803b06ea1134234846d1e4606c40fc84fe84db385c1b8821d0c96180c202862509ae0a8c05e8fbd21e200541c1838104da109a1c0c625046a0e0422983e902490e0e325860306e2101431284d70542385c10e90f1002a11a42368f23036207e41b1c6a11e1d0876325860306e2101431284d7054602f470b90f1002a3e5c2a4833f0c4a101417785371d8a3c3c27c821d06ea1eac1b143718c063f441b8829b1c1609621c0c23520ca3b8a1b8cfd1035306a412c436588221d1c2e6860f098a15a44de89271ef23f447de87ef07ea0ed453b8dff14410d665128ac90aea2f1a135c26b14be128c530426b9e5e3ed4531425d896228ca0d4c00b0a75057e27d840b081a057a05cc377017105ee147821281ef05ec44d80f70e6a14bc0d4888302f6226c18588891e320c4444241a99172397c443417b9012005444c81a9112e05ec44288831c2e225481c8886835315fc448864b094e22342cf90ed0e6e149c1f284ef027e128c2608473111d05ee4418fd10c16041c7d58015112e22642c6856f0c1e221c3e18f191172217c72f827b045e1d1c4de820d0d4e1aac37b88950a0609740d484cb0b06138c7a290a681ef202407b8897112205ec44583c90da905ee72484a70be617b4446889504d6226207bc47b119e2262037c623004e10142fe8a8901ee01ba00dc01b02f50d4e00d847c80e3006c0384111803604421a8c01b0b8d08ce00d82328697006c1fb429780360a5a0a3c01b028d00ee00d803a82bf006c0af419d80360672139c01b04e50cbe00d84748637006c29242e780364332164c01b0c7d0a4e00d82e68073006c01c425780360d2a112c01b06b1088e00d86de843f006c7184213803614aa101c01b12e507d600d853882ab006c0aa41f3803619a20f4c01b0cb9059e00d81668397006c31641c9803639d20d8c01b0c3d05a600d8482827f006c309412d8036180205bc01b075901fe00d84548057006c0154069803601fa033c01b065d01966b38d5509723592024c5ed0ad6194439d86f30e7a1bdc38084c70b16142421d88c10c2241b483b8049025a16b409f83a120621c343518257039607ca024cfa5016d011e26d87188037072400d883109e9006e0238049003606c2031c32b02d1006e032806300ce01a482e832b0035074631981068393060475280470ac906a62c784e081771fe44d740b99e4a0e7c385821f0c4a168c83d84050636051403f83e1017202ec278417b8c16197426b416d89da1bfc38c80bf02da41b4116899682ef161482c416d898e162c27686fd1bf60e84733415b93920c2c54d414f959a053c46841598d820d720a7c00b12c104c66c681891af104b610982170b5d007600a801d002a3ef447b88ab0af60ec48788e1711b6248448e80ef0806232a088c64b0afe056a07fc0ff088e3bfa083c111020d04763ad86f88223044400a83b1023a410c4b58947025a3c644af8e172072267a096c96b0222254c0e082931341047600a83b1108225da088c9a31126251c8788315134d041e4a389a7062a224a078c4d104b103be00a9039076103963198892810b1ad4092829f057d01b61c7813f0cd9003e2a78b2e8007000c6c5400d87f62b6a001c00d03d2000c2e78dd3096e224a006c00d029e3752006c003001a10cc21b8d5b208e003c1b8841d067d003e00184b503d2173c449400d896a116400181e90b9e26340078dd1089e0e1400687670849003e25a85cf03d2000c1b2800f112500de34986890dda1a540bb845e801f173c0f484b50006263422c85c11902375c0068d5b006e074c1d88415084611446e7860d0c4a0e2c4d0845f02b21b9c00780ef01e21b341a98b5f0bde172201bcd390f9a3dd401b400d8006))) (q (ReplayFast.packedGroup 6 0x5ba014c035006200cc0288d35005e330c3ea82c51a6e05543cd802902de08d46a484fd0d62350a0aac02f0062014466181230fa900d6017803100a2330c3ea812302aa00d40b7c0310066014469a87d510b210bc3dc403582aa00c401980511a6a1f5401a8fab10c2137426f85be82ab00bc018805119861f548338123878a351a028c02f006a01446748423024501460aa8051067e00cc01a816f1b62419c1e28db682df182c0709021056a3bb483382ff0e8221ca028c033006a014415b8db1056e05ba028c19f003a389c028800b020e3dd42e8419f806600bc66c82b7006a33a4211801d1c4e1e8a0aac155003905be2118db682ab014400581071eea1f6a06bcb9b097e041a061c6b50f6d00a601483aa814b002c0b440938fb603da047c5f719e5003e20d8353000a2e6c00e4005811e0a3400280d7029204fc1cf828f0d0e11e400b800f1711023e00284bd16fe19644378005097a0d0c202828d051e05548338864800b0014052808f0962024c42580171711024e1fc808f814a030c0498261020e074424b800b080a0b2400b860b06be04fa00bc46d08d204fa002c08f20ce0f141e1828f1dda3dd481080c3001606d43058333002e0afc85285e10009023e04780a5012605bc15c40a59f56030c0cf80470926419c052419f81860c147d5800b0186179c04782b88187024c061800b083613040cf40c39f56024c061816f0836067e1fc810682df130414b8147033d030e06187b502de12c4260829706f905be06187b51f56106c1fc88728187106c260902105120a3c0db8df30152407c061800b1f5605ba0dbc09308361304151810700163eac20d84c110e60cac20d84c1204206dc0a0813f00760d5424b42a388360fe2049c289051e060404986b50959044680f81a681270c140c080930ba21ad40ba409384c20604144828f1e9603043918021003e024c088816f0bcd09861a984c083930a3414782e3039216da10acf05062d0566155816880d723c4185893880a7123c00e849b00a60a8c130848f11d222a429d84050c4613ec1604053891e0074248848f003a01ac30d82a30af2085445c804b1cbe1d1c3a186f70cbe3bcc78d85c30bda37fc48c892b074e380c481850300a60f440ac42158546123c00e8261042a3c64160c31102d10a8e247801d092a0cd2130c49504c2123c19a801c84c3123c00e830b00d505a64648169093600720b4c8c909463ed4463412d87f20072062c19901ed0256062859f0129047e3f2806780ce05a4005828f051a047c00e812d07f105ee07386ae8203174407b406780ce05ec080828f051a047c00a812d05450406146848505820404147811f04c22e220bdc28d051e043c096817a85830a3c146812d051e0a3408f810107f218ca151c2c103f10a4e14982a2816312e405841a98352122a0c8c00b032101e60c18078859311b4267404583060112109c42b1a35075e5cd810682d30a3c146811f02020962096c47f090201a208fc1690981019e14780670a52110c199811f05f2176c751411f85ca0c1a080c623051e0a34197810105da0b242e980670a520ccc1a5801508860be418f4101851e0a3419786470426403c14490bb0a5216d42d981db0c463acc1a581010db212147558441023e048404a812d0ac60f9415c412d800a075c0968346860f005418f415b8642193c0ad8311060e276a190c9ef15e60c0c54d42f392e22594185893c82b7056c54742a391aa238c18588a085270a4c1868a748527276c18a8af2850b2a247e2417b82f6191a140c8770eb109ce01290368403200c1b441eb83d6067a0f8c7631299074e1428309062a2d820d4c1a9061a0c2452141a993fa0c545b541399eea1e8a091c865003902c609e80d91cfd029e05b9084814b002c3d8407b85c2171415e405386c2014c047874e80a7380c091860706c2014c2ef842d073e15542c28fb7075214d42408069211203741f24053814e029403d80731c06161430383611f6e02c429a82930246120402940b18e9e3bb428f40a7814a01ec09185850c0e0d847db8e651c0638140f2851f0a6a3f2c0d440a58246161430383611f6e380c70290891eea02940f2876b0df2147c01080a701623f2c7fd83e0814b0d842c28e0321123dd470281e303a622741b085851c06181c7db9089024601a405282730c7a04e20e9c3610b0a42247ba8e03113a0d842c290890c0e3edc5f4833e82731614844808f02ed048e1b08e050b0a181c7db908902461ba4701813901c20adc19f41399eea29041f0412380e6043c25580a6822f0ecc217411388663a2c22f40e581b2207200ec0e511d6130c00e40e585e6009c31188ab003a101427d8112804f22ac00e802711723c64089402791b60ec400e85ed004e248432681c1123e045c14d8faf01ca0c8485e4117803a044e18888ca804f1bbc072812311b6101409c88b900960a0448f81f10402188c2fe81d309f6009c08b8112840300741d885ed0b4a16543a185030a0e197c72482008503039409188db0272012c202861b0c4a02f446582810e8a1acc37982a307622cf47ce83568547146c013428181ca236c02588b91222169425383b11cf2240209cc123020e10c405f87f68247039441f83b10c46041c24285fd080a1cfc0e98139004e048c1408f17024214a40bd882b0e29080643888f683f3) (q (ReplayFast.packedGroup 6 0x238415b87650ed216342248e5f041a08bc1888747029e1aac37b83cf12f2096c2d887c5015e033410583910f4233e2111c6b50a82053c18882b6843f060449a41338266055410f8327045e164413d83150446397c2578747056a1aac12d8335053e128c12b421f8266055410f83cd14b504ce0998315043d04ce005831504ee088c19583231cbe38d412b87470ab21aac0998801046a1894251829e854b0c4418182a4826715bc3558133100208d2158c60b01fd0a7e48682b1062a2872112c29f053a07a41a28224869b17c430a903f0462066a180cecd06023b2a1a5cddb1f46357a0e0c1f9055e08f40d281c1058108de2f68f77217e42f20dbc1b713e20c544724061891e12c40ca837280bf017c155868508ba01820f8c23703e10d1e195831e866f0e7c0a5806884772dfc25e801c82df3eb40c440998476026200ac01502dd07ae00a81ea80d700540354191802a0642100c01504010a4e00a829282b700540ad42f3802a0bca0e9c01503a507c600a81f08177005405d4335802a168213bc01504ed0c7e00a831e865f0054578404d802a0132190c0150c890c7600a8566863700543024309802a20ca183c01510e506a600a81a885f3005443742f5802a1e62176c01513f50ba600a82f485cf00545e242d9802a1f72166c0150f090b2600a8782858b00544c942c1802a255a15fc01512e10ade00a8938856b00545d242b1802a2eea157c01513610a9600a8b6c8547005448d4297802a22d2141c01511c509d600a890e84db005449b4257802a2f52123c015133908fe00a8a5c847b00544d54235802a2faa111c0151645087e00a8a8c83f300544d741f5802a2ee20ebc01517a5073e00a8962839300544c041b7802a2cca0d2c0151299067e00a8a00833700544d44189802a125a0a6c19b031205320cac0151f6a125a052c0a5032a067c4ad4195814a06540cfc4a906d9065e00a884c82f300541e3413990c6115c43240a38272065a024c1b7002a27bc0cf89eb00921d0c32f8f77039217b431189ec8093012414a89e5033e278c25389df21d627a430b89b516762e3c49e80a30599012600a89ef033e27ac14a89e50f161e3c0d289e113c6129c4ef85a702f227a402486d913d9072600a89ef033e27ac79a89c9080a13ec149417981721c2c1bb8178836f27840d2c4a313c5067e00a89e3052a27944f7819f13be130422c847b13da183c25189e1044607d42b88460833f129c4f140a3854a228400a84b100160a6c83089e30146129c4ef832b067601ec260807707d2054c3f040159fa200520cec4c70b26202a0cac55d029d05be0b784af09a62e5a0b7c4cd133905b60aa85ed0ad6194439a852f082203dc0b682471e320c4c4ae416d82aa17b42b586510e6a14bc4ba885d12d105561368fd1136203dc18a894a826b0cac5bc833b06a20b840a987fc824706940ca8d5482133d5c26040a7871e40b203fc54d0522147c795400d826a0032023c01500a6125a01ec35b014d005600a8047001600f2023c123008e01fc0848011020e126c4ba4109904a01fe03f84a1043a2c1a03fc047024600442509096802b011c00a807f024600f424d80110612278a03fc01502460044422803c802b3ef47d5801516562d2c5ac82e915da15b4202909102462d2c30780b90372142426c826b00fe087200acfab1f7a042424d81230c1e00542528b2907ea15b40aa87471c9e128418e871f063225d40df85a702da06e20aac56d0b1a048c00a86f70992140c28585090df606e41de8f2507462d5a01ec0471fa2007400a803c829b063c662407f865a01fa091c01502463f442984123808e00547e883b102460c2424d8a288247126c5a9407f8b4e05b203ec3b113ca00444fb407591da0ec201ec49b0cc5004e0918013004e22f401e814c8027048c260829b004e16fc00988bd05fe38d44278fab00ea01f42ce80bd0a3a16f41a180690b024144071807f02aa0b0a03fc29b0c16193420a84d709e62cbc0e4407d8246130408f829b004e22f417f8e350b7e182c3268533073a0e640db807d082a1b6c26b844f0c4d01f614d816f058501d6091829b004e22f417f8e350b7e213c2be831b0b7a328c29e87d701c6022c03a82bf0586078c26f807f066e0ac203ac29b004e22f417f819f08ad004e03e807500261d22091c29b004e048c45e82ff1c6a03d40ce81ad1ced072678c87d6833b0a6c0138123117a0bfc71a887b083606740cfc027117a0cac71a401380d2087c009419d897e20340eb4123804e20dc08f829b117a38d42df884f0c16193415f8749029601a40918275087e2cbc19582b882470a6c01385bf117a0bfc71a860b0c9a0cac09184bf081e39647b584d682df0a0c0814123804e22f471a829b0b7e1d2441b82bf029601a417f8f19109e12fc597848f0fae4144071409387f205ba013c19f023e0014049814909820fe4013409382460ce40cf8b790d6a0a6c15e8005051e3c640ce82ff1fa6024a0dbcee10685048e147819f05360b9c2a983330aa215642218f0d03920e6407a8122833f0a6c15f82c30aa60b8c0cec19d039d05be3ed810682ab10bc0fc403d85360bfc71a803d02821502091c563047e08f412b405185b2007201acd3f055e36ba014c031005e01443ea8cc3024600c401980511a6a1f5401484df006a00bc661879b0b7e) (ReplayFast.packedGroup 6 0x62c6ab409b84f2064c04d82d506220afa04dc94f0b4a1664069409384c60ccc1e781ef00f2001c09d8009063209e40ad861b0126019c04d829f04d616645c780d3845e391204dc2a5029d024e10d82650a46344466c8083012501e6635800906660354178809b0436098c394862b03fe0cc414f81d5030203cc033817104ca148c69a875701a601e2079c2f5029d03ae06680f30236344204dcda1000e0354178813b001201241658d5701d60cc40d581af013503ae06a82f106660cb413386b51a22039615d8193063503560048007066603ac6d080490596355c06a8329065a1ad415d8d350556272a06ac0490596355c09d80e506561ad469a82ab01aa1b14340810a81cb01241658d5702760cc40d581af1ae603943c484a713e903ae199821b04c61ca40f78c6b000e04ec0048319009218ac0ff81d501d634d40b8817d06563dcc054813101c905f663c89ca82e30ccc310836b0b1103ae15582151366039c0758e5f0c360b420acc1591a6904c635a8d57031603da097c50f0419039668882a9062e1b1434f80e5040a071c86a8d148227361c15483170d8a1a7c0728205038e43546c440f39b0e034466c40e58552083c0ef40ad8276026e6888d73010e024e2328db280f334446fe8cd880730b2c2fc8078803335cc688886b1a69002600c80090f9605d401c80e1000a0c6413c8eed015a3814049832905fe095c14d8434803300243e58019023605d400282f91cd614540f8403980121f2c00c811b02ea00141998a89208e17440c8803905f239ac0f840398bfa043c15e89c503b607dc01c4093835209dc4de81d2803300240ba8057065600643de40578962024a004c0090962015c049cfb506e5015e00480a9098204243ed81d90609002617380a90012015a031c07b0521015e432841b00320cac36d80928033106c1fc8306801303d4045806308ad001e1998d8d000e1bc46f281711af202a436d841b0f82015c1758de109821e046f181c303a20e3c0898698800f0ccc6c6809b02620cac00380a90356346c3e08d5d019a06ec34a868904461c1400484651bc1001e098809b066636346bc80071aba06bc68d80cd010e039409780b51e721f4c33c80f31f8a1b2415984331bbe006420f8ddc825f0f4c1ee83791bbd03961998d8d1bc600de26084b50039001e1998d8d025e35e4098817d065a0cac04d800719ca00dc07286950d1209fc2198de1096e07cc291825b0f51039604d83331b1a03946f040379b1a04bc6f18587096a10dc01b413181ee026e199800719ca36340c0811b1a36061404d8d788237099c7a5409b8666060402b80070e3a3392003c333000e3634098819306a9001e00380f680af35746c68cf9030602a46bc400786663634068809b03020cb412680571bc21a5434b867515ba0d5c1278dad0442046c00383330b520e5410f4007866636346f08181049a015c34a867502361a241958006823706bc1ac40079bc2026c6ae811b0012039c0038d3d0846379208dcd5d1b1a1f040c0822302350936199824d1bc105f61998d8d065a0604033834b19ca05f4068835b03761f4c14287c086b7363467280d102fa1a5434b867515ba0d5c12783e900ee36b411081531bc20d663b68d1a86af3d0c04f8d7901060d560548d1a86970ccc195834b04521cc403d831e86970cb4033852285f3088429142e781b640840ba42d3857605a215bc2b71a1d02360468f2b10850b367ba85e705933dd43e580910c61094e80f833a849b12dc6c6400799ca001c6ee4219878235420ecc41b01ad06f66c68d9b09ce367a090c121036504f609e81bd113e1a6a0e0c19109420be208ac09d01ed02ee2cc803f817600fc16082bf064607ac0cb81a5055e183c32d874501ee064400181eb055e183c14d85bf049a140c26c84db047a14fc0cd40bb807e001407b403f85820afc19181eb032e069411782af0c1e07e405d81c11c9e15bc001820d0e8e1d141f485110a1e1a9c35586f70de61c1c4bc85b103de08640e7829b00f6148c0ec82d30666363c1018ce7058a0d2c0be8115007d076615f82c9059a02143e282bd0f820764781817d04a5086616a835708b2130408382eb066608620f5c1eb0463041c24d824683d708c423881ea84631304173417983de1c2c0bc41e5839e17c43038e031c0a16141b08fb70462140c28c81e5034a41543b585df0bb213a41e88501058105b6326829b07fe05b21a8c35105710d4e18680f686a33ed43ba41f783b60e7c3984123824607da19ac3730946229a181c0d903761a5c56e8083016a0fb480542b79a4a12e469142b584122a1a14fc01102b5096e26084bf08ce0184077c22301dd07ce002801d044607cc0774257800a0a4211ac0870165088e111839b06160ab2111c4a30545082e00e849b054504ce09980ef02ab0fc418f413388f6127400e406b84f201ac459813302aa09dc195833a826712a446f406b826601ac13d88b880d7088c11a806b0b52082c099856f000601dc1f48a85044e14840a990db1c6a22e447088bf123208b42c683230e8e32446738d1d076e41fc7a242358666000a035c13300d5088e105815502660ce4195806a843f363468d8ce500ae1f043ab80830d2e02d456e80a107de3782105c20b00060ce42d48a8501be069a105c181066204cc00183330446087c099856f1172)))) (q (q (ReplayFast.packedGroup 6 0xe416d404d80821b1c1658f4d19b637044078d15005e0c0c3bd87871b7e137c6e2403380320104014800d000e1b1c000822100120a3c2be803305963d3466d802f01a2013440c84890d2e0dfc33f80690e4e34dc0a48dc3071e3702026cc7b030202544074033803200a400680070d8e00240bd80330196013416d8a870d761a640dd818b011e003c15b404d803200e6153803900920c440c782be80730cac0ad4033851e00040048007015200cc16d82a7206e3dcc0ad40338d6e1aec3448699008a333c62480f90302025200cc029001a001c363800104420ccc62c80190066037c05482911ae203b401c804d0afa02540c0832b0232056c1a08690809b037c3998e2d1f820a9c6c48021038e1de416d4039841200e47168d8880670004003803304123d346c4403399aa032c6cc8d0f010601040008009000e05ec69980331b3e01341c783891b36107c6c9404d805e199c7e68add054e3fdc1678d928067366466a80cb005e001c19985030722390475a841b1b3900a6006800700020024199825506520cb41318267006600a400c8d0f03460bca014c6c70052084c3ed82f280671b1c6aa8cfd1992020c3ed80b28053062c17980b30596020c66d400d800e1b1c0048333009a003412a826904be098c1338055042600a4165818b046a40846ba4029809e1b1c6ac8d6504121f8c61880cd037602cc34d8081201208646b0400d809a0004004800706660be4019805b001a3d3410980cd00ce0174165818b1b82206434b86990cfe1c9c69b800f0982370c25c802907620b5c053405d809e1b1c6ac820900ba01940078d2d20420aac6a785d1020901766b28f910afa13542d481c50ef61a646b086d709be35ac2db83910b3e144c71e883a801b000417c803300b6013c02680070d8e00240068cfd019a35947c881fb1ab2082402e8a870ef60a9c6b083610f350176032800f1a5a408415580e90ac100ce17c811b00660cac38881f2801b00040268009000e016c81082f90ba21ce4209805d001a003c697405d8e72104c6bf82f90b5201741538d8102ae1e6c1d9813c80bb1ce47c8841303f635d40ab82b480b703843f38fc0809b001c3638001066631646aa801900aa0be4019804d1a1e40846b885d101da046434886bf00b61ccc71682a71b12082416d405b800e04643478001066600e416e8eb509be364c2108d9880ab0ca4149404d80020024003833305f2003c69987eb01ce1abc01cc2170412367c6c4851703f500ce0708221023601fc044832b048100660e687c48003001c00c8d870552002419982d30032001c0048d87055205a400c8333057a0a7414d90d500021f14149400180320ccc00380090072016c02e800119aa038402a837f1b0e0aa40198fc5028201a41148d9f037a0e1c2228d968003361c10782a9049e000435c82df0c52044c17882008073001c00c8d87055200241998039057a0aec14e90d51b12024c3e286b5035606bc6b8804d19aa032c127907d1b79013601c8333138a001c00480191b0e0aec15e829d21aa024c3e286b503020cb40d58d71035e343c04d82431b3e3f146c4829b00ea02b42228d971f7613ac02640ad9d6a13041fc83b080eb038401c8333138a001c00480191b0e0aec15e829d21aa024c3e286b503020cb40d58d71035e343c04d824302823f142918069001e23742cb8eb500e9026e1148d990e12033c31783db0cee19f400086e319aa0ff42d4852281270ccc01c82bd05360a4a01cc0070032361c154800902d10066004800700320aa40b4800906660af414d8039010f019c03c403986660af414e90d505360aec01c80070032083c154813b001202b4049833100ee06040dd86970d321a7400086bb05b60b7c314809b015e03540f080d309aa14340d590351b0a34a404384651be903563148cdb0a4608a46e2850f1091034e31482cb03c2135428690351ad502be03b86f50f4e02bc16581e10a1a35aa057cf7519b5026e09d81bb0d36083c0198e731ea2010c02786f51ab1024e19982bd05360aec01c80190012001c1968267012606c435a834f06fe026a056c333021e0aea04dc04f041e00cc09d8e730cce00040f6409384ce002419982bb0d6a040201cc7390072046c0b940398e72099c1998039079e0d1a01cc739035e02a406c80070032083c154813b1aca35fc01c8dc080f30804156401f801203da000c69d15ba0aa41278001013d006603c8009000e0ccc18c827901261f646d0801f05120ca4196826701d6344404d80191aae0504072401f803e002400380af035606bc05640af803e0cac0498da1000e355c1658292803f024c6d080070fb201e4004833101d602bc1478013003e34440698d570596062c15f831112b1034e009800700121ad40ac401f8b52010c0548723023603046b983d319b236cc00f86e5005e355c1b78e371b6902be18c827907d2006468880df015203046b9801f0dca04946ab4019815e026c6ab86b50e4a35cc0c280188137010c09d82cb03160afc4b687730f2615e4307812f1ce5024e03c8c67000e04ec004831904f207bc10d82630c560094049832b1ee602a4688809b0a460fa466c8125010609441228db31aae062c05a80b30b360f54354409b84c618ac0498f73015234441958333079e07bc03c80070632019c04d814f05560c4469a82af0d6a) (q (ReplayFast.packedGroup 6 0x397c3a1865f0bda3c6c4a2401f802a007c18980f6803f08744ae4015802a07ac0cb4015803e001400a81c905e20afc01381cf05da00b40cd80431c0622b411e402d803e009c0e782f105da0afc00a81c9005e1d1c38081eb055e00c40029041047a00cc0164027857e00540e4801f005e1d1437981eb055e00c400285430a06380c0cd8507047a00cc013402f8062397c160807106a2129c123401f802a072415f823103d60abc247801f039e00bc7d98319023a069481c819a805f073c16a85f10c361d1c3a286f70de641dc81f834d047a066c20281e4803f00540e48231091e07ac15782f1057e186c14d82ed003e0c8c5c7816303350056123805b0766005419480ab01ee069404e803e802b005415f82c10646186c5c787470d5600bc0bc8707034900fe0ca8cee805f00bc1d28246805f00bc0cd857307660afc01f85490aa2069402a8319064638d416081cf0256013c0ee8f2b022a336202ac03f034a1524017819b098a001417882bf0c3637fc16082ed06520924027403f80aa02ec160402f800a00bc021805505b200fa02dc4a30589006604680188027004c00c40598b5205da02ac7370031014e08f8018800b001400c4051a1260062027c431003101364178018809716a41f440458b5201da021c53f003101062d48712807b328c00c40399d4e006201bc59f003100ce2ce80188063160400c402f8afa0062016c5bd0031009e2dd8018804b16fc00c400d864a0122004cf0d1c6a025c0ae803b1f720cec0048ebf10ca06242b1855112aa003445d8423058d00861158336803300642548026803300940108057003100860108018804b009c00c84a31f6a263a00cc2a1005e00941508031003200b42368469026900661508033003200d619580070675006600c831507f228c2019c031005b0d7401688468063009401884050c4613ec0288019005a0c345ac4031854200be0058050805b126c0134025804e00b40128106805b09743194027804e0062014c41901fd009e78a8916804b12644c74017802e0cfa010cfb50895007e70281e300421fcc204801e804338140f1810d003f02dc740401985d200840fc801908f60d74260846f08e60cbc00c8135003d008625481d6803f002c136401983ea128c0eb400d807a3f02004c00500023c1c14d8062800f001400f8001067200641138009003a37a40068007052201dc01282e502d2012c01040258296121c09a90da80430a541888282803f002425f4019801208ea006c009000e000413e8de88013001c00083390002002403980df00a606543a94009800a2a12003c00106720a1c0048007008e130423c816680130ab4077831f07e20802003c03b02ba3b0c83084071d8a174c73182fd02cd00160038001051a0a3c002802d06710016004800d000200140624009801a00040048007024204fa00bc0010671001e003806700020bbc19c400d801a000419c8261000a000400482891172001c0b480171c4e0c7c7dc9037006a0c9c07b803b008e0d14214400d8002002400b8405000e0a3419c844f089a03ec8154009801a0024260834280130014004400d8002001c033828d10fd00262608046800f009c002808680030ccc004800106560ab40778a890401000600f800d00020ccc0c08007024e008431c86b50a8240da003c181000200341998007028a38dc0428272800f00340c086b5004a001c0c98d32800f00340c086b5000e0094014800104420ccc0f381cd001200640c98d9a80330aac0c086b5026e013c00c802f04120bea017c2ab00be1af200cc031026e36240de820909be00646c94029819a033c6cc40258302000400681cd0442002400383331a1e304c68a813b0412009419486b503ce33d4155802f1a4a1ce4014402f828a03fc04285fb014900960038001001a073468a82091a1e04ec110800906661ce435a833103ce33d42a082ab206e00a40128e371a4900a6018804f09ce34a426f8d1f00330e2c35e400f830212b2006c001044200a40078c31001a060401987db001b001c00780191ab208240218d55001a3324068802f0d8e000411080090376122434b837f15ba19fc01b8cfd010602d480583eb1ac900de6aa80a902a6353c1b38d2d029200dc6b3403381be0a44060809500420c3a00cc0291e9a0002007c02900023d34003800f0412085c02c8019001a00040048dc519b63704019880f1a2a2064041869715ba3fdc05081171b7d00ce003800f041200a410b8dc51b8231ec00c80010442037c1489023012a0cac25b81f2801f006400680070d8e000419980330e6638b43f5800f0596336c01c8183101e02a46ba403981a200bc63b80410002088400483331032122434a869706fe19d456e80391a2a020c2a28fef2016027c4d6859b074609142a38661053100e60878152801f00040198733054e006400680070d8e002416d86b70d761a2434c8045001e206407c80cb0152333a007c0070d8e00040198733054e0b6c35f8fc100420ccc3f58019008200a40068221001206040c580390522030400780cb03da3494017806d0ea100e606480df00b62a1a019c019008200a400680070d8e0004110800900660fa403b829102a60324026817b0072062c0f68751011e00bc02a81c500b70adc20d8d2680ab1b1c34c869b0caa402439684df1a3d00e640c86990d76) (ReplayFast.packedGroup 5 0x148488051009a3bac411850309b2007a013c3b1061a0c22010c3f908362e6a00fc309061a06e200ec0330005001e194801f0302001c19c400d863200c40108f0d001a007400a400d80860034188803e80430c6401880270042094a013c027002a0086001800b00420c640044027863206040d08ecd06710086260831900760004010802d0062009c0208034804f005418c81a7002a3d5c80f878d031a16aa010c03b005a00c418c8005067a13040128001002a00841f380270ee21c74071403b89620c6401d815d0006002c1b9815f008a002c30584b106e6119c0308349089d01167ed84c0805b12c418c802d0006002c1018372805b00c418c802d03fa248a01ac01502220cf2018c031002a08e418c83390602048a018cf19003b002c00140079d9a048a001c003000e0a8c7da84a304e9001e10580038006001c10840038006001c077832b0061001e00e8007006a05a418888a8806b000c00940078266198a001c0350a7600d4077800306560842001c0470006012c0228339000e089c00a8153034d000e02380350962000c1084047808e00d410880490fe9011e01a88fc800722e401a800304f60cd44544035806a013c23d8046809f055401ac035003b126c7da801c806b01e401a8015009e24642f68270808f1934023806e809f3ed4105404981de10e409481450981010e1938325047d00f60c080c3014500a60b28000803f0604000c015102a007c26080150002204400a800100521742000c0011f6a007a000cf75003e0054021803d029a0b3400083e304960a5c0a383ca8087007c77f84c0803f013c0248043003e017402a86b5002a016c0c3825903120c7c30584050f9213dc0b783bf044a0264198405d80aa005402d8811025a176402a8049063e182c00f86b502de1a2a02dc01f00aa1ad47ba85e702590156024831f0c16007c02180fe809f204c00a404984b2072c00a8f73003e010c35a80171d9603f42688049058e13ec15880bd1e7e040c7a48f5b1c060622024c2ff21b63bb42f386ee8087157c2aa864d003e1c440a88c3f04b20ae421983d307be11146218c3501620ecc0c48cb6807f060417b403d833206cc00a4033895e0c72018c005067500be7ba82c901b500b60d38014804f00f4063401f8fa20052008c015003e0cac008847b060d0046195832d00020c64008401f802a0cac19680010632007c008c00300d610443a1865f004e0044024827b06160c82013c26b04f6233c0cf401f8962005419583f1050203ba00ac0d7003e08cc00a401f803e0d4c00a401f843a007c013801512ea014c0b68258804f007c10e897512d2266c00a8f1912a2))) (q (ReplayFast.packedGroup 4 0x3d401580910fb5002600380090d6a3f1403084ba800f0024003802909623ed41be400780121304258800d000e002c1b98b7906560a6c03d82e308de0cec5f48e4c800f002400a8001000e04243ed800f01ba036a00dc00909620dcc7da80098012004600a8001002e3b3401787da8013006c0c0800b0022002200dc01b0002009c00f831f004200c42f3401b8052009c00f83f9006a00cc0d68091004e007c18f802d0836008c0c48fdd06721c4417082e3003600b401380db0a9a0f0c3a684690f7e0e5a01ac03301220c7c3058027003e00b405f803508361c440118f650312105c7ee81e900362e24234862500b2040c1614033805a3d940118181063e00d420d803301b500d601383f9003d00ce0458011028500b6432803300160604016902100220cea019c139005b00b43d1800b006306047ba8011036900b601e8014804f009c00582e5002d009e0788028803f0ec4184830d076217b400f81b71c921cf42bb87f1004e07442028433002a2d2c2538b39017206e410386ad033a00dc18c822d000a38341374027803e060401383b1000205ac0b0887500fa027466a8193197d009e0c08165003e0624051401f87620c242f6802715da2d2c254801503a2007c85e8237094e09bc0dc81bf1671007e1d88027169612a40e8801515da) (q (ReplayFast.packedGroup 2 0x2c004400d800e004c0e0800b8002015c00a81090246015c01480010982001c009800b015200947988016801712fc02b8029000e004c000810905160054260841b011e05fc0f6800500320072000c1750002130420d87bc8003000400580170f6a0b94004c021003d001e00d8009000e00540008e59207a) (ReplayFast.packedGroup 1 0x60034000800520a2036c003831f00a60022002c007000a0cec0038001002206b401c831f00a6002c38f801e8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22061 : (runProg 6 (evenMask 217) (s22061,get4 s22061 0) p22061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h30 h46 h47 h63 h64 h78 h80 h86 h91 h96 h104 h106 h109 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s22061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4411,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R Z5113 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2083,(R (R Z6026 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2977 121)⟩,⟨⟨Z175,Z4722,Z175,Z175⟩,⟨(R Z1203 u32 32),Z5292,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z6489 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R Z4852 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,(R Z5474 u91 91),Z1499,Z1499⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,Z3789⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨(R u4 Z1822 4),Z5693,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4526,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5165 u86 86) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2178 106),Z6162,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z3027 121)⟩,⟨⟨Z250,(R (R (R Z4753 u78 78) u86 86) u91 91),Z250,Z250⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R (R Z6650 u64 64) u128 128),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3496⟩,⟨⟨Z526,(R Z4885 u78 78),Z526,Z526⟩,⟨Z1570,(R Z5504 u91 91),Z1570,Z1570⟩,⟨Z2700,(R (R Z7021 u64 64) u128 128),Z2700,Z2700⟩,Z3837⟩,⟨⟨Z722,Z5037,Z722,Z722⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨(R u117 Z2836 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4626 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5187 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2219,Z6274,Z2219,Z2219⟩,(R Z3100 u128 128)⟩,⟨⟨Z328,(R Z4782 u78 78),Z328,Z328⟩,⟨Z1338,Z5386,Z1338,Z1338⟩,⟨(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),Z6732,(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2505 u80 80) u104 104) u111 111) u128 128)⟩,Z3589⟩,⟨⟨(R u68 Z574 68),(R Z4909 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),Z5552,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3881⟩,⟨⟨(R Z782 u32 32),(R Z5067 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1957,(R Z5819 u109 109),Z1957,Z1957⟩,⟨(R (R Z2911 u104 104) u128 128),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4665,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R Z5227 u109 109),Z1158,Z1158⟩,⟨(R Z2266 u42 42),(R Z6378 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3339⟩,⟨⟨(R u68 Z372 68),(R (R Z4810 u78 78) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),Z5409,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2607,(R (R Z6828 u64 64) u128 128),Z2607,Z2607⟩,Z3692⟩,⟨⟨(R Z646 u78 78),Z4949,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u106 Z1755 106),Z5575,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2750 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4026 u78 78)⟩,⟨⟨Z888,(R (R Z5093 u86 86) u91 91),Z888,Z888⟩,⟨(R (R Z2025 u104 104) u111 111),Z5847,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2941 121),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4482 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5133 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6042 u80 80),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z202 65),(R Z4737 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1217 96),Z5305,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2308 47),Z6514,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3422⟩,⟨⟨(R Z464 u42 42),(R Z4869 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u30 Z1508 30),(R (R Z5482 u91 91) u109 109),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2671,(R Z6937 u80 80),Z2671,Z2671⟩,Z3801⟩,⟨⟨(R u47 Z709 47),Z5010,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u4 Z1831 4),(R Z5717 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R (R (R Z7422 u64 64) u80 80) u128 128),Z2806,Z2806⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4540,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5169 u86 86) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2184 106),Z6190,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3052⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u30 Z1299 30),Z5352,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u63 (R u47 Z2417 47) 63),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,Z3538⟩,⟨⟨(R Z543 u91 91),(R Z4890 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1581 96),(R Z5524 u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2709,(R (R Z7036 u64 64) u128 128),Z2709,Z2709⟩,Z3859⟩,⟨⟨Z742,Z5045,Z742,Z742⟩,⟨(R u117 Z1900 117),(R Z5790 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2859,Z7514,Z2859,Z2859⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4634 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,Z5194,Z1088,Z1088⟩,⟨Z2230,(R (R Z6292 u64 64) u128 128),Z2230,Z2230⟩,(R Z3104 u128 128)⟩,⟨⟨Z334,(R (R Z4791 u78 78) u109 109),Z334,Z334⟩,⟨Z1347,(R Z5392 u109 109),Z1347,Z1347⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3620⟩,⟨⟨(R u68 Z587 68),(R Z4915 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3947⟩,⟨⟨(R u1 Z814 1),(R (R Z5073 u86 86) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u104 104),(R Z5824 u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7642 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4681,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1164,Z5233,Z1164,Z1164⟩,⟨(R u106 Z2270 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3353⟩,⟨⟨(R u1 Z392 1),(R (R Z4818 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1436,(R Z5422 u91 91),Z1436,Z1436⟩,⟨Z2613,(R (R Z6862 u64 64) u128 128),Z2613,Z2613⟩,Z3727⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4958 u91 91) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1788,Z5581,Z1788,Z1788⟩,⟨(R u53 Z2754 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4039 u78 78)⟩,⟨⟨Z914,(R (R Z5097 u86 86) u91 91),Z914,Z914⟩,⟨(R Z2029 u111 111),Z5864,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2945 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5141 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2164 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z4743 u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1231 u86 86),(R Z5318 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2386 106),(R (R Z6597 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3428⟩,⟨⟨(R Z487 u78 78),(R (R Z4876 u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1518 30),(R (R Z5486 u91 91) u109 109),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2684,(R (R Z6958 u64 64) u128 128),Z2684,Z2684⟩,Z3809⟩,⟨⟨Z713,Z5026,Z713,Z713⟩,⟨(R u4 Z1837 4),(R Z5726 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2810 53),(R (R Z7464 u46 46) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4590 u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5174 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2188 106),(R (R Z6232 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R Z3074 u64 64)⟩,⟨⟨Z301,(R (R Z4764 u78 78) u86 86),Z301,Z301⟩,⟨Z1316,Z5364,Z1316,Z1316⟩,⟨Z2454,(R (R Z6686 u64 64) u128 128),Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u4 Z554 4),(R Z4895 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5528,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2715,(R Z7077 u80 80),Z2715,Z2715⟩,Z3866⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5054,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u117 Z1913 117),Z5798,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),(R (R Z7545 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4650,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u30 Z1096 30),Z5202,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2238 u111 111),(R Z6330 u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z4796 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1367,Z5399,Z1367,Z1367⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6787 u80 80) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3641⟩,⟨⟨Z602,(R Z4929 u109 109),Z602,Z602⟩,⟨Z1735,(R Z5562 u109 109),Z1735,Z1735⟩,⟨(R u117 Z2741 117),(R Z7191 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u65 Z845 65),(R (R Z5080 u86 86) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u104 104),(R Z5832 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2933 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4303⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4688,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,Z5253,Z1178,Z1178⟩,⟨Z2274,Z6422,Z2274,Z2274⟩,Z3373⟩,⟨⟨(R u1 Z402 1),(R Z4823 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1447,(R Z5426 u91 91),Z1447,Z1447⟩,⟨Z2639,(R (R Z6883 u64 64) u128 128),Z2639,Z2639⟩,Z3735⟩,⟨⟨(R u30 Z655 30),(R Z4964 u91 91),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1802,(R Z5672 u109 109),Z1802,Z1802⟩,⟨(R u53 Z2758 53),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z4058⟩,⟨⟨Z935,(R Z5103 u86 86),Z935,Z935⟩,⟨Z2038,Z5966,Z2038,Z2038⟩,⟨(R u57 Z2950 57),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5158 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2174 106),Z6126,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z225,(R Z4748 u78 78),Z225,Z225⟩,⟨(R u57 Z1248 57),(R Z5323 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2402 47),(R (R Z6628 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3471⟩,⟨⟨Z514,(R (R Z4880 u78 78) u109 109),Z514,Z514⟩,⟨Z1553,(R Z5491 u91 91),Z1553,Z1553⟩,⟨Z2695,(R Z6986 u104 104),Z2695,Z2695⟩,Z3828⟩,⟨⟨Z717,(R Z5032 u109 109),Z717,Z717⟩,⟨(R u68 Z1854 68),Z5732,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R (R (R Z7478 u64 64) u80 80) u104 104) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4606,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5179 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2197,Z6250,Z2197,Z2197⟩,Z3093⟩,⟨⟨Z316,(R Z4775 u78 78),Z316,Z316⟩,⟨Z1329,Z5371,Z1329,Z1329⟩,⟨Z2472,(R (R Z6710 u64 64) u128 128),Z2472,Z2472⟩,Z3582⟩,⟨⟨(R u4 Z561 4),(R Z4901 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z5535,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u53 Z2721 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3875⟩,⟨⟨(R Z757 u111 111),(R Z5061 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1931,Z5812,Z1931,Z1931⟩,⟨(R Z2907 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4258⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4657,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R Z5215 u91 91),Z1146,Z1146⟩,⟨Z2242,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2242,Z2242⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨Z2581,(R (R Z6805 u64 64) u128 128),Z2581,Z2581⟩,Z3647⟩,⟨⟨Z618,(R Z4937 u91 91),Z618,Z618⟩,⟨(R u106 Z1743 106),Z5568,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2745 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4018 u78 78) u109 109)⟩,⟨⟨Z864,(R Z5086 u86 86),Z864,Z864⟩,⟨Z1984,Z5839,Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R (R Z7687 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4701,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R Z5286 u109 109),Z1182,Z1182⟩,⟨(R u106 Z2279 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R Z4845 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1495 u94 94),(R Z5448 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2660,Z6906,Z2660,Z2660⟩,Z3780⟩,⟨⟨Z663,Z4974,Z663,Z663⟩,⟨Z1813,(R Z5681 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2762 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4090 u109 109)⟩,⟨⟨(R Z964 u91 91),(R Z5109 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2047,Z6002,Z2047,Z2047⟩,(R u121 Z2973 121),Z4402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4414,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R Z5130 u86 86) u109 109),Z970,Z970⟩,⟨(R u57 Z2095 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u1 Z176 1),(R (R Z4733 u78 78) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),Z5294,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2285,(R (R Z6490 u64 64) u128 128),Z2285,Z2285⟩,Z3417⟩,⟨⟨(R u65 Z431 65),(R Z4856 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1505 30),(R Z5478 u91 91),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2666,(R Z6928 u46 46),Z2666,Z2666⟩,Z3792⟩,⟨⟨Z706,Z5003,Z706,Z706⟩,⟨(R u4 Z1825 4),Z5694,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4113⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4529,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z5166 u86 86) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2180 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z251,(R (R Z4754 u78 78) u86 86),Z251,Z251⟩,⟨(R u121 Z1280 121),Z5335,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R (R Z6652 u64 64) u128 128),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3498⟩,⟨⟨Z532,(R Z4886 u78 78),Z532,Z532⟩,⟨(R u63 Z1571 63),(R Z5506 u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2703,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2703,Z2703⟩,Z3839⟩,⟨⟨(R u47 Z723 47),Z5038,(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u53 Z1874 53),Z5748,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2844 117),Z7501,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4628 u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z5188 u86 86),Z1082,Z1082⟩,⟨Z2223,Z6276,Z2223,Z2223⟩,(R Z3101 u128 128)⟩,⟨⟨Z330,(R (R Z4784 u78 78) u91 91),Z330,Z330⟩,⟨(R Z1339 u94 94),Z5387,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6747 u64 64) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3591⟩,⟨⟨(R u68 Z580 68),(R Z4912 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1668 1),Z5554,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2732 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3882⟩,⟨⟨(R Z783 u32 32),(R Z5069 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1959,(R Z5820 u109 109),Z1959,Z1959⟩,⟨(R u57 Z2916 57),(R (R Z7626 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4286⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4666,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1160,Z5228,Z1160,Z1160⟩,⟨Z2267,Z6382,Z2267,Z2267⟩,Z3341⟩,⟨⟨(R (R Z384 u80 80) u104 104),(R (R Z4811 u78 78) u91 91),(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨(R u96 Z1432 96),Z5412,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2608,Z6831,Z2608,Z2608⟩,Z3696⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4950,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4029 u78 78)⟩,⟨⟨Z899,(R (R (R Z5094 u86 86) u91 91) u109 109),Z899,Z899⟩,⟨(R Z2026 u104 104),Z5848,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2942 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4483 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z5134 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u65 Z206 65),(R Z4739 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1218,Z5307,Z1218,Z1218⟩,⟨Z2313,Z6526,Z2313,Z2313⟩,Z3424⟩,⟨⟨(R Z466 u42 42),(R Z4872 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u30 Z1509 30),(R (R Z5483 u91 91) u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2677,(R (R Z6940 u80 80) u104 104),Z2677,Z2677⟩,Z3803⟩,⟨⟨Z710,(R Z5021 u109 109),Z710,Z710⟩,⟨(R u4 Z1833 4),Z5718,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4129 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5170 u86 86) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2185 106),Z6206,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3066⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4761 u78 78) u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u30 Z1300 30),(R Z5355 u109 109),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3540⟩,⟨⟨(R Z544 u91 91),(R Z4891 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1582 96),Z5525,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2710,(R Z7038 u80 80),Z2710,Z2710⟩,Z3860⟩,⟨⟨Z743,Z5049,Z743,Z743⟩,⟨(R u117 Z1903 117),(R Z5792 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z7516 u104 104),Z2878,Z2878⟩,(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4638 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1090 30),Z5199,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2235,(R Z6294 u80 80),Z2235,Z2235⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z335 4),(R Z4792 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,(R Z5393 u109 109),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6764 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3632⟩,⟨⟨(R u68 Z592 68),(R Z4918 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,(R Z5559 u109 109),Z1706,Z1706⟩,⟨(R u117 Z2738 117),(R Z7173 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3963⟩,⟨⟨(R u1 Z823 1),(R Z5074 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1972 u104 104),(R Z5825 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2930 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4682,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,(R Z5250 u109 109),Z1165,Z1165⟩,⟨(R u106 Z2271 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3355⟩,⟨⟨(R u1 Z395 1),(R Z4819 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R (R Z5423 u91 91) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2623,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2623,Z2623⟩,Z3729⟩,⟨⟨(R Z651 u109 109),(R Z4959 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1790,Z5582,Z1790,Z1790⟩,⟨(R u53 Z2755 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4041 u78 78)⟩,⟨⟨(R Z915 u86 86),(R (R Z5098 u86 86) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2031,Z5866,Z2031,Z2031⟩,⟨Z2946,(R (R Z7796 u64 64) u128 128),Z2946,Z2946⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5142 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2166 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z213 65),(R Z4744 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R (R Z5319 u91 91) u109 109),Z1235,Z1235⟩,⟨Z2388,(R Z6606 u104 104),Z2388,Z2388⟩,Z3430⟩,⟨⟨Z493,(R (R Z4877 u78 78) u109 109),Z493,Z493⟩,⟨(R u30 Z1519 30),(R Z5488 u91 91),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2689,Z6966,Z2689,Z2689⟩,Z3823⟩,⟨⟨(R u47 Z714 47),Z5027,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u4 Z1838 4),(R Z5728 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,(R Z4141 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4594,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5175 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2189,(R Z6234 u80 80),Z2189,Z2189⟩,(R Z3075 u64 64)⟩,⟨⟨Z302,(R (R Z4765 u78 78) u86 86),Z302,Z302⟩,⟨Z1317,(R Z5365 u109 109),Z1317,Z1317⟩,⟨(R u47 Z2459 47),(R (R Z6688 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3575⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1637 96),Z5530,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2716,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2716,Z2716⟩,Z3868⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5057 u86 86),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨Z2892,(R (R (R Z7556 u64 64) u104 104) u128 128),Z2892,Z2892⟩,Z4198⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4651,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1099,Z5204,Z1099,Z1099⟩,⟨Z2239,(R Z6342 u80 80),Z2239,Z2239⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z346 4),(R Z4797 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,Z5400,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6789 u46 46) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3642⟩,⟨⟨Z603,Z4930,Z603,Z603⟩,⟨(R Z1736 u42 42),(R Z5563 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2742 117),(R (R Z7198 u46 46) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u65 Z849 65),(R Z5081 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5833 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2934 121),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4697,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,(R Z5260 u109 109),Z1179,Z1179⟩,⟨Z2275,(R Z6426 u104 104),Z2275,Z2275⟩,Z3375⟩,⟨⟨(R u65 Z415 65),(R Z4824 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),(R Z5429 u91 91),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2647,(R Z6886 u80 80),Z2647,Z2647⟩,Z3756⟩,⟨⟨Z657,Z4970,Z657,Z657⟩,⟨Z1803,Z5673,Z1803,Z1803⟩,⟨(R u53 Z2759 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4061 u91 91)⟩,⟨⟨Z938,(R Z5106 u86 86),Z938,Z938⟩,⟨Z2042,(R Z5970 u80 80),Z2042,Z2042⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4518,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5159 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z2175 106),Z6142,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z228,(R Z4749 u78 78),Z228,Z228⟩,⟨(R u121 Z1268 121),(R Z5325 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6630 u104 104),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3472⟩,⟨⟨Z515,(R (R Z4881 u78 78) u109 109),Z515,Z515⟩,⟨Z1564,(R Z5492 u91 91),Z1564,Z1564⟩,⟨Z2697,(R (R Z6991 u64 64) u128 128),Z2697,Z2697⟩,Z3829⟩,⟨⟨(R u47 Z718 47),(R Z5033 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u68 Z1859 68),Z5735,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2822 53),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4610,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5180 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩,Z3094⟩,⟨⟨Z317,(R (R Z4776 u78 78) u109 109),Z317,Z317⟩,⟨(R Z1335 u94 94),(R Z5382 u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6716 u80 80),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3583⟩,⟨⟨(R u4 Z563 4),(R Z4905 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5537,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u53 Z2722 53),Z7126,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3876⟩,⟨⟨(R Z779 u32 32),(R Z5064 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R Z2908 u104 104),(R (R Z7577 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z4270⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4658,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,(R Z5219 u91 91),Z1151,Z1151⟩,⟨Z2248,Z6350,Z2248,Z2248⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z4806 u78 78) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1415 u32 32),Z5405,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2582,(R (R Z6817 u64 64) u128 128),Z2582,Z2582⟩,Z3675⟩,⟨⟨Z619,Z4938,Z619,Z619⟩,⟨Z1744,Z5569,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4021 u78 78)⟩,⟨⟨Z877,(R (R Z5088 u86 86) u91 91),Z877,Z877⟩,⟨(R u47 Z1986 47),Z5843,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2938 121),(R (R Z7704 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4338 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4710,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1186,(R Z5287 u109 109),Z1186,Z1186⟩,⟨(R u106 Z2280 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z4847 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1496 u94 94),(R Z5449 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2661,(R Z6913 u46 46),Z2661,Z2661⟩,Z3784⟩,⟨⟨(R u30 Z664 30),Z4977,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1814,(R Z5682 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2763 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4092 u109 109)⟩,⟨⟨Z966,(R Z5110 u86 86),Z966,Z966⟩,⟨Z2052,(R Z6006 u104 104),Z2052,Z2052⟩,(R u121 Z2974 121),Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R Z5131 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6030,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z180 1),(R Z4735 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1215,Z5295,Z1215,Z1215⟩,⟨Z2287,Z6506,Z2287,Z2287⟩,Z3418⟩,⟨⟨Z461,(R Z4857 u78 78),Z461,Z461⟩,⟨(R u30 Z1506 30),(R Z5479 u91 91),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2667,(R (R Z6931 u64 64) u128 128),Z2667,Z2667⟩,Z3795⟩,⟨⟨Z707,(R Z5004 u109 109),Z707,Z707⟩,⟨(R u4 Z1827 4),Z5698,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2785 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5167 u86 86) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2182 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z258,(R (R Z4756 u78 78) u86 86),Z258,Z258⟩,⟨(R Z1282 u91 91),Z5336,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2414 47),(R Z6654 u104 104),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3505⟩,⟨⟨(R Z540 u91 91),(R Z4887 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u63 Z1572 63),Z5521,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2704,(R (R Z7030 u64 64) u128 128),Z2704,Z2704⟩,Z3854⟩,⟨⟨(R u47 Z724 47),Z5039,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u53 Z1879 53),Z5750,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2845 117),Z7510,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4629 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1084 30),(R Z5190 u86 86),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2224,Z6286,Z2224,Z2224⟩,Z3102⟩,⟨⟨Z332,(R Z4785 u78 78),Z332,Z332⟩,⟨(R Z1340 u94 94),Z5388,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6748,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3601⟩,⟨⟨(R u68 Z581 68),(R (R Z4913 u86 86) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z5555,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2735 53),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3883⟩,⟨⟨(R Z784 u32 32),(R Z5070 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1968,(R Z5821 u109 109),Z1968,Z1968⟩,⟨(R u57 Z2917 57),(R (R Z7632 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4674,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R Z2268 u42 42),Z6394,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3351⟩,⟨⟨Z387,(R Z4814 u78 78),Z387,Z387⟩,⟨(R u96 Z1433 96),Z5413,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2610,(R (R Z6838 u64 64) u128 128),Z2610,Z2610⟩,Z3725⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4952 u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4037 u78 78)⟩,⟨⟨(R Z911 u86 86),(R (R Z5095 u86 86) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5850,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2943 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4359 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4486,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z5139 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),(R Z6078 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2999⟩,⟨⟨(R u65 Z207 65),(R Z4740 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1226 96),Z5310,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6529 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u106 Z476 106),(R Z4873 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u30 Z1510 30),(R (R Z5484 u91 91) u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2680,(R (R Z6942 u46 46) u80 80),Z2680,Z2680⟩,Z3805⟩,⟨⟨Z711,Z5022,Z711,Z711⟩,⟨(R u4 Z1834 4),Z5723,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩,⟨⟨⟨Z35,Z4543,Z35,Z35⟩,⟨Z1023,(R Z5172 u86 86),Z1023,Z1023⟩,⟨(R u106 Z2186 106),Z6214,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3072⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4762 u78 78) u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1302,Z5356,Z1302,Z1302⟩,⟨(R u63 (R u47 Z2420 47) 63),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3543⟩,⟨⟨(R u4 Z548 4),(R Z4892 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1587 96),Z5526,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2713,(R (R Z7052 u64 64) u128 128),Z2713,Z2713⟩,Z3861⟩,⟨⟨Z745,Z5051,Z745,Z745⟩,⟨(R u117 Z1907 117),(R Z5793 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2880 u64 64),(R (R Z7521 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4642 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1091 30),(R Z5200 u109 109),(R u30 Z1091 30),(R u30 Z1091 30)⟩,⟨(R Z2236 u111 111),(R Z6318 u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z339 4),(R Z4793 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1363,(R Z5394 u109 109),Z1363,Z1363⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨(R Z595 u80 80),(R Z4919 u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1712,(R Z5560 u109 109),Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z7184 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u65 Z840 65),(R Z5077 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1973 u104 104),(R Z5828 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2931 121),Z7662,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4683,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,Z5251,Z1176,Z1176⟩,⟨(R u106 Z2272 106),Z6402,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R Z4820 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),(R Z5424 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2634,Z6876,Z2634,Z2634⟩,Z3732⟩,⟨⟨Z653,(R Z4962 u91 91),Z653,Z653⟩,⟨Z1796,Z5584,Z1796,Z1796⟩,⟨(R u53 Z2756 53),(R Z7298 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4042 u78 78)⟩,⟨⟨(R Z916 u86 86),(R (R Z5099 u86 86) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u57 Z2947 57),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5146 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2169 106),Z6106,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z214 65),(R Z4745 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R Z5320 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2391 106),Z6622,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3469⟩,⟨⟨Z503,(R (R Z4878 u78 78) u109 109),Z503,Z503⟩,⟨(R u30 Z1520 30),(R Z5489 u91 91),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2690,(R (R Z6970 u64 64) u128 128),Z2690,Z2690⟩,Z3826⟩,⟨⟨(R u47 Z715 47),(R Z5029 u109 109),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u68 Z1848 68),(R Z5729 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2819 53),(R (R Z7470 u46 46) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4596,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5176 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u47 Z2194 47),(R Z6236 u80 80),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3087⟩,⟨⟨Z303,(R (R Z4766 u78 78) u86 86),Z303,Z303⟩,⟨Z1322,Z5366,Z1322,Z1322⟩,⟨(R u47 Z2461 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3579⟩,⟨⟨(R u4 Z557 4),(R Z4898 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),Z5533,(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2717,(R (R Z7094 u64 64) u128 128),Z2717,Z2717⟩,Z3873⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5058 u86 86) u91 91),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1925,Z5800,Z1925,Z1925⟩,⟨Z2898,(R (R Z7560 u64 64) u128 128),Z2898,Z2898⟩,Z4242⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4653,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1129,(R Z5210 u91 91),Z1129,Z1129⟩,⟨(R Z2240 u111 111),(R (R (R Z6345 u64 64) u80 80) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u4 Z347 4),(R (R Z4799 u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1398,Z5401,Z1398,Z1398⟩,⟨Z2560,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2560,Z2560⟩,Z3644⟩,⟨⟨Z609,Z4934,Z609,Z609⟩,⟨Z1739,(R Z5564 u109 109),Z1739,Z1739⟩,⟨(R u117 Z2743 117),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z5082 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1981,(R Z5835 u109 109),Z1981,Z1981⟩,⟨(R u121 Z2935 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4698,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,Z5266,Z1180,Z1180⟩,⟨Z2276,Z6442,Z2276,Z2276⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z4841 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1473 u61 61),(R (R Z5446 u91 91) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2649,(R (R Z6900 u64 64) u128 128),Z2649,Z2649⟩,Z3776⟩,⟨⟨(R u30 Z658 30),(R Z4971 u109 109),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1805,Z5674,Z1805,Z1805⟩,⟨(R u53 Z2760 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4080⟩,⟨⟨Z940,(R (R Z5107 u86 86) u109 109),Z940,Z940⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R u57 Z2953 57),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4520,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5162 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2176 106),(R Z6146 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3014 57)⟩,⟨⟨Z248,(R (R Z4751 u78 78) u86 86),Z248,Z248⟩,⟨(R u121 Z1270 121),(R Z5332 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6634,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3489⟩,⟨⟨Z518,(R Z4883 u78 78),Z518,Z518⟩,⟨(R u63 Z1566 63),(R Z5500 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2698,(R (R Z7008 u64 64) u128 128),Z2698,Z2698⟩,Z3830⟩,⟨⟨Z719,(R Z5034 u109 109),Z719,Z719⟩,⟨(R u68 Z1860 68),Z5736,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2833 117),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4158 u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4614,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5181 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z2207 47),(R Z6270 u104 104),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3098⟩,⟨⟨Z322,(R Z4777 u78 78),Z322,Z322⟩,⟨(R Z1336 u94 94),Z5383,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z6725 u104 104),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3585⟩,⟨⟨(R u4 Z564 4),(R (R Z4906 u86 86) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5538,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u53 Z2725 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3877⟩,⟨⟨Z780,(R (R Z5065 u86 86) u109 109),Z780,Z780⟩,⟨(R Z1945 u46 46),(R Z5817 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7603,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩,Z4278⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4662,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1153,(R Z5220 u91 91),Z1153,Z1153⟩,⟨Z2259,Z6358,Z2259,Z2259⟩,Z3317⟩,⟨⟨(R u68 Z361 68),(R (R Z4807 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1419 u32 32),Z5406,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2585,Z6818,Z2585,Z2585⟩,Z3690⟩,⟨⟨Z637,(R Z4944 u109 109),Z637,Z637⟩,⟨(R u106 Z1746 106),Z5570,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2748 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4023 u78 78)⟩,⟨⟨Z882,(R (R Z5090 u86 86) u91 91),Z882,Z882⟩,⟨(R u47 Z1995 47),Z5844,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2939 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4340 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4712,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1195,(R Z5288 u109 109),Z1195,Z1195⟩,⟨(R u106 Z2281 106),(R Z6470 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3390⟩,⟨⟨(R u65 Z427 65),(R Z4850 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1497 u94 94),(R Z5450 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2662,(R (R Z6916 u64 64) u128 128),Z2662,Z2662⟩,Z3786⟩,⟨⟨(R u30 Z666 30),Z4996,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1815,(R Z5683 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2780 117),(R (R Z7376 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z4094⟩,⟨⟨(R Z967 u91 91),(R Z5111 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2055,Z6010,Z2055,Z2055⟩,(R u121 (R u106 Z2975 106) 121),Z4406⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4478,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),(R Z5132 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6038,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z186 1),(R (R Z4736 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),Z5296,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2293,(R Z6510 u104 104),Z2293,Z2293⟩,Z3420⟩,⟨⟨(R Z462 u42 42),(R (R Z4868 u78 78) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u30 Z1507 30),(R (R Z5481 u91 91) u109 109),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2668,(R Z6935 u80 80),Z2668,Z2668⟩,Z3797⟩,⟨⟨Z708,Z5005,Z708,Z708⟩,⟨(R u4 Z1828 4),Z5699,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5168 u86 86) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2183 106),Z6170,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4759 u78 78) u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z6666 u104 104),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3531⟩,⟨⟨Z541,(R Z4889 u78 78),Z541,Z541⟩,⟨(R u63 Z1573 63),Z5523,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2705,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2705,Z2705⟩,Z3858⟩,⟨⟨(R u47 Z725 47),Z5040,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u53 Z1885 53),(R Z5789 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2848 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4630 u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 Z1087 30),(R Z5193 u91 91),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2225,(R (R Z6290 u64 64) u128 128),Z2225,Z2225⟩,(R Z3103 u128 128)⟩,⟨⟨Z333,(R Z4790 u78 78),Z333,Z333⟩,⟨Z1346,(R Z5390 u109 109),Z1346,Z1346⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6749 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨(R u68 Z586 68),(R Z4914 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3884⟩,⟨⟨Z811,(R Z5071 u86 86),Z811,Z811⟩,⟨Z1969,(R Z5823 u109 109),Z1969,Z1969⟩,⟨(R u57 Z2926 57),Z7635,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4678,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1163,Z5230,Z1163,Z1163⟩,⟨(R u106 Z2269 106),(R (R Z6397 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3352⟩,⟨⟨(R u1 Z389 1),(R Z4817 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1435,(R Z5419 u91 91),Z1435,Z1435⟩,⟨Z2611,(R (R Z6855 u64 64) u128 128),Z2611,Z2611⟩,Z3726⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4957 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1787,Z5579,Z1787,Z1787⟩,⟨Z2753,(R (R Z7286 u64 64) u128 128),Z2753,Z2753⟩,(R Z4038 u78 78)⟩,⟨⟨(R Z913 u86 86),(R (R Z5096 u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5857,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4489,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R Z5140 u86 86) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2163 106),Z6082,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u65 Z208 65),(R Z4742 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1228 96),(R Z5313 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2385 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3427⟩,⟨⟨(R u106 Z482 106),(R Z4874 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u30 Z1517 30),(R (R Z5485 u91 91) u109 109),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2683,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2683,Z2683⟩,Z3806⟩,⟨⟨(R u47 Z712 47),Z5025,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u4 Z1836 4),(R Z5725 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4131 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4546,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5173 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2187 106),Z6226,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z281,(R (R Z4763 u78 78) u86 86),Z281,Z281⟩,⟨(R u30 Z1305 30),Z5359,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u63 (R u47 Z2421 47) 63),Z6682,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,Z3546⟩,⟨⟨(R u4 Z551 4),(R Z4894 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1593,Z5527,Z1593,Z1593⟩,⟨Z2714,(R (R Z7067 u64 64) u128 128),Z2714,Z2714⟩,Z3862⟩,⟨⟨Z748,Z5052,Z748,Z748⟩,⟨(R u117 Z1909 117),(R Z5794 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2881 u64 64),(R (R Z7538 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4190⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4649,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u30 Z1093 30),Z5201,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2237 u111 111),(R (R Z6326 u80 80) u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z341 4),(R Z4795 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R Z5395 u109 109),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3639⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨(R Z1734 u42 42),(R Z5561 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2740 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5079 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u104 104),(R Z5829 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2932 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4686,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,Z5252,Z1177,Z1177⟩,⟨Z2273,Z6418,Z2273,Z2273⟩,Z3359⟩,⟨⟨(R u1 Z401 1),(R Z4822 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1444 u91 91),(R Z5425 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2635,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2635,Z2635⟩,Z3733⟩,⟨⟨Z654,(R Z4963 u91 91),Z654,Z654⟩,⟨Z1799,(R Z5655 u109 109),Z1799,Z1799⟩,⟨(R u53 Z2757 53),(R (R Z7303 u46 46) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4043 u78 78)⟩,⟨⟨Z917,(R (R Z5100 u86 86) u91 91),Z917,Z917⟩,⟨Z2033,Z5958,Z2033,Z2033⟩,⟨(R u57 Z2948 57),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4390 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4502,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z5157 u86 86) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2173 106),Z6114,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z218 65),(R Z4747 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z5321 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6626 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3470⟩,⟨⟨Z512,(R (R Z4879 u78 78) u109 109),Z512,Z512⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5490 u91 91),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2693,(R (R Z6981 u64 64) u128 128),Z2693,Z2693⟩,Z3827⟩,⟨⟨Z716,(R Z5030 u109 109),Z716,Z716⟩,⟨(R u68 Z1853 68),(R Z5730 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,(R Z4143 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4598,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5178 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z2196 47),Z6238,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3088⟩,⟨⟨Z310,(R (R Z4769 u78 78) u91 91),Z310,Z310⟩,⟨Z1328,Z5369,Z1328,Z1328⟩,⟨(R u47 Z2463 47),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3581⟩,⟨⟨(R u4 Z560 4),(R Z4899 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5534 u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2718,(R (R Z7106 u64 64) u128 128),Z2718,Z2718⟩,Z3874⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z5059 u86 86),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1928,Z5811,Z1928,Z1928⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4654,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1130,(R (R Z5214 u91 91) u109 109),Z1130,Z1130⟩,⟨(R Z2241 u111 111),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z4804 u78 78) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1403,Z5403,Z1403,Z1403⟩,⟨Z2576,Z6795,Z2576,Z2576⟩,Z3645⟩,⟨⟨Z615,Z4935,Z615,Z615⟩,⟨(R u106 Z1740 106),Z5567,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2744 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3994 u78 78)⟩,⟨⟨Z859,(R Z5084 u86 86),Z859,Z859⟩,⟨(R u47 Z1982 47),Z5838,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2936 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4699,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,(R Z5285 u109 109),Z1181,Z1181⟩,⟨Z2278,(R (R Z6445 u64 64) u128 128),Z2278,Z2278⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R Z4842 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z5447 u91 91),Z1485,Z1485⟩,⟨Z2659,(R Z6902 u80 80),Z2659,Z2659⟩,Z3778⟩,⟨⟨(R u30 Z660 30),Z4972,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1808,Z5675,Z1808,Z1808⟩,⟨(R u53 Z2761 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4086⟩,⟨⟨Z956,(R Z5108 u86 86),Z956,Z956⟩,⟨Z2046,Z5986,Z2046,Z2046⟩,⟨(R u57 Z2955 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4522 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5163 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2177 106),Z6150,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3015 57)⟩,⟨⟨Z249,(R (R Z4752 u78 78) u86 86),Z249,Z249⟩,⟨(R u121 Z1271 121),Z5333,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6646,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3491⟩,⟨⟨Z523,(R Z4884 u78 78),Z523,Z523⟩,⟨(R u63 Z1568 63),(R Z5503 u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2699,(R (R Z7015 u64 64) u128 128),Z2699,Z2699⟩,Z3835⟩,⟨⟨(R u47 Z720 47),Z5036,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u68 Z1864 68),Z5745,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2835 117),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4622 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5185 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2217,(R Z6272 u104 104),Z2217,Z2217⟩,(R Z3099 u128 128)⟩,⟨⟨Z327,(R Z4781 u78 78),Z327,Z327⟩,⟨(R Z1337 u94 94),Z5385,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R Z6730 u64 64) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u111 111) u128 128)⟩,Z3586⟩,⟨⟨(R u4 Z566 4),(R Z4907 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5551 u109 109),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u53 Z2726 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3880⟩,⟨⟨(R Z781 u32 32),(R Z5066 u86 86),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1955,(R Z5818 u109 109),Z1955,Z1955⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7611 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4664,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1157,Z5226,Z1157,Z1157⟩,⟨(R Z2264 u42 42),Z6370,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3331⟩,⟨⟨(R u68 Z366 68),(R (R Z4809 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1420 u32 32),Z5408,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2602,Z6827,Z2602,Z2602⟩,Z3691⟩,⟨⟨Z639,Z4945,Z639,Z639⟩,⟨(R u106 Z1749 106),Z5572,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2749 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4024 u78 78)⟩,⟨⟨Z885,(R (R Z5091 u86 86) u91 91),Z885,Z885⟩,⟨(R (R Z2024 u104 104) u111 111),Z5845,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2940 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4714,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1198,(R Z5289 u109 109),Z1198,Z1198⟩,⟨(R u106 Z2282 106),Z6486,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R (R Z4851 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u94 94),(R (R Z5456 u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2663,(R Z6917 u80 80),Z2663,Z2663⟩,Z3787⟩,⟨⟨(R u30 Z669 30),Z4997,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z4098⟩,⟨⟨(R Z968 u91 91),(R Z5112 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2056,Z6022,Z2056,Z2056⟩,(R u121 Z2976 121),Z4410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22061 ok22061)
