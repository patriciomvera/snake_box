import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26688 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1144052852273938476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 17181728956) (lf 15638012101) (lf 15638012101)) (lf 13282128667113555558440)) (node (node (lf 1812045835) (lf 3359091) (lf 1812045835) (lf 1812045835)) (node (lf 7583686701) (lf 963870383332311094) (lf 7583686701) (lf 7583686701)) (node (lf 15101206729) (lf 990899679556829196) (lf 15101206729) (lf 15101206729)) (lf 974931)) (node (node (lf 12147957909) (lf 1026938371845161046) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 1022418279878557708) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 140752253534230) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1153056760913527000)) (node (node (lf 12684845197) (lf 123155906429024) (lf 12684845197) (lf 12684845197)) (node (lf 139650796044470) (lf 1022407286104293408) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401054597152) (lf 8560226100085774745656) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260685))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 1144016568389681198) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 1022435875957178438) (lf 1679437) (lf 1679437)) (lf 811083)) (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691405331) (lf 1026922977138868282) (lf 3691405331) (lf 3691405331)) (node (lf 12544308436063486623812) (lf 846767998940528654) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1859795)) (node (node (lf 1253401) (lf 102265185058860) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 124807187382286) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675210) (lf 8560118000500578123808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 208915598884980)) (node (node (lf 990895282853200012) (lf 125351036829740) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161633475) (lf 1022418281489170468) (lf 14161633475) (lf 14161633475)) (node (lf 123709622460577) (lf 140753059151976) (lf 123709622460577) (lf 123709622460577)) (lf 3227927))) (node (node (node (lf 122887) (lf 3359067) (lf 122887) (lf 122887)) (node (lf 335911) (lf 1144034160575987758) (lf 335911) (lf 335911)) (node (lf 121509793800333) (lf 17181728988) (lf 121509793800333) (lf 121509793800333)) (lf 1663147)) (node (node (lf 139277) (lf 125351036813317) (lf 139277) (lf 139277)) (node (lf 11363716797751741530148) (lf 119854284357716) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 1153003977911222292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023543)) (node (node (lf 14563877013) (lf 10604118062) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 124809334915092) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 990906277968871456) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544365527102)) (node (node (lf 105014032031887) (lf 100063074762796) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026932878649892996) (lf 1022425978204897318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859747) (lf 999920077514719312) (lf 1859747) (lf 1859747)) (lf 3195173))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 981883682330198068) (lf 1400875) (lf 1400875)) (node (lf 1071978771065159878) (lf 7674539165976971395084) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8523751535)) (node (node (lf 10134659219) (lf 1026919680147488820) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 9372081016405773746266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 140752253517844) (lf 135804116066455) (lf 135804116066455)) (lf 16577650871)) (node (node (lf 14698111123) (lf 102265185501242) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1022439171270885398) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 1044956070835716132) (lf 14967070879) (lf 14967070879)) (lf 3227907)) (node (node (lf 1297089471455625232) (lf 1035945568885194796) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 140754334187576) (lf 4899528773) (lf 4899528773)) (lf 65427989127207) (lf 3424565)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 837769590141796398) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1022431477373730878) (lf 1663051) (lf 1663051)) (lf 15638257865)) (node (node (lf 10403029131) (lf 3506547) (lf 10403029131) (lf 10403029131)) (node (lf 368681) (lf 1026920778115612726) (lf 368681) (lf 368681)) (node (lf 5839167571) (lf 1153040261258608652) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 84023517546404981246148614) (lf 1026943869403299936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 1022424876948422668) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384969) (lf 1153009475872096282) (lf 14564384969) (lf 14564384969)) (lf 1153056760108089528)) (node (node (lf 12684894357) (lf 1144039660281905252) (lf 12684894357) (lf 12684894357)) (node (lf 516153) (lf 124807187529760) (lf 516153) (lf 516153)) (node (lf 123710025179345) (lf 140752253812792) (lf 123710025179345) (lf 123710025179345)) (lf 3244303))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 112157702848558) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386436) (lf 140752723689542) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1958125)) (node (node (lf 1215980696489771014) (lf 3441023) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550840499) (lf 9372080998813587701818) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486509076) (lf 882808890587643918) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8389566565)) (node (node (lf 5972893719) (lf 119857371365420) (lf 5972893719) (lf 5972893719)) (node (lf 12416639145) (lf 124809334865934) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 7674701306558673305632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037)) (node (node (lf 88521357615247) (lf 139646432821292) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042021443) (lf 1022424878559035428) (lf 55531042021443) (lf 55531042021443)) (node (lf 8302034753247350751392) (lf 7674737355146901635140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195163))) (node (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 126451354222638) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 140753059471464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194637)) (node (node (lf 663569) (lf 9060614188) (lf 663569) (lf 663569)) (node (lf 101716973740197) (lf 139646433362004) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 8560009907512451268628) (lf 122610110881991) (lf 122610110881991)) (lf 7986798679)) (node (node (lf 1269787) (lf 1008905283181477940) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 140754333892628) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195735) (lf 1153040262600785952) (lf 123710025195735) (lf 123710025195735)) (lf 141304358756543)) (node (node (lf 122606218043535) (lf 963872580610506796) (lf 122606218043535) (lf 122606218043535)) (node (lf 12027736542807803314182) (lf 1044959919260631078) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 1153049061915164752) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326245))) (node (node (node (lf 1646727) (lf 3178857) (lf 1646727) (lf 1646727)) (node (lf 12550758563) (lf 9371972909123995729972) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065127054) (lf 7674566187574735667212) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8523735087)) (node (node (lf 10403111059) (lf 1144013269854748677) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1144037459111051360) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 7674566193072293806102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577798361)) (node (node (lf 102815008776339) (lf 112160790151244) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 1022407285701640218) (lf 4228309039) (lf 4228309039)) (node (lf 140202699579551) (lf 1153030367398641702) (lf 140202699579551) (lf 140202699579551)) (lf 3514795)) (node (node (lf 123705863954577) (lf 119854284357676) (lf 123705863954577) (lf 123705863954577)) (node (lf 5436416069) (lf 124807724630084) (lf 5436416069) (lf 5436416069)) (lf 135805324288167) (lf 3424567)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 99517145063587) (lf 1035927976698888238) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679563) (lf 1022425980218163268) (lf 1679563) (lf 1679563)) (lf 1049465172316979368)) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 925713) (lf 918836586081779770) (lf 925713) (lf 925713)) (node (lf 14430134467) (lf 1153002877996924942) (lf 14430134467) (lf 14430134467)) (lf 2007267)) (node (node (lf 118208171532435) (lf 126451354222597) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 124809334849548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1153035864151556122) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 14832607393) (lf 98959536537644) (lf 14832607393) (lf 14832607393)) (node (lf 175926021652512) (lf 1022431475360464928) (lf 175926021652512) (lf 175926021652512)) (node (lf 141302345490593) (lf 120959433932868) (lf 141302345490593) (lf 141302345490593)) (lf 3178773))) (node (node (node (lf 106501) (lf 3539285) (lf 106501) (lf 106501)) (node (lf 127005875298467) (lf 123151745450030) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (lf 1941675)) (node (node (lf 10671480971) (lf 8926167047) (lf 10671480971) (lf 10671480971)) (node (lf 12282388643) (lf 1008918474234003532) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 1153030365788028942) (lf 52232775721031) (lf 52232775721031)) (lf 7852564533)) (node (node (lf 3825475609) (lf 139648580960300) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 1022408384810631188) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353243) (lf 1153025968949411872) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131196)) (node (node (lf 105014166282391) (lf 98961684070444) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 124809335046180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746396616225063072) (lf 1153040265016705092) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3211553))) (node (node (node (lf 204807) (lf 3318163) (lf 204807) (lf 204807)) (node (lf 7046897705) (lf 1144052852273938478) (lf 7046897705) (lf 7046897705)) (node (lf 14027415751) (lf 5903624713299868942348) (lf 14027415751) (lf 14027415751)) (lf 7315693613)) (node (node (lf 10805715085) (lf 126450682675205) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 1035945569556414550) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 990893083023835156) (lf 119311441649815) (lf 119311441649815)) (lf 2023655)) (node (node (lf 1270064574753816586) (lf 1008906382693105718) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 103364160151574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862871) (lf 8560289137286418513952) (lf 140202833862871) (lf 140202833862871)) (lf 9408965512754617893054)) (node (node (lf 8191075032088930599054) (lf 112157702848556) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 124807187726392) (lf 15503794375) (lf 15503794375)) (node (lf 134705812644005) (lf 140753059414120) (lf 134705812644005) (lf 134705812644005)) (lf 3260711))) (node (node (node (lf 1384593) (lf 3309929) (lf 1384593) (lf 1384593)) (node (lf 24741897609229) (lf 1144013269855240244) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 7674593209172499939340) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489)) (node (node (lf 1220629) (lf 1008918475777507404) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1135033558256975974) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 7674674279463350894614) (lf 53332287348821) (lf 53332287348821)) (lf 17248985273)) (node (node (lf 120409073868939) (lf 1008923974879150166) (lf 120409073868939) (lf 120409073868939)) (node (lf 69823216705591) (lf 1022421579353014298) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 7674701319752812838968) (lf 53332690018385) (lf 53332690018385)) (lf 3211529)) (node (node (lf 2885984291) (lf 1035953265466703916) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 118759873077336) (lf 7047094345) (lf 7047094345)) (lf 9076870068535266394310) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 102260219002926) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1794251) (lf 1022439174357893188) (lf 1794251) (lf 1794251)) (lf 892971)) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187619) (lf 981886980865081402) (lf 3557187619) (lf 3557187619)) (node (lf 981902380672499858) (lf 7674566188674247294990) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023635)) (node (node (lf 7895918115861830975622) (lf 139647037456496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 140754333827084) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1153011675298037792) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2056411)) (node (node (lf 14832607373) (lf 5637521452) (lf 14832607373) (lf 14832607373)) (node (lf 13356277955) (lf 1044959918857977888) (lf 13356277955) (lf 13356277955)) (node (lf 141302345474257) (lf 120960776110168) (lf 141302345474257) (lf 141302345474257)) (lf 3293461))) (node (node (node (lf 1155205) (lf 3227993) (lf 1155205) (lf 1155205)) (node (lf 1035927981128999046) (lf 1035945568885194798) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912724033677) (lf 1044959922616074328) (lf 114912724033677) (lf 114912724033677)) (lf 1958059)) (node (node (lf 2214731791) (lf 3087368199) (lf 2214731791) (lf 2214731791)) (node (lf 6863008549520194945170) (lf 1035940071998275660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1153043559927758862) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 10805780631) (lf 117658348077102) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 1022421578950361108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353229) (lf 1153029267484344352) (lf 16980353229) (lf 16980353229)) (lf 2089087)) (node (node (lf 122608365609119) (lf 1135006070465789996) (lf 122608365609119) (lf 122608365609119)) (node (lf 918844288368394372) (lf 103365233893414) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811043) (lf 8560226107782356140102) (lf 811043) (lf 811043)) (lf 3359011))) (node (node (node (lf 598033) (lf 3490145) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 98963563380788) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 1153002877862707212) (lf 14027382927) (lf 14027382927)) (lf 16980484325)) (node (node (lf 1204243) (lf 819754097288069172) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1026940569324912730) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 990899680093700116) (lf 118211661586583) (lf 118211661586583)) (lf 17114783959)) (node (node (lf 10671579275) (lf 963872585442574394) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 1022425977131155478) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967070935) (lf 882808892064038948) (lf 14967070935) (lf 14967070935)) (lf 141304291885280)) (node (node (lf 8191210140077751713934) (lf 7516880940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044291) (lf 1022435875017654328) (lf 127008023044291) (lf 127008023044291)) (lf 9003074085041039229124) (lf 3440941))) (node (node (node (lf 1646761) (lf 3457387) (lf 1646761) (lf 1646761)) (node (lf 3154436111) (lf 918834385179476022) (lf 3154436111) (lf 3154436111)) (node (lf 101553901350691461164236816) (lf 882808890453426188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 958563)) (node (node (lf 10182981044251920580612) (lf 117656804573268) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 1022401787203895308) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332377) (lf 990900779739562006) (lf 53332287332377) (lf 53332287332377)) (lf 17248887001)) (node (node (lf 14832378011) (lf 1026940572411920474) (lf 14832378011) (lf 14832378011)) (node (lf 140200551866551) (lf 124809334964250) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457315920) (lf 7674728341350577111096) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217)) (node (node (lf 12013838499) (lf 1135033558256893996) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 122058407960670) (lf 14564270279) (lf 14564270279)) (lf 1908841) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 98961684070446) (lf 24741763391523) (lf 24741763391523)) (node (lf 14564335817) (lf 17181409403) (lf 14564335817) (lf 14564335817)) (lf 13282160193960348811304)) (node (node (lf 2885787659) (lf 3391859) (lf 2885787659) (lf 2885787659)) (node (lf 7583686697) (lf 981884781841825846) (lf 7583686697) (lf 7583686697)) (node (lf 15101206673) (lf 1153030365653811212) (lf 15101206673) (lf 15101206673)) (lf 974899)) (node (node (lf 810731505810817156) (lf 117656670568534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 103363489062924) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 1153049058022850582) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153056760913526968)) (node (node (lf 14832328845) (lf 1135030262003892320) (lf 14832328845) (lf 14832328845)) (node (lf 1144019321196298398) (lf 1022408385615937568) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025212121) (lf 1153035866164822072) (lf 123710025212121) (lf 123710025212121)) (lf 3326221))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 112155823800366) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 124809335324742) (lf 44535388921869) (lf 44535388921869)) (lf 811051)) (node (node (lf 13758472331) (lf 3359103) (lf 13758472331) (lf 13758472331)) (node (lf 3959840803) (lf 1035930176393625658) (lf 3959840803) (lf 3959840803)) (node (lf 12544182333624451366932) (lf 1153012773601722382) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1859763)) (node (node (lf 1677910037) (lf 112160789856300) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 1022424877082640398) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1153022670414479392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 208915598884972)) (node (node (lf 990895282450497676) (lf 126450682675244) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8338874188302428700867) (lf 103365099675684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441441) (lf 1153035866567475262) (lf 141302345441441) (lf 141302345441441)) (lf 3277079))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 123152819290158) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 17181925596) (lf 130306960629901) (lf 130306960629901)) (lf 9224444023323630321834)) (node (node (lf 5435957261) (lf 126450682658821) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 123152819290196) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110882003) (lf 1153006176934510612) (lf 122610110882003) (lf 122610110882003)) (lf 8523800679)) (node (node (lf 12416458905) (lf 139648580960302) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559979) (lf 1022439171136667668) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 8191291205416773091360) (lf 69825498701911) (lf 69825498701911)) (lf 115457101795695841518534718)) (node (node (lf 122606218076303) (lf 1144014369366392876) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 1022431475763118118) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044956073788506192) (lf 1876069) (lf 1876069)) (lf 3227941))) (node (node (node (lf 1187975) (lf 3506533) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 1008905280094470196) (lf 3154485291) (lf 3154485291)) (node (lf 999913480043151502) (lf 1153006176397639692) (lf 999913480043151502) (lf 999913480043151502)) (lf 7584210991)) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 1026943867859796064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 1153049057888632852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249001705)) (node (node (lf 12550627467) (lf 1144016570537721914) (lf 12550627467) (lf 12550627467)) (node (lf 4228341815) (lf 1044959918186889238) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612319) (lf 8191183122324250886182) (lf 140202699612319) (lf 140202699612319)) (lf 3260675)) (node (node (lf 10805829785) (lf 117655261069356) (lf 10805829785) (lf 10805829785)) (node (lf 5436416071) (lf 104466221916222) (lf 5436416071) (lf 5436416071)) (lf 57731273252903) (lf 3473717)))) (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 918834384642424878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1022435875420307518) (lf 6107537483) (lf 6107537483)) (lf 15638257833)) (node (node (lf 13624254603) (lf 3539315) (lf 13624254603) (lf 13624254603)) (node (lf 7583670313) (lf 1035927977370370102) (lf 7583670313) (lf 7583670313)) (node (lf 6107603027) (lf 140752253452300) (lf 6107603027) (lf 6107603027)) (lf 111830139851395718072385586)) (node (node (lf 118208171548823) (lf 123154228707424) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 1022425976460066828) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 140750106083354) (lf 14564384921) (lf 14564384921)) (lf 1153055660596461752)) (node (node (lf 14832378005) (lf 126454441312358) (lf 14832378005) (lf 14832378005)) (node (lf 4228325409) (lf 1022421579755667488) (lf 4228325409) (lf 4228325409)) (node (lf 123710025179297) (lf 8560289150480558047288) (lf 123710025179297) (lf 123710025179297)) (lf 3260687))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1144026463994478638) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124497688531386380) (lf 1022435876628267088) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1941731)) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 112157702914124) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 140750105985038) (lf 1761367) (lf 1761367)) (lf 8389566549)) (node (node (lf 2214797333) (lf 123155906297900) (lf 2214797333) (lf 2214797333)) (node (lf 12416639129) (lf 140752723230734) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218715) (lf 990896382364074016) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653501)) (node (node (lf 105014166282395) (lf 819754091852234796) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 1022425978070679588) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 8560181070686570725444) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 1144040757645852718) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 5903597691702104670220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194605)) (node (node (lf 9731956877) (lf 139646432804869) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 981902374027870294) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 1153009475469443092) (lf 135804653084887) (lf 135804653084887)) (lf 7986798647)) (node (node (lf 50031738707987) (lf 98966650617908) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911211163) (lf 1022401787874983958) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 999920074293493792) (lf 15101321435) (lf 15101321435)) (lf 9445881521099734106334)) (node (node (lf 122608365592727) (lf 102262098051116) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821732469624815622) (lf 140752723427366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 999920078051590232) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407))) (node (node (node (lf 1187973) (lf 3211625) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 1035926877858742324) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770662473870) (lf 1153009474932572172) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114718439)) (node (node (lf 12013723795) (lf 1144013269854748679) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1035953266137808996) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061472918) (lf 8560009908611962896406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577798329)) (node (node (lf 102815008776331) (lf 1144026466142371916) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 1022418280818081818) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 8191327237512327004198) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 1144034160575987756) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973286981) (lf 108864268427334) (lf 5973286981) (lf 5973286981)) (lf 128108608413863) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 100063074762798) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 1022431477776384068) (lf 14698520779) (lf 14698520779)) (lf 909421)) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9371864826031473524794) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6124994650483552600078) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 118209782145171) (lf 138546787516421) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1022439170599796748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 140752253567002) (lf 52232909840411) (lf 52232909840411)) (lf 1007675)) (node (node (lf 12684796045) (lf 100059182383148) (lf 12684796045) (lf 12684796045)) (node (lf 1597507) (lf 1022435873407041568) (lf 1597507) (lf 1597507)) (node (lf 123709890961617) (lf 140750643232836) (lf 123709890961617) (lf 123709890961617)) (lf 3195157))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 819747502366670982) (lf 126450682986542) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121509793849485) (lf 140752723771472) (lf 121509793849485) (lf 121509793849485)) (lf 1958115)) (node (node (lf 711647915559436422) (lf 10604290160) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 9371954907919625748556) (lf 12282388627) (lf 12282388627)) (node (lf 65427317923927) (lf 1153035863346249742) (lf 65427317923927) (lf 65427317923927)) (lf 7852433461)) (node (node (lf 5972959257) (lf 100066161770542) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1022418280415428628) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 7305793446681575456800) (lf 139103322218701) (lf 139103322218701)) (lf 9445872513900345000124)) (node (node (lf 122606352326807) (lf 963869282075574316) (lf 122606352326807) (lf 122606352326807)) (node (lf 97926681115941660810297348) (lf 1044959919126413348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 1044956072983199812) (lf 827491) (lf 827491)) (lf 3244321))) (node (node (node (lf 598023) (lf 3342687) (lf 598023) (lf 598023)) (node (lf 11342766245) (lf 837768494254080052) (lf 11342766245) (lf 11342766245)) (node (lf 14027415695) (lf 6051198665889813790732) (lf 14027415695) (lf 14027415695)) (lf 8389501005)) (node (node (lf 14026940557) (lf 8926396462) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 1135024762163953750) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 1153022669609173012) (lf 135804250415255) (lf 135804250415255)) (lf 2023639)) (node (node (lf 1270064576834265106) (lf 100066162245686) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 124807187447830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025162911) (lf 1153043561135718432) (lf 123710025162911) (lf 123710025162911)) (lf 17249067261)) (node (node (lf 8191210140627843104918) (lf 1144026463994478636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023060679) (lf 1022421581366280248) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 1153049062854688862) (lf 128108474179749) (lf 128108474179749)) (lf 3309863))) (node (node (node (lf 1646737) (lf 3342697) (lf 1646737) (lf 1646737)) (node (lf 3020201997) (lf 9372080995515052818484) (lf 3020201997) (lf 3020201997)) (node (lf 12396644407632368042000) (lf 1153012773467504652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7584161873)) (node (node (lf 46732801122323) (lf 112159246647372) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170161703) (lf 1144052852273938544) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 990893083158052886) (lf 48934106603593) (lf 48934106603593)) (lf 16443580633)) (node (node (lf 10805797013) (lf 117658348290134) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 1022424877887946778) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 8191210153817619808312) (lf 53332690018337) (lf 53332690018337)) (lf 3227913)) (node (node (lf 87650737709102135901454371) (lf 125351842578476) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047159881) (lf 124809066807384) (lf 7047159881) (lf 7047159881)) (lf 9076870068535266394278) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 963872580610506798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663115) (lf 1044959921273897028) (lf 1663115) (lf 1663115)) (lf 909411)) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187603) (lf 9298140900131284402234) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 990879888481452046) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 7896026202252887867526) (lf 1144052852273938439) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 1022405085873045518) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825607806998102042) (lf 7674593220167616217120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379)) (node (node (lf 846764701211852940) (lf 117653515911212) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 13624713411) (lf 140748226584608) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 140751985410136) (lf 123709890896033) (lf 123709890896033)) (lf 3326229))) (node (node (node (lf 1220741) (lf 3277145) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 117655261069358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960662733) (lf 140752723837016) (lf 130306960662733) (lf 130306960662733)) (lf 1859787)) (node (node (lf 139279) (lf 9060073516) (lf 139279) (lf 139279)) (node (lf 1482805) (lf 1144026463994773580) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1153049057485979662) (lf 65426780905495) (lf 65426780905495)) (lf 16980549861)) (node (node (lf 12416393367) (lf 119857371365422) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 1022424877485293588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1135030266232520908) (lf 990900780410650656) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 14093884496544902529118)) (node (node (lf 87421577519247) (lf 837769590141796396) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 124807187578918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 1153035867104346182) (lf 1876195) (lf 1876195)) (lf 3424547))) (node (node (node (lf 335897) (lf 3514795) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 1144013269855010868) (lf 15637749925) (lf 15637749925)) (node (lf 14966988943) (lf 5903633720499123699724) (lf 14966988943) (lf 14966988943)) (lf 15906676941)) (node (node (lf 1543675923) (lf 98961684070407) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 1035947768579670106) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1153029266679037972) (lf 135804653068487) (lf 135804653068487)) (lf 17114783927)) (node (node (lf 12550660251) (lf 981886983952089146) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 1022431474689376278) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 120958896865316) (lf 140202699612375) (lf 140202699612375)) (lf 3162371)) (node (node (lf 1318945) (lf 139646433132588) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 124809335210040) (lf 15503909063) (lf 15503909063)) (lf 9003074085041039229092) (lf 3457325))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 4228243471) (lf 918834387058524214) (lf 4228243471) (lf 4228243471)) (node (lf 14027432137) (lf 140750105968652) (lf 14027432137) (lf 14027432137)) (lf 958547)) (node (node (lf 83418980840614172431630340) (lf 123154362794068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 1022405085738827788) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 1153030366324899862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 17248886969)) (node (node (lf 10403094669) (lf 119857371545690) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866527) (lf 1022439171539320858) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457315872) (lf 990900782021263416) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178765)) (node (node (lf 11476983971) (lf 1144040757645852716) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 127555966140515) (lf 15638012103) (lf 15638012103)) (lf 62129454243941) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 98963563118638) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 17181925564) (lf 15638077641) (lf 15638077641)) (lf 13282160193960214593576)) (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 385041) (lf 1008906379606097974) (lf 385041) (lf 385041)) (node (lf 1008921229187940496) (lf 8560226075896518934540) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 811091)) (node (node (lf 10256632912558071889926) (lf 117656804786262) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802102669463) (lf 124807187365900) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210304249880) (lf 7674566195271317061658) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1153056760913395896)) (node (node (lf 14832607387) (lf 1144037461258649696) (lf 14832607387) (lf 14832607387)) (node (lf 139650796044446) (lf 1022418281220735008) (lf 139650796044446) (lf 139650796044446)) (node (lf 141302345490653) (lf 999920075904106552) (lf 141302345490653) (lf 141302345490653)) (lf 3162383))) (node (node (node (lf 1335435) (lf 3260753) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 963882476215304238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1022439174492110918) (lf 42336231399437) (lf 42336231399437)) (lf 614443)) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840787) (lf 1135009369001164858) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623764) (lf 990893082621181966) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1728691)) (node (node (lf 2214797335) (lf 10603888684) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 1022431474152505358) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029609626) (lf 882808891795603488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1711436586065756268)) (node (node (lf 990895282853150860) (lf 7516569644) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1613893) (lf 124807187562532) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 1153040264614051902) (lf 141302345375905) (lf 141302345375905)) (lf 3326231))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 125351842578478) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 1044959923018727518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194661)) (node (node (lf 270353) (lf 8926396460) (lf 270353) (lf 270353)) (node (lf 11363716796102272647188) (lf 125351842578516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748167) (lf 6789122476433113088020) (lf 119311441748167) (lf 119311441748167)) (lf 8523800663)) (node (node (lf 14563942553) (lf 837768497341087796) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 1044959918052671508) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 8560226086891635212320) (lf 69825364451415) (lf 69825364451415)) (lf 141304358953151)) (node (node (lf 122608365592731) (lf 918836583665713196) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630687899719) (lf 1022435873809694758) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 140752254009424) (lf 57731139018789) (lf 57731139018789)) (lf 3260709))) (node (node (node (lf 1253511) (lf 3539301) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 9371954894725486215220) (lf 3959791659) (lf 3959791659)) (node (lf 1071971074081079438) (lf 6125039685380314759180) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8523735143)) (node (node (lf 12013707411) (lf 98963563118597) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1035951067114553440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1153006177068728342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249001689)) (node (node (lf 14698111115) (lf 981896879556739148) (lf 14698111115) (lf 14698111115)) (node (lf 4228341807) (lf 140752723296278) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 8560118003799113007142) (lf 17114587351) (lf 17114587351)) (lf 3326211)) (node (node (lf 10805829777) (lf 1144031961552699436) (lf 10805829777) (lf 10805829777)) (node (lf 5973286983) (lf 124807321976894) (lf 5973286983) (lf 5973286983)) (lf 108203214782563847118798886) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 100061195714606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521091) (lf 124809335259198) (lf 6107521091) (lf 6107521091)) (lf 15638241481)) (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (node (lf 925741) (lf 1135007169977909302) (lf 925741) (lf 925741)) (node (lf 6107619411) (lf 1153043559793541132) (lf 6107619411) (lf 6107619411)) (lf 2023669)) (node (node (lf 118209782161559) (lf 123154362925152) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 1022431474018287628) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1153029267081691162) (lf 15101272265) (lf 15101272265)) (lf 1024123)) (node (node (lf 12684894349) (lf 138549069316208) (lf 12684894349) (lf 12684894349)) (node (lf 516129) (lf 1022424878290599968) (lf 516129) (lf 516129)) (node (lf 141302345490641) (lf 1153043562746331192) (lf 141302345490641) (lf 141302345490641)) (lf 3293455))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 117653516222510) (lf 100616656707747) (lf 100616656707747)) (node (lf 12249124496039062568972) (lf 124809335406672) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056429)) (node (node (lf 1215997189231337478) (lf 3506559) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12148170899) (lf 963882477960216652) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721043) (lf 1153025967741452302) (lf 52232775721043) (lf 52232775721043)) (lf 8389566517)) (node (node (lf 3825410069) (lf 10604118060) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 140754333843470) (lf 12416622761) (lf 12416622761)) (node (lf 15101305051) (lf 8191210140623480274976) (lf 15101305051) (lf 15101305051)) (lf 141304224522429)) (node (node (lf 122606352326811) (lf 837768490630152236) (lf 122606352326811) (lf 122606352326811)) (node (lf 55531042086981) (lf 1022431475628900388) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 1153030369411907652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 466985) (lf 138546787516462) (lf 466985) (lf 466985)) (node (lf 8707854107422429315212) (lf 7674485122781442850828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389501029)) (node (node (lf 10805715087) (lf 139646432804871) (lf 10805715087) (lf 10805715087)) (node (lf 103915996995749) (lf 1008923971792142422) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 1153011674492731412) (lf 122610110881943) (lf 122610110881943)) (lf 7986667575)) (node (node (lf 50031738707979) (lf 1144013272002838580) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 1022405086409916438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195679) (lf 1044956070567280672) (lf 123710025195679) (lf 123710025195679)) (lf 9445881521099734106302)) (node (node (lf 122608365592719) (lf 963882476215304236) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027736550504451858438) (lf 140754334040102) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 130307766132933) (lf 1044957174105440350) (lf 130307766132933) (lf 130307766132933)) (lf 3211559))) (node (node (node (lf 1646725) (lf 3228009) (lf 1646725) (lf 1646725)) (node (lf 102266058326154) (lf 9371981916323250487348) (lf 102266058326154) (lf 102266058326154)) (node (lf 1712209) (lf 846766899294666764) (lf 1712209) (lf 1712209)) (lf 1958119)) (node (node (lf 14161207443) (lf 1144016568389681159) (lf 14161207443) (lf 14161207443)) (node (lf 65425170178103) (lf 1135032458745348196) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798001593970114710) (lf 1153009475603660822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577667257)) (node (node (lf 120409073901723) (lf 10604118100) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 103364428587034) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194654) (lf 1044938479991849016) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3383707)) (node (node (lf 1335331) (lf 123152819290156) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 114361826566224) (lf 7047028805) (lf 7047028805)) (lf 131407143297191) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 1144014369366392878) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 1022435875822960708) (lf 13758980235) (lf 13758980235)) (lf 893027)) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 102262098264122) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1153003977508569102) (lf 14698569923) (lf 14698569923)) (lf 2007219)) (node (node (lf 118209782210711) (lf 138546787516423) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1044959917515800588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696389844703002698) (lf 1153049058291286042) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 2072827)) (node (node (lf 14832279693) (lf 102258474074156) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 124809335013408) (lf 4765294659) (lf 4765294659)) (node (lf 141302345474265) (lf 140750777450566) (lf 141302345474265) (lf 141302345474265)) (lf 3227925))) (node (node (node (lf 303109) (lf 3178841) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 7516880942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 124809335472216) (lf 121510062301381) (lf 121510062301381)) (lf 2056431)) (node (node (lf 1187857) (lf 10604306544) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1026932872743518284) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1153040261392826382) (lf 52232775720983) (lf 52232775720983)) (lf 2072821)) (node (node (lf 5973155865) (lf 102265185058862) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 103364025933844) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 7674728328156437577760) (lf 15101305037) (lf 15101305037)) (lf 9445872513899808129212)) (node (node (lf 105014166282383) (lf 981883680853491756) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943860034904068) (lf 140752723410980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 140752253911108) (lf 843875) (lf 843875)) (lf 3277089))) (node (node (node (lf 204805) (lf 3375457) (lf 204805) (lf 204805)) (node (lf 12416524455) (lf 918833287546896436) (lf 12416524455) (lf 12416524455)) (node (lf 14966988999) (lf 7231790286609372577804) (lf 14966988999) (lf 14966988999)) (lf 8389500973)) (node (node (lf 14027071633) (lf 7516569607) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 1144031961552912470) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 120958896734228) (lf 122609976631495) (lf 122609976631495)) (lf 2023607)) (node (node (lf 1270064576834265098) (lf 918836589168787514) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227823600260169882) (lf 1022421579084578838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 1153049058693939232) (lf 17114603743) (lf 17114603743)) (lf 17249067233)) (node (node (lf 8191210140627843104910) (lf 117653516222508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14430036163) (lf 1022424879901212728) (lf 14430036163) (lf 14430036163)) (lf 130307497435301) (lf 3326247))) (node (node (node (lf 1384601) (lf 3359083) (lf 1384601) (lf 1384601)) (node (lf 11068532857727317475340) (lf 837769593765707830) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716465226405969936) (lf 7674674273965792755724) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13577312605488510992464)) (node (node (lf 46732801155093) (lf 1144026463994478597) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 16845865059) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 140750106050582) (lf 53332287348809) (lf 53332287348809)) (lf 16443580601)) (node (node (lf 10805797005) (lf 1144031963700510806) (lf 10805797005) (lf 10805797005)) (node (lf 69823216672815) (lf 1022431474957811738) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 8560145035292481929272) (lf 53332689952801) (lf 53332689952801)) (lf 3260681)) (node (node (lf 11208532131) (lf 1135032458745249836) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 14765490275) (lf 13490512069) (lf 13490512069)) (lf 9076843046387410583718) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 1035930175722176558) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698504387) (lf 140752723673156) (lf 14698504387) (lf 14698504387)) (lf 909387)) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959873587) (lf 1008908578629353530) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1153009475066789902) (lf 48933972254741) (lf 48933972254741)) (lf 2056419)) (node (node (lf 7896026205551489900678) (lf 10603577388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813353) (lf 1022408384407977998) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350171) (lf 7674674284960909033504) (lf 122610379350171) (lf 122610379350171)) (lf 1711436586065756268)) (node (node (lf 990879889287708812) (lf 119852807602220) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 14161584323) (lf 140752723378208) (lf 14161584323) (lf 14161584323)) (node (lf 141302345474209) (lf 17181671612) (lf 141302345474209) (lf 141302345474209)) (lf 3162391))) (node (node (node (lf 1351813) (lf 3293529) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1144031961552699438) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 124809469722718) (lf 121510062301325) (lf 121510062301325)) (lf 1859755)) (node (node (lf 5435957263) (lf 98959536521221) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 9372081008709192351820) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 5903633724897170210836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16980549813)) (node (node (lf 14563877015) (lf 123155906297902) (lf 14563877015) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 1022431474555158548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 8560181050895361425440) (lf 1826911) (lf 1826911)) (lf 14093884496544902529086)) (node (node (lf 105014032031895) (lf 918834384642424876) (lf 105014032031895) (lf 105014032031895)) (node (lf 1026930679425286276) (lf 1022421580158320678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1044956073117417542) (lf 1892579) (lf 1892579)) (lf 3506467))) (node (node (node (lf 598041) (lf 3375461) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 963869283820683316) (lf 15637881001) (lf 15637881001)) (node (lf 16040730767) (lf 7674521151578461880332) (lf 16040730767) (lf 16040730767)) (lf 16980484301)) (node (node (lf 1812111379) (lf 1008905281637974068) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 1135026961187209306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1153030366190682132) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 14698143899) (lf 1008908581716361274) (lf 14698143899) (lf 14698143899)) (node (lf 16980091061) (lf 1022435872735952918) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099679) (lf 140750106165284) (lf 122610245099679) (lf 122610245099679)) (lf 3187075)) (node (node (lf 6509830169) (lf 981902372551442476) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 1044959920468590648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9003056068993060733092) (lf 3506477))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 9371864823832450269238) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 1153025967607234572) (lf 15101206733) (lf 15101206733)) (lf 958515)) (node (node (lf 10182981059645284720644) (lf 125351037140999) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091751) (lf 1022407284762116108) (lf 105015777091751) (lf 105015777091751)) (node (lf 103971162662587912732344344) (lf 1153035863883120662) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248755897)) (node (node (lf 12684845205) (lf 1144034162723766362) (lf 12684845205) (lf 12684845205)) (node (lf 140200551833759) (lf 140752723329050) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457250336) (lf 990906279579484216) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195149)) (node (node (lf 12013854883) (lf 138546787516460) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 127558584074344) (lf 14027399365) (lf 14027399365)) (lf 62129454243881) (lf 3490115))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 55528894308389) (lf 1144013269854748718) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143177) (lf 1022424880303865918) (lf 15638143177) (lf 15638143177)) (lf 15638257893)) (node (node (lf 9597722763) (lf 3473779) (lf 9597722763) (lf 9597722763)) (node (lf 925743) (lf 9371954895824997842998) (lf 925743) (lf 925743)) (node (lf 1728595) (lf 1153035863212032012) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 10256777027746147745798) (lf 1026943867054456839) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642841255) (lf 1022421578413490188) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 8560009910810986151962) (lf 15101272279) (lf 15101272279)) (lf 1108019664322756792)) (node (node (lf 10805747853) (lf 125354929684580) (lf 10805747853) (lf 10805747853)) (node (lf 139650796011678) (lf 103364831240224) (lf 139650796011678) (lf 139650796011678)) (node (lf 123710025212065) (lf 1044956072177893432) (lf 123710025212065) (lf 123710025212065)) (lf 3211535))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1035940071326973998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1044959921408114758) (lf 44535388872717) (lf 44535388872717)) (lf 109412288176133264657432618)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1144016568390123578) (lf 12282405043) (lf 12282405043)) (node (lf 12544308434414017740820) (lf 1153022669206519822) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9224480056518695862450)) (node (node (lf 3825410071) (lf 117658348077100) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 1022435872199081998) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 140750106132512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 208915598835820)) (node (node (lf 88521357615255) (lf 138546786975788) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412128323) (lf 1022421580024102948) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397716005191888) (lf 140752253861950) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162395))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 335909) (lf 1144039658134208558) (lf 335909) (lf 335909)) (node (lf 8117504253868195217548) (lf 140752723886174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389533805)) (node (node (lf 5436088337) (lf 7516553223) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 138546787516500) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 7674566191972782178324) (lf 119311441748119) (lf 119311441748119)) (lf 8523800631)) (node (node (lf 14564139161) (lf 981883685417205812) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 140752723279892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1576329145255452758) (lf 1153035864554209312) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141304358887615)) (node (node (lf 105014031999119) (lf 102260219002924) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664485213765386246) (lf 124809335062566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280644) (lf 1153043564356943952) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309861))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 1026919678603984948) (lf 3959808043) (lf 3959808043)) (node (lf 1071978771065159822) (lf 6789122472035066576908) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7449927727)) (node (node (lf 14161191059) (lf 98963563118599) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 1135030259722092640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 6789122477532624715798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249001657)) (node (node (lf 14698373275) (lf 1008918477321011276) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 1022405086678351898) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 140750106181670) (lf 14967038111) (lf 14967038111)) (lf 3416479)) (node (node (lf 15100813471) (lf 1008926169741606956) (lf 15100813471) (lf 15100813471)) (node (lf 7047028807) (lf 107764756799556) (lf 7047028807) (lf 7047028807)) (lf 108203214782563297027211302) (lf 3408183)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 88255274414891845003001860) (lf 963870381587218478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521035) (lf 1044959920871243838) (lf 6107521035) (lf 6107521035)) (lf 15638241449)) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 925737) (lf 1144014369366868022) (lf 925737) (lf 925737)) (node (lf 14698602707) (lf 1153049057351761932) (lf 14698602707) (lf 14698602707)) (lf 2056437)) (node (node (lf 100615985488019) (lf 1144037459110920199) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 1022435872064864268) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 1153030366593335322) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1040507)) (node (node (lf 14832377997) (lf 139648580960368) (lf 14832377997) (lf 14832377997)) (node (lf 466977) (lf 1022425977802244128) (lf 466977) (lf 466977)) (node (lf 123710025113761) (lf 140750240579646) (lf 123710025113761) (lf 123710025113761)) (lf 3326223))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 119852807913518) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301387) (lf 1022439175163199568) (lf 121510062301387) (lf 121510062301387)) (lf 1941707)) (node (node (lf 10671497359) (lf 3539327) (lf 10671497359) (lf 10671497359)) (node (lf 12550856883) (lf 981896876469731404) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 1153029266276384782) (lf 48934106587159) (lf 48934106587159)) (lf 7852564565)) (node (node (lf 5972893717) (lf 138549069316140) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 1022405086275698708) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 8560145022098342395936) (lf 14832853197) (lf 14832853197)) (lf 9445872513900345131228)) (node (node (lf 88521357582479) (lf 918833285130780716) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926090784102505085681668) (lf 1022435873675477028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445746397715736690848) (lf 8560226106682844512324) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178785))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (node (lf 860201) (lf 139646433361966) (lf 860201) (lf 860201)) (node (lf 8707854109071898083468) (lf 1152999579327774732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693645)) (node (node (lf 14026940559) (lf 100059182383111) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 1026938370301657174) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415303) (lf 7674674278363839266836) (lf 135804250415303) (lf 135804250415303)) (lf 2089207)) (node (node (lf 1270046982567772170) (lf 837769596852715574) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 1022408384944848918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321431) (lf 140752253616160) (lf 15101321431) (lf 15101321431)) (lf 9445881521099733975230)) (node (node (lf 7010483411371519295630) (lf 1035940071326973996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12027736550504384708614) (lf 103366441852984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307766132901) (lf 140752388325470) (lf 130307766132901) (lf 130307766132901)) (lf 3227943))) (node (node (node (lf 1253521) (lf 3260777) (lf 1253521) (lf 1253521)) (node (lf 3020251149) (lf 1135006070466281524) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 7674584201973245181964) (lf 62128917192781) (lf 62128917192781)) (lf 2089199)) (node (node (lf 7748434236364146507923) (lf 963882479503720524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 1144039658134306916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 7305658333195195957270) (lf 1777753) (lf 1777753)) (lf 17248985305)) (node (node (lf 120409073868947) (lf 981902377114878038) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 124807187480602) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 140750106329144) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 2617548835) (lf 1144037459110920236) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 124808529936464) (lf 5973352521) (lf 5973352521)) (lf 135805189808295) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3375437) (lf 548899) (lf 548899)) (node (lf 810740302977712260) (lf 918836583665713198) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663171) (lf 124809335308356) (lf 1663171) (lf 1663171)) (lf 893003)) (node (node (lf 42332338626571) (lf 3391869) (lf 42332338626571) (lf 42332338626571)) (node (lf 3959857203) (lf 963872582355566650) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1153006176531857422) (lf 14698569875) (lf 14698569875)) (lf 2023651)) (node (node (lf 6715326495144419672198) (lf 139646903238768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 140752723214348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 7674584212968361459744) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2089211)) (node (node (lf 14832607381) (lf 112155286683692) (lf 14832607381) (lf 14832607381)) (node (lf 97322144410151951708749891) (lf 1022439171941974048) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961569) (lf 140751448539216) (lf 123709890961569) (lf 123709890961569)) (lf 3277077))) (node (node (node (lf 565253) (lf 3211609) (lf 565253) (lf 565253)) (node (lf 8486322021408760414342) (lf 139646433132590) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 1022439175700070488) (lf 130306155323589) (lf 130306155323589)) (lf 1958091)) (node (node (lf 1140973581) (lf 8925855788) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 9371972922318135263308) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 140752253468686) (lf 48934106488855) (lf 48934106488855)) (lf 2007269)) (node (node (lf 10268893333) (lf 112160789856302) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 124807187431444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980386013) (lf 8560172043696106668064) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 122606352326799) (lf 98963563118636) (lf 122606352326799) (lf 122606352326799)) (node (lf 125907840311491) (lf 140754334023716) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 1153049061109858372) (lf 811075) (lf 811075)) (lf 3326241))) (node (node (node (lf 204817) (lf 3408225) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 9371864822732938641460) (lf 15637749927) (lf 15637749927)) (node (lf 16040730823) (lf 7674512144379207122956) (lf 16040730823) (lf 16040730823)) (lf 7315497005)) (node (node (lf 936836693155233932) (lf 9060614190) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101716973625493) (lf 1008926170815397978) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 140750106034196) (lf 122609976631447) (lf 122609976631447)) (lf 17114783975)) (node (node (lf 10671579283) (lf 102265185271866) (lf 10671579283) (lf 10671579283)) (node (lf 12685107381) (lf 1022424877619511318) (lf 12685107381) (lf 12685107381)) (node (lf 15101321375) (lf 990893084097576996) (lf 15101321375) (lf 15101321375)) (lf 17249050849)) (node (node (lf 8191210140627843072142) (lf 125351037141036) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777987) (lf 1022431476971077688) (lf 15503777987) (lf 15503777987)) (lf 134705543946405) (lf 3375405))) (node (node (node (lf 1646745) (lf 3391851) (lf 1646745) (lf 1646745)) (node (lf 4228243495) (lf 9371783759039157452854) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078722576) (lf 1153022669072302092) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 974965)) (node (node (lf 10182836929063844724740) (lf 1144026463994478599) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091763) (lf 1022398488668962828) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 1153029266813255702) (lf 53332287332425) (lf 53332287332425)) (lf 16443449529)) (node (node (lf 12684894363) (lf 1008926173902405722) (lf 12684894363) (lf 12684894363)) (node (lf 105015911309471) (lf 1022435873004388378) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332287299617) (lf 1153025970560024632) (lf 53332287299617) (lf 53332287299617)) (lf 3293449)) (node (node (lf 11476967587) (lf 126451354222636) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 15235514556) (lf 14027399367) (lf 14027399367)) (lf 9076870067985174806694) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 1026919682362613892) (lf 102262098051118) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14698504331) (lf 1022431477910601798) (lf 14698504331) (lf 14698504331)) (lf 909355)) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405347) (lf 9371954898024021098554) (lf 3691405347) (lf 3691405347)) (node (lf 64327135043605) (lf 1153011674090078222) (lf 64327135043605) (lf 64327135043605)) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 98966650126380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 103363623280654) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066907) (lf 8191183119025716002848) (lf 122610245066907) (lf 122610245066907)) (lf 1711436586065756268)) (node (node (lf 990895282853200020) (lf 123151745138732) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14161600707) (lf 1022408385884373028) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 140752388063326) (lf 141302345441489) (lf 141302345441489)) (lf 3211543))) (node (node (node (lf 1613957) (lf 3342681) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 119854284357678) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 127558584336488) (lf 130306155323533) (lf 130306155323533)) (lf 2056395)) (node (node (lf 2214731789) (lf 102258474057733) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 117655261069396) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 6789077440436839301140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443547829)) (node (node (lf 12416393365) (lf 126454441230382) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1022435872601735188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1153030366995988512) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902398014)) (node (node (lf 122606218076311) (lf 100061195714604) (lf 122606218076311) (lf 122606218076311)) (node (lf 1026932878448541828) (lf 1022424878693253158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859779) (lf 1153049061244076102) (lf 1859779) (lf 1859779)) (lf 3178789))) (node (node (node (lf 598057) (lf 3424613) (lf 598057) (lf 598057)) (node (lf 1044936279962468516) (lf 9371909858729212428340) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966907023) (lf 1153003977374351372) (lf 14966907023) (lf 14966907023)) (lf 7584211047)) (node (node (lf 1812127763) (lf 1026919677798285319) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1144034160576168026) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1153035863748902932) (lf 135804653068439) (lf 135804653068439)) (lf 16577781943)) (node (node (lf 12550627475) (lf 1026922980225876026) (lf 12550627475) (lf 12550627475)) (node (lf 138551150198964) (lf 124809334931478) (lf 138551150198964) (lf 138551150198964)) (node (lf 17114587355) (lf 1153030367264423972) (lf 17114587355) (lf 17114587355)) (lf 3195139)) (node (node (lf 6509830161) (lf 1008923970718318636) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 140752723574840) (lf 1646665) (lf 1646665)) (lf 9003074083391570215076) (lf 3375413))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 385069) (lf 100063075008566) (lf 385069) (lf 385069)) (node (lf 14027432081) (lf 7674728317161321299980) (lf 14027432081) (lf 14027432081)) (lf 974947)) (node (node (lf 12147925139) (lf 9060614228) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 1022408384273760268) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438565912) (lf 1044956069896192022) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 15638143161)) (node (node (lf 14832328853) (lf 1026943870946803808) (lf 14832328853) (lf 14832328853)) (node (lf 105015844192414) (lf 140754333941786) (lf 105015844192414) (lf 105015844192414)) (node (lf 12986944728738332016672) (lf 8191291218610912624696) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244301)) (node (node (lf 12013887651) (lf 139646433361964) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 17181409379) (lf 14564270277) (lf 14564270277)) (lf 108807456308923179341512744) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p26688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366a77cc63d1df13b0e09780371d853be631d80931cc13bde18881cb06293bd66938ef3871e35ba778c6910d2e1c0254dc7110e262a6a275c2af06ee13aa570c7110e1e2b82777c04f09c936366c6838f1aa53a561958e948bb31adc70085d88e17043477347098e121a343854eed883602c40494eeb8e021c0c0a383309dd310442334ee78a16139274ac32900f50086033802104350c5e025804d062d1c9638687248bcb16d433386cb0bc9225e74a88968bcb088c2f248a38e1a228a772c693098e1c12771c5b310ba1f7c2e482c10bf20c643814ee18d52193438fc70d0e3d3b7e3f187db90fe1f6a76ecd5d19ae0afc6b74edb966e2e9415f8bd09db31b3470d4e4984ce3a62390c70d0e4137c61338df091471c7c72488a28fd7151439d47258e4a1faa761c49d1d853b5e15c86a69dab0b04430c86110fe1f8a769c2651d31386670c868a9da308fc5e44ebf9d7e0182767c0611d7e0282420c841114a21542bc4e4d9c9a10a2766c3671ce13b2e43f88609d932edc1398b188ebb01043ae4773911a1dcc03047b7904e07843fb87b69d5311dc75480609d8f217c447889a913320d43cec8910f39220e44c88830d151dd63ba80609d6f078475b87a09d873b0c07c8ec5906e1e4e44987929d870fac2824ec180c2026c75fceb50ee13af606d81068efb04f408b415582aa1df23f4c88f0fd13aee3588885911e22143454839911a20e275cc7af0f0b22443c24eb7911a1eca75ac8930ef93ace20187009d63035403d4eaf8efa224c3cf4ead874a12823bac77501f221ec3cb4e458a0a0184722883a9d533aa43b94eab90723aa644688228f8722343e14ea7819e01ea752c26506753a8e0938135097d1c766f186ab0c2e1c723fac7f50ff6212a750c7170dae19ac3a64e879d0e1d32419c88f10653a7e3fd87f490cf21fc4334e4f8e260dc472748a391461fac39ec70f0e7a1a0c19b4e9d90ae15ea74dce1311293a6638983631c9d3a5e246853f0a293a5644c88569d271b0c332873a9d2318ec35085269d1f10442224e8d880201ea3d3c8910f4d3a2e72280609bb31c6c320826904d63762744c48d097d3a1e34d834c90f3198439d462790f2189a742c52b0e661a4c2904e838db21d2a732c71b0d4a0ad415b8e650a513a0638d852d02ce149429186410d4a0d523b3c767112d0c4e15783129cb71c4420586531cb539fe0ad8e789cfb229442047418e1e1d021a8c71b06a12166363873e8ed31da442c411f81d2047a728c71b055e394273dc4f1097d39e638d82af06ee0d3a73bc71b06f61d4273ac71b02da397a275c6e1022a0c5a272c4eb0d3213921bac6690e1e1b1c1ba873c9ce7106c20b802e9ce31c3c38e8e531cdf1c3c36186650e79179e2da85e69cdb16f433683db0dba17da735c6530e4f1aac3934de584ae094c2ed48759bca1cea3b6c76d10ea189a734c5bd0b8208d2424c7691091397638d8e5c908722644214e67883e399620e802e9cc71cec707ce0f108539862df85c1005d397e247855d0a51206e43f881a8ebb1d743c280a89cbb0d6c39b4e5b914e1d9c42188a30eda225438e867b0a2939663308e578e1e1cf272ac5bb0d7619642ed43138dc204541894e539c92228a43bc8770c4d39461bb834c9c9f0a7419b44bd891212f239dc70f0e75393642088a5102d392e4208e49914a2252723c0e1020508ce02682329c8b21ec3ba4e43807a094c0fa821a85cf0bfc19842dd85ba1a541734e418f26055644987b082a7123c29140e782aa00340a940e581ce03943534e3f800e00240a74e3d85520d3271dc1170dc2046271cc2a7062538de34d86a509c5132e26184cb0d4d38d6126824f1a4138ce01d813f00f5136e2f583fb09b535160fa82189a6f1ae41704d359a6a34dc1f48d449a6734cc69e83e11a6d34ce1f383ed1a650d2e1a581fb04d934d61f883ed1a6938c6208864289b7013426d4e2f809a095403d44db846e00b41ee44d589b613543534e2d809e0fec03d4e2b9aaa19cc6a34e298b7a1c5c36b86a69c4f0cc4712c6b905c91f0644987c09c43094c7104e23828607aa710c04d03ea08da70fc011000e000403083c70ede202e448880a8e4b1db444a87249c3b1c5432c86bb0e61386e70d8725112a1db43f58881066e188c3454e1b8c2a186434583371c33221444787ee9c2f01bc2874e15891213c425e4e13914a1faa708cdff0af1383e3b388a69baf375c2944e0d87aa00ba6f7c5b30d6219446f74e0b9082122c1d6876d10521282704c53102ba1c542b084190a49381e27885789c0b16ec2ec49f79c0a27da1a8c34f06a21a5431887369c0b09fc5244e038f4222343c44de78dc21a9a3fcc7191bcd1dae3b587f89c030ffc3804dff9bbe21526fec7230c320cda1dbc3b7005d37ee38c848f0ab210642904df98e32123c2ac84190a5137ce35686550e3d1fb63878df30eda22546f687ed0ece229c39f87410cee184c38f4ded867219f46f64df7914e37d644c87ec9be71c3c3f588a306721a0c39f4df1852e0cda6f7c2090b9537b619d86190e3d37ae387884110861db43b38895114e1c74309873a9bd319a45244de78832123c2944de58c4e229c43bc89910ed378e388848b0a2937861cc83f50d6e0ef26efc8a51145377632a87229bb7149c35283529bb3149c6ebc495092e00ba6eac6db0ea1) (q (ReplayFast.packedGroup 6 0x22043984fa98d6a1c127d3c3270e093e96153832705bd3e8e10482c09f17194c7c54fa18c9a19544f94f9f875a172a7cec3571f093e6e1548eff1a893e661a386a69f2f1c7c729873e9f2b3bfc1a94f678cda3d9a7c9c6bf1c093d6e35b8f5a8e9f1b3c3a74f91810e00ba7c7c6d10bed2b4636586cd15a13e3609b81169f1719544e84f898caa27627c3c5b50d9622127c2c2a9069d39ee2448e7a9f0712342458abe9f0304f408e4f7f8fca1a2a7bec25504712206314863111013dee34686950e9a18e41a64f7980de12127bbc139022d3dd63c9876e9ee71aac7728e4b1bad3dc624484a09edf1b14278873f1bfe15ea7b6c4130a5e149a7b5c6ab09e21c8444b857a9ed314e439b4f5f89163d7a7adc6d11eb53d9e1ed84609ecb0e741dc4deb9bd6145430b861d0e771c7c729873a9ec71acc4424f5f8d561c746f58515114e3d7a7b0cddf0a2a3d7e30e873a9ebb17e43804f5b8c0e3d4a7acc8490a2d3d4e2f885f50c5237947a982329eaf394c38f4f55905e227a7a9c1f50bb53d4674d83389e9f0eb425084291e9b206c41645338a663c727a5c25704653d2642185149e8f14dc2d34f45875e20240304f438cb21aec397460d87f20fec38045d98c1a17623dec8490f793c8632c8f209e830eb470d4f3f811a02ca79ec6b51d0a101c3824f3b81d23ce609d81169e6f120c2d74f358d6a3a92799c25d0c213a7638e8e9c9e630d5c1a94f2f848a1dca796c209114937c63278df09c37386c6eb4f2b914e210c6eb4f298caa1c7a38ec8430ece1c72793c3ad09e2122435784a09e4b1d7c3c34f238f3a1d92790c6bb1c093c7e29b87329e3b19743974f1b8a423c66317872e9e2f1b3c3a54f15881621ba789c5c71e231284786c82f10c53b96329871e9dc7392c38f4ecf8cba1cc275ec66f1d053a9632e85390e5d3a5e20585149d0f19bc2aa874a9d0b1ad43814e1b894220ac4224dfd81d2045a6f8c3ad0b8d37b63678de38cde1d2a231c63708c537761cc83dc9bb71d6c3b24dd78816378a452c6b11dc5224e0238f0c912300c4767488f8e1a386a446c70d1bf91c76386871c91171c646eb48898e1a37b22ecc5bb0bb1221e38c8e8491031c5c743487f8e36376a43ec6991dc921ee3898df090e7010c75e48718e263a92437c7111d2d21b63868ddc85cf04ec17348598e1e216219dc7130675171e2d985c681ef00cc07b420d806a0832107c035041d082e01a820a876300dc1d843af806e0eba1d9c0370765027e018809e813700c404d409d80620272050c031014104260218108820f010c08341058086041207dc03301f502ae02080aa8153010405440ad808202b2113c045044d08a60228228844b011411240fd806603f21dac037076908ae022822a81f300cc07c43c9808e0f221e5c04707950f1e02383c6879f011c1e743cd808e0f3239fc70f0e7d1ee645287b88eef22943bb476390f61d8a402c87b10091f4643d87d08f8b21ec3e2478190f61e0242dc87b10dd1e2e43d878a904b21ec412481190f620423b0c88d0ec1203e446886c9007223440147cf911a1f3a3d0c88d0f411e5644687948ff7223440747e58ff61f921cbc85b072d20be42d882e903b216c40e462790fe189a42fc87f10f91de644787788fc3223c3f0482b911e20aa429c88f10bd1fde3fb885290131fdc40448518fee21ca41fc7f7107d209e3fb8826902b1fdc40a484d90a221c23e9c8510fa51f1e42887c68ebf224c3af4801912620023d4c8930f511d6e448875a8ffb224442647cb91221f2a345c88b0d151ef6444868a8f77221c34547b991021a2a1cbc7fd072d07ce3de81f28ef31eec0f947778f7207ca030c77900c11dc63bb80608edf1dc403047658ede018200cc76500311d8e3b180188ec31d8400c475f8ebe006219bc713066d0cfe389833e86731c4c19c433d8e260cf2391c70d0e451d0e38787428a371c4428d45158e22145228bc7110a2d146638885188b9316cc2e445cb8b66172a3bec04b0ef93a0e38b8e829c77012c71d4e5f84a608ca6f2c5bb1bc9391e01d8e46823f012c08f4e3d8e32397a0a9c71902a5351638d8e3c8697094c6a2409181220d2a26dc25709b508d60268234846f013411b423b809a08ea1eec04f07b91d3e38b874e8e9b1c5c3a6474b8e2e1d2a3a8c7170ea1375638b8dd48473013411c4219807a0862292c7190a49148e38c852286ab1c6c1aa45298e3214a2290c7190a41149e38c85268e671c5439942018b8208021d1c5bf074517de2de85f68233012c08c411b8096046a08ec04b023902ce02480b2814b00e405241038076040a08bc04b022d176e2dd85da8bbb16ec2ee45f58b7a17d22f9c5bd0be517c62de85f0842f00f410b421f807a087a10dc03d0435087601e821c877700fc1dd43b9807e0ee21dfc03f077d0ef601f83bc878300fc1e0434d8e360d321a7c71b069d0d4e38d83529be71c346f945df8b76177a39bc7150e6d1cd638a87348e631c54398472f8e2a1cba54dc70d15352b863868ae0804300f40104e918e323a42734c04d1cd1378601f8de08eb71d6c00c4f0d81923c32787c58b0a1d3c361f18ea89e17018407b87930ee13c267828f07850e0a344d34f05949a09fc4fe4f0387ba16fc1cf86a69e031a9c0778ef89dff18f413582690d4e3bf62488493005d3bee6938d970aee) (ReplayFast.packedGroup 6 0x134465a84dd197212ac2f7804519461274458805311b61fe459585c31c86327c2e282bf19761bd465347f9809615cc2b88c9d196604e406a807b1c5e094c65382bf193d014e24e8cb90956002c004805100a60aec35e80fb0f2e1e6c402883f075e13f4210856f0ae632dc64e853b02f21fe2867c5ef218f1ae47234cad87320ef2596c047196217b42688cb509ba32e425585ef008a328c1e983fb07ee0fd47108cbb196632bc64f85710b8a2cac24e8c91196e391c0c586bf0b5e241a595c00b00a2014c27e83b3100a20ea2f6c5ef008a328c0238cb109b632ec5958cb5165a01dc03c811b005203842f68236965b2cac65a80471962011465184db19762cb4869811a965b17bc0238cb1005600a407083dd0bdb32440238cb1008a328c2f6868d0d72378435b90c7195e327c24e85c511f92cae0238cb1008a328c26d8cbb0bde04f408d80e10d72378437b86b7192232bc6538e4311bf327c15f85c511bd17be0228ca3008e32c45968b2b195a04f426883f9219e046c01590750bde0f72867c04b061e0c2c18187030bd63c0a656d0cf193a011465180471962434486580451946011c6588b2d165632b4015802901d608dc86c807907b932b609c80451946011c6588b2d1656046c08b90d9036207f4656823704aa0e2465350d1808a434465150cf808e32c45968b2b21ae43648678047196201148658ca2a1b3136427086a6a1af011465190d7008e32c418581fd219608da86bc255071e329a86ac7b10f2603da867c0451946011c65890d109b6433c869c13b0e11434618783030e09433e08d84db00521c24866c255046d432e2f585ef0e01391e09b8e46a19307d410b50c78436390c12d85f2869b0ad4134834c9e9717dc7a585f0a18b177c12d8e04a187012c02481d8a18305b4732816d11160d52732c6a51cc9222e320826904d6222a85fc3791ba942f61d685c6a1771b1c72b50b98826148285bc259043d42d6014821a9bd71b142468deaa16708247bf50b182720462857ce4b0a3142b6337856b1ced42ae14a86cd0f7142a60148232a14f156c3a850a59a520e2468e4e658a52107c73250a387b61b7427147eb8d8a1faa7d8c6d50e363ec2850ce9f115e395a84fc36b1cad42762b3811509c93cde72b861f066d1eee31387ba83d307a479b4f7f9ffa0a547bf509b9eca0ee41cc84e2a1333b2c42345c78b8e10a484bc81d10c538061e084011c01425612d821ea1270d9c13290048db71c5c36d9091854e1a9a847c265066d42360fa8232a1170514844c0d503d5421e2fd85c69c731b541938e38a10b059c7b6c48f1ed93e6e38d8f9aa10704641be811aa1031214067846aa0ff03ac07686e8a06340c41dc46e98de61ba4353507d84fa089283dc2bf041541e609d86ff0dee1bb42f9830320ef046c83ac0ed01d61a9a839c3c720e320543c74025804a41be06681af016541b609e84d102313e3e24e844f81b603ea223cf8f0c21110e227862f088d10ce22184330c851ede06387b708e541ae15a826906a541a62f18226a0cf178c11383cd102a1f52718c3bd0772196c71850658f3a0412831c5cd086e0eea830c6310c82112a82fc4050909417616b810288d320543d2446388c611a282dc66b0ea129de1b6836506d229da81dd03b0f7d41661d788090f05415e21e8484a0ab01e403a850ea087410c2424013820a004c1125053a09e03e2774c66f1dd1414631486370895413e404879a9ba719cc6e9504d8bf60ec23aec0850eb9412e1f38772a093191c356871ea08f0a9c18850458d7a1cda821c431087e190a820c249006a010c0938e8aa07f1324287503d90ce1eea81dc7cb044d3fde0658ff6a073036c07c503783f2086a81ac5930a1d40ce2e8821aa06311f4287502f81ee003404d502d8d6e176a815c4ab0a1d40a618282fb0d4d409e3e1877f013540962e983bca04710d41dc502181ba03e280fc79f203b1e4c07c501b81b603e43c8879d10e5406611487cb0f7d1e663e38798a02f0bbc0f78228a02b0e646ee86070779403603f900ca0273ad43c3501181ee3f4c083500f80fe02aa806c0a9201a1e1a3d5c0df02a2041c3d087aaa01b3ad404e473d9bbe384c39e500b8d461a5c18a50098e26401c31387f111561cf2803c67f0d0e401672b90039bee0cda800c4190ac214a27efcefd1fbe138c0888e0c9fff096410c4ffd852a0c6c16043118daa0c427fdc1251fd6037c3c487a1020d3a3601f8e8c9d530fbc2bb80c71d513fe62e983c09fef021c0524ff589321a9a7f9c6131cad3fc676385c69fdf1a0c19b4fed81be04127f5c08501513fa63d081049fcf0fbc6184fe58f8e1dc27f1c2ff023918163b8884d0c093f865ad84b5185d3f7e77e84e69bbb0fd46ee4fdd83de082a5a5c0a9010a2d2a7edce530e453f6609c811c9faf19b411885f69fab03dc7e9c7930f3d3f463f082c29f9f1af41ac82a90e623f3631883529f970a547c34fc984963a2a7cfc64f1f3d3f1e3c087969f8b102c2164fc19d163f027e1ca6315c608244f64fc1907614027dfc6b50e013ef677f834c9f4f1b547d34fbb81d204627dcc6810c3a14527dbc32714dd3ed61938faa9f671b6c1bc874c9f630abc3534f5d89de3d727d3c6b91f4d3ebe33686dd07b617c22e4c2090d6217227d6c6690e813eae1538d369ef71aac39048819ef6))) (q (q (ReplayFast.packedGroup 6 0x16e43bc47778b721dda1cbc5b7072d469609e91a48437096c10d4437880a10da831c40520c5058e1ae81629a8b0d646a2503384b640ca164c2590591455e2c49156a2ab10048aa45eb84ae17aa8b2c3ff22c93f7611f8fdca0bb04fc82e5047864e411a7ebc6df1fad47a605b900e9fc704ec7f14f8b8c8e3e2a7d0c6471f4121ce09188728a671d5c29940538082014a656c3f519591fe61be87f8a1430ffc869505b8dae416a72fc1f51cbd0d2e01e834a9c9f0dc48508e4ea3cf09941b88336a3870ab48e151e59eae42ea27ec12f09f9478e74f88a10e41078e0f281e300f5478670983368c27184c30c9004a3bf1b7c2fb51a589a6046a3f3c8830fce0bd227fc3b9234a0ef227dc4fb00ba13fa8eec3ef01921d928edc4b1078d476602181290ee53e4e10b8f930431475e12285c5041b07bc10651d58ace13928e9c6d10be13fe62008ff88437174c10d51d1826a1dca8e7c03710061dcc00583aea39b3ad48d351cb84f244ba2e6c1ff04d910de21b85cd078146b606991aca39310848c051c781aa12128e2cde50469470e155802ea3830e6481151bf8ca6102c2144eb182723ac28dec2ab055a39ca0b1c5392089057e0b1815f1cc114ce35a8532a3771394369887d09c546e605c878906da02b280ecfeb01be40728dbc7850f3a02a400681048edb0ddc7ce465f8b6a197c3b648b18cb222c26a2cd450d7a18c439b51b5915e1d02843c645210d407e06d901ea2df0fa48b75039824640e28b3c4dd023120864109166a36704ec17f8116a363209c23951af9d6a45ea8d6c439014946ae8688600a353456c1ee51a780fe02dc04e51a58cb6176a8d1c39522f146860f78224a33f00dc1f48e8aa33b0fe403d519b8dda1bdc0725199884245ea0aac1550139465e2c881eaa32b3a2c41d8502a327205403051918056463e1fe84390771463674587b503c1462e37786e520e93c3e1fc814509923c3a8c4c77f013a10841dc51878102030c75f917ca30b11a41e5501d9c060412280c501203a20da2f5c5eb046d435686a81e0a30710041de43fb87f60f728c0c39907ea0ee28bfc3ff0a1d45f60618427013945ee040809ca2d31b642b291469043208c41087fb1d6a45a48bcc3e3078d3ade0928eb7020d45de12e807aa20b051406681eaa03f048c80f9104a2eb18bc2354fbb834e3eea8b9c07f016e02a28b8d0750231452e0dd914aa2df0e548b6c4b9078d0c0618082f70d4d45ae12d8e2ca2d3004404e504b808e412a00fc1f90571006e00d801f00f5459e1f1847280df01bc03882f7058e0cc28b2c4410771458e36986d107b9458602383951e89457e202859909090b26164821a85b3040c16582d90d4d45766ee915b8cda17ca8acc12b2041455e201813d099a143a8aac5d3077540962009024a2a709f405550c984a643228a8c07100f2029401383b88eeb00cc3ba514f806604bc1f78774a29b10ec8a4514b827a3eea22ec45308ba190a8a4c4030b3e12128a3c66f0ea145161b2887a9d7b159475e5143873a0efa8a0c53b030a387289fc4b7020d022e06984310116029289ec0dd057e03da89dc273013d44e601683d7046944de2e88e42a26b00b410d4ec5824a037c75b810489fb03e476284fca267135c0768118a26303a43be4e1780e6385a80dc123203500164088e8b000a0f1a720c1e11c8203e2811c3fd204544be04280aaa25b0e3c5e8512b961a15dc5875129981615dc6044c45987215cc6225127811a39827fdc0b91ff544965bb857716e9448e1938c9ea243012c026900aa23f012c0748e6102b2045a88ec3df221230c288dc67317214466597812f1725445e40583c8a22b048c882c0db0209440e3bf81dd0ee530c68818c1b07d230c2768d1051da22eca889c13302562cfa888c303046d443e06580870165443605f910b8102026a884c599194d441e5f7857717e544161258245173d440e1f883ed182543fe87f876ea20302fc0638b0ca05f1dcc3b7877f0f2640ba87fc79301f943f622083bea1f70b5c64f4b1d808a010458e4c2f849e09045e44b97985e2e4c5cb8571172130be87d8c2b0ae630ba87dc5770aea30da87ccb3f0aee2cf287bc7a3020d43d606e8ec2a1e719cc61650f1817e020404d815582aa078264fc5bb0b82327a877ce130fbd2f5e5eb8bd5084e2c02876c5c5171943ae0928106a1d3011c0218b58a1cf1a5c35084e908aa139a872c0af08cd438e5ca90e1985a15dc61a50df8c4a146286ec5bb0b82096c10d4f138c9e0eb478950db983a127461d50d7971a12745c950d38b7616fc1de50d1909a1dc2867cc3b186615dc5ce5057886a0ff41dd4eb387fa034c21c8484996b0e3c5ee4cb3972a0e3c5ed4ca781a6415a651c6970d221014759460d8d2e1a443064c9f84b2086a612cb8517020afc5974b61973a0e3c5ef4b2d984a30dc25b8b609657097419848df8b7616f403b80750c2122c635d873682c305940b0802e8ff319bc2b58dd480a7010c0298c948bdf07f415c45ed827a134408d40538bde1ae40228ca300a60c0c65385ef008e32c47238c910bda32d46f086b70de632bc72188df197517b67238c91008a328c0298303194e17bc3fc849d0bda32ba3fcc0451946236c15f8c9f0d6e390a2f6c5ef008e378465840538bde011c65880531bc232ba029d0cf19222cb40238cb10bda) (ReplayFast.packedGroup 6 0x189a35ec6bd0e653dd63288a66910f14ac44340fb9eea03ea96cc5411d2d40ee0f7903b041d4b5e7a18a66a5ab0f6c27652d39cde27da78cc42702a9148e29185250d263c6281ec5b5207a179214fc5b9053e1ee290fc0a3082a112a7abc1370235378e3098f568e4b122c20f461b8abe106490f8de28c2b1c9419b441f883e185430d8f56a5a31a4c3178526a59f191c38f4f698cba3da2966c3d507453f467e8889aa59338148c08f528fd3464c8bc42f584461fbc3f482f4a3cb19848f250df82ba4b2219fd0df067d4b2e75a80a086a30d6c1a8488186b62202964c6dd07b6428c89884ec883f1c344418885114e226c20f4f9b8d7a0d647cd47eb8cc21faa963c34b062949be36f926ea58b218416250ef852e0994104833d21de0b12802c3730cd2099c802504586ba41123ddc70f0b6a19943dd52c39c2621728e5c6bd06ba1cc285cc66f0e993fce29790b8883b1a94158841d0a5125c644d882b0949107e7f9871e82cb059420f85288d7f15144b8434d869a08d2109c6bf04260b8a159c0bb23950ac615882b2a58305740a952bf817207823f6c3670fd94af636c86a6a57710642b0852482a715740a952b9859a1a9a43bcdf50d0e21da95ac521030a14a21a8c1670a620d4491087490e661a4c34a92b4a56f123c2ad8528a56b059c29883530c82149a959c1671bf14ac635e9090a55f384c84750a78db2429a8fbc13723ed3d2e1ed86dd0cda3d2a956c36d1e6d3cae795873e9cc7398c6eb4213842a084c11a52ab9092375a954d295254f27b4952c27f14851a2e387868aa3c70d6c73f4f5f8a8a3d7a79bc6691cad1a2e803868b110a3a7c4548f36a00f188c803487ba3c621ea951cd9b1b26127466b52a18caa3d5a3b6c15b0ed94a7e20090d2a53b353c1c78d889bc7157c6f14dd982ce376294dc55b1d054a663a48354a52f1b642b48e76927b0d9449e4dd586fa375294ac28d25270a1c4cf5291839e1d240e84fd581b6048c7ea4f239e46041a947c56b228d4a360a281ea864b0a9c080832505c117c633585f0a5170ffc1e0528988da118a943c6bb0cb2177a82dc56b20b54a164b4928386f63e727a0c48b1e814a06031802ea4ff044c24980ee9dff1b8477f527d809e3bf486c80ee9f3b056c7ce4ed98e1a0d8c14e8ed8a4f70ab493cc63b0d4d495614e86ab24a949de1f99194a4eb45145275201a40227fa939c6d30d720aa477f8f30855b0aac15652718a5a48da937c66d0be1270e14689c2a4db181c7d7522d891248b2343c6230d0e0cda92ac48924a9497e2a6852d02ba497a933c5f924cd49ae2598884a4d31b5435c83270e0d499e18c8706a4cb17141d85263851a24c2930c6b721893cc61548f30a4bf1064292525d8eaa47fa92dc3f108e549661f59194a4af0a344d4481f817a11cc3ae881e9e533a6c79452558d9a223a929c04d009e17da3e8c7d10f4549460ae8960a497492c496524f940a09fc4db524d93d209fc51f524b84fe2502215c40b085549266ee8460a48f07d411a524581523ae675c81e0a4871ebc0f04155810202fc0aa4d2b87120e3c69552418cb638127eacfd5020948fe06e80f6a1ab037409590d4a47b00cc01b84a6a4770a4c1aa52398b6a1b243dc522d8b6a48b291bc4190a96149276bc02b005a3b5a91ac46d08513c3678685ca9c331c4c14e8ed30d9a3862338c3ad0d5e16cc20586491d96206c3138df10ce210a27d2c6b91f49425e84b8fc48ffb1ff42a35233891e1a9a918c553022a074a159c2b3005d48be28c86250675058e32e8162a45b1b24442522b81c6040a914c3ff077115562aa91469ccb1044732522788020ee2912c4110895488e07491b2925f24bc4c64e6588fa119a445c88b1cca0d4a910c5230a4a1a943208352876f1afc1db492f851a24ba90fc6990a5148762da86cb04461f9a90bc6af075a485c90dc48b0816146290cc7b910b9485e84c85caa42b18a431b844487370e6c1df521387fe0ef22edc6d10be50ede32d8e05076e176a908c39b0771483e1c3834ea36346c403045dd8bb617741fa83990cb60ee28ffd20323fe27fa906c3f12355482e0a0810287b3013c1ec802ea413095411a52078c6e14a2902c13d0231480e146920184fe293a1d0c3a1093147fe14389a89c6f38dc3be84eca3fb056c8fe43b784260eda862c5df218a085a8fec2af06ee0d528fdc36b21753d263f5848d0a8a3d2445351f9815e118a8fbc0e10231399e3638ddf1c26395c30f8e98855b1a941568e670a51125e2a6852d23ea05842918525092e107c01751f5892a107429051f384ce3b8474d8e98a3c3225430f91e0910f1cd431788869eaf3d5c72b508f852e423a821c0d320853f7e2b38fde9f2b1c6c7ca4fbd8e363ef28f2c64723c9208606188208a0304bc280516187c2458216cc13f05b1001602380049c8304ac720503187ee40c2833c3e720cd41e62de90789d5304cc7544f6f8a863dba77fc71b1dfd3c0e0278f029c9f1b1c7274f718d563dc275bc0df1d6d401e30d90069c37122c70d4f418d5e3d028f3c29d23cd42ee33090baa3b70f948ed4eb180963ac289ec12d227947c605e8feaa277030489d51ef817a02a289fc129227d47b609290f0a3d704ac07c500d816e40327c7c1291f1d41a61229068a0f7092483d41e98aae07a280ac401202907ce2dc81f28ef3)) (q (ReplayFast.packedGroup 6 0x379e0b08e90996b32d45cc4d19a25a2e2251bd0f3187d276e88d8b988c830a1c51b4639841227fa275c5bb0b824d121eccbb10b8a305a1e9c63b0b7618ac2df83fd069b112c1df434981d2449a189c4070c210abe33683db23bd09ae2838fbe846b100c753416b9a3209cc635406d9a9e37142ba8dce803b01b400e83770626045415784eb04aa1b8418b815b25e60d5411a8eff04d61a4c37886f709d20f641e9927f03c6065c0b5406d803a1b841578377062e0c4c08a8e791ca23ef403686930dee13a2134c9db051a2b220b5c16b1b4d08d6979823482d70e346a7406d82d205ac00e84eb06ee0c4c12a834904d20f641a6401d82b600e400e803f00da13ac1bb831304aa0abc08a834f06aa08d49ab86310c7219046f38191089a159c1ed90811ecd379e9ab855307b63d9c2d084e492333f4438f491785aa0cc2486c2b11bcd242e3149174920b4a2433a49038db2123c71b48b58cde104423548b380c601a4242488b80d2019428747198d6a3c72313c3f90806118201ec03d22d508ce12a823282e305c42a1854515ad05c65668541159505be131865506da19a4387840b10da227444a86271bbe05b633f8f3682cf4c9c9288e8102de05c40b38ad30a862b9c4c6816d0a5a4aea0b3c35b02ce14f4910852b0e32150c481890511151c66485890d111505c65798919122e37620b7c53d083239d44c686d3083239d46fc816f116605c445a8e61091e1c6435a8fb11c1a1a9a740d25125663a0271bc04b009e13b2706ce37009e0ad47068e369d034c9c740898f24e24d7e4b98543130149c69389250a6bb47dc7da4f89852a107a71bc69b1c6d3a06993920124a205b429e8f89218643047408df912053a0629e816d218643042a18e8112153e269288f8902da48dc928852d1f130ddc0b6935d114e1d9c7c4535da6ba150c9af83751bf228ea9afcdf915014d76521837515093c9679280a89f131c8439186ab1f1149469938aa724a22a742a18a9726222582928c52d24a248da993d32726ba492a36bc6b70c0e1b5a9aec37b26b7287c999c27f139538f60ae8e3ca4e3059c9385327a64e14f48a384190d324cca993c9610a7a4d6c3679326a6b714f434c9146a48b01fc9225359871a363a9abc56703a54d5617782289f1b03847c6519d809e467286fc1bd2261366624790de99ab364466a849d1b314d4e4538df526a30d9c847534f8cd2228a95bc3f707b949e638c92790a5149ee35c8719091e156c36c927b256d4d3624486c50d154d2e36187428a3f1a6428f874a9ec708c48ef46bd86ba1af217ac6cb05e917de2458f628bdf16f436e83db0cda4b5435385f7022a41d42f75349883602c4235515f81a6457a215c65308554cf699e8894a00709941b388a391464d2433e9002a693395c33b88a2a68f2124456884b1d3e3fba9a2c25b04314bce15a826906a948ce044802ea3c31c649194de38d121a0433d83670c26378c8f0871ea1cb11fc87246d78dae19ac2f892f30be54d0e0fb826c9fe319347f88ee0a68311140cc8448a67f4cfc43f4f71875a39ac7aa8f70a67f3b1c735533d9bbe0dd299dc0c104e915f606480c50af93d8673e8f60a6730f5423053378cc219a451a4fef86ce3fba99ac66906da1d02393c64d0e4d09c631282709faf4b541ed8f671fae044c7394fef8e821cfc30f8feea667059c29453319dc2226c415889d1036122c1d68f73237e15c4250532f80ee07aa996c4892659129e24583ad094d4cb627884a08c07102c245864f075a1c3c2d9931f1bae3d0442388451d96206c313882b10fe10b42148665094e092c1f880c3025e180a84bc3ad212e37c2726c645075a102c6eb846f1c993d7e3628f5ea65719843a05329853a3e1a993c75102ba481a992c4190a514c8e3238726912f225c3905321a436392c73550d186ce395c729ce531ef509c6138842c8c074344301531f9bae42646f8531d8a5e37ea98dc66f08c14c66230931787f20f72290c4190abe1482771c6530d0219dc7718e96a2ef10148bb52ef8eae4bba98ac753262715ac6f650018a861b1443c4ff382ba40022aec48f0aba3fca441c2950d66220a988c15d1bf14c3e3a0871d114d4c360fd8314a617051403d83f90806118a84fc6c7213d2a8e2028f32943b28741438aa2a6131d4c6f647a18d9e1d42009c7a10f9e004a983c11d022e1b4c83a53058d6a1cba981c6f7098e1a9a6bbc38d1aed03ee09780dd01f54c0643f83ad212d4b9e277849d25cd1ef63888f15091a1ef26ecc7370a62376297fc7630f5a053a97ec0db0ee93ca67948ed2a5f7102c31352b19caa43242f9503b847e40ea932c71525613e7e1f692649bd715046f54df18d5e3e7a43fc6af1be1172632885c8859307e416447378a620d6c0b383530d2a1cdc43f52f99c5a01ec02484629dab19442e482091da94bde095877485eb0a7417a8e489e371a3434c8f1a8a9b14dc0ae854d0a454bd631487308be31b5c2f852f39cbe1772978c66b0dae397c2f952ed86ba4bb2977c5371e854bb629b86bc9e9b3d3421652eb86de250239bc62f0e6d3a6e74d8e48a5d30e942fc8f20a5cf10a423685aea023048c06d9010a5cb099c19b4f519ea21c8296ac6dd25a94b8e560854115854b86573854115b90eee1cc83baa5bf02bc06b52dd8cc219d27cbc5411f2d4b6e389866904ce) (ReplayFast.packedGroup 6 0x1242df85c1007e021c01780cb0d421a8c05991d1183603ba8e8c6330c7616f40e48111249143b68508b92a0271a5c34884ef0e0d305e93f8c169c6709747194fff85b643727ddc5c10b7e01240438fba9c5b04248508e2c9f7700bc7c8c6a10d4606bc0d480ee983b012435086a303d630740d780ee9c5b042494f8ef0993f162c9464c1d983607aa053c1091f7e029a60dc15726cd029e08480a70c66306631d84659752119260bd0a1182b1a5c34887069827048c97e478d8fa61e32608c3e523a1301e181928097d330d425b8b5e869b18ec2dd862b0b7e0d325eac5bb0b7e0efa5dfcc490ce630ca5d4c5bb19592d6661e8c2309722d7a596cb2d175212c425a8b589753308425c8b5c971b04e47dd4b73809603a45914b57a026026a59dc3f921d92c2608387a5107e140a551c0bf1d6d13a634b86a10096013c274438780923e42170c4030a1d04260848c168077012401d42b38b7a16fc95b410982122cec0cb8be8821304241c3824d17a90426159838717aa04b41708b5701b62a8c07b938102112a8e1c38bd50b76170415d8c9e8213036c0218c13070e2f5409680330b7a16fc3c887970f3a3a2c1ef8c3107c630441ee84ab02120ba41778237177d0b861c38bd516121e5c1708ba9227a2a8c5b94b238b8216fc01c923285c30e1c5ea812d16121e5c07886a30d223ffc15d82e101ee03749c18b7296130acc9c082b318262e341c38bd5025a00cc7458045177e2c2403c8e68961300cc1598c13171a0e1c5ea812d1d16010459180471822001c3c0882521da117c60a8c190ae211dc60b828d01362c240c781991a312e361ef83ef07c64dc460a42b3870e2f5409680f10d461a4460d8b7301ba38b415d82e301ee1e443c28b8d164616ec159834b177d2e361c380f10d461a4471682e317aa16ec2e080cf071e0e245c68c1d180e06d42d281eb00ea0862716c38717aa38b41c78b8c9c5b3ffc5d48c1b16e603741c38bd5025a38b407b87970f024db458482731d513ffe2dd85c104393aa604080c1013538b61c38bd50b76170464fc2bf043a2ea260dcc1b27162e3260dc387071e2f522e3c64f0b8d0e1e1c38aa3a7062fa21c3c3871d6a2dcc5518b0901823ffc8854aa396e603749bc8ea9070e1e4c9b68b8d025603dc15d8c9f175238b49b7824b1546306a716cea900b238b437f8c1b26e60f9c9bb8c110f461e2c22c8feb164538b60698039182a4a249b483e5183604ec608825d1c594de6022937925022efa9b7cb8d02562dcc01980c50ee61e249b78b23225e09e413d8bbf180e0bf4940536f80662e3409580c50ee61ecc754845b183207842b9938e9d534dfc5df8033008a09049b78b8d18264e24754938f982a1bf460e5389a71230729b7c38727023ad49b78fff22162dcc9c5c179182d3ffe2dd85c104e63ffa9b5c0dd26d54e0e0c28c16a6ff095473443f785d244521c3c79f070e4dfc94043878f3e00cc5df8045070e2d5c091938326ee1dbc1fb93818192304a1fbc38716ae036c9c0879f08060fdc9c58c14a0d341a42f1801707954e061c38b570f3e036c34b86a30d3a16f43489381182a439c781938ba27e30429c0c38716ae1e7c0a3887309564e0460c85890a1d4dde5ab85bd0b7e0f7c9bb93690dfe306c1f38c1107ba4df62558872a6d30f7c34b86a30d3a16f43488c1507ca439c9b45377a71e304a1c3d38b180e0e1c05a80c1018a02ec5848b8d1646021c0d880b2870f2efc9c58c0702764df4019863326ee306c9b9937b025604bc5c68c1503621bf408e8387099a3a0a9c7c3ef18621bfc60a538d86d6284a9c5c38d171a2fa40c88c16a71319cc37d8c1aa70f06bc0f5537d977e4df49c193869fff3ffc5d4538785fe301c17487cd22462ea49c2c1ef04ee08929c1c24526ee306a9bec2e90f3e4df29c0c4ab0b7a16fc25a84b9182a4c5c608537f86060ba49bed11516ad4dee02282450edd4de60228043177e0c0c5ab53778df630729bac1910e61004e05680130f114dce1ef928907ce4dc68768c109e17036c785536f96124db60c68be8a6d704ac07b53699e0630429b3c1591cc144a61b58a08971744a45c54f298d523ca29b2d1cf0efd00ee01d85c10b7e0234071802ea6c7099430a4bd394423ca44d442378b7a170412b823696c72d3c5b185e316b12d565e98bbd05de2d529b0c27f13f54d5e2a98f8c9fcf3f9c1f983f118553f9e7f38c38a0af16ec2df9056a68b10841df532780ee434a961c5c10b760862959c2d3193d4a261f683f31829245e09f8916a50316f42e090cc975730442e28baaa4ff16ec2e08ffea4e32c24587849d15ed435e86b8b2ea4a3312460e85c517693ef67de8b988c732bbc31c8a70954716ec2de8aa2a44306d471151758b7616f479945c98b924b0c847516b975a2bf42138ba8a25b2c145f4842717dd436e86d8b46a24f2bec1398b8080d717042df806b25012dae13c8b8296d32dac1c78b6695f32da41398af8a23701c403a81eaa1e72ec41398b10a1db16f42df84d107b93f465cf85c5177d3efe1fe90d29f7b43b45c04f37a20e2e223dec6c90f79111e12d803d080e111a6f3c5c10b7e379a78ec29705813bfe14b87b89d4f0a344e94e918ce630fa740cbb504e62c5a73cc2571cd139d634b86a10d461a7434881b103563c02728c5bb0b7a383603980710c21)))) (q (q (ReplayFast.packedGroup 6 0xe648185067848a419a75cd1ef0aea3ae2870c0db01ed3b8621391cf0efe027400380111dc142f61ce9182a16b1ae489b4f3986063ce2084c0c7021142662138fa2a0f7048c06d84b91f8e43da44cc5711131415e693838b1add40f699e8ee49cbb1ad472e48b186b622c2815c6592089404e7a186f91e41403e032806303d540166eb909910fd1e6618486a683df07bc3cc42e38d720b8a378c4cd1f011b9e37886e720e93fc609d91332052045c08e84df20e93f9e01f8b07084e30227eec8b722ed3f4625c8eb69f930f9c78f4de587fe32b48c0839922c613446f0860f0cb637948d44b2580622c927e3c78b102202a400883c69f87091c9c24fbf872a0f841d94fbb84b20b5c85a905c8fd300c405b876489f3011c27c84f10fd13e8e05f917a9b570fa41f88daa9dab00cc0188c508b931ac476a83890b9135de6bb8d310712348a6bbc38f1aed3e861f583ae9e930bfc17386b9260d3d160de92229e3f00d47e444a98252041a251c4a90cf6128a450c7f31d3e212445085190c2f185c3914899825e12d4281889910e502b605e80ac9e2713442f6802b07b93b8601b842707d23d12763c6290e993aee3678e769d0f1b3c3aa8e86914b423c1048e13114923163588fa2916f22dc14388c49d231ad43ab8f1e918b22dc13f88c491a70a5c80248b791a60a3445b4e2d86e638b2746c6c50a861cea716c267269d30761d68c1c98731cb42ca8758983f15049a392d8983b37cc7638dee8c071abc3014c138086304a60cc36b23c9305e2058f488d031a0443c4c07882211325f4c5b31d752f76323872297ab0d7c0d24bc9830a37e25e0cfd5097d2eae32a9362975301fc05b8b57201d2e0e3578f1297031d5c9824b75875a37ba3e4c6471ce109ae3ab826a813f030413991d70f921f0c404877f1f3e004404f43f5872a018440a902b078d0eee1fa83ba8f3341ec3cc913c96b71b2c81e4b018c9e42f21c3cb01018a0e1c5ad819917112d6e0628b94870f2c040c7818d17ed00e601c85c10b7e0e1a580c0c116012ca624e901e961b2f241778bdc96032c440628afb03222c124fcd18510e527d625a810693b700fc1d28bab0bc63f4223cc395078d0d2605f915905cb3f1c8bd410987c63a2a053c3e71d1500fe08490a102124a7c01f8c2f007e08f4734403f82120b9482b8fe7014e16ec2df803f185630e406389db069243f41df8b0f02fe10845bb917b0f06209c3398478869300fc4fa8c2113b6029c08482e520ae30ac0638c3922262cfc019904b0691276e08485bb195a305418c8b0113b600fc58780a702120b9482b8c2b018e3f9c59e8b29084227e45bb910322f527e608482e520ae029c0c29106807f029c01f81df014e00fc60a810905ca415c7f389f5167a04cc2dd85bf13f200cc3b780611d6a1e4c40a83bf02120b9482b89f5014e15dc60f842108822c3404e800d002247ac27883c693f3029c01f8577182a042417290571fce27d459e8133063216ec2df90fd077e27e44ed8b0d08422c968d7876e807f04242dd85bf268a0b9408490571fce30544fa803e86931ecc0f080a6807f2cf405381330632042482b803f0b7616fc86983bf00d2110488089db0ede018475a882708e6307c586917b16ea02748d38e1f164a12dc1a48b5a93b700cc01a803113b62bda59ec555180e43a2580c10905ca16ec2df90fc95d703743ba49f9967a05fc5ba49f597520422308c5bb0b7a18424f8c25d1d19276e57e90fb16010b9608485bb0b7e460c17249d7871e2f62172c1091f7e0b924dcc133024a2d72172c63302120b9460c4555808e01145e0434d8046043c05942e58212434c039834d010e02cc0848ba9069a155402485bf0b8200fc043802f014e438417289db25861a8435181c9183603bc07f85bb185a2ec47488fc291272fa461145558c6618ec230434d869a0422172c0a71de2076c34b85a905ca15548ff42e59de21d5c2de82e511262bc42de828d13f1224e17285bb0b7a224c4f8828d15d5224e08489db17524b0c35480a721c23fc46168c3518462ec47488133006a092c44942e5814e076c2d4853d1d26229c3b382e51dc216ec7d0871f0d56275c1468ac485cb029c0ed85a90a7a04247788e9311563b2c4ed804921a601dc3ab803f258618ec35086a30c5617042df869113ea2ca4225921f005e26e407f82e5030203bc0e4854f24d204724dccb8114de0a344dc4b818d6237bc84389fc96532f5408449f58eae16ec576828d13e915563a4855493b701e4869475d82622f62232c1e10eba1eba1e9c23d1cd23b42053c1091c5a276c053846507a50d367df834c87a7434c594818707a52ca6066803f0c6618ec2dd932721a632b41fe83d31f76465c230446593b638b42ce8109014e05e40c7818b21a601dc0668049007e18f42e085bf183a07ac776802e814f029c08486330c762ca482b846493b7029c08485bb0b7e2c6c8c18fbf1732305c5c0824b006a012401f85bd0b822e441f889db21422e4c80980c921da1f0c8ec8b4d01c239840439127170609548884b8397063f7415d8e46a1db00ec5b3877f172a16ec2df90fd077e2bec21080812275276e5c891d115f6030c5978b9907e2305c5c0824b006a012401f89db224e231c8768349169a048c2dd85bf268a2242876c8c715f62cbc5b3910b0efe1dcc09790eca3a3) (q (ReplayFast.packedGroup 6 0x3fc41d187011e66132c17482f706023e9c17e821f23be45dc26a839f1342126406c89231b2e2cac64492211d860eb423789d8991332bc6868cdb19ee04bc80e4b2b9912109c6d844cb96563f3c1bf43a380c601c470b84cb0986132417b83a323060cc299cc7530d9e1ad429c81911c3a3802860c7530d6a05e48604f3d8ea61b3c35a8f3d0e0a416425f4ee187d23b82998c62926e94c9e337856526714bd697a874ca5d30ff42424e57851a26626f4cde91cad1926324885f103610a49748674a61716ac2d39303828603547ee48a384ca228a95cc6b9257108d60248234a6030e543fd8803209a0f220ffc1ff0d4d4bf61f98251232945b61f1916ca5f70944019812d20954be68f89071079140be019902ea59b010c8db80a900021d92834c7cb101641a2962c5d3059242f43534783902a1e0a7fac5d306953a8e06d90ea8a0312dc06d8500897f051428743919d460e440928133097d177e2dd85df24c200a40fc8ff4a4f726c41408a029c2313c480085431c21148e295852298af15146eb4a699e0649ec1ee49e78c561cba4c2c73912de29a44f3496f92de15042a189dc92df27ac29f89e48d7f25bc35f898498a34b1462b80c718a14b1606180bf198d42562e99094a57b21542bd527d8cda49f295bc04d04ae01ea958cf170a7a3d72705c6af1c16486a955ce1126554a7e0fc821ca4ff0a5c4524a698a8a277a241c483090201ea462c6af0d6629a235fc6bf12ed218646288611bdd25f62e289a092eb34443398d1492df25bc4be853f12e925be2a1854112dd3cb63288f2ca4fb1b4430392b0a4f700ac01682b8a4e717141f686049d230d6c74852698cba14e472e524985560862923c6b9064e1c0a860c1770e6527ce14b8336934327cc14389a08ac3158486045c98d6a1d4c767434f854e0c9c17142b7852e17220b4c2b702d20d3a919c48b08160eb46f8931f1e22218c2b8881d08513c461d68f111be13f3629b89ee9ccf1ccc39a86951f99184e1b586c7053a399c30988950e45488e359829726993de603b8f78a44331642138cdea43f096c12e82e29f131b1c1b58f8897d30a5c5f44de98cca19846f4521785a6085a8f7c2732219474609483e5096e140a584c12916113666061917a8227123c6fc85590226366282cc7531d793d668be842720b128a6146827f145128e62dd86b70d4d278634485411eb124fe36186c5127e00744f0827f147124fe361893e9f731a242a092aa8e831504344873f0e8221247dc4f5da00a3d747a050af854e0b7a7ebc033025603143b240138482004a772c14122fd28f626689f5836647da441c0df13e91d0e363868910921504387848b0a2a187431087431106229a344c541115a1cfc2a088ad0e8215044568a3d265627dc33486c50d8e3b9219cc68906713b965098a3b055e159c4a04dd586b614ea51ec66526950eee1dd91432516138a385c40b215e3b92335c70b147a14fc29e866b1baa0abc49cc939050e25ca51ec70b0ff224fe49f828713151c2e51e870b0a824d827aac2a7064e0d7418a82df1c07094c9234b57a2e601fc5ab470b947a14f42a0853f0e15292e70191728e170abc1438ad4855f1b7c3369253055e0f6c7d7823104ae044c77e841b1ece11ac20280cf0e1601ea089cfaf055e095c11883db0dbe19b49298fd709c64b54089813d1ce608d42354a3d8a8214fc29e8a4b0dbe19b49298a3d12860abc1ed811504624d2477e84ec9c4317a47104f1d8d6208241c78f1d071a4abc3ef4f4d8e224bea66cc6e5117d320635591d11eaa4b3a488c259066122361b38e57114e37d43b387210cfa2232468c03719023642460c031006e102c3248f4d23a122fe072920a917b00d401988bd118222fc3588297258a47ba461c8c312220a044684c81806200dc0198c81032633628f7c035006e1ac42e551d1891648f276fc2c51dbe09d2416c6ab091648f4416881b006200dc3298fc4a39f037c0a74f4984f643f275fc13b03623d2260dc0c104823afc75448b7916e306a11ac8b70469057e45b815e9ceb22dc73a4de7916e379a8e1c8b724f5078e45b81e2a33b22dc8ce490d916e24327ebc8b71fad46f645b930a9bb322dc6ec51af916e4be2860c8b721810ac645b82b0883b22dc20e4f9b916e3e6a8d0c8b724f9465e45b9272876f22dc1db42ad916e0ab224bc8b7092d3ac645b8eb0a30b22dc8de5183916e470a0b0c8b702c1447e45b911e9fbf22dc7ef4f95916e3e5277ec8b71df93c0645b8f009df322dc77c4e95916e3a52739c8b71ce5398645b8e609c5f22dc717402f916e00ba03dc8b700f52736512827f13990fd61f083f4a1db049c876517798f609cc6ae51638e2e4af28b0c3a109320e7c230513b824e041289bc6af2661304636993028213011c084489987de22622fbc7110bed18660238c1084e318641384fc9808e3f22308c4050c21444606692209b3315646cc50e588224392253c6af094d441e3279300a12f193c84b42f586de0bd2881c64f242d438609190e088f30f8423c4f1387f23c4a880c23f234143f605c912ea1ef124496643258d720c9236dc6b90db50b7e35c82de9207156c48150338d7240ca347c68f0d221a4c34682d88e4b1aac39247bb8d861eea718d0d31c6143be35890ee90f71ab443d46718e2219c2733c36b1ccd43b601b9160a063) (ReplayFast.packedGroup 6 0x3bc0cf86a508ba0d7c9a182e2882b0ab42b5866f11223fdc2088627082a05043aa850e882b15ac1568da90e2e1fe433788911fee1044230841503a60dec3a286270162012407788b908661be413681fb005a46a220ac13d082a046a45cc7551b5215ac37c86fd197e4a546e186731a7922466d4856b0e2e07447858463082b2cec8c542ad8ad619bc3a982ad0282126420a87bf8806167c28744998b2a143c3138419082214ea20ac7f9055a3d5c3a98da9257606842b5866f0e2e07440e9804901621d141bd835f0d7203fc1678e6122c21a9a156c7531b5215ac337871720c2165470b934d0dca1bbc1bd82ad080612148a6850f082204f40e885cd01621a84321826d005a00a42978498855b1d4c8308595269a0dec37786e51c2e415437e86f9111636a42b587f90cde066c1af82ad0822118431384950e9a105224ac71705c64bc4781441583a202c4642841108c210841af82bb198a460c16691390732314c4f08415092a33c414680430f7e35e4448449593c24a5414682871172350220ac9e1190a10546348cc704e6345a156c88b0a763fcc20c8495055a118431382e31cbe46a2830cda9033938c6221906108220ffc718839908c117360e88049016203bc35385cd0c8536a62d1856b097e385c3728da8a1db0b3c3534dbd851a2492052c089014936ce1ab837f069e0a9c9634d7da142111269ec38f1af910566628ed51a79024e20a809299ff36cc67f8d8721da36f2785c1d11e16075267cc04319f11116315863b08894576315863b08990b7669b924905b903be35186a101dd420e8c18d369eaf03847ab4f0b827a420a009c2ef002534f669e8f0a9a6b34d4785502f998a34d4638902f18d13c2e6388ceb00863c2a6bacdab1aea46328a3c3ff242133be4f08cef0ee50e761ff839d09fd35062388d40a24f04f47ac4d81871e1d2c6c08d7c9a3b347465f4d818aea36aa6bcc38f1b020fb46bc4d419d161ed41c781e10aea1d2a3dfc7bf18e934ae7de84429a3b34ac6378d7c997f34746a04347868e1a8c3199279068a1e821a3c7170d4e41941a392070f41321665f8c849a5b0e241c78d2ca14b0a341438990a06f332400f8a3894d31c5c534915d116a45226dcc287132936a603c8069237a06d48a34d7587da0f9c6d44d29871234a26b8cd71214931be3398c6e9ae30e3c1c68d709a370c2c0fe823a99cf1dfc8d34cc79a36331a575c12b15d5315601980370062315263fc217206e31fa17cc2f91cd21a9a662c0c5224d32f66dc83e11b5d32166738cbd024e3312637c38d071e35d262ec23d047227823dfcc5d18de1efc6425127819203046344c53806600d40188c529b87370c2ba8dcc9f7b100c6034d6188c60fe48ae4d2f9f7a449c4d04d299a5e19cc6944d579aae09241288d6081df03bc7304ed78b7e3b5a0ebc37d03ad45fe146892a99d719cc6754d1d8ce63532649c0431925346e68d8d1d1a0a07bc68b515d8cde119c231841707b936ae06381e10f661ed43b981091b5533be0218cee98e331c46634cbf825632fa832c7170e8a0d043534d218192477a1dac3ed0b8a0ed48bf47e980fe00c43b987e90efe0a0404d4cc9a53e087463fc5c10d4d31c63398cc898c319cc69047bf826231fc6308c7123ae037c17790650f7d1fa63f4878523d133be023804519dd324e02280411925355e6ab824b1b0d34f62368d3507e20f8c8ae8d3ca69f033409c9386a1ff03748a743b58efe200c1da4f29806643fa673c12d0256048c6734983809a01ea4a8c92b130625744bf8f2912a14d363ac934b8d9e4a3a64ccc991b920f9c6dd4c9987e20f8c6df4c4d989a326406180bd1895326663480b71931313605f80c7017231329a2c21105c541a61f39068a48f1b54923533da292467445a4cbf8262049465f53398092032c03d401b87fa006a07ec0fd1f921e5a109c3150696181c1095331851a0a1c4ce401b81a6006a603cc070909112e316863f089548861468997850e265a6c1cd83071e351a8efc0bb193133c6678838f19d1455621c9154a30f035c03d517f84e60282888c28d050e24724bec27312f9431605d80c11895430614689a091770a3414388ba8037006c8d64fcf8b8218ac3518f9305c5029e02380a69f7f033c9744f5981d2046a79ec28d112136d60698484900b1adc70243af825645645758797001620141d74db1808600cc3b2879d26fa143a6c5c14522fd35fe38b87150eb135961f491869a1b18ac31d844899ef47c483884789913030c3b2878522e50b4635c82d10d4d175e2eb83c0965706c475f871b0e2e0e0a4f0c24d049e09046b24799a09e3efa3a6c13d233911a625b913f08d20f323a5cd7f0ce6362a26ac48b13c10e8e01690c4802709e40094301898e1e6200ac27b05e2004a006cec3093a003400a8f5885ef371417b8c8a843f3a1c10f42f7884e36d210fc7530d9e1ad438a90c11e7a050c17b872f1e861ccc314862b0c5e18c432e818d0e961d341808ff1222207ac04986bd031201cc0388063016a0354037821f06621a9c17482fd2286080477e84bf0746132e5148922874737145958c89084e322a17bc7530d9e1ad417b933106031d2c0dc874c85ef4ce479e814321821d4c36786b50e2a07ac29c818b031e14c40c8807300e202d406a80cd0e623874314862b0c5e18c43a5874d0126))) (q (q (ReplayFast.packedGroup 6 0xd8423684ef0afd078e00f81410026078c36986ef0df206240fb8235047a3ebc058856708b2012421080f109de1d649a68717038e13b424386a10926124466c83b7242611ec78482912182080467f85fb050e28ca100c7230d5625c20fbc7590e2e4a4402580e11c8e131c77c90ec83c71c54369843f03b342848ae41c58ad23a0a0acc56708c613440e8401f838a05642b3801f0956118c26881d6838b007c009819d036a347a0acc01f0026100c2b381c5218606740a280d500f60e843698159035e02c422c809309da34ac34986a51dfa18c438192b704b608020e2c01302b206d40ce4159803e004c75e856702a6067406a83a1084233cc64640938da60714381860f217a07da00fc01302a61be42b3801f012645a4679826c8127121400f8d7f0ace18b437c86ef002606d40d88463009e131426791811e020d0404987590e8e119c8c2835e812706d4231804f1afe1bbc0d88f0106820fe415587532026024c664830703c5024e9328380803f159c24286f90dde004c06a86e5003e01240da81af016211649a680ef09da1c5439581590425007e242814508061b9406a86450ace1be43778013003e1c5c94787471cee087c99e88b50362019c26283d51e0207640498215a3060d7a0ecccad09fe08541af401f890a100c37280d50ace1be437780130eb21c5410990d30572430c0ec8115098e044400f86a6857311b40ed815309de0ae22bfd1ff19e64aac94a42b986c247fc67992950afe37fc99541fd89da1a941ce838121920c5200fc7591a521cac72e8509003e0ae40f181fd04bd32969098cad092213b2183c25f060e0e0238dcf65230213b2242c013033909b66e086731b9908b622c845d09da0d0c3528cd2839f073c26681d48427100c242865d180d07de65684ec802705dc00941d79916338465b81d71a01004e009929c83af292c43941c58da61a4c6f084ec82af0a9c109834e8027004c0e081570db24a3a0acc39d1dfa07dc22e41578eb21cac38a86e50a161be428486ef002606a40e0818102b2012445b815b011a06ec0e180cf180e1174116826d03ee0e72009c17702fa057436981d70026071423184c507aa142c0ab42ab8c7618cc23341579afe1bbc0e28463009e0fe437c818102ae461a116ce3709da01ec1cc815683af004c0acc6f91a39024638d8f988027341c0de83450ace1bbc37c86e50026019c04883d5098a34ec38b815780ce055c0ac88b7005e1a9c0fe81f904bd02462018071090a104445a822d0c5211aa009c6e50dde341c0de83450ace100c048848500c6004c1ea84c51a761d4c38b815702b222dc01782ab0d4d004e20185671a0e0d140de8091090a02d46da86f91f5e32146a181d718ba08e4652838f0025350e2018485016a1be40de8ca519e60e3c6a54d41868a0e02048c6e50a16100c23f933d233a01ec276804d01220e02683c56722d233cc6834d3d8302301a155c2ab06bd08b6201807100ce13b43528381062a094c116839d1dfa02246034d3b8eb21c541a28159116e24364868380859b097c166801e99e74a548ff854126613346965879e994b33cc6528cd11b0e35ec69d8d848c5b4894828862d1c6134ee1f3907a9a5b3cd41af4d2986ba1d62690c411242a118268fcd890712369a172c0c305c932e66e98dc6991b32e48068c8c930b26144b789ee9a2f0db41b38a169a0f34b46b9838d1a3d34162df85bd0c7618cc98c4cdf9aa219cc6a14c9b9a0e19cc6824c93850e0a344cd430983aa074418483808c9704c40928cf28027324c0098c9b1a9a192c69d40939f7a18c40494cd387024c34136464b87ce1fa2322c0d5229111ee322864b13410ef60678f3e81cb11ec072920b00560ef2663c6b50e61319e2d6806d2529319605f809c98b736dc2138c8e98970ffc7b2928b24521adc76b401398ce312c62d801318c933060958125198132f61f683e71b5931be095813119a5318670b80b296d7051c2874b1b8dfe3bd2534cdab231a35d465e40e58d6e196c81680e520ba1c0a4f0d03709fd22e634886a30d423c02448cb6b16351efe06290c48e8b340c3398cfc8c4f031469044158a7610522f9c6b50e6517366478673190d1266671867319bd12560a0922907823d940158a39059e040a23dc6b905aa1c0a20ac4151b8910fe35a843386ba22fa20ac6731ba101de03b91108743100c24242dd8d4e1c0c1638eea80ef01dc98942b199960e3c66940a39d2a0ac438192b7062901de03b911081231a9418a408b9ae231bc6b88d2918c101de03b81410f7e01dc0a0808b01c6040c0ae856b0cde028c0e087a080ef10543a9808b0ad61fe4337871705ba165424c888b20aa4d3437c86fd00ee1b9437781c106f606140ae88b70a761044774843508764904048864285bb1054045856b0ff219bc38b934b0742056c3a281c103020294774847b1cca10e421f88b520aa1be437e82b30dde3814821809185ba02442f98a68882b1d5470b43a1a696022c0e0874506c205740ac815b02ae1d4c6d487f9029215ac0d2835f0d72028c201859f1116385c37c86fd090a22d41db849505263c2486086a91ea20ab61468db881471ae4337846308ce358402783a1230a38a2045c2ad0ad619bc38b8da90ea6105404580d30806167c242910911161bf49a6850f014610fc37286ef06f604f40a085cd03a2) (ReplayFast.packedGroup 6 0x4a2c8a386b714721c0c16380872052007c0488c4a8017142400980e5194e01b406b8197086a1084268850b0016323c6718dbf1b6e04ac02383e102ca08f4141828b046a2ea465d4165818a3cf2005c43b086a20140cb8421030a002a037c395209a0f2a005cc5509a2002c0958c6f19862d2462c8cdb19ba30447d1839505921dfc66688031f3d002e12784d1197a031428585090956002c023904b0eca1dfc1c78287051a0e3483480a118e62c6463b8c7d182201bc717400b997a343c6418dad1f4605643bf80450016014c4018d69046a3e7c1298d5e81cb01b406b84cd1972134400981970a1212ac0b28199093204ac01985cd198a03941478dc91b7e316c2ba83b903c20e4c3d7880b22f10a3e12786731b76412c3bf828d071a360c8868da31e8a25d20b2ccb908420664072cc99093204ac2e68cc501ca37246df85751041039612786731b76011c79e40d780260614009806d032e142c28484ab01ae33b47158ca71a1231ac0608ed518d6332c6aa88730246093c3cf87a31b62029c75a83ed1a7e45ec8e48d3881af01b40628013032e142428580d7194e12ac88880e508420b32072c28f02ca0392166c3a1019e159c0e840d78026035c0cc85cc81cb339466080e4851f317c631812501be43ac3d1878b051e0a1c62c8c8f1b6243f41f38c4f08b2320a0b2c08b024a0a3c143828d1a2a330c6d88ba907ce325c22c8d0e81cb3e8c3bd87850efe00c4681824f20960a1c67d91e908b2325206bce2b095625d43a2808b824a037c083879f1d6a0a34886406d8026064403686ef0dfa004c285850903320d0407281650222131c08a84d122c617c468d808b00960dec0e380d7059a01ea0b2c34101ca15a439c806d002606646628185032e1bf4396850b0a1212ac64281d3073a14ec210834302ca38d46388cdf19d621cc6d887a508e21fdc2a3416580261cb40368197033206141a080e50dfa15a40e9839d0a761084255834302ca4a521a1ccc5068631c464d8ce918d20dfe1bf8872873b0dec108835e86873314146834286ff3abc8bd4343871e33c46678c7519a23a8a180c0df21d503961a087170dde142c36980e5060245a2072c3410aca0d0403680130e5a1b4c07284ed091e14ec208931a81cb0d04009872d0dfa1bbc0368197033245a46428717198a1b4c25584c520ca0d7c15d92b90db6314c2ee8ca512a203940b28e351a6905962ba838f0e9503966428cf1051a0a3c0728043205d0396678838f2022333a047c4c5009e0dfc0b2841c80db004c0c880130dde1bf439686d3032e061403683410e2e37e433791690a760c2421d842f086a190c70283431b660d7a036c013030a065c37e872d0a161b4c28483410e2e15a46fc866f251e42b429d90e5087610bc32180e5011e01240e3845909da01b41af434180261cb43ac43098db21c5c09e8301a0ea0c0408b430781863b8216dc0c71d710b3e0da8e74812704ac04942b985fe2caa155c13311050a4611f901684db048c227420d847e0832135c259242d0856369826a8423240c8e141ff882e43da0fec0292341078e2b385ee81f700cc07d4159817e2c920a9c6ad1231024e05f9244810f1bdc2858c1105f64c1a036c6a505c63bf4108807a80c70da41b2894e8027004c88840398e2e142c98384c70db5004e96080130ace3af401c40138dfa004a00fc567039e074426384d103ee01b2009c01f031a004c94e403999e6373a009c01f0326007c0098ff70dde1b4c00f8013010e01240a98063007235f40498411264e4c6c85684c5042a458a009c153003e0634009815882a7007c2018db50862018c01c818d0026142c3698093215a4a3c072804908b2021c99c81c709da0d7c35293451df90396337929109a211aa049c0390eb1018e01c85690eb100e63a985670026007c0c680390e521cac37c80631fee0d74049801f1fee35f436987150026134426281d30d4e0d04747808700920e6448640939a421b4c284871506b6024c08a84c702223b5c4f0409383fa074a031c01f031a004c2b381cf03a204541ad83808073007c0c6801f1d66100c6da843121ee159c394872b0e2a004c031804b09a6131c26881110ea601b40e78087007200bc0ff845c80db071c0ec846b0c661a9a031c01f0326159c00981d103a6021c02480ef0e561c5436987530459007e00f818904da3104072801302a6078c13680631a9e331420a801f0da6101c148864b01261c6c03681e10f623ad46458d1305ee45ea049c6d30986310c049426d803e062400f86f901ca078c0318cbf146e35fc3ac86ef0a121b4c2b48cd9092a0b6c16788d11aae458c26384c504da011c67c426d8c9636020f1c6d304da007c10981e284db1ca400f86f900c61b4c51b87150865084e34889e683c71c5421f40e580c6007c221844b07fe434c369818903c6039404984c318cd078e1ff90d30df21bbc66c82db059e34a41ce916281271bcc1364063803e004c2018093238e0e8403180cf0ace07440708ef903c507de31a863f08d5078e2698e470d720d740fb829083b30d041844093803e004c20181410da607640c481e30522084c02480af08a6116411a85671d7a02c404984ed03a643dc349869f014622fc1ab83808523391c26386b9059e310c35342138026007c0a98189039e07442b4821284db1ba416788be8427)) (q (ReplayFast.packedGroup 6 0xabc7014417801626321d0c98d1ef6225470989610742250220ac29d0d56122c7c3898b1d7a1be47d743a1a28a252a108c013001608445638a95146a0d9443d8a5906fa276453f8e9b10d9084600983a106be057410843a18026002c54d8ebd0ff21be47d78f090d563dec44d88951c260e84245935b082a29249948a12882b3924209c27f13810e8654c8a3f1c922a0a1bec37d074110268a28a3e8123421404843f59bc60d9c2a08741268e229c28a87670c2d0f562a0848b06ce4d1c34487410a2a1da441788a70c4a10242bc8df508da0cdc9a0867d1d590ede1b292e4865b0cb403d43a1822a38e20abcf6110a9004e00584ef0026055c1ad835701220b1a0abc1570df21d6469486fd0e5a37ec1a141578026002c2778157059a14c46fd42cd80160b344c7896d068325ec245898112c2307c4b442cd86ba002c166834115862a545608a5913b20d9c9a88df70e810d06005835d059a1ad4369856706822a6455789e914c20d9c32b9351052e229474f8ad9115e39bc1d043418d6a0d742458341153a2ac453189ed06ce102c14b86b30cae099445287bb15c60e8693e89f6868315046e781911aa60e347dc82db94522742166c6b50da62a9c56f8abb14e227fc14b865704ca49d470982cd1e5a27dc93e8aee859b16d43f88f4d0cce293a0abc091068214ec158856702ae373c97182831ef60d9c3098895059a0b6a0abcac915be122c0ab401380261be43ac8d290dfa1cb41ad931d0687002c1bf8343130225ec4c785411f5e27dc2da86c31d2622a44b0894b052e17da1bfcac9152a27641d08a588687002c9008343153a2b5c531836709160a5c359868b0d860dfa1a1c00b06862a644f48a6107430d9c9a88e9f115e39bc1bfcfaf13ed0d0e27785410ace36141c7838906fd004e00584ef1e6a004c1ab9085058f0d0c4c6896d131e26044bd82c706da25021bfc57b0ed21a221a1c01d06860dfc5648ac31582276452c8a7f0caa1ab4363836b1f2d0dfe00e86ab24020dfc56b8a63150a122c7c4437f803a3dec44a8ddf06fe0e765418375147d0dfe2a082c7071a3a721a1caf315ce2b1c56e8a6f151a07661b5874280273cd400581d90aba004c7b6853d029226344c787ed12c1076679a800b03b20d064b682dd931a25ec4c7896113020d9c16341d99e6a142400584ef0562159c16e88ff15922b0c9718a95158207643098dcf08da29fc0cc819125be3a546c642dd8016159c16e8a9915be3dec3098367112a0b6e16d8a8285bb002c277848b02ae0b24166c567059a0b1c3098f7b150a225416dc2af1bbe4b4a163c541058d0b3654e8283058d055e3558f7b113622544158e13094a03c455386d3149e3924547811502ad0b261b3836d143d0b1e38e88a70e81055e1af832702ae491a141ca9d05062a9a158caf315ce2b1c5528add25c20d9c24593470e821a2428a88a70ed2189430e8df50af6159c727833703b62a3414b8fb71b190a3e5d586150c9a2682141c541153108b6328927e83df15044bd4091812237ea0ecc54103b207bc42a867b0cee3d820f7c89703b315042bc406f891e4ad2009c48f08264ad2005c013001618ac350863b214201bc396875903b2022c2ad92b483b3004c0c2801300de1cb43ac800b21421a5c35081d90aca38dc0e741d98016004c0378509194e18cc39687590d2e13343a8911102d7012c08881c71df1022e9a0853a80df004c005816b177e100c653819100de06142558b7d162e2e740458b6480df002c0b58bbf00260644201803f006e4284319863b0956133459d8197210210846248b9d168e30a4062824f197a04ac03741cf8d2e1a84351869124f2073c29d416b802606140b541cf8d2e18ec350869d0c5613b40cb81992682116445c416b8026002c46f84071ca24adc2dd8633088e1bfc0cb819917be2f2c5da8b7d168e3a040f7400b80260644005416587c627e206bc3e325f1012604282da8017004c0c291110092002c37f86f901ae071c6bb40e5819e0e8206bd1110092134426684c700161bcc37c81cf0da63af40fb81d90d4d028e1ca83e10795012600981850091021e2ba81e08093004c888800b0de61be42858407010e0b342b3819903a20124369871b03a63af496f8df9016207fc6ea80a30701021e88885670842002c88880130332065c37f86f90a161b4c20384ab03a60744043843b019e08d475e80b1256e096c06b822c810f321466280e5010e36342ba81e10f5e1ec43ce8eb5056221cc6728d9918bd03966438cfd1a8e022c68840d7979a2dfc5a48be1176e3b240f74087999631ac684837f19d9002e0098191001501b64398fc70f45002e036850b0da6142400980d7098e1334268800b1c56021c0cb8e2b194e108421a80e51a6631ac6aa8d3f1a7232749808ce681cb38ac11a823d1a663b546358ccb1aaa34fc69c80c12602007c3bf812d1a46028412c816a810f0e8403880cf03ee024435a8e8520520b72037c0470ede0184400881500dd007e02383f48017142400980e5194e035c268806d032e12ac00583a1016a033c00f808681232f2429d4087810e323c6df8db702ca32ea043cc55197a093c04380910256316466d8c9102cb11e403f90710151024602987731c3e1d943c4880b015211e4657408780a633746418cb102561fa200fc4d1099a07dc75e84c70da6) (ReplayFast.packedGroup 6 0x3ad43e982252202003c5d6917d15f90a0e8ff803f0b760d9c14143d3833200fc1d28c31006e16f42e08cc507a6433461787bb008a1d2c5c98b2f0e861d3a3a5c5bd0b8243343dd8045007e00dc3a547bb807e2bfc5e28bc3001a2cc23d0c03f006e1dbc92c8eb518562ddc84c8b0e87a706646628185007e0e9461880370c7a1a8c2dd85bd0b820c9c8918d2f06be444c1aa83d324120bfc372918c8ea300fc61a8c2d16820034588474f825e3912313c03f006e189c4488b1d0e97444c8c647478b62065c2d8856f0e8b066401f8c3b07d600fc61d8c33168e003458b4743807e0e9486b472b807e0e9461d90db18662d1c09780c90db63ca2394c03f18162ce487a8b708a0318341ef803f074a30ec86d8c29168e14045b247258e5a022a189c25b062501be1c3803f0b7a16fc61a8b7917622f6c5af83eb0492410406f87a300de44fc25583fb18451c7621e915e8e2f184460a46eb826a04cc5c246159da21b9430a4129972604a45a64615870e00fc1d28c31006e46c46158fe10c291b960228043169d1b7e617824f048e4a048918bb28db7091c1208b9e8caf494474089a08477254c2de85c10476195c5aa46d9839647da34dcd1714560d94549468da222492a33dcfd304d9195e4a992eb12c119361f083eb1841192e213801e8c8b091405340158176005231bc6d30a0e3ea2316c6d30d6a331c005870489cf139c31686a51f2918d601987728c1309dc304462d8d1a1a4c2734617807e2d045bc90f5186918568ca927707d636ba2f8c3ef08e63aac2f8460f849e49da285c50b0a1201ea305c6071009182613d8ca089230d9c24845f187de140a2f7d0a5249d177e09c9076895b12b493545dd8ad64d343a745db9d2627da2e6cf61257907ce42481f287430dcc1d092e48b03171430042638e1e19a413188748aff0db49c6456984fe278a2b2cc93147515769988a3e87af16d414a822306360da43f342318dbe49bc8ad83d704610e8e35b83a2883b1b142a2841c8ab7099413389a48ab31b4430392c889ff0d9c91144ed84ce0dcc80443d18cda0f4430491d2899f1b44305822f22b5126609d9076892b02bc8d7449186da44a2243c8390a050ce66f18367114222247258338890b1b0c4464339867248ba238c66d0bb5119e6cd8cf5096a367a232d0571b1d117663684271ab1114e31982b308d5113e35c8d370d361c0a225c03f074a3432031c063126a0d8c4994447849a093c6b6421784b2085a1d1c3a30bbd110e06a8e228803100495b443f8dea1bac353443b85d644ea219c4b107ca140a1dfc3c1077e01e489a4003a36e4b343b2878900063fa2218c6b9212110be24e8500883b198473144178d8a4d4c39f4415864e3e941a58ef686ff16cc3898297243237ba1a1c6b51f610cb63898be885bb13c47a042cf88de3842166ce0d20bd0b1e9ae82b1854e0c9c7d286d5258d0a0e4ab895f075a255212fc6552005084e197832c8423092c93941cf849e3a2a048c0b908c9007e15f8273135d004e01f83ed07c2309a005c6d300261a840058e370ab2007c009835b06ba024410986f90dfa1d4c1a141c591f624241d688f08017007c009800b007314c46f3400b803e004c00584ef06b60d7404882130df21d4c1bf91ff007208444c040398026024445b801f04260d7437c86fd0d421b4c2dd869d0d22332401f84ab187e355c5ed8b7907da00e2048c191003e1cb404880130d42007c36985bb0d3a1a441ae8cc9007e002c5b086ff176a31242e289868123007c39680130c66071429c835b059900e603784cd007101be01f8037070e2d7c021812701be3c8a01cc633167604449a48e60803f007c048801f00261a8434e85bb0d22142c3698509001613bc1ab8cc9058e00e462086f90dfa15943199297007e00dc35085bd0b8238dc85f89530476317412f807b016a2ec45e38c3f17b6011419092728073007c00984ef001614241ab86a10da616ec34e869119920b1c869863b0c7a1a8c31585bd0b82142c6ea818501160d541bc823b1d7a1be437e874904be38dc23f807a803f004c00f863b0ab201ba00fc0130b7616f4005801f15862b9c5728ae3153a1aac32680391d9a47fa00fc00b050625b416e856500160a0c4b682dd06be142400990d30c663c5c37c86fd003e32cc946818900e23f3a00fc4ef00160a0c4b682dd002618cc78b86fd0df21b4c3508e3706be00fc01b850921a618ec351862b0a16065c0c881850a76066404581cf1f9e0b8c65a8b69084211b459d823d04a60fb42aa898d1ef6227c3b48581018a07740ac801f16150a0e284801321a618cc35086d3001613bc14181c50ad21bf471b87a1056232cc0c68189059d0ac645b819902d6073a141c5bd23fe1d644fb82b10d8619942b38c4725c6434414143d58d8e0dac14a872487433a7c8da4231846200ba1beca95069f28d456291f314fd0d064f5827f14810c2608a838084230d0432e896107aa25ea047c96106e6250201cc6ab0e4222547098981148639248a28a8506fa298a009c03900261b4c00590ad249500e6009905900160844047803912d9023e00986d3091e156c03786372536429c3778dfb23c20c240c2808f09d900e654d82110026002c1d0841712c23dec44d800b12f620ac35586b900721b4c277848b082a12944a980f1054e0c9c1a783150aca))))) (q (q (q (ReplayFast.packedGroup 6 0xc173838d17c9000e06280031641056600780a10a7216f42dd803b0d2e1a4439682cd0e01028601d800f0142066c21e853b0d461a44350869724f2003c2718c0081430664198803b0e9e003c01f80e30df60f4c2aa842101422e4c5b3874317322bec1f5917b049e4d92050c4210df600fc1d280a1188a4a2412780fd0ae62ddc587815900822cf422c8b2681fb00fc5a18c3716f60d2458940a188421bec31e86a30b7a170411b835506be0aec19382d3219a3b4422a803f006e2cf4035876f1d6a03f4050815915f103f601f83a515fa49c457b8b0b01fa2c522aac6970d421a8c348853b24f2138e2af875887a703140608afa869312741a443538db600fa198c00f255108de3a4875881c7038c01dc00f007e0e943f4803b088a438c11b80a58ea200fc2dd81c5164603640528c34846f185c01dc03b001e08dc8678b970a3a3cdc01f83a50c7618ac3924237807608dc0c1800c846f061401d419389ba04720b5c63d0d460d5c173835480c744ac57d403b82d600ec0318f368007010401f80370eca1e140018b4a80c72e5c007803f074a18ec31e86a30c561cb43ac808b0e92158c5c5835500c505ae0b5823682f700fc1d2862b0b8209647c9416b8076003c01f83a50c761a8431e86a30c564d04396853b0eb24ad42b1874906aa1ca4031c35f064e018a0afc0c501922e4201dd0cf007608da037c1cb1fc500ee8678744801f1a8c007806f00763054308807504b6057c915817d05bd057e01d8c15001e184403386910d2e1c142cc875700de1a8c90f815f02d62dcc5ea416b8076305400786110d221a5c382859904ae08f42b7838721ce1b94159806b066100ee0078193027e01bc915832702fe447c87382b300d604a401d85bd0b82433458e90fb0ade05ec3df816b0df63b441e943459126027a198c74f07a5064e0c9800f02d61bec3ab874f007e0e94037856f0b7616f42e08331034a0bf41af832f064e0b4c8668d2f1da2447c01f8037070e439c1598b3d00264632198c16b0df6003c2c681930e9e01bc2b7803f006e1a5c350869d0b7616f42e0869116e60e1c87382b3167a004c596833104b231fc89182bb219a30bc3b791950f262cfc8708b5c866301bc5b9800f21ce0acc009818101110bf61a283308327003c34b85bb0b7a1a441a9409f807e16ec47788f9075a2402037c00f0d2e1a8431e86a30b8216fc348809f05fa1c1460a86110eaa16342cc806704ae096c5fb81930aaa03fc798802f1df202c422c838509c60c447ab806e8aab184412d8e4700dd0bf6007816b0b32027c2aa81a105aa391c87382b30df6004c59e8129070e1d5c2b7835f05fa08f41e942fd8c7a1a8c1aa816b0df6003c2cc809f0aaa068416a8e4721ce0acc0098b3d21f615bc48b82fd1da21d2a2aac16b001e166404f819d83262fda0b5c00f01c71a5c2dd85bd0d2205aa04fc00f0ade1a5c348809f01c61c1204fc00f0d2e16ec2de8691013e06741a9c59902d71c046518f3281c7166430b409f8ade185c0cc823680d7193401f400f80d6003c68c406b8fd215bc2de85c100d604fc87d87a1013e038c01d817f189a16a42d881030df60c9c866875d1da22c743a3409f801e01ac87d87a10ade18f435185bd0b820d4c0d085550eaa1bec2c291ff0f760c9c866809f0252185204fc63d0d460d4c01f8f571f1a05ac2488c0f160e2e9c7f3809f177918568ff83810c2a12447f34555801e1e8403590fb0ade16f42e085af0f760c9c866875d07f704a437286eb070e1a5c34887010fd200fc01b85bd0b7e3a2c2aa883b09560fec8c68b93169a47445c747bb9c8e04a401f83a5171244b4582815516dd1e86007806b032a2fda3aed3571ead1d2e1c3874782520f4a375cbb5047e2f2a313cb8902662fca035c00f0ade01ac006c7e9007e2fcc5f78b05001a2cda035c6eb007e0e94007856f0306111403540a59d862d02044c387007e0e945fe8b37174a2d4c66a824b182501ae04480a500d6036431346eb801e15bc11b46db97262cbc87a8b668c4f00fc5f98ec3166d08de01f8bf3166e43d45b7400f801e05f43138c151cf208da36cc24d048e2e822aac7e9007e00dc3d04237801e08dc3138c15032e16a46628fff11be15bc36d855500de03849ab811a8aab08943f4803f006e1a5c351900b1dee0c4407086d922ce12ac2aa87a08c4f003c3a387e90ade16f42e086fb21f60b540cb8e47241204a41c38ed10dca0f4a094c9b902510f4e01f8037231a2e5211bc193001d0896375875d1725003e3f4856f0fce003c0c28750801f15bc3f3822507a6305427587e90e961d1c3a78757001e08dc3dd80450c4e1fa401f8037231908963f4803f17262e441128b2e801f305472888df001d189e121823f1741003e3518c1509d60b8c1af82e90fd21d2c60a874f007e00dc31e835723fa437473c86db20161eec022800f0c4e0d3408c84ab0f4349643d08b928c4f189c3f4c03f07d20fac61547e783321f9a1e9c03f074a1d1c3aa87570ade1bec61883d30fd206743fb833123fe00fc6a084910fd90cc61ab815f00ce019419847f7864e0d141af47ed98162ce4604800d160d0d1634b86a302be0d1418b47e987a61f9e0c0856f0c2d0f4e3a386fb0eae15bc1e9474fa22644623a5c03f018a31445c98b91044b003457d400f808a00fc01b876f0ee2) (q (ReplayFast.packedGroup 6 0x1a5c3488705182a184438e807502f2062c05290888027003c0098003001a166c22181790316063c052400d8072003c0068003031e062c35185bb0b82004c69b821d003d00360078bf7001e1a8c0068003031634dc0c78c1521ba007e3518d37089600fc1d28b37174a2c14896801f17a100360068039801e2fda006c003001a063c00786fb046d003634b86910e02000c8ba8073001e18ac39886a10d4600340bc818b031e112c29d927900c6388a006c00f000615bc0c5818f0019003e001803b028a002c00785a105c1003e01d800b0006051434b8691001e00e438185a3031a05dc0c48e1703d63414031c6970d3a018a01cc00f0076000c959818d0071003e01d80030d461bfc37c800f014206240c682e3011100ee00186970d2200ec04587071de2050c2d29089031a22dc0c480a58d2e18ec31e85c11dda39840778fdf1f2206cc229408b800600ec06a803f074a1a5c3158691080a4c0c38281910b4a06346034063836e06cc45c403b8006062401d80030d2e1a4438392b30322018c01f8177186a30b451b8b7916822c4487980c10dbe231c24e90fe8077000c0c4808b00761a8c27582e281430644001408b8076000c86e81910312018c044c03f074a11145ed8bb1185a2c443258b4080c70634001403b8fd216f42e091750df6183459e803b05760b547d382d3219a1caa01dc25d0df6000c8ba862b02ee06240c8930506be05ac28040138dfa3002007c6970b7616f434883130e05000e0018013001e1bf468c40139802003e00180130dfa003c65940139882003e0cb800e8017141c005400f8b7a16fc001803b0b26002c98b8403001e00fc01b86330c76022c37c8013030a06641e98089014201dc840842120aa222c28792c3024204f473490e901de33bc03e877f013a018a044c0030076164c0058199030a100c2c9845b0111022e0078b6080c72bf41088b148077000c34b8691001e00ec381859500161cb401f83a50c761a842dd862b030a0284031834b014a14a404540a5800601dc31e86a30e920d5418885dd1f0208ea031c6970d22003c01d87030142000c2ca803f074a18ec31581850e5a1a8435182e306be018c1a3808a814300ec00186970d22003c61c870281131a5c34e850f111604f445c403b801e000c37c8b60801f061400740398dfa00fc1d285bb0cad003e001800f0b26100c0058b6a801f000c959803f074a18ec31585bd0b7e003c005931703324d0459e80030dfe1bf401f8037074a16ec0af8bbf1a5e00e45da8c4903ba084201cc03f074a30c42dd89ed15622b8c57c916b075a17141028aeb1689003e00185070b063412001c0031a32003c0be8038801f000c68c803b0072000c60a800f007e0e9431581850112438a01dc0390006305400786a3007634dc86e8edb11ba22dc4a4403b8072000c0078185182a00fc1d2862b00760226308840500e234f201dc03f074a1fa422280a48073000c659803b032e00e401dc0031a3100e60018c150d221a5c382800f007e1a8c39680390c221c7411e825b243e0f4c198803b17262cbc5b38743184a0fac46d80fa807730542de85bb059a108430886a3243e1a4434b8705007603f4031c63d0d460d7c94c8758807715cc4eb4039800630540cc84eb0006089401f815f0db20224031803917221d0c1834039807e0e9401c90f9224a00ec5eb913d0f2e1e048f7408980060d4c0af87e9007e0e945b4838f16662f645eb849d075d00e636c87e9007e43e489283af093a275a001c003007205f45fb800302fe00e604480e30342022401c800321f604fc16a8e470206439c06c82b3167a028437d806b02520e1c61a8bb1187e2d7c6118f1f0f4644fa071c089033a000a050cc410113000c0ca90fb032e4dfc01f803717e62dbc3138b05174a2eec1f58273008a306a01cc003007205f45fb800302fe00e600180390112438c0d082d51c8e04a401f8b95185a2de478c8b108113022437d8039000643ec0cb81608113003c01c90cf01121a8c31586910e62000c87d8697007e0e9431d84490d4216ec2de85c10a7607143dd9279064e03fc8668ef907f607247c64089832e000a01cc03901122e5201cc7e9000643ec007803f006e16ec06280390df602248718c35176230fc099824b0b8a241c8c64089832a000a01dcbaf0aee2eb201cc003032a3102001c0a1172a038c050800300761d3c0078039034a038c37d817b001e00ec00180a101c61d3c01c8b7321ce0acc03586fb011100e601f83a50c7618ac0c0844d02b21d4c4598e5d007222dc13590e71e8a0a0c606426b8d7e15b461e4159a566031417e86fb06be00fc01b85bd0b820aec1978327219a447c76890e70dca0acc035876f0f2600fc61a8b411f1e2d7a050c0a10df605640018183007e0e942dd817b1a5d0566001818301421bec0ac872d046f05ec0b0c03f0b762c145d2897d17f90566007803b000602840c286fb02f6060c0628161084205620b0c5c10b7e14ec459816082b300fc5f98b37160a2e945fe849d0769028600181851801000e001819f00062e540018c410df6170413580c5007e0e942dd8c3516822de461f83eb093a037436f83d911fa4bda001c15917120284315869102b21cc437d817b0d3a00ec34b86a10a72066c7fb800f194e01e47bc86a31c4e0be476882e91c4a00fc1d2911d0e9e) (ReplayFast.packedGroup 6 0x28ea0a9ca951c5a28d2031caa715922aec355865324ba1c7c44a8e13149e45147d38a70801f029404582d90a6a054c00783130d563d7c0318553022a13940b783db0cc2191c7168485144d05be50b836d07b61f2450e4063850e2892007c2d9011602940a9840b00c619840e99321029239ac44a8ddf113a1aac29e864702de045491884e503a20d8422c87c9060e0804007823a84bf04ac8c6423b822a13941ed89a282df39ac44a8ddf113a198460b840b0c8e05bc100825f133505be3308c17143605bc4e4420186e64b6c33f8e5883a7018c29e8661182e191c0e9811509ca08044468e2d0d860f6c51941d3850e28b20a9c5351d4e022c320831124ba39ac36a889d10be206c32385af08da46fc1d682f90e121c142fc86b70cea198c52340a581160b6429a801d1f1602947c191ff0e46225473e815315563d7c55641539d2e1514080ca3b02de278a052c08b05b200748ff8bdd112a377c3f58c9281170b6429a80a50202054c045925c82a714d416c80a50b0a1664080815304c21aac96788951c26377c73e889d1ebe122c323849107020b4c8f28e590f9219fc341826f067e052428981d303aa4b6c0718a0f04760f447d784cf02161252137c28714110986248832f0c8e3f6c85d4201943205bc4e34153a4ba0292080c15b020249740a9820114f6284c0b789c084033d7c1ea82d5112a377c1ba8a3b232e28120a9c15b02a5040692e81010d564b3c44a8ddf0cc2427c0f4c287051a264a080c10114f228340b789be820347ec453876717b9029629a810103d20804045c261014a29ec5098a750816194c04540a58d56184c052426194fe184c54a4201954e2b2454786ab06c60a745d589fe83d30404296853715c20b6429a91ff02b6054c0f48a7b1ebe0f54556919714a907a6355848b0666194c416857f1ebe3dcc73593211ce214f444e88950b5e206c236842b237e02041d683a703d22a04544926d151507a6363903d083e0a7c46a82a125fd054e53f8aab146a4cdc60b903d157e1ab48cb8a588203191c29a856f02020e040a984911b4a34c409981e90d563d7c1698c8123ca4b3c29e889d0b5e217c23692dd018a183c14388ce83d312441c08da5026619842b78313182e13ec41c87b3018a07820a9c64113860a1c3558bd2820314b429b8ae105b214d40ad83290d5604040a98c19050e282a0a9c6ab259e227442f881b112a226c640866109160ccc323840b00c61c2c130853d0b5e11b421591bf25ba030404083ab075a093c300886910d621443d38eb5029e38fc75480dd00c209bc100813317363d32080c5351d4e0b64194855703d216bc08089c30aae0a1c2d7846d08161aac24586470ade281c824831b052a1c2c44e8153103603d421592e71a920a34878410189020aa41ab82131a6e0b7c384810104b6120a194c6410aae07a42d7848106520cac197c28714190cae60c86ad24f50ca61ab82131de905b60b692da862f0a1c51742d99d0e0b62189c28714450c4629e8f7285b30b64296897b05b214b4143893a84c3377c2da86c31cde197c442836104c248ea183ca1d05fb19b47b390a307b63d8c2498e7285cf0b9c6eb42f986560ca424142e18da23d7216cc53505b2132c29b82e1125d0b9e42488ad26550b86888894102de24b216dcdbd12d90b66931898e85ab1aac7c5871e85a7198498742d1a6624932166c20900190ae638a865907450ace5148283932e0b6a135c2871cad08ee5078f4b1421000e00185de846f000c24c4225800610fa10cc00305a10846001843083fb000c1a141eb800645c20eec0030571071600192c4833b000c75f4199800622fa0c4c0031fe1061600186e68303000c814417d80064c1a0bdc00303f905ae001918a82c3000c16c415f8006466a0acc00321b104fe00190748253000c83f410380061ba207fc0030c8503f600186a681f70e541e540ef86d6264a071c4911cde2842052caa7143e29d481e8a908143000c37a8ff0813f092c2c0408b8cd213b2044c669074101ce358837e80d7019c3164069816e2d5a033c7570c6d01962d0908a80c7396c7718878809b0104644403f87c613e201dc0331ac900e601a821080431abc919401f8daa3d52009c3e508d1003e32a88a2801b1abc78840038006004c5fb4003801e0034001800b003e1684445401f801e002c009800d009e012c0348003007e0e9422284bf013e162c5ac4013801e0034027804d0096000c35185bb0b7a062c00986fd0df244840c88d3700423b6c47088e311b2276c5868b6280270284600400f801a013c0258003007e01ac0078013030e30d46118b5f085e2d02009c00f007e0e94006863b0c561134031400f801a019c00780390e2d003e00181910d46063c0c5800d0b76003c69b8021003d003e006804f0096000c274818f0896027c596800f03221a8c0c5801300ca019c34b86fb201e06e418b817b1c4d003e009800d09d2013c0258003007e0e942ce85a50b2211140074013801a000c01f83a50d2e1a44382803b00c645740c681870025018e025804f09d20d1201dc6970d221c1401cc0030322062c009c6a3001a019c2e085bb04320194025803f1c4e0ba45f98b3716522d4a007cb2d013d003601c80130006062c00785c10d4634dc2dd818f043a003401d86f902c100ee0078c00801b004c001800d0b36))) (q (q (ReplayFast.packedGroup 6 0xad60818560850b040c985423b8206120a11cc10313e108be0818fdc8447040c7194201820646f20ffc1031f3507de081849683c7040c74a407b820601ea0ebcf1508de21020ccc5432002176a0abc1570af105f66b382ef1add043632783a0820722ec464827f11ad022614b8088805f141c36e866d24a63ebc2038e6d04ae043496a813d00f60abc37986f9083e05f423f82351c0242040fb81ff083604a409f810301fa00bc15a81e282fb11848fc863f02f904367d784071cda095c36e866d24a60abc089820100f61be420f86ff0016131c352869f0d2612ac086847f046a034c485806b069614ec16f819903ad08062638ee6821b1a4c194404b9f5e39b412b804b021a120c17e41d38ad228ea0cbc56b26121fe411d82391e12065c8b48361262208ec1e987f9050a088c2e1837d03a6080450f41d387a608ec0cb856b0cde3a0c9888f09050a088c8b483610ff21ce48f9925d153a44dc54890e5045e074c50e4285953228fc1fd8ac084473c241e9819704761fe48b4836104464ccc1fd83d68447287c51a8a45053a1aac24586d7111e1b2c52441d38d9609fc4e589d9053a1aac245888e832f08ec1e987f9032e1b5c0e98aa5076a2b4c5638aed091216cc3578e1913f9074e3fc8e87032e15ac36b823b07a6074c53a8a97152a2a7455086cd07aa13c43938f711136227c54888330ed2104425e8e07078611b498d41d38ff2065c36b823b069e074c51d8a8123e62b3a0e9c7f9032e1b5c11d82390912074c76c419784760f4c0cb8a4d154a245448983b515a62bc45638ad10912088c33385b5053a1c4c72482f50fe21fbc18f8321050a219c44285e50bce1abc1e28604832f3a1c2ee836104760f4c2b587f9032e0f5c1e88a3b15020fee74d8f7a87af28d413f89d887a31aac2448ed90473104c50941978e1a29d450f8a97143a2a5454e8ad107aa13c424482230d560f5c52986cf1bda065c37e90550472358c1c78f6a832f1ae41118d6b082a372c72f8f7d0526065a100ca450d52080211dc287051a266478483fb051a1fe41e8899326462254709889d10be191c2b587f91d3208ec30f85651f5e08bc1ed85f9015e24121e8cf0907f64c8c44d86ab051a1c4c3fc8993053a08ec14689a319263e1c988848b0ab903f635c918301f908be7a58e6d07b60f44117898302163b9a20fc3db1eb5074605781d0882b48749338b5a880b13d43b243fb87a60ab21eec28d13290f661438a1887ab059c29f8a9887a715ac3378eba876b1fe45464197832e0b7a1d7c6b324590eae85a80fc8743122c2058f4e870f150442388ab0d0214521c1d20f07050e06763872e827f04fc2698f8086ff45fc4c0437581d23dda1b1c3f90b0640fa1afc5d3217a0862197c0e10236469419743578f3203e21aac2d7219100e61ca8037008e092c03088091f3e11bc01c4353808a3cba1a8d0c703350d26068928c868f05048fb8f8d01c2391c71d84c704210d168398fea80b31e943ce883f0f5e01642814343a372151a19fc1251fd90cd6023803707c24632198c6d30e0a37848dd432f898e0582195c405256d029e12880a6809304ac02442fb9f1a03848fb830505f61a3c26380fc85ab1ae47cd8f9506c20b52194c4c5091e130c005850708c218bc20887310a76002c6ce405980b20782192c0df05e20412184c66f0c36147c290413f827e1df217cc00f0b510b8e33d88728097012c77742d9a3021c6c28484e485a74c5414782d30ea61b3c4ae82d906ba2524495893d05c614f498442e384ca3cd44b386b513e608b43f9897f10923d0c6eb853112ed0b663a98f3512ce1ad436785f3198e3874298862912fe4ac44bb42d38d6a1d4c36782d306b60d4479a8cc71c3a25dc4b38629256225fa169c37b11010a3e1478ac2832f065c171428f850e28c2118c3350a3507560ea830903a1013e937804f046105b6910816c83bf1cdc29886311cb905b60b682d3139a0ccc4798dd9155e3a4455886c50a8a1cfc4568769114e210c4548833091a145c28a8aab081e13c47b78e7b1c2a15e40ef80df07c6053c23a88250f5905b616c922105f20b4c4e68aab02da0aec3628aaf13a21514132873f1152229c41588331bea3b4c19b867d051e0c5c558416d939a2aac24482f906ba0b4c38a8531208a40ac3178ab513a216cc3578e1914f60c940b6853d0a4a05744b4416d93a2273424486c5156a1abc34582930b66386453d873f114e37d443881490a4e149434c841502d90c5e3ab92ec85f30be4189ca5506230a344d74307851e19f419b42f985a6273491186c511a6288a16cca1704fe271216ac14909a90b4e39c836b06da1a6c1ad89371cfe282a150c48b0a82173214fc3770ac10a3e29f848d1cf613c47ea84a4811729dc045426fa0b645a41ee408b8922022a130c36d123908ee1b192548403156c14e828e83a71aac3548ac482df31ec0498cd682db1b5435c81eb0561054e7b28a38814b28ac13f89d2811728541b18a20801f3a1c0074063862e2b02007c00f0a6e3c1400785371e0d003e007852d05a1003e16c853501160294007806302a62aac54886ab1ebe0d9c55687210aa6045444a84e51bbe0f6c7378ab882a7102c32981530d5605bc2a9811509ca39ac990889d112a05246ef923103a20d8422c8e71060e05b417e8a4882df194c7af8a971c5a) (ReplayFast.packedGroup 6 0x2cd40918b51025e2fc406e805500a2016c2dc85b7021a2c0c068821d10d21f2c3ad8085163e06bc01280a51771087637f8bfb00ba016c108c5b50b661802086cb6d01e62cd40978bf10dfe2fec06e805500a2017402d85b90b6e16d42d980810ebe21ac30040f58b7216cc08640f181e22fc409780f4821b0aec16b810c81e303c45a8812301e9081e04081fd830e2c0a0f8c085029705cc5b6410d841e2e8a078c2e900ae016c2dc85b501e2069c0d881af16da2f8c58f8085021a2ee4114878d22a504361818bcf025a03d659a80f383162fd2078c2e900aa014402d85b90b6e16d40798b1f01e2036407480e116da2cd4042812d0ebe2f3c3e6830304522ee2078c2e900ba016c0908af50b7216dc2da90b120da38ec25584c717d608441e588130fa608a407840f380ba016c0908af50b6e16d4066834d216241b471d84ab098e2fac10883cb10261f4c05280f197720c0c5e78e47025a2cd2052c5b90b6a08a417480b300461df2012c303004a08ca04dcf431341026615482d4812b141c17c40839fca083a002c0c7000901ce206840f0eb5003614581f10d6216cc388808304d2122c00688f711ea274c549865104120a5c132809501364cec13a824f013201cc04e80f50efe0b1487787cf0fc61f7c0a58ecb1c261ee42e5908f07521d843bb82f304ee029204dc2970412194424585f90d621f643eb87dd0fb6214c3f0832d1c261da444e85cb058a0b04360908f093a0c641768df314fa2af4742925d1e3a2aec559857b0bf619aa04cc265052e0824328848b0d621dcc3b2877f0f960264079809b04ea1f643eb88530fc20cb470982c1067a423c0a682ed04fe02942e5877907521d6a052c5e10455026e039809c8133099414b82090ca21ac48778edf029a027204ac48b07e60fb415340738102103c1ee400d810609a4245828b03e21ac4205864f075a02542b7809b041230745ba9097263e00344318031013214f4277881d105e10a420d807308da104a039caa912360a5c039886109664bf204dc269075a193c205828b03e21ac446588cd01360a64500409b810607c41458269012a1ac435a87570a6e24c44ff81e70bf610444fd853d05c1025604a89ef013614444f2896f05b9026e2fc8faf13f617ec4ff40958c9e082401083fb153d020e0528269051607c40fe8095119a232c1d6864f08161ac42e1921b2206382c4238845040e0fcc40d882b085a10a420d80c30ede3ad404d80830ce218e204ac1fd03e20a2c46588cd072e28041ad864f0b860524835821d012a00847e68d5a812b232c466839714020d6c1d6848b0c9e102c2fc86b10b8616cc3888095085a206440b882b1cfa129c2508dd7057a14f42fb84ad0d8227941dd82151b2231e44f7818f0ae6349204ac149119623341cb8a0106b60eb4327840b0d62170c2d98711012a0a6c086842909de206440b882b1cfa129c6eb80f1057a14f40cd81a30bee12b429b86c113ca0bd41dd934f00d232a214dc081040e0ccc35883f10186026c3bf877b0ee61e9c19180f5083620c43f282c30536053a1cbc3ad0c9e102c35882998e3e4c8444e889b1d96206c4158df1085a46fc20d820701020fc40618ec083fb0eb4327840b03e21ac42e18c1d04122dd40109103212e218c4328149012a207441787e50852129c13f8ffd01e229441ad906b0346087429b845d150e450c0fe428b814a0a2c0f886b10b661c442058415091623041d69107200a21fc5808b8310ba218c2378e7d105e486c253808101e64cfc20f84b109660e5c3dc829705324bfc487891b1d2223b220fc41503e20a2c245900517061ac42058b0108de0fbc43f8863105e106c28187fd10691056320828b84d22aec24581f10d6216cc388840b220e401443f8b831602217443183ef0ae239f4417921b094e106c04080f3051620ec3d6850309663bfc0a74413a4ba3d1a145c0c3104a11da0f8c5c314ae23ac4748a5b0816231424584150ade07c4883887f17062c04061885d10c60fbc73e882f2436129c20d8081247e1e5c41287811d16026c105c28b08ed07c652b841514b607c42e188c5113a193c4a68e6b082629ca0f8ca5b0c9e0eb42058ecb103637c42148fc50496030c105808304e2409c0f8420b8416296a20dc48b075a129c09784a0841719c453841f183e209c4105441594b6105452b85c3118a04341eac3d514e1105652b8a5b14ca170c46283ad081613c452f84150ae2171c2fc8faf14da17ec538441594ca296c52b8e4d14e1104e52d83ad081614dc92e81e7082214f46eb8f41108e13bc40d92350b6110462d585ad09de11b408643fb852e0eb45ba886110ba0e2495743dd8916099414b833d0fe6212428c43d7870a35da1eaca6508de295a1c3c26b07ad0d3e330840b069e0e1a0f7c3d303de2b5a1e9c54106fd0f462c38583001d0f162988308860b0f7450f42a78d5e3c3425040ff88a203fa0f5c2a70d7247dc0f583051a6d0f0e3708210876b4ab451f41718ade05c456f853f15a90e860b68aba85930b247dc437d827242221a7c40b08de19221a5c67d0cee424a025c3db0a9e0ca402584e4866f1ab474643298a9e00be1ed802e82070a7419b40fd820603f216ac10305a90be608182f8853f040c14f400f8206003a190c10326050bf6081850a85eb040c27342138206084a16fc1032105)) (q (ReplayFast.packedGroup 6 0x45f6802d17e215c41f780c9003600945c38075038e2c7c0248085166a02a47ab87890956121a01ac00117da00b45f8857107de00942db91db0962202c41a8502805b006c57a813d005a2e1c02e8b6d006a2cd4197805a80bb00045f6801b0b6e03a486f9127037617b45f184ab163e2fac13d917920e202b201ac02d170e00d4042811c806b03740168b8700660ffc09e800117da00942dc85b7006a2c7c0e48bf900ae1ebc3ad8047008a2fac5dc8de5015e260a01ac00117da0124119402d80022fb400d85b90b6e16d402881b1035e2db45f18b1f01ae09ec020808517d602b42f6878701b203843af80331669000600d83fd00022fc40168b871d62014411e8b6d006a06c40d78be3163e09ec05d808501561e243fd87c30f9e05ec5dc825504a6095c5e78ba317f6083c02e8f57166900d602883fd0efa3e34015918f077210d40d1402d80022fc409e801b15ea03d401680c500022fc400d85b509a62ffc5fa84350dfa1be494586ef17f6111c7a988c301e100b60008bf1027a1344818400187fa08345c38071005a000401a813b00b500d600d8f8d00f637f4069819a805b00cc0188b35160604dc069807a800300045fd83f3049e08345c380c504722fac22a8bf90ae6009422c8b1f00824632000c20d170e006c57a81fb00022ee407f8beb005a08e41268247179e2e8c0fa90331c420712016caf50b6a00cc01a88c3044e2cd45d185e9005a0d7c10d4239808e031401285b70b6a1d9440583cb096208ce5fc81cb00e9089e01a80311746455458140ff8732115c83180fe8003090400041fb841a2e1c062801b004a2bd402f83e517d60e6422a845720c62fe42b980ff177205ec3e5924281ff17ac0fd80fe82f716e42da822680e308345c3807102f62fec12e805a844f089c13b827917c6071c58f417b847a0fcc0008bb904aa016a000c0c5004a000408ecb1f038e01d61c68be2800301142dc85b504f2089c3e587cf0eca1e2400080aa80e308f403a8071041a2e1c1fe801b0b7216dc6fe8117023a3e345b6802301b203ac59a817b00662f3c11c8e2f17f62ee41f9804501663f5c58f8229810a1d6a106c3fd003600942dc85b702723ac402880d5047a2db41068fd91eee3e3401180d901d62cd4019817b179e08e47178bfb17720fcc02280b3163e02ec0428dda82f72cd4011823d0b6a16cc0bd8bfb04b60cac5d18bb9057e40ec13c80b3163d05ee59a802309560ff457a85b70b6a0fcc115886910d6202c3e083cb041e2fac5fa8ba302f610d42eb420d803601445b6823d027216e42da81b1035e2f8c58f80bb04f644bc3c487cf101e089c5dc825508022f3c1158bfa81eb046c0b58bfe810f009428140558b7216dc08d80d90eb6490a00dc0f517720904145801b04b20ba42dc85b501ea2ee411487cb00aa2cd4019823317ce0bfc5f18045010e2fc401291dd17da0ff4758838d170d006e17485b90b6a03d45dc82290f9a1f041198be7051604ec0438bf10b662e8c106823f07de0fcc5f68bfb04ba006c1398b02847f0ba42dc85b501ea2ee411485b3051601543ea88510fa62cd4019823317ce04ec02280250ee202d411c860117f508ce14580f517720a6459a80e1046608fc82e8ba28533021c5f883eb01ea2ee417485b90b6a043440387d3048208a2145c0f51772021c5f882e90b7216d45e7824304521f34400828b166a0a645f3829b87d6043214ccbcf01ea2ee412182e90b7216d411487cd0f820a2c59a820f17463eac0438bf10faa2144115909517f5083e2dc85b3057e083a145c08717e22f3c17485b90b6a03d45dc824304521f54428822b17f62bd41198be71c8e42bc36a835e84670ba42dc85b501ea2ee411487cb008a021c5f88025006e0fac3b28bf5031606545c380bf160508ae2da85b304a20fcc300410d8b6e16cc24e83b2810f0154086822b17720c0c5e78fab010e0944124869317f62e8c72181f51fea173c30591c4845704341218245043b2f3c090c6ff17f5043602a8b35006604f417480250b7216d407a8bb9008a08a43e587af021a2e1c090821d163e02e43b283df0a1e15bc01292be843b04840868b8705d216e42da80f5177208a43e587af0f9a011402a8b35006604f401285b722962db406e875f01022c0c065821d038e07245f18bf900ae2fb4201850f03c6167c82b421da2962e1c59a8033027a0094902802b033e45945f3812717da031c1f48764824f100c81a412185d216e42da80f5177208a43ea88150b6e0482086c2e90b7216d407a8bb904521f5440a85b7021a048625584d1079e2faa086c2e90b7216d407a8bb904521f340228055166a00cc2db8b8d16da03743af807d010a41bc58f40f5861a2f8c1818389179d03c62688beb008e009402e83e7232502961c58bce810f2bd4121825104922ee45fd8ba306160c3c1d5405d8b6e16d425584d117d60f9c1e5405580aa03cc5c3405580aa016e1c78bce80af031c043405585fe0c0c8238e46804b16e42da805b004a2e1c0958131024a2cd45e78b5100aa0ba41818e471772406407a4055804a2e1c0928b5102562cd40988bcf02662fc40908af5065d0096078802500a22d440918173166901460d38374804b03c402b805d0b6e2db40128bcf026a04b40938bf1166a2d447c68f57035e12ac2688b1f068a2faa012cb6d01e6) (ReplayFast.packedGroup 6 0x1c60008b51018e16dc2da84ab13f23adc5f5857509922fe2030c5b70b6600641f483b1084e2c0c5fa8061031e2e1a030c121018e16cc01b800116a2010c01285b5049e483202ec037005a2fec1f680f3170e00045a88043004a16d42d9824f018a46aa02dc17f16d901565f6842700932c0c0ca8bf4805b1be45ff4019900e1ffc40487d30f0a1e6c00c83df00be0fac1f483ed17e22fb45fd8049166a015406780d3005901263ce804880ab00045a885b90b6a050411192b7179e4d545dc404980022d4488a90e106361bfc5e7402d960645cc58f4019806e20240168bf100022d440218025009200640628b8680930184126824f043900b600c8b8710121e6c0008b51005a2cd406d849d23d500b601b87ff00322e1c0168b6d006b05fc5fa402d8f3a00045a880430b7216dc18080df055612dc3ad8bf917d6021400dc45f163d00663ff8037005a00645f8849d00362cd200cc8070fa6010440487ff006e00045a88043004a16e42db8019016a03340688061163e2c0c120824d048e01fc5dc8bcf17461d6c1aa80db1669006601a8bed028a201c3e980410ffe202c01b800116a201245f5916f17f2006464f4049901200045a88043004a467411e80c900c100d60a288070fa601043ff880b109a00045a885b50b66035420185a100f612fc11e84ab0c02028c5fd8beb06424adc01a404180022d442da83eb07d20fb41f08bf117da2fec5f5814501aa0cac1908035807a2ee45e78291174500b6404879b00022d440169039166900b63ff8037003700045a880430b7216dc0c3817316062db404080df0eb500660008b51008616e42db81ad036e2db458f80df045100060008b3501e600b2000c01b005a01445b6813900022f9c01b85b90b6e037401a81af163e0104042875b0ebe1ffc3c3829b17e22fd400c812723e22fb200cc00117ce16dc01b801b005a01445b680dd006a06bc58f80410b7202143ad87ff05362fc400c88150b6a12ac26880a317d500d600d802d00a22db406e800117ce00942da8fd9095600d440680a317d613445f8849d20a60a6a01ac01b005a01445b680dd00022f9c01b85b90b6e200414d8bf109a22fac0238bf50ebe02040c78b02805b00045f380370b7216dc5c38049006a2cd40168bf90392072c0df8b1f17c62db402080b9010a037497f875f0f0e0d94897402d80aa00b45c3801b15ea15cc5f88bff027a05ac08d4055806a2cd40168049170e00045f3801b0b6a12ac088805517f215cc5f88bff0bda2fac02383e101f6202c37c8bfb049e3f5a02ac035166a01240008be7004a16cc26681bf09ba2fc45b68beb093a03741ab403580922e1c0008be7003616d47ab84ab006a2fe426681c9039606fc26e8bf1163e2f8c5b68beb07d603ec3fd87891e9100d600d8f57095603840168b8700022f9c01b802515ea16d42b98bf117ea17b48d284c717d605840ca804707c203ec5e78b031016093405f8764805b012400d805516da06f40df8be317f200b459a8f5700ba12ac01a8bea805b012402a8b6d03762c7c0008be7005a2fc41f58b87004a043440087b1257d01560008be7005a2fc41f58b8700aa2cd424e810d209e456202ac00117ce00b45f883eb0092006c01285b51eae12ac02d8b1f038e2f8c02a805d80363d5c5c38af51c8e1ae40ac82cb0149016e00d8f57095600045f3802d17e20fac5c38037004a2bd42dc85b70b66010405c8e4705761ae41a28beb09c213640ac821905962e8c5e78249010501562818beb106a202c07d402d80922e1c0008be7006e006c012813d005a3d645b6805b17f2072458f80410172021402a405b827a006c0168f5916da2e1c08d802b009200045f3802500b62fac1fc8091163e071c5f1816904de022a02dc0250b6e16d41f08bf5024e2fb402b91170f5d00b65c3800117ce00dc57a85b70b6a16cc25584cd098e134c2688bf917d6011c1f080fb101a204c4058801109a1ebc1d8803516da2ffc01686f9166a2fec723809f04322e8a01ac00117ce0f842da80fb0ff6213c0248b87037606f458f834317c500b621080250b7216dc06e875f257e078404b8b1f1fee2c0a000c01b00022fb4016805b006a2e1c2bb857517e21bc45fc4035806a2db400d802d1f1a2cd457a8fd91eee00ac014802301d601745fd8071010e2f3c16f87c504361e5c03a405d805a006c7ec84ab0272016c7c68b35006600045f680c90b6e16d42d9824f07e219cc07885ff17e221a42b8880b17f20f2c0c98bea80b7006c0168f8d00022fb42da85b300b63f647bb80eb00ba216c3e2808717f6093c1f886730bfd021e011802900562cd457a8071179e0b7c126820f04362e8a02ec02d0036016c7bb80eb004600a40158fd9006a2db47c68b3515ea1e5c02e8bfb00e22f3c16f821b00eb44f45d140718926089202ec83b005a006c02d8fd909563e3459a803300022fb40648025049e0fc4078850317e1016e016804995ea2e1c1c6838f17c62f3c5ff8185236500d600d802d1f1a2cd4019800117da032401280511e7644c408f8b87179e2fc42558577049a0fbc043883d10761f1c42681091d16083c1158beb008a2e8c5fd8bb903ea17aa016c01b005a01440de8034805b00b45fc81b3039600d603a8b86805b2db40008bed005a2fc41f78571006a2fac02481af163e472440f404996da)))) (q (q (ReplayFast.packedGroup 6 0x1fc66b92a3227a48fc6ae82bb1ff20efc8648da10b86359c2f1860080ff47dc03f8f8c814301d46b78d9b026a0f94018804701823a2c3cb809f1a1601bc0d9902119ae47dc25580a0818301d4057c24d1add02866cd83e5008e00c46b781351f8101d603781b3180a062434a80a11ace02bc03a8d8e815f06cc0ee8fe305fe3d1488d855107050286181825521523ce203ac0751956027c685808500de06cc05d8053180a062434a8139226609f405080ab0f1202bc17486f11f1a08946cd8cd71b4204bc1f98634815f01d4655806f036630140c480a3015b31ec052c18f1b39028603781b3180a09140508da0814709f435c91e90f121f3c8808d5d216e085c2e881ed1b42091483e409f803601ba03ac06f0366033403a90b1069a3f6203ac06f0a9e4d3a037cd2700ea01bc77a4097a21e066a037c06f26b1022e1fc86ff0dda08dc1818181073e46a202dcd6f0492016c6ae407580ea3bd2043c38f1a4d01d604380751a16020e0c18d9c80eb022c60285670312021c03a8cd7099a366c26e8d9507ca011c69381330956020c06e8d9d09fa4a8c22086b90a0620ec37a86b71b420efc78f8d5c8117159c043813b00ea335c2668d9b09ba36541f280471a4e020c77d80d31b3a08bc0c18da11a1603741c6824f1b1e4bdc8d991912545021e693808703964d62043cc0503120d446938f4526b101d626f84d7180a03840b080748107031c05c8d9708b632aa03ac13701c2135c6028075022e01fe1e18e4680eb072c232407187de018622a8d9680bb0f942b98d9508aa367a007c00f0b55016e6b7824304a2359c7fa8da080ab011c029845f1b29012602485891b2e0fc437f8da08093051c28784c90dfe36541f38da0808309248c6403d836a06a46c78d0b05e20c943e88fc2806b335c016c18b1b39009e8b98caa804b342c00dc1791b39006617290208027100c2d084be8003006c0128b1f00262fac0008b5100322cd42db85b508b62fe425c83cf102a1e94439402580022d4400c8b3501b600d40218025004e2c0a009c01317ce00f400d4027816e01fc02e402580262f9c00d918f004e006c00991ad17cd00660098be700360ff400c8141004a2c0c21c80d322a201ea012c02500262f9c00d802d17f60f9c5f5803da3822fd2016c02d0031009601e8019006a00045a88043004a03043b8884d008200b45fd4041842200f60098be7049a093c1238bcf17f62e8c2e98fba8033006c0098be700022d445f8803d17ea47045f583e50032062c40a8b870f4a0c0402d403d803600045a884b5096e2fe422a8bea8037006c01ac0330062012459a401b97da01045c380c700362fc40098be700022d4401285b7007a2fe42ba8035166a07843d787b10f6a202c3e0882522da01c45f54035806a015201ec01b17e200f42c18bf4807b018402a81c300822e1c00d8bf117da2fd45ff817f0a3a2cd401e8be30dfa029201ec00116a21d242b6845f095600f45f540718732460421087b724b6017c5fd90250dfe020a030c05517da00045a88b1f006a2cd406d806100fe2c0c0c18bf480ab2fb40008b5116da037c02a8b1f010a018202acb6d00aa020458180750f261ea40208b8700022d445f6801317ce006c5f883ff0c4219e43428bf5088206548c08b3517d645641f1803d094201c425c882917f239f470985830a2a2dac0738bcf07161a1a03ac041170e00045a88bed018e006c5f88043004a1ec43cf833f00ae2fe422f8bff17d61bf41f18bcf063e1dba02ac041170e00045a880df008616e42db875f0ec61ec43cf87ad067e01045c3800116a2037c5f680250c421a143118057029e054474c87f50a2901060098be700362fc41ff8bed00022d4402180250b7216dc0a2804116da037c02a8b030062030c040875f0eb61dec03a8b1f019a01ec11e876f07c645ec8e48bea80eb00045a880df00c101560c78bf48083004c5f3801b17e20ffc0008b5100aa12ac25f85970b162fe425c804080ab00045a8801317ce05cc59a8bed02f200f4020cbeb195a460432d8175244900f62db85b502c9006e01e8b8717da006c59a800116a2010406f814a80832fb401e8b8700362cd402a8b1f008201d40b9820716d901060008b51096a01045fc407580022d4402185b90b6e12a43cf80750ebd01565f6803d170e006c59a805500c201d601881fc80c302f40008b510086017202ac01b03e22cd200dc00116a2010c01980db00aa2fe400d8041163e02f402e807f010a2c0c0ba8b6c80bb16e42db8f24803701545fc800116a2036c01983ef008616e42db85b510e627e43cf8beb0ebe2fd40c78b0300fe006a02ac00111322d42020c00116a212dc22f8bea807b2fb42bb80c707de004c5f3800116a200940f087af101600645f5918108421eda00cc5b70b6a12dc1e540138b6e16cc00c803d17e20fac14d83b1166a015400c803d17e20a6c59a8bf503162e1c0008b5102fe2db406f85b500262fac22c8455163e2fe425a8ffa807b00642db85b300c22fb42018075170e168401e83b10842471a01ec06117da100c03a8b87028a035403d823d00ba2cd41f683e100822fec5f587cd064200f43e08083979e083c5d14075871e2f3c37e8bfe80c3006401b800116a2010c01285b70b6a16cc1f483b1084e2fd45818061179e063c5c380c717fe1be45fd82512419) (q (ReplayFast.packedGroup 6 0x46a407b8a3900fe01d2011c13d0022000c6938c051eae449c08d8f1319ae342c015802301d603b4094866d0da211c486a8a3920f203f403ace431db900960018d27006a00146cd813d0022365402380251b2e0f8c03a8f57224e046c0348cd71a1600ac0f087b7006602443d787b508424634655880b104a48a411e84771b260e5421383c918f617f499c84071b4101d66ca83e300e901361288245009901d60018d27006a028c0374027804e31ea037c0031a4e491c7238cd70256078403787b2804b000c6938035000a366c2c980751b420f9c012812b00d2335c9238e4680eb000c58d4025800a366c00880031a4e07843d980751eae449c01240758006349c051806f9b42491c7238cd700664bec1a9804d9ade0c0c6b34035818e01346cb40058006349c09984ef002201546cf8035254636740208d9507ca12c421988351076202c41283cd078e0e4c81180051b2d01066ee8de1202a432c23840359eae3e9c7234011980a01bc0088d9509c2136401a80412546391c07086b902c21c12020c0551b3e000c693806f1b3615cc020828e806b00446ca84d909c201546cf80031a4e01bc6cd85730956301401a842100ea365c21c8435034206940748161066101d609980c70be100d601a80118006349c0378d9b026601546cf857309560f942818835106e202c75a8479078e364c1c9801100ea365c1fe83b91a4e108421c8c6518f501d6255806f1b360f940018d27026601546cf85730a0620d440583cd078e0e4c23c8d9310762094002c0c7000a11dc23985fd0842489c6d0406f89a2365426380410956000c69380551b3e01d403785751b2e36740508115018a021c1f383e11b42364c3798435086e1cc429d815d2649021e0018d27010e3684051c6ff1de5021e023813d0006349c60280871ade0cbc66b824f1fae387c3c293590152071c65540a1980a131c03f809f9ade021e001808680ff1bdc0c0813e80eb000c6938c05026204ac0348d6f19ae045417d406f8006349c062806f1b2e04f40018d2700ea01042688d951a1602446558235047a0cd46ce8d93086a3efa03ac04106fe000c69381bb195636740bf818302dd01be25584d100ea3652020c0031a4e010466b812b00aa01bc2d784d11b2a365c2b784ab00eb0f8c0018d2700aa367c02b87b70f5e108440591a322f2364c1c99228808301bc6cb8055000616bc2688d9507c6011c26384d31a4e031c2d6856f180a03841a381611c8e065408a8d6f043231ec0348d5d00620102037c00300aa00a40074069827a000c6938c05026204ac6b7832f19ad013605f80b918f632ac23e8ff68053164c6ce4025833e000e0168003009a015401480251b36335c09784ab1b2e0fbc6cf85710a0620dc3c98eb501ba48fc6ce84fd0576063c9518c7b0da6030c6cc910b084245dc84d83bf0baa1762026c0031b36035403780691a16367403a818b19ae014409780dd01f21e54026807080eb01bc1be404d835e0134655406980de069c1be402980d200a4037c59b1b3900a603480031b3600a48fb8cd7025e00cc7ec82e9216203b45c68d0b00aa30146cb85a707de01bc0298cab010a02f405487890ee6063c11e80af18f606740c083031b1e028c6b3406f805242c40378fd880d300a40018d9b00aa367c0348d970ae20dfa034c37d00532e3468580031b3601546cf81af00a632ac0168cd7006604bc6ce81e70052365c06a805119ae03746cd812f01f21e54052804d18f50146951843525d101363c49172806b46046ca40298ae20fbc05e8feb031e1e243c78c7b0ee6209c10580688007000c00bc5971b39000e001804d002e04440324017809a100c758802900a2342c00184d1095604e408b81af0362363c01a8cab010a365413d80bb0156005c3c483e70f2a3684190825b1ade44f46ae4017806632ac042823d008e02a41a28789002e1dcc0968d6f04ba09546d0860920ce359a026c02900a2342c00184d11b2a12ac6cb83e3009a06bc65580bd23e233dc1a287871b260e4c75a8d9d031e31ec8cc9228809b015400184d100521df40118463019a0132038c18f18f5013605984628053000c08a834900060454038801b1a1631ec040800309a2365425580291b2611e43c1917c8053000c26384d11b2a045463d802919ae0f8c602804d0dee0602026c0311ade016c096804d220a32aa038c0651b2d00a60018115180a0d1a001c13900aa000c08c81af03ca41541004003971a342c09c8c0501c2335c05280031f0207ac014806f819a0d32014cc7b195645cc63d8cab016e014c01487890f0e01bc75a8d6f2216085c8bb4003971a342c0528c7b01c2335c09c8c05035e043c0298cab016e3fac3c4806f1ade1bdc376800280df00cc18c812d015e1dcc1ef850e80ab01bc0d980751ade027c68580550b16133451e8cd7025a3c3c6ca804722ae365c0578071069231ea038c03b1b16364a02ac06f036601540388c7b0186365c2c7837c80ab015463d8071814a01ba02ac0751ade366c09a809f1a1601bc09c81b300fe365426e807122ce27d406c8cd708aa365c0508019084e364c02a805b0ee902860188d6f1b3604d4951805508be016c8c08cab0ede10848e6407f813e342c040803100ea35bc6cd813500de04e40d99133180a011c1f280c10c323a2c3b8877f0f2e213404e84210142) (ReplayFast.packedGroup 6 0x367c0018cf500360dfc003800519ae1e443cb879d10e6150c01280231bda253200dc00319ea009c6cf801b1a1600540098d97000a335c06d81230056349c07c87910f2e1e143ce80251ade10ec6c781b50059001e0018cf5004e367c00a80131b2e001466b82bb04da0b8c3c88797095612e43ce8d95222a0ba40128d6f089e0bbc003401b800a335c0018cf50026365c00d8015004e367c0158d270356363c06d812301f2407c3cb82eb004a35ba015c0db018e15d4720401b804e367c0098d9706fe15d400d8d26804f009c00a800319ea001466b80db024603e480d879109561e146ce802b1956060c8b98c7a805702340e18c60804f00540098d97000a335c68580271a4e45643c88785005632ac04b8d27039a4d62015c0c71fd5009e00a80131b2e13bc685800319ea001466b80db024603e480f87910f0a1e9c01581b7037232ac6c78085004e0dbc8e7402b800633d40028cd701b6048c07c87910f0a342c29e837f0056068c887802da3e232aa015c00319ea001466b80db024603e43c887a72036076c0c7857b18f6215c00c80811086108c4378150804f02f489740158026365c0018cf5000a335c0918043002a01e41ef83ff07f2101c6c98d951b42126c24f8d9d005621cc88a84bb05d2009c01681791a16063c63d803b049609146ae908d1acd00b60098d2705d236846ca8d931b2e000c67a800519ae048c0198043180600040168d67211a3574125803914d100b60918033008609149bd8a690f2600e47bf90e0805736846cb800319ea001466b812300661e7c3d18793004e19147e480a71ace35746b781f521c20aec10b4027818e030c0388d26802b004c6cb800319ea001466b80db0246005425f84ab020e1e8c0128023202100960018cf5000a335c091803300861bfc6d080c907e2073a011c2bb000633d40028cd7024600cc0218d6f1dba03241268e8b233e0fc46c990951b4100566ce80231a16004c6cb8d27018e060c63d80151dea000c67a800519ae036c091803300862dac37f80490956368408381cf0f4500560098d97000633d40028cd70246367c2ba805706fe024c3d78cab0f3a070443991151b1e12ac1758014804700140a4819b1a4e001466b80131b2e031c0018cf501b6048c01980230956041c75b87a30aea1e2c6cf84c91b2a47c40848cab047a032c17e4013800633d40028cd70246100c0128d0b1b3a004c0ed819b087a3fdc65580b91fd63fec80e878909561e549b5831b002b2dac6b74013804a342c6ce800319ea001466b80db0246349c0c78c7b002612ac08387a30f16009c00a8d8f036a32ac05b8fea804f01946934015880603540a2800319ea001466b8123004e078c71782131222359c6ae8015007a32aa013c3891add009601284ab004e00ac0418c7a805710840018cf5000a335c06d8123020e1e8c408879f1d6a469c6558d9d086a364c22c84791b29009e01284ab000633d40028cd701b6048c08387a30f16100c6da80e5004d00966ce81790806008e5b58ef4802310d48e3400789b6359a002c02d000e00141e88d9c800b349c003853d002200146858d9d032a31ec0118d9b1df601740018cf5004a12dc22a8d94804b02fc018800319ea049402183010f3e1e8c75a8e8b05124432011c081017e00c40018cf501be366c0928043051e05548f68aa31d8a078425784f300461ebc8c68d930f4e10941d38151029e1d6c28a8265053a088410181f28047366c0018cf5095612dc0208d948023001c00885831b3900460a0800319ea349c09280111b3a05fc0ca8d0b18f602fc55181e109561ec477281271d6a364c84c8d968023367469380c50282001c0018cf5024a30141b18d950022143c772812707be101c6c98d971b4200e46ae80231de50046693800319ea05fc685800702820d8c6ca812509560c043cf87a3032a3ad44088c7b01023e8c3d584210a2214ec70e928b08f2364a003cd27000633d46cf80070ade15d42b98d971b3a366c201817f0282143c68584ab1ff60c040ca8cab0f3e31ec75a8fa308420392003cd271b3e001c6ce800319ea0494021817f1a16065463d8031017e2a8c0f08fd11d8a12ac3d987b51b2a00443b9800319ea010c60280091b42094478f8d6f1aba008e0af905c802305040048da107da0fc46c990311b2d0026174800319ea1bfc26d817c800f000c2338d9b1a4e000c67a812500b20c04685800582fe3672001c009000601540078007000a0a3a004c007000a00440018d27027a00247ab811b19ae03640628e408013001c00280090a1a0a3a004c0070022000c6938c05013e0c0c37f81e30dee0c9c6b38da1016a022c7238045048a365466b83e70066097a003c0110006349c02a80071b3d001600880031a4e01546cf8005000f15d42b98d971b3a366c09e8126800b00440018d27000a366c09e80071c2e4154287874d07be0ffc20184071b2a364c6cb8da1008e00dc063806f00d2093c6d54007800a366c0018d27014600146cd80031a4e00d4012802307f204f46d09247009a391c66b8033025607843d787b10f661e1475a87930056013c1cc8d9307da36748c683530b26001c00480531ace365c8be80f7060631ec76e82532671013e8368011262e013c03e80b1015232aa015c0031a4e335c09592470daa0fe40088c050056036407580ed021e))) (q (q (ReplayFast.packedGroup 6 0xca014c7530d9e4bd200ac531007e005470481df006e251400a8e091bf600341bf81df02c600a44ab896112c60b3c4ac40159c1237ec00a803f006200341bf8163125a24c44918939059e0b6a018c0151c1200dc48f4015807e0a3401b8dfb1c1200344a5898f002a40ac1ae8031058e254a01bc00d006e38240ef85311bf600fc4b0898f002a25cc496808f082d00b657489ed005a2b8a01bc0370a6237ec704800d008247fc146837f124e24742a18088808314c401fc753061100de0ef82ac804f1ad415d80271a5a3b3a013c003006e009c7a1853123fe0d9c9a88e9f115e1d041684027851a009a01bc003051a2a9c5488aa11e8614c454a82c91531000e01b8003007b09fc1824039855a2a82001c753000500de3a982bb066600dc69685c8806f0a3401b8039007600f40cb896c807b0a5c36782bb0d66065c4c38033131616d482c87bd12e500ee0cb896880730a5c38987530d9e0aec2988ad900c600cc56d84090fde0ebc75e8aca806f09943a986cf0d6a3d0c1c0836113e61fcc424828d156a1d4c82c8197078a2b3c78a89788067196401991810c1500d633286c31cc60e1a019c6070bea432472a403186e2479c6fb8858805f4ab4182402982da2a4a013c27f14890036743800c801f29545488ab5045a2742001c35b00050036299831725de00a4007800d13420a3455a400f8a660c4a006ce9125de14cc0138317005200343ab816d042a003c2fc8923056e2552014c537070e00bc01891ff0eae009c97780330052079c146841d13422724357841106ce14f417340338eae0c5c01392ef005200cc5298a5d136e4b5c47388e504ca15143014033806a122c3628c57108e21144258ecb1d3e00cc5ba832d139500ce04d9351154100c60178317004e4bbc8ff8e911272107401b894a805f009c97787570a0e085403385370bf20a1429e8553200a026c1468986805b0d9c116402b86ce0db418240278a6600ac01392ef0eae4bb47488063128e24a44ad896507f625e2015c02b006600bc2a4858f005900be3ab852302ee221a016c7570a5600b40bb85f2805b00bc0b692ef0eae14ac016818d00621cbc317852722860bda01acacf152e0fec4f140318d2600c42934033806600d201bc96d125a261c1fd8960806b14ac91b4033804e152c0ef87570a5616ac019814707ad00ce3ab852b0b5a0ef43ab852b0b5a16ac20191f51e36077c1c28d770dfe00cc5c085070c5218bc8d4846a8067095411d403187360bda017c7570a561c62015c027005500b639992d10e6900ae016802b0eae14ac35e81df04d224c44b183fb129900b69778988805714cc4b540278eae15341a0802700531d5c29b835b02b6399a013c75725da009c97787570a9a14cc3ab800f00c600ac1468ad900522982015c367136a488c4ee402987f60a345574027804a1d5c2a64025855a2a62011c209000d00868608a88801f141c007401b82fe3e1200cc7531e69005e0a983c0802b4d7c4c7400d801a2ada009d33b013a09d2008c3db005e4752007c1e70aa6003a005cc9303a5002636982d8800f193c01040058da6002c38240038012000c0628d268007001c6cd800319ea001423384b71b2a004422f8caa8023002405b80ac800b0024003800319ea001466b901b1b3a4a8c0c78c7b0186365c2cd83fd002100260038d9b000633d40028cd701b6002400a8cab002e3bec6ce801309e2063c63d8a4b0951004e0018cf5000a335c06d812301f2000c67a8043000a335c0198123000e366c00b8d9707de1e5c74587910f3a004c25b8d950956093c1208da11ace0fdc26d4017802a32ac0038d9b000633d40028cd7002e00646ca84b700d90066004856f000e366c0018cf5000a335c22a8d9f08ce15cc6938d9d01aa014480d40178012001c6cd800519ae000c00b8cf4802b001c6cd8009002a367c2b88d97019e15cc693800308ce33d40028cd701b6048c019804309521e7c3d1879300323a2c00d92a301f1006e1fe801a8033001c6cd800319ea001466b80db024613dc07c40158012001c6cd800519ae000c67a8015002f13d427b901a802b0024003845f1b2a116c6cb8efb1b3a06dc0bc80cd1a16063c63d8017002a00240038d9b000a335c0018cf50036036c0918033008602043ba8019072600fa00dc23d00b6050c03d4019806647648c44017819a00242b7932e802b001c0018cf5000a335c0918d932546109c00c4009800e366c00a8d9507ca001466b8009000633d406d8b08802b001c6cd80050012004c6ce92a32302108421a8d9707de00544118472802b001c6cd800319ea001466b8123090d004e0018cf5000a406c66b4009800e366c0018cf5000a335c06d804308ce12dc6ca80090026453c0304013800633d40028cd701b6048c00480f90f3620fc0038d9b00be1412004c0071b36000c67a84b71b2a12ac00280412545001e0018cf5000a335c06d812318060004003856f0026349c01a80091c8207843d787b10f3a1e4c439911521c212243598295063a42ac6b787df0dfe0b041258da08013001c0098d27006a15bc0018cf5000a335c09180330086463400480291b2d002600380131a4e00d42b7800319ea001466b812307c60fc46ca8da103c21ebc3ce8873222a12ac0044013802e001e0018cf5000a335c06d8123002a03e40098d97004e) (ReplayFast.packedGroup 6 0x26aa007c003001e3ee400b9269137607644d64017937a07644d7400f80060db40774009a3fe001c369800302c60024007801706d60d9c4dd40179f720aca004c3590131001e00189250006005449491ff000600341bf8007124609847dc4007801a0f4c0b19269123e2484044891c800b0d3c72689a080070e1c1468003000a001c9348009007a0d9c9a88e9f115e09fc00a800d147e1d0452140098006058c2f740078ea647fa002cf350007004c00a800d0006001435a86d5000e0de43a980291baa0e02003c0050006001c8f1898f0502250a003c0050006003400391e306fd001e00280030566122c7dc854125b20d8442488ad1d260024003893f10f227da004c3591a8a006c7da4007856600140018031000e008c14691e3130d001e0038036800b0acc0048017000a47fa00bc02b1f7100261598003000a00040068017008a00341bf811500320d74158801f0ace1964004860a8033045400680190ace0024010828d14c60fec57140218daa196493092871e4207e40fa86fb0629006608a800d0daa1ad400a80190cb23d0c8a08e1d0bb201ac2b3819103a2078a00cc00d051a00b45314005801a0b4c00182b300021c5435a8753001600642f783c3064e472c002887d0cb20ac200cc023004d000e15980190006008490180030d720acc00087530d9e472c31486591e2e14f47ae9059051a2b3a010c001004200bc24592d9109222b42a08fb90bb61b44012402f8a823934860402586c200940ff8faf0bf20d9c8028038804b0dac540402189164b6442488ad0a821ae432c834f1d2615644fb400380320acc24580030a824b6442488ad004a008c0ec80211d260d3c02640258032000c2a082b31f72001c012834f006a0132003c48b25b221144158847103615043578e4d075a001c91e827111ce180a012c36b0041000e1468001000629c482c8a5c80070acc00c8023000647fa00cc00d051a4a9200bc00d051a2b32007c567022a0abc00f4001800247fc020801300320e1c278853f0d6a1d4c7528017004a3d04141853f09e21ad43a98ea5002e00947a086cf05760a340178ab91d420d84007837b12d100be2d986cf0ea61ad415d848d0e221b2401f8a7b0cde42e47d98361001d009600189a0802f1b3c3a986b309e20aec246853f0e2212ac00a87150b8619642ec80310746000c1d280171c364cb414989cf247220a200cc041000200641c3802f0076004c278848d0a7e12ac00a871500861b3c0238a55136e3c547a088451096299c41588331d3e196470e803107460d6c53583a5007a1b24012404780920c42021ca57009229c201dc00d0ea60f54021402f808e1d4c020801300320e1c023803b005e4884024c4f10a7e075a017c35d1c3a13c4246853f1f4e01244e88a7b156a16cc3578e19005d00ee2558077007612ac1ae821f0ea63bd41938e1d00ee13c429f80499e2a3d0442589a100423a7c7698987250600e2023c00123fd010e00984f1091a14fc255857910ae210c74b89d3051a0e82017d285152100967698bc109450066000801923fd004e00a82d08003010400a8001002600bc02180470a7222c401240478086005403184ab02da0b3c244870f00620134530897b1532066435991e311523f2c54140438d7612ac02380490a723a944588043074a013c1ec8a94809f123436285430d663d84414932c809312ac024404d806227da023c4ab008e0126018816d0332383c78a4047a4d20142017c01300820d9c017804709fe014a023c6c50a860d9c39f88a71bea011c46993511331011e4d8828d14b100be00a80630082004c00a84ff009a2982009c0410956058c0b680150026018c99b8c16802712ac0b1816d0d8a150c24482cf00263a5c42488ad005e0122009c0152499000602380410d8a150c255801500260d6c934816d009e016402a89b714c2000420582631409015600a9001114e210c1468f151369013e255926902da013c1678386809f12ac934816d0d8a150c00a802f1152229c41588431e2a013c56c402fa55a1cfc1b08f9d1281004e02380410d8a004c01784ab002a22a4453882b108601440b1816d00723c540274051935a0a345294013808e0104362854309560d9c39f88a7108637d4028848d1d2e05b40b1805500263b4c72489908027004c3308669140901564d08037851a299a009c3670d8a150c39f88a71bea210c24690070e1e22a44558055110a015c19d805910ee10340a682a3054a014c41988af0ed60e4401b8e97115a1da43ed8ecb00260a3445e80730ebe1ffc406879f020a3a2426084f51f42421c1e44013881a123401b88e5136e01cc3af857d0ef61e7c0098105040a1014744405988f63dd44db40578c4a08c202ac67d06960edc4c840538d8a150c39f88a71bea210c4548833105621bc312861d1c9e0c1a028c04d0d8a150c1b3873f115220ac255801515b229840b1816d009f3c9c031404d8956005403182cf02da0a340b189b4808f010402383868093150c2468e97109200ac34440478d8a150c25584f109121acc27f804702da197429c804902ae3d842368829265a0e947474049802a49a40124047891213c43628543059e011c150838d1e55011e00a89e9059a2b62022c28d1539010e00a82b90dc63c82020c00d255100fe35890b2806f011c02184c0806702244cd40318da2)) (q (ReplayFast.packedGroup 5 0x32005c1e708fa002c4cc8f5f133500360f3809503aa00342838459213a038a004c0110011000600083048023065c00a9294801f065c0ae92bb001e0a1c29782b3083238f464991ff04d60b3c00c400fa4be1a32006c5530021002e2a9809480130ab4002c2870003000c000801d001a001c00d89a90026002c0024001801a000400491fe8003006c0004009800e324c004800f02b64bcc00b801903ee001c32386610d8a007c39d801b0a8a267200fc6ad0d56280a00dc28d000d0066003828d133d005e00386470cc20a344c883371335003e7ce800980120ddc1b08007000607a4146800ba3ca1aac4cc4009801a495c003c3870d1a0024001800f032e001c56f800b147d001e00381970012000c00ac3f523fd003e0cb800923fe000c00386ab0e4222547098ddf06ce002c7f78e6f0a8627dc0898a3a8013003400180070d561c8444a8ddf002e003c00a801923fe001c2b782d1001215fc3a040158ade00540b8801d23fe15041ce400f800e2a645538541001d005e00186ab0e4222546ef8167001e000c3558721112a377c00b801992824cd44c74017a3fe0ad414f83611f5a2164509400f860a4cd4553400d832e1a32004c01d001a1db40044007a54e1a347438007002e006492f80030d561c7c44a8ddf001e007c00d8020801f000c38f8895003a012c0158e71143a003c524402180062b2c08089cc8037006c001401f8aae000c0f3847d012a074c00dcf5f0d8a0ed200cd2a7002e1a340f380030caa497c2ab801908fa27a47af809513c500667c58002802f3a1c8ff4007a4be000c00b81e700322a3c7af8f7b150222542ab80071bbe15fc7378a8a8033000c00b81e70032293c7bd8f5f06d61b1c44a8a3b1bbe155c0038de88033000c8ff86c71ca64ab200bc0030d562b7c54189e900061b1c1b592a10cd228fa00ac1ef131d004e002836906d626a2008c1e7000d002e334800f111a225433b8720801347fc00182d12552002c00485ee801f099c1b986690e7900361bc86cf251e1a32004c6ad1bd5000600089a6800f00441948e6d1f5e042c17c8257047500164e082871325000e7848001800a4164000800313c60a1c4cd4005800e000c0008009136647fc0068015130a2754002835b00662722002c6b5002a000c0068007130a00044ef89dd23fe3da44f1800502d9002600a8003001a001c4c2800113be27748ff816302da278c00289d4800f004c001800d000e4a4c4f64007870e001c8ff80030012003c00e802b0916150434487411092229c28a8df50c4a00742f789f3055a272a007c48b0a82000c00783670d121d0442488a70a2a37d431289f30206) (ReplayFast.packedGroup 1 0x70d1a000c00782d1000a065c8ff86610012065c3238287051a00042ab800b0566305c39186130672266c44a81491bbe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26688 : (runProg 6 (evenMask 217) (s26688,get4 s26688 0) p26688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26688 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5192 u86 86),Z859,Z859⟩,⟨(R u68 Z1860 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2690 u60 60)⟩,⟨⟨(R u1 Z180 1),Z3833,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u24 Z1186 24),(R Z5477 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u103 Z2061 103),(R Z6859 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z478 78),Z4600,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1374,Z5986,Z1374,Z1374⟩,⟨(R Z2266 u60 60),(R (R Z7289 u46 46) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 Z686 78),(R (R Z5038 u15 15) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6294,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7721,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z5234 u87 87),Z919,Z919⟩,⟨Z1924,Z6634,Z1924,Z1924⟩,(R u53 Z2731 53)⟩,⟨⟨(R Z254 u14 14),Z3879,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1251 57),(R Z5573 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2157 u46 46),(R Z6961 u30 30),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2942 121)⟩,⟨⟨Z546,(R (R Z4907 u15 15) u86 86),Z546,Z546⟩,⟨(R u32 Z1400 32),(R Z6062 u30 30),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2342,Z7442,Z2342,Z2342⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u78 Z702 78),(R (R Z5067 u86 86) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),Z6358,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2498,(R (R Z7768 u30 30) u64 64),Z2498,Z2498⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u24 (R u4 Z976 4) 24),(R Z5291 u87 87),(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,⟨Z1968,(R (R Z6698 u46 46) u64 64),Z1968,Z1968⟩,(R u117 Z2751 117)⟩,⟨⟨(R u24 (R u4 Z346 4) 24),(R Z4165 u86 86),(R u24 (R u4 Z346 4) 24),(R u24 (R u4 Z346 4) 24)⟩,⟨(R Z1310 u30 30),(R (R Z5764 u106 106) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,(R Z7052 u64 64),Z2215,Z2215⟩,Z2999⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R Z6154 u46 46),Z1474,Z1474⟩,⟨Z2404,(R Z7475 u46 46),Z2404,Z2404⟩,(R Z3235 u64 64)⟩,⟨⟨Z745,(R (R Z5098 u86 86) u120 120),Z745,Z745⟩,⟨(R Z1764 u106 106),Z6422,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7837 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R Z5393 u120 120),Z1023,Z1023⟩,⟨(R u103 Z2024 103),Z6773,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z415 65),Z4292,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1337,Z5837,Z1337,Z1337⟩,⟨Z2235,(R (R Z7169 u46 46) u64 64),Z2235,Z2235⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4975 u15 15) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨(R u103 Z2442 103),(R Z7562 u46 46),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3321⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5160 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1822 4),(R Z6532 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2622,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,(R Z5208 u87 87),Z882,Z882⟩,⟨Z1871,Z6578,Z1871,Z1871⟩,(R u124 Z2700 124)⟩,⟨⟨(R u65 Z206 65),Z3840,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5495 u120 120),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u57 Z2086 57),(R Z6877 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2928 57)⟩,⟨⟨Z517,Z4652,Z517,Z517⟩,⟨Z1379,Z5998,Z1379,Z1379⟩,⟨(R u124 Z2276 124),(R Z7306 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 Z690 78),(R Z5046 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 (R u24 Z1611 24) 32),(R Z6310 u30 30),(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨Z2485,(R (R Z7729 u46 46) u64 64),Z2485,Z2485⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R (R Z5254 u87 87) u120 120),Z941,Z941⟩,⟨(R Z1945 u46 46),(R Z6650 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2737 117)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3883,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 Z1268 121),Z5586,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2162 u46 46),(R Z6993 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z4913 u15 15) u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1429 124),(R Z6086 u46 46),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z7455,Z2347,Z2347⟩,Z3197⟩,⟨⟨Z733,(R (R Z5072 u86 86) u87 87),Z733,Z733⟩,⟨Z1720,Z6370,Z1720,Z1720⟩,⟨Z2502,Z7797,Z2502,Z2502⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5303 u87 87) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,(R Z6710 u64 64),Z1973,Z1973⟩,(R u53 Z2756 53)⟩,⟨⟨(R u24 (R u4 Z353 4) 24),(R (R Z4176 u86 86) u120 120),(R u24 (R u4 Z353 4) 24),(R u24 (R u4 Z353 4) 24)⟩,⟨Z1316,(R (R Z5785 u106 106) u120 120),Z1316,Z1316⟩,⟨Z2220,Z7080,Z2220,Z2220⟩,(R u57 Z3013 57)⟩,⟨⟨Z599,(R Z4945 u15 15),Z599,Z599⟩,⟨Z1481,(R Z6168 u64 64),Z1481,Z1481⟩,⟨Z2428,(R Z7482 u64 64),Z2428,Z2428⟩,Z3247⟩,⟨⟨Z749,(R Z5106 u86 86),Z749,Z749⟩,⟨(R Z1788 u39 39),Z6442,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2582,(R Z7842 u64 64),Z2582,Z2582⟩,Z3496⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3793,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),Z5407,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2028 103),Z6787,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z424 65),Z4309,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5849 u120 120),Z1341,Z1341⟩,⟨Z2239,Z7196,Z2239,Z2239⟩,(R u124 Z3086 124)⟩,⟨⟨Z637,(R (R Z4998 u15 15) u120 120),Z637,Z637⟩,⟨(R u32 Z1558 32),Z6238,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2446,(R Z7617 u64 64),Z2446,Z2446⟩,Z3337⟩,⟨⟨Z793,(R (R Z5168 u86 86) u120 120),Z793,Z793⟩,⟨(R u4 Z1831 4),(R Z6538 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2648,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z892,(R Z5217 u87 87),Z892,Z892⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6602,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R Z2715 u120 120)⟩,⟨⟨(R u65 Z218 65),Z3866,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5528 u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u121 Z2123 121),(R Z6900 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2932 121)⟩,⟨⟨Z532,(R Z4693 u120 120),Z532,Z532⟩,⟨Z1389,(R Z6014 u46 46),Z1389,Z1389⟩,⟨Z2295,(R Z7387 u64 64),Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z694 78),(R (R Z5057 u86 86) u87 87),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z6326,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2490,(R (R Z7744 u30 30) u46 46),Z2490,Z2490⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3715,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,(R (R Z5270 u87 87) u106 106),Z958,Z958⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,(R u117 Z2741 117)⟩,⟨⟨(R u103 Z322 103),(R Z3935 u106 106),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨(R u121 Z1276 121),(R Z5689 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R Z7021 u64 64),Z2194,Z2194⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z563 4),(R (R Z4920 u15 15) u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1441 u96 96),Z6118,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u78 Z2384 78),(R Z7460 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3206⟩,⟨⟨Z737,(R (R Z5078 u86 86) u106 106),Z737,Z737⟩,⟨Z1735,(R Z6386 u46 46),Z1735,Z1735⟩,⟨Z2506,(R Z7811 u64 64),Z2506,Z2506⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3756,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z5312 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2004 103),Z6733,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z371 68),(R Z4233 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R Z5807 u120 120),Z1322,Z1322⟩,⟨Z2224,(R Z7124 u46 46),Z2224,Z2224⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4959 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R Z6193 u30 30),Z1497,Z1497⟩,⟨Z2433,Z7486,Z2433,Z2433⟩,Z3263⟩,⟨⟨Z753,(R (R Z5134 u86 86) u120 120),Z753,Z753⟩,⟨(R u103 Z1797 103),(R Z6494 u30 30),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2601,(R (R Z7851 u46 46) u64 64),Z2601,Z2601⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3799,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1082,(R Z5414 u120 120),Z1082,Z1082⟩,⟨Z2047,Z6812,Z2047,Z2047⟩,Z2865⟩,⟨⟨Z440,Z4488,Z440,Z440⟩,⟨Z1358,(R Z5864 u120 120),Z1358,Z1358⟩,⟨Z2243,Z7242,Z2243,Z2243⟩,(R u124 Z3091 124)⟩,⟨⟨Z645,(R Z5022 u15 15),Z645,Z645⟩,⟨Z1566,Z6258,Z1566,Z1566⟩,⟨Z2459,Z7699,Z2459,Z2459⟩,Z3352⟩,⟨⟨(R u1 Z817 1),(R Z5178 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),(R Z6549 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2660,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u86 86),(R (R Z5225 u87 87) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6618,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2725 53)⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u57 Z1244 57),(R Z5562 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u106 106),Z6940,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2937 121)⟩,⟨⟨Z541,(R Z4720 u120 120),Z541,Z541⟩,⟨Z1394,(R Z6028 u64 64),Z1394,Z1394⟩,⟨(R Z2320 u46 46),(R Z7410 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1689 65),Z6342,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2494,(R (R Z7759 u30 30) u46 46),Z2494,Z2494⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),(R Z5280 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1963,Z6682,Z1963,Z1963⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z339 4),(R (R Z4123 u86 86) u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1282,(R Z5698 u120 120),Z1282,Z1282⟩,⟨Z2207,(R Z7035 u64 64),Z2207,Z2207⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u68 Z577 68),(R (R Z4928 u15 15) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),Z6134,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u78 Z2394 78),(R Z7467 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3211⟩,⟨⟨Z741,(R Z5086 u86 86),Z741,Z741⟩,⟨(R Z1760 u106 106),(R Z6409 u30 30),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7821,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3477⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R Z6747 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2784 117)⟩,⟨⟨Z387,Z4256,Z387,Z387⟩,⟨Z1330,(R Z5824 u120 120),Z1330,Z1330⟩,⟨Z2230,(R Z7148 u46 46),Z2230,Z2230⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z627 78),(R Z4970 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1533,Z6206,Z1533,Z1533⟩,⟨(R u103 Z2438 103),(R Z7523 u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z757,(R (R (R Z5153 u86 86) u106 106) u120 120),Z757,Z757⟩,⟨Z1805,Z6514,Z1805,Z1805⟩,Z2607,Z3530⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3806,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z1135 24),(R Z5444 u106 106),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2056,(R Z6840 u30 30),Z2056,Z2056⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z462 u14 14),(R Z4556 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1369,Z5966,Z1369,Z1369⟩,⟨Z2255,(R Z7274 u46 46),Z2255,Z2255⟩,(R u124 Z3095 124)⟩,⟨⟨(R u78 Z682 78),(R Z5030 u15 15),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1592,(R Z6278 u46 46),Z1592,Z1592⟩,⟨(R (R Z2475 u46 46) u64 64),Z7706,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3359⟩,⟨⟨(R u65 Z845 65),(R Z5185 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z6557 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2666,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z865,(R (R Z5198 u87 87) u106 106),Z865,Z865⟩,⟨(R u68 Z1862 68),(R (R Z6567 u30 30) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2691 u60 60)⟩,⟨⟨(R u1 Z181 1),Z3835,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u24 Z1189 24),(R Z5484 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u103 Z2065 103),(R Z6868 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z490 u106 106),(R Z4606 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,(R Z5989 u30 30),Z1375,Z1375⟩,⟨(R Z2267 u60 60),(R Z7292 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 Z687 78),(R Z5040 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1602 u96 96),Z6298,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2481,(R Z7722 u64 64),Z2481,Z2481⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z5248 u87 87) u106 106),Z935,Z935⟩,⟨Z1928,(R Z6638 u46 46),Z1928,Z1928⟩,(R u53 Z2732 53)⟩,⟨⟨(R u78 Z263 78),Z3880,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1253 57),(R Z5577 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2158 u46 46),(R Z6970 u64 64),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4909 u15 15) u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z6070,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2344,(R Z7443 u64 64),Z2344,Z2344⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z5068 u86 86) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1706,(R Z6361 u30 30),Z1706,Z1706⟩,⟨Z2499,(R Z7786 u64 64),Z2499,Z2499⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5294 u87 87) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,(R (R Z6700 u46 46) u64 64),Z1970,Z1970⟩,(R u117 Z2752 117)⟩,⟨⟨(R u4 Z347 4),(R Z4169 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),(R (R Z5770 u106 106) u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2216,(R Z7067 u64 64),Z2216,Z2216⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4936 u15 15) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1475,Z6158,Z1475,Z1475⟩,⟨Z2407,Z7476,Z2407,Z2407⟩,Z3237⟩,⟨⟨Z746,(R Z5101 u86 86),Z746,Z746⟩,⟨Z1765,Z6426,Z1765,Z1765⟩,⟨Z2560,(R Z7838 u46 46),Z2560,Z2560⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z5399 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2025 103),(R Z6778 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z418 65),Z4296,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1338,(R Z5839 u120 120),Z1338,Z1338⟩,⟨Z2236,(R Z7172 u64 64),Z2236,Z2236⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z633 78),(R Z4978 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1554 32),Z6226,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2443,Z7585,Z2443,Z2443⟩,Z3323⟩,⟨⟨(R u78 Z785 78),(R (R Z5161 u86 86) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1825 4),(R Z6533 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2623,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z885,(R Z5210 u87 87),Z885,Z885⟩,⟨(R u53 Z1879 53),Z6582,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u124 Z2701 124)⟩,⟨⟨(R u65 Z208 65),Z3841,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u24 Z1195 24),(R Z5499 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u57 Z2089 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2929 57)⟩,⟨⟨Z526,(R Z4658 u120 120),Z526,Z526⟩,⟨Z1381,Z6002,Z1381,Z1381⟩,⟨(R u124 Z2278 124),(R (R Z7361 u30 30) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u78 Z691 78),(R (R Z5047 u15 15) u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1612 32),Z6314,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2487,Z7730,Z2487,Z2487⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5257 u87 87),Z942,Z942⟩,⟨(R Z1948 u46 46),Z6654,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2738 117)⟩,⟨⟨(R Z304 u39 39),Z3884,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1270 121),(R (R Z5668 u106 106) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R (R Z7000 u30 30) u64 64),Z2189,Z2189⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z4914 u15 15) u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1430 124),(R Z6098 u64 64),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2377,(R Z7457 u46 46),Z2377,Z2377⟩,Z3199⟩,⟨⟨Z734,(R Z5073 u86 86),Z734,Z734⟩,⟨Z1723,Z6374,Z1723,Z1723⟩,⟨Z2503,Z7801,Z2503,Z2503⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5306 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z6716,Z1974,Z1974⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z361 68),(R Z4185 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R Z5792 u120 120),Z1317,Z1317⟩,⟨Z2221,(R Z7081 u64 64),Z2221,Z2221⟩,(R u57 Z3014 57)⟩,⟨⟨Z618,(R (R Z4948 u15 15) u120 120),Z618,Z618⟩,⟨Z1487,Z6170,Z1487,Z1487⟩,⟨(R u103 Z2429 103),(R Z7483 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3258⟩,⟨⟨Z750,(R (R Z5111 u86 86) u120 120),Z750,Z750⟩,⟨Z1789,(R Z6446 u64 64),Z1789,Z1789⟩,⟨Z2585,(R Z7843 u46 46),Z2585,Z2585⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3794,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z5408 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2029 103),(R Z6792 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z427 65),Z4311,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R Z5853 u120 120),Z1347,Z1347⟩,⟨Z2240,Z7200,Z2240,Z2240⟩,(R u124 Z3087 124)⟩,⟨⟨Z639,(R Z5001 u15 15),Z639,Z639⟩,⟨(R u32 Z1560 32),Z6250,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u103 Z2447 103),Z7624,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3339⟩,⟨⟨(R Z809 u96 96),(R Z5171 u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u4 Z1833 4),(R Z6541 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2649,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5218 u87 87) u120 120),Z899,Z899⟩,⟨(R u117 Z1905 117),Z6606,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2721 53)⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1235,Z5531,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6904,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2933 121)⟩,⟨⟨Z535,(R Z4713 u120 120),Z535,Z535⟩,⟨Z1390,Z6018,Z1390,Z1390⟩,⟨Z2310,(R (R Z7394 u46 46) u64 64),Z2310,Z2310⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z695 78),(R (R Z5058 u86 86) u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1659,Z6330,Z1659,Z1659⟩,⟨Z2491,(R (R Z7747 u30 30) u64 64),Z2491,Z2491⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z5272 u87 87) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1959,(R Z6670 u64 64),Z1959,Z1959⟩,(R u117 Z2742 117)⟩,⟨⟨(R Z328 u87 87),(R (R Z4106 u15 15) u120 120),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1277 121),Z5692,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2195,(R Z7026 u64 64),Z2195,Z2195⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4922 u15 15) u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨Z2388,Z7461,Z2388,Z2388⟩,Z3207⟩,⟨⟨Z738,(R Z5079 u86 86),Z738,Z738⟩,⟨Z1736,Z6394,Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7813 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3757,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R Z5336 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2007 103),Z6734,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4238 u87 87) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R Z5812 u120 120),Z1325,Z1325⟩,⟨Z2225,(R Z7127 u64 64),Z2225,Z2225⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4962 u15 15) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,(R Z6194 u30 30),Z1498,Z1498⟩,⟨Z2434,(R Z7487 u64 64),Z2434,Z2434⟩,(R u124 Z3291 124)⟩,⟨⟨Z754,(R Z5137 u86 86),Z754,Z754⟩,⟨Z1799,Z6498,Z1799,Z1799⟩,⟨Z2602,(R Z7852 u64 64),Z2602,Z2602⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3800,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u24 Z1088 24),Z5417,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2052 u39 39),(R Z6817 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u24 Z2878 24)⟩,⟨⟨Z450,(R Z4500 u120 120),Z450,Z450⟩,⟨Z1359,(R Z5871 u120 120),Z1359,Z1359⟩,⟨Z2244,(R Z7244 u46 46),Z2244,Z2244⟩,(R u124 Z3092 124)⟩,⟨⟨(R u78 Z679 78),(R (R Z5025 u15 15) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,Z6262,Z1568,Z1568⟩,⟨Z2461,Z7702,Z2461,Z2461⟩,Z3353⟩,⟨⟨Z833,(R (R Z5179 u86 86) u120 120),Z833,Z833⟩,⟨(R u4 Z1838 4),(R Z6550 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2661,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,(R Z5226 u87 87),Z914,Z914⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6622,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2726 53)⟩,⟨⟨(R Z249 u14 14),Z3876,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1245 57),Z5564,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,(R Z6942 u46 46),Z2145,Z2145⟩,(R u121 Z2938 121)⟩,⟨⟨Z543,Z4731,Z543,Z543⟩,⟨(R u32 Z1395 32),Z6042,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2321,Z7417,Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z699 78),(R (R Z5064 u86 86) u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1692 65),(R Z6345 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,(R (R Z7762 u30 30) u64 64),Z2495,Z2495⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z5281 u87 87) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1964,(R Z6686 u64 64),Z1964,Z1964⟩,(R u117 Z2747 117)⟩,⟨⟨(R u24 (R u4 Z340 4) 24),(R (R Z4124 u86 86) u87 87),(R u24 (R u4 Z340 4) 24),(R u24 (R u4 Z340 4) 24)⟩,⟨Z1288,(R Z5704 u120 120),Z1288,Z1288⟩,⟨Z2209,(R Z7036 u64 64),Z2209,Z2209⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4929 u15 15) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),Z6138,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2395 u106 106),(R Z7470 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R Z3232 u64 64)⟩,⟨⟨Z742,(R Z5088 u86 86),Z742,Z742⟩,⟨Z1761,(R Z6410 u30 30),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7822 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3481⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z5381 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2012 103),Z6749,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5828 u120 120),Z1331,Z1331⟩,⟨Z2232,(R Z7151 u64 64),Z2232,Z2232⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z628 78),(R Z4971 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1536 78),Z6210,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2439,(R (R Z7527 u30 30) u46 46),Z2439,Z2439⟩,Z3317⟩,⟨⟨Z758,(R (R Z5156 u86 86) u106 106),Z758,Z758⟩,⟨(R u103 Z1808 103),(R Z6518 u46 46),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2608,Z3531⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u24 Z1137 24),(R Z5450 u120 120),(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨(R u103 Z2057 103),(R (R Z6847 u30 30) u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2917 57)⟩,⟨⟨Z464,(R Z4564 u106 106),Z464,Z464⟩,⟨Z1370,Z5970,Z1370,Z1370⟩,⟨(R Z2263 u60 60),(R Z7277 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u78 Z683 78),(R (R Z5032 u15 15) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1595,Z6282,Z1595,Z1595⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7714 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3372⟩,⟨⟨(R u65 Z849 65),(R Z5186 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z6561 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2667,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5204 u87 87) u120 120),Z877,Z877⟩,⟨(R u68 Z1863 68),(R (R Z6568 u30 30) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2692 u60 60)⟩,⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5490 u120 120),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R Z2082 u120 120),Z6872,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z514 u15 15),(R Z4608 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1377,(R Z5990 u30 30),Z1377,Z1377⟩,⟨(R Z2268 u60 60),Z7301,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z688 78),(R Z5041 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z6306,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2483,(R Z7727 u46 46),Z2483,Z2483⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5249 u87 87),Z938,Z938⟩,⟨Z1931,Z6642,Z1931,Z1931⟩,(R u53 Z2735 53)⟩,⟨⟨(R Z277 u86 86),Z3881,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1254 57),(R Z5582 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2159 u46 46),(R Z6988 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1423,Z6078,Z1423,Z1423⟩,⟨Z2345,(R Z7445 u30 30),Z2345,Z2345⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5069 u86 86) u87 87) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1712,(R Z6362 u30 30),Z1712,Z1712⟩,⟨Z2500,(R Z7790 u64 64),Z2500,Z2500⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5299 u87 87) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z6702,Z1971,Z1971⟩,(R u53 Z2754 53)⟩,⟨⟨(R u24 (R u4 Z351 4) 24),(R (R Z4174 u86 86) u120 120),(R u24 (R u4 Z351 4) 24),(R u24 (R u4 Z351 4) 24)⟩,⟨(R Z1313 u30 30),(R (R Z5775 u106 106) u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2217,Z7071,Z2217,Z2217⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z590 68),(R Z4938 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,Z6162,Z1476,Z1476⟩,⟨Z2413,Z7477,Z2413,Z2413⟩,Z3244⟩,⟨⟨Z747,(R Z5103 u86 86),Z747,Z747⟩,⟨Z1773,Z6430,Z1773,Z1773⟩,⟨Z2576,(R (R Z7839 u46 46) u64 64),Z2576,Z2576⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z5402,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2026 103),Z6780,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z421 65),(R Z4297 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R Z5843 u120 120),Z1339,Z1339⟩,⟨Z2237,(R Z7187 u64 64),Z2237,Z2237⟩,(R u124 Z3084 124)⟩,⟨⟨(R u78 Z634 78),(R Z4994 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1555 32),(R Z6230 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u103 Z2444 103),Z7586,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3327⟩,⟨⟨(R u78 Z786 78),(R Z5164 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1827 4),(R Z6534 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2635,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z887,(R (R Z5212 u87 87) u106 106),Z887,Z887⟩,⟨(R u53 Z1888 53),(R Z6586 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u124 Z2706 124)⟩,⟨⟨(R u65 Z212 65),Z3854,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5504 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u57 Z2095 57),(R Z6882 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2930 121)⟩,⟨⟨Z529,(R Z4660 u120 120),Z529,Z529⟩,⟨Z1384,Z6006,Z1384,Z1384⟩,⟨(R u124 Z2285 124),(R Z7376 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z692 78),(R (R Z5052 u15 15) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 (R u24 Z1614 24) 32),Z6318,(R u32 (R u24 Z1614 24) 32),(R u32 (R u24 Z1614 24) 32)⟩,⟨Z2488,(R Z7731 u64 64),Z2488,Z2488⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,(R (R Z5268 u87 87) u106 106),Z945,Z945⟩,⟨(R Z1949 u46 46),(R Z6658 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2739 117)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3885,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1271 121),(R Z5676 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2190,(R Z7008 u64 64),Z2190,Z2190⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1435 124),(R Z6100 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2378 78),Z7458,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3200⟩,⟨⟨Z735,(R Z5074 u86 86),Z735,Z735⟩,⟨Z1729,Z6378,Z1729,Z1729⟩,⟨Z2504,(R Z7802 u64 64),Z2504,Z2504⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3750,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 (R u4 Z987 4) 24),(R (R Z5308 u87 87) u120 120),(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,⟨Z1975,Z6725,Z1975,Z1975⟩,(R u53 Z2758 53)⟩,⟨⟨(R u68 Z365 68),(R Z4187 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1319,(R Z5798 u120 120),Z1319,Z1319⟩,⟨Z2222,(R Z7094 u64 64),Z2222,Z2222⟩,(R u57 Z3015 57)⟩,⟨⟨Z619,(R Z4951 u15 15),Z619,Z619⟩,⟨Z1495,Z6174,Z1495,Z1495⟩,⟨Z2431,(R Z7484 u46 46),Z2431,Z2431⟩,Z3259⟩,⟨⟨Z751,(R Z5129 u86 86),Z751,Z751⟩,⟨(R Z1790 u39 39),(R Z6448 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2598,(R Z7849 u46 46),Z2598,Z2598⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3795,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5411,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2030,(R Z6796 u30 30),Z2030,Z2030⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u65 Z428 65),Z4419,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1348,(R Z5858 u120 120),Z1348,Z1348⟩,⟨Z2241,(R Z7201 u64 64),Z2241,Z2241⟩,(R u124 Z3088 124)⟩,⟨⟨Z641,(R (R (R Z5017 u15 15) u106 106) u120 120),Z641,Z641⟩,⟨(R u32 Z1562 32),(R Z6253 u30 30),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2450,(R Z7695 u30 30),Z2450,Z2450⟩,Z3341⟩,⟨⟨Z811,(R (R Z5174 u86 86) u120 120),Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z6545 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2658,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,(R Z5221 u87 87),Z905,Z905⟩,⟨(R u117 Z1907 117),Z6610,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2722 53)⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R Z5547 u106 106) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z6916 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z538,(R Z4715 u120 120),Z538,Z538⟩,⟨Z1391,Z6022,Z1391,Z1391⟩,⟨(R Z2316 u46 46),(R Z7397 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z696 78),(R (R Z5059 u86 86) u87 87),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z6334 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2492,(R (R Z7753 u30 30) u64 64),Z2492,Z2492⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),(R (R (R Z5273 u87 87) u106 106) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1961,(R Z6674 u46 46),Z1961,Z1961⟩,(R u117 Z2743 117)⟩,⟨⟨Z334,(R (R Z4108 u15 15) u120 120),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5694 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z7030 u64 64),Z2196,Z2196⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z566 4),(R (R Z4923 u15 15) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,(R Z6129 u30 30),Z1464,Z1464⟩,⟨(R u78 Z2389 78),Z7462,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3208⟩,⟨⟨Z739,(R Z5080 u86 86),Z739,Z739⟩,⟨Z1738,(R Z6398 u64 64),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7814 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3758,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),(R Z5359 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2008 103),Z6740,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z378 68),(R (R Z4239 u87 87) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,(R Z5813 u120 120),Z1326,Z1326⟩,⟨Z2226,(R (R Z7133 u30 30) u46 46),Z2226,Z2226⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4967 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1499,Z6198,Z1499,Z1499⟩,⟨(R u103 Z2435 103),(R Z7488 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R u124 Z3296 124)⟩,⟨⟨Z755,(R (R Z5148 u86 86) u106 106),Z755,Z755⟩,⟨(R u103 Z1802 103),Z6502,(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2605,Z3506⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1101 u30 30),(R Z5427 u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u39 39),Z6833,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z2880 u64 64)⟩,⟨⟨Z456,Z4509,Z456,Z456⟩,⟨Z1363,(R Z5914 u30 30),Z1363,Z1363⟩,⟨Z2247,(R (R Z7256 u30 30) u64 64),Z2247,Z2247⟩,(R u124 Z3093 124)⟩,⟨⟨(R u78 Z680 78),(R Z5028 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1571,Z6270,Z1571,Z1571⟩,⟨Z2463,Z7703,Z2463,Z2463⟩,Z3355⟩,⟨⟨(R u65 Z840 65),(R Z5181 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z6553 u30 30) u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2663,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u86 86),(R Z5230 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1914 117),(R Z6626 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2728 53)⟩,⟨⟨(R Z250 u14 14),Z3877,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5568 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6945 u64 64),Z2151,Z2151⟩,(R u121 Z2939 121)⟩,⟨⟨Z544,(R (R (R Z4904 u15 15) u86 86) u87 87),Z544,Z544⟩,⟨Z1396,Z6050,Z1396,Z1396⟩,⟨Z2325,Z7438,Z2325,Z2325⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z700 78),(R (R Z5065 u86 86) u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1694 65),(R Z6346 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2496,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2496,Z2496⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3730,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z5284 u87 87),Z970,Z970⟩,⟨Z1965,(R Z6690 u46 46),Z1965,Z1965⟩,(R u117 Z2748 117)⟩,⟨⟨(R u4 Z341 4),(R Z4125 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,Z5707,Z1296,Z1296⟩,⟨Z2210,Z7038,Z2210,Z2210⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4930 u15 15) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1472 u30 30),Z6146,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,Z7472,Z2401,Z2401⟩,(R Z3233 u64 64)⟩,⟨⟨Z743,(R Z5090 u86 86),Z743,Z743⟩,⟨(R Z1762 u106 106),Z6414,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7828 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3485⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z5386 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2013 103),Z6758,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z392 1),Z4288,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1335,(R Z5833 u120 120),Z1335,Z1335⟩,⟨Z2233,(R Z7157 u64 64),Z2233,Z2233⟩,(R u121 Z3039 121)⟩,⟨⟨(R u78 Z629 78),(R Z4972 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1545 78),Z6214,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2440,(R (R Z7530 u30 30) u64 64),Z2440,Z2440⟩,Z3318⟩,⟨⟨(R u32 Z777 32),(R Z5157 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1815,Z6526,Z1815,Z1815⟩,Z2610,Z3533⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,⟨Z1146,Z5453,Z1146,Z1146⟩,⟨(R u103 Z2058 103),(R Z6855 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z466 u14 14),(R Z4567 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1372,Z5974,Z1372,Z1372⟩,⟨Z2264,(R Z7282 u64 64),Z2264,Z2264⟩,(R u124 Z3097 124)⟩,⟨⟨(R u78 Z684 78),(R Z5035 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1598,(R Z6290 u64 64),Z1598,Z1598⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7719 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3373⟩,⟨⟨(R u65 Z851 65),(R (R Z5188 u86 86) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R Z6562 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2673,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z879,(R Z5207 u87 87),Z879,Z879⟩,⟨(R u68 Z1864 68),Z6570,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u124 Z2694 124)⟩,⟨⟨(R u65 Z202 65),Z3839,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5493,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2083,(R Z6873 u64 64),Z2083,Z2083⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z515 u15 15),Z4651,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1378,Z5994,Z1378,Z1378⟩,⟨(R u124 Z2274 124),Z7305,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 Z689 78),(R (R Z5043 u15 15) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6309 u30 30),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2484,(R Z7728 u46 46),Z2484,Z2484⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5253 u87 87),Z940,Z940⟩,⟨Z1937,Z6646,Z1937,Z1937⟩,(R u53 Z2736 53)⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨(R u121 Z1265 121),(R Z5583 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2161 u46 46),(R Z6991 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4912 u15 15) u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1424 124),Z6082,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2346,(R (R Z7452 u30 30) u64 64),Z2346,Z2346⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z732,(R (R Z5071 u86 86) u87 87),Z732,Z732⟩,⟨Z1717,Z6366,Z1717,Z1717⟩,⟨Z2501,(R (R Z7793 u46 46) u64 64),Z2501,Z2501⟩,Z3441⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u24 (R u4 Z982 4) 24),(R Z5302 u87 87),(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,⟨Z1972,(R Z6706 u64 64),Z1972,Z1972⟩,(R u53 Z2755 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z4175 u86 86) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,(R (R Z5784 u106 106) u120 120),Z1315,Z1315⟩,⟨Z2219,Z7076,Z2219,Z2219⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z592 68),(R Z4944 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R Z6166 u64 64),Z1479,Z1479⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7478 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3246⟩,⟨⟨Z748,(R (R Z5105 u86 86) u106 106),Z748,Z748⟩,⟨(R Z1787 u39 39),(R Z6434 u46 46),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2581,(R Z7841 u64 64),Z2581,Z2581⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z5404 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2027 103),Z6782,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z422 65),(R Z4299 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R Z5848 u120 120),Z1340,Z1340⟩,⟨Z2238,Z7191,Z2238,Z2238⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 Z635 78),(R Z4995 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1557 32),Z6234,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u103 Z2445 103),(R (R Z7596 u30 30) u64 64),(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3331⟩,⟨⟨(R u78 Z788 78),(R Z5165 u86 86),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u4 Z1828 4),(R Z6537 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2639,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z888,(R Z5213 u87 87),Z888,Z888⟩,⟨(R u53 Z1891 53),Z6594,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u124 Z2707 124)⟩,⟨⟨(R u65 Z213 65),Z3861,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5505 u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u121 Z2121 121),(R Z6883 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z531,Z4671,Z531,Z531⟩,⟨Z1387,Z6010,Z1387,Z1387⟩,⟨(R Z2290 u106 106),(R Z7382 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z693 78),(R (R Z5053 u15 15) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6322,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨Z2489,(R (R Z7740 u30 30) u64 64),Z2489,Z2489⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,(R (R Z5269 u87 87) u106 106),Z947,Z947⟩,⟨Z1952,Z6662,Z1952,Z1952⟩,(R u117 Z2740 117)⟩,⟨⟨(R u103 Z316 103),Z3886,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u121 Z1274 121),(R Z5683 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,(R Z7015 u64 64),Z2193,Z2193⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z561 4),(R (R Z4919 u15 15) u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u124 Z1436 124),Z6110,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u78 Z2383 78),Z7459,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3205⟩,⟨⟨Z736,(R Z5076 u86 86),Z736,Z736⟩,⟨Z1734,Z6382,Z1734,Z1734⟩,⟨Z2505,Z7806,Z2505,Z2505⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3753,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 (R u4 Z989 4) 24),(R (R Z5309 u87 87) u120 120),(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,⟨Z1976,(R Z6730 u64 64),Z1976,Z1976⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z367 68),(R Z4195 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,(R Z5803 u120 120),Z1320,Z1320⟩,⟨Z2223,Z7122,Z2223,Z2223⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4952 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,Z6182,Z1496,Z1496⟩,⟨(R u103 Z2432 103),(R (R Z7485 u46 46) u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3260⟩,⟨⟨Z752,(R Z5133 u86 86),Z752,Z752⟩,⟨(R Z1791 u39 39),(R Z6493 u30 30),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2599,(R (R Z7850 u46 46) u64 64),Z2599,Z2599⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3797,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u24 Z1079 24),(R Z5413 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2044,Z6800,Z2044,Z2044⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨Z436,Z4480,Z436,Z436⟩,⟨Z1349,(R Z5859 u120 120),Z1349,Z1349⟩,⟨Z2242,Z7220,Z2242,Z2242⟩,(R u124 Z3090 124)⟩,⟨⟨Z644,(R Z5021 u15 15),Z644,Z644⟩,⟨Z1564,(R Z6254 u30 30),Z1564,Z1564⟩,⟨Z2454,(R (R Z7696 u30 30) u64 64),Z2454,Z2454⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R Z5177 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z6546 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2659,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u86 86),(R Z5223 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6614 u46 46),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2724 53)⟩,⟨⟨Z232,Z3874,Z232,Z232⟩,⟨(R u57 Z1242 57),(R Z5555 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z6931 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2936 121)⟩,⟨⟨Z540,(R Z4718 u120 120),Z540,Z540⟩,⟨Z1393,(R Z6026 u64 64),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z7405,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z697 78),(R (R Z5061 u86 86) u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1680,Z6338,Z1680,Z1680⟩,⟨Z2493,(R (R Z7758 u30 30) u64 64),Z2493,Z2493⟩,Z3417⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R (R Z5276 u87 87) u106 106),Z967,Z967⟩,⟨Z1962,Z6678,Z1962,Z1962⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z335 4),(R (R Z4122 u86 86) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5697,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,(R (R Z7033 u46 46) u64 64),Z2198,Z2198⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u68 Z574 68),(R (R Z4925 u15 15) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R Z6130 u30 30),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u78 Z2390 78),Z7466,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3209⟩,⟨⟨Z740,(R (R Z5084 u86 86) u120 120),Z740,Z740⟩,⟨Z1744,(R Z6400 u64 64),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7817 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z5362,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2009 103),Z6742,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z384 u88 88),(R (R Z4240 u87 87) u120 120),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1328,(R Z5819 u120 120),Z1328,Z1328⟩,⟨Z2228,(R (R Z7136 u30 30) u64 64),Z2228,Z2228⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z626 78),(R (R Z4969 u15 15) u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1532 78),Z6202,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u103 Z2436 103),(R Z7518 u46 46),(R u103 Z2436 103),(R u103 Z2436 103)⟩,(R u124 Z3302 124)⟩,⟨⟨Z756,(R (R Z5151 u86 86) u106 106),Z756,Z756⟩,⟨(R u103 Z1803 103),Z6510,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2606,Z3527⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3803,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u24 Z1134 24),Z5430,(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨(R Z2055 u39 39),(R Z6838 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z461 u14 14),Z4511,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨Z2253,(R Z7271 u64 64),Z2253,Z2253⟩,(R u124 Z3094 124)⟩,⟨⟨(R u78 Z681 78),(R Z5029 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1591,Z6274,Z1591,Z1591⟩,⟨Z2472,(R Z7704 u64 64),Z2472,Z2472⟩,Z3357⟩,⟨⟨(R u65 Z843 65),(R (R Z5183 u86 86) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R (R Z6554 u30 30) u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2665,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z916 u86 86),(R (R Z5231 u87 87) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1917 117),Z6630,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2729 53)⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨(R u57 Z1250 57),Z5571,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2156,(R Z6958 u64 64),Z2156,Z2156⟩,(R u121 Z2940 121)⟩,⟨⟨Z545,(R (R Z4905 u15 15) u86 86),Z545,Z545⟩,⟨(R u32 Z1399 32),(R Z6061 u30 30),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2334,Z7441,Z2334,Z2334⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u78 Z701 78),(R (R Z5066 u86 86) u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,(R (R Z7767 u30 30) u64 64),Z2497,Z2497⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5288 u87 87) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1966,(R Z6694 u46 46),Z1966,Z1966⟩,(R u117 Z2749 117)⟩,⟨⟨(R u4 Z345 4),(R Z4133 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R (R Z5757 u106 106) u120 120),Z1302,Z1302⟩,⟨Z2212,Z7042,Z2212,Z2212⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z4932 u15 15) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z6150,Z1473,Z1473⟩,⟨Z2402,(R Z7473 u64 64),Z2402,Z2402⟩,(R Z3234 u64 64)⟩,⟨⟨Z744,(R (R Z5092 u86 86) u106 106),Z744,Z744⟩,⟨(R Z1763 u106 106),Z6418,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7832 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1018 u88 88),Z5389,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6763 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z398 1),Z4291,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5834 u120 120),Z1336,Z1336⟩,⟨Z2234,(R Z7162 u64 64),Z2234,Z2234⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z631 78),(R Z4973 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6218 u46 46),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2441 103),(R Z7551 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3319⟩,⟨⟨(R u32 Z778 32),(R Z5158 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1818,(R Z6530 u64 64),Z1818,Z1818⟩,Z2611,Z3563⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5469 u106 106) u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u103 Z2060 103),Z6857,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z4576 u106 106) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,Z5978,Z1373,Z1373⟩,⟨(R Z2265 u60 60),(R Z7288 u46 46),(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z685 78),(R Z5036 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z6292 u64 64),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R Z2479 u64 64),Z7720,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3375⟩,⟨⟨(R u65 Z854 65),(R (R Z5189 u86 86) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),(R (R Z6565 u30 30) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2689,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26688 ok26688)
