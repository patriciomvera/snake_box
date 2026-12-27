import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s33443 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293473) (lf 90117) (lf 90117)) (node (lf 10625756950164750401552) (lf 737285) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393167559) (lf 7896125300132025040954) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 9529720846) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646761) (lf 3293529) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 1080966172666970140) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 1080987063388209242) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 114359142055956) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 98959536390149) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 8486511167091189219358) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151171) (lf 1130506871703568422) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 11140382752) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 98965106638900) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648923) (lf 112161863598126) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 792710503452639244) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 1044931877553029168) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1117018060839911524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 9150611983537613340730) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 120955809021966) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 1080987063388209180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 136354475212896) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 90170020102166) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 1105948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1116988373152940076) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 1022424880169648188) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 120959432949792) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 102263507337270) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810909) (lf 131953073193006) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510305367) (lf 7674638245168773726220) (lf 6510305367) (lf 6510305367)) (node (lf 1139548161054703836) (lf 12348538936) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 122887) (lf 3506491) (lf 122887) (lf 122887)) (node (lf 1035923583082487942) (lf 16912449541) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 9150611993433217990732) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 990876590349172756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866342) (lf 963857187447603230) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843418185) (lf 1130506869958737932) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 108861718052886) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279848181766) (lf 112159112134700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 1026922976333217836) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 15235481688) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 828752495550857252) (lf 2072821) (lf 2072821))) (node (node (lf 2214846491) (lf 1035930177802911802) (lf 2214846491) (lf 2214846491)) (node (lf 1540272) (lf 1135006070466101300) (lf 1540272) (lf 1540272)) (node (lf 1585320401054597152) (lf 107761535320076) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293449) (lf 14765490236) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3375437) (lf 598057) (lf 598057)) (node (lf 15637749927) (lf 125351036813340) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 125358150811726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 828743699457835028) (lf 893003) (lf 893003))) (node (node (lf 7600842271574581174406) (lf 3187075) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686353) (lf 102265185058846) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 1130506870898262042) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 7674692296060883664922) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893717) (lf 810743599498428462) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 1135032458745249836) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 6051198665889813790732) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 990893084231794726) (lf 2039929) (lf 2039929))) (node (node (lf 4228112399) (lf 13691314252) (lf 4228112399) (lf 4228112399)) (node (lf 13758931139) (lf 13825065014) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 6789077437138304417806) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 118760544075846) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 1026943867054456837) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 9150503897146556252218) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 7305658328797149446158) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812045835) (lf 3440987) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 13690830876) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 15301640282) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056363) (lf 693636808134836246) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 102258473926661) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 8486529181489698734110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728707) (lf 15235072038) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 936849882931986464) (lf 2023669) (lf 2023669))) (node (node (lf 85232590831888008332066826) (lf 918833289090400308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126003273486385306) (lf 1026916379263713326) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272217) (lf 972854491231813644) (lf 15101272217) (lf 15101272217)) (node (lf 1024123) (lf 108863462883376) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 1026913085091496068) (lf 15301910628) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 131953878499386) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 108861181181966) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994319) (lf 1117018059967332380) (lf 34637904994319) (lf 34637904994319)) (node (lf 936862535504150670) (lf 131956697071716) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175177933) (lf 91269531746326) (lf 16175177933) (lf 16175177933))) (node (node (lf 83417800140907063963435012) (lf 10603446277) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1008905279020367916) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443285653) (lf 1022435875286089788) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 120960238354464) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 136348368306230) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 98962086740020) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510272543) (lf 8560117989505461846028) (lf 6510272543) (lf 6510272543)) (node (lf 9335178535360133824700) (lf 127555697705016) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1171591) (lf 3350935) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 927828389891653660) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 131955086458956) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 81368021467156) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81605370723245044590043142) (lf 3457393) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 101553310987325458780586000) (lf 15234875406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 127553416003606) (lf 16040714415) (lf 16040714415))) (node (node (lf 711652314142883974) (lf 123151745122309) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 93696104730988573316399126) (lf 1117004865827602476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 1859804) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007221) (lf 103365099356196) (lf 2007221) (lf 2007221))) (node (node (lf 34636831121423) (lf 1116994971095728186) (lf 34636831121423) (lf 34636831121423)) (node (lf 4765294659) (lf 123157382692916) (lf 4765294659) (lf 4765294659)) (node (lf 15101296856) (lf 114358605185036) (lf 15101296856) (lf 15101296856)) (node (lf 3244301) (lf 127558113624126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253511) (lf 3490125) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 360476) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 136353267253326) (lf 121509793849541) (lf 121509793849541)) (node (lf 811083) (lf 101165002326036) (lf 811083) (lf 811083))) (node (node (lf 2214731791) (lf 3416479) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9150503881753393463326) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 138001326243872) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919587536) (lf 10335272986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893333) (lf 918829990421299246) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 1135039055815114796) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 7674512144379207122956) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 882796790993633318) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671571094) (lf 13825515598) (lf 10671571094) (lf 10671571094)) (node (lf 125907840344261) (lf 15033172022) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 693632410088325134) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293463) (lf 14765654096) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 113262180548666) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 7674638246268285353998) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403029131) (lf 3162463) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 13825064988) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449747535) (lf 16107044954) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 84672461881366) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 6040027141) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 9150620975343705309214) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836819) (lf 11812167728) (lf 14832836819) (lf 14832836819)) (node (lf 2007219) (lf 936852081955274784) (lf 2007219) (lf 2007219))) (node (node (lf 837756402512576650) (lf 1026919677798285319) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064504365) (lf 8486529190285791756334) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930329) (lf 6789140486433576091660) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056379) (lf 127555160834096) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3178809) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9150512914241415659596) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 127552879132686) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000833945388945089052676) (lf 3260777) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 1117024657037197340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 131956831289446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 101165136543766) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 98959536521221) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 117653515976748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070428668052) (lf 16845865020) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566565) (lf 1802272) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478020867438799962132) (lf 918836583665713157) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576148511) (lf 8412553066105004310580) (lf 34638576148511) (lf 34638576148511)) (node (lf 6107553823) (lf 7969840193544191967244) (lf 6107553823) (lf 6107553823)) (node (lf 3326211) (lf 1044938474622795836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139271) (lf 3227973) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 1116979577059786780) (lf 3825541157) (lf 3825541157)) (node (lf 927853687049044106) (lf 117661569302606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150666052579048063176) (lf 9932374036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695672337) (lf 98966650126366) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858317001) (lf 1022420479438716948) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 120956614082586) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963857191810515078) (lf 126452763508780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 66524279136309) (lf 123151745499180) (lf 66524279136309) (lf 66524279136309)) (node (lf 118211661586583) (lf 639588115048153100) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 107763145932836) (lf 8121147447) (lf 8121147447))) (node (node (lf 34636696870935) (lf 112156226453509) (lf 34636696870935) (lf 34636696870935)) (node (lf 8338874188302428700867) (lf 131953475846196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1044956069225103372) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 7969930296323065118788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253509) (lf 3211601) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 1008905279020367900) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 8855446079352376918102) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 103364025614356) (lf 1958125) (lf 1958125))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 9150512888952648220702) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 1022408385884373028) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 1044956070164627482) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14563877013) (lf 1026916379263352837) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399019) (lf 810743594062610478) (lf 34638710399019) (lf 34638710399019)) (node (lf 12691900407449987383320) (lf 675616912067182604) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775325369) (lf 11140579366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 53328528793629) (lf 14362001413) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 15301640246) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 84671925010446) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440925) (lf 15571058792) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1080989262411497477) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 12482986042) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 101164599672846) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 125351037190172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300615) (lf 8855464099248444571744) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 1044917583901622294) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 136347495137285) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 138549069316126) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836805) (lf 936849884207251512) (lf 14832836805) (lf 14832836805)) (node (lf 2023603) (lf 118753161887776) (lf 2023603) (lf 2023603))) (node (node (lf 102264984453258) (lf 12080021509) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860077) (lf 8855473078959908634670) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 90169349013516) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 882806686598283320) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 13690945612) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 693635708623208468) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 79174300680324) (lf 3441003) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318524477583) (lf 16912449564) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 136355548954736) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 120956345892886) (lf 7449927759) (lf 7449927759))) (node (node (lf 47832447049751) (lf 8925921324) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 442412) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401683) (lf 15235334214) (lf 5973401683) (lf 5973401683)) (node (lf 16712114405) (lf 8560036937906308562980) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1008908577555300357) (lf 1302559) (lf 1302559)) (node (lf 12685090993) (lf 112162266251316) (lf 12685090993) (lf 12685090993)) (node (lf 6510288977) (lf 972854491232059404) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 990906279847919676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204805) (lf 3211591) (lf 204805) (lf 204805)) (node (lf 7046897705) (lf 98959536521244) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 8486511193479468286030) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052579047833768) (lf 90169885884436) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198828687) (lf 3408249) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 10603642910) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573321) (lf 1022408384944848918) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510795824) (lf 90170288537626) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 360453) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 737324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108004270019068054) (lf 990869992742436876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 1117004865827602437) (lf 4228112411) (lf 4228112411)) (node (lf 11953940559313576148996) (lf 112156226453558) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 990873291411587086) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 118760409858116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384593) (lf 3178841) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 442396) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 131955757547606) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 1044916484390240276) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 2953019397) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 9150548917749667250206) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 1022424878559035428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 846766893925957664) (lf 958515) (lf 958515))) (node (node (lf 32437673631771) (lf 11677319173) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 11677384750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 693631312589963276) (lf 14564384921) (lf 14564384921)) (node (lf 136904835801273) (lf 101166881374256) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87046200935750735069642768) (lf 123151745499141) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 16107044918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003056068993060733092) (lf 936826793187606542) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1089626) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 918836584605384762) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 738668408375377934) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767374980) (lf 3342681) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 12482723868) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 15033172058) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 118757188632596) (lf 1859787) (lf 1859787))) (node (node (lf 14026940557) (lf 98964972404764) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 8855446048566051340318) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586627) (lf 1022425978204897318) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 936845484885409824) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 837768490630152197) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399583387) (lf 8265069182209072152622) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043033) (lf 846753699786391564) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531562716496056) (lf 11811668016) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 125905424130211) (lf 1117018059967332359) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028805) (lf 125356808634426) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 1044913185855356942) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1135030259721961500) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 138553498501216) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 7305658333195195957270) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 963857190736281630) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 11677319212) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 1130511271226540092) (lf 16443449493) (lf 16443449493)) (node (lf 1859763) (lf 13153894432) (lf 1859763) (lf 1859763))) (node (node (lf 15944730714125) (lf 123151745204229) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 136351119769646) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510305359) (lf 96766418878476) (lf 6510305359) (lf 6510305359)) (node (lf 1139548161054703804) (lf 114361557975096) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 16912523388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 125358016593996) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803301) (lf 84672327663636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81604190059559036492267526) (lf 3375473) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 1116979577059901470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 15234859020) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 114359276273686) (lf 16175194287) (lf 16175194287))) (node (node (lf 118207768879251) (lf 117656804573228) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 1080966172666970156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151175) (lf 16846094424) (lf 5839151175) (lf 5839151175)) (node (lf 16980549813) (lf 7674674287159932289060) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 1080966172666970117) (lf 18144022421519) (lf 18144022421519)) (node (lf 1507504) (lf 12080332852) (lf 1507504) (lf 1507504)) (node (lf 123709890961617) (lf 990900779068473356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326217) (lf 127555966140476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3391821) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 126450682658844) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 9298194954321929224270) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 7674674278363839266836) (lf 892971) (lf 892971))) (node (node (lf 7600842271574514024582) (lf 3219847) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1080961229026295952) (lf 7600977379558972555294) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 137999044558874) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 990895282449776666) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 95666437537838) (lf 3825475609) (lf 3825475609)) (node (lf 16711622837) (lf 15301640236) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 6936642381429482881036) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 101166210285606) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87421577519247) (lf 963883579015348302) (lf 87421577519247) (lf 87421577519247)) (node (lf 125907840311491) (lf 14362001462) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 7674521152677973508110) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 127556637229126) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 1080987063388209157) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 112162668904506) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 7969741115451901263886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885787659) (lf 3473755) (lf 2885787659) (lf 2885787659)) (node (lf 837765199679471754) (lf 113255738097692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1117019159478976602) (lf 1695823) (lf 1695823)) (node (lf 1663147) (lf 693636810148102166) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 102263507337244) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 8855464062964560855070) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 16845684774) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 972878680487821344) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 98962086723589) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224218816401005428890) (lf 1116988373153300526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 120955674558476) (lf 16711885001) (lf 16711885001)) (node (lf 1007707) (lf 114361021104176) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 136351925076026) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 114358739402766) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 3424615) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 15301640220) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 9298276031209849946212) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484325) (lf 96767089967126) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182728842672787832836) (lf 10604290078) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 6936804533563976614036) (lf 1026919677798285356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269854691524) (lf 1130522266342981692) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389599349) (lf 13959299104) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537319477269) (lf 442373) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091061) (lf 12080037940) (lf 16980091061) (lf 16980091061)) (node (lf 6510207007) (lf 101164465455116) (lf 6510207007) (lf 6510207007)) (node (lf 3162371) (lf 891816085010497596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1008893184392282140) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 136353133035596) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 936830091722489876) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 810734797969588254) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 16845488142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1080995317645164718) (lf 846761396367786010) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7895918115861830975622) (lf 123154362794028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 13690830892) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 2056412) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 882795691482005540) (lf 2023543) (lf 2023543))) (node (node (lf 2214846479) (lf 12482723845) (lf 2214846479) (lf 2214846479)) (node (lf 13356277955) (lf 9298185932829023305780) (lf 13356277955) (lf 13356277955)) (node (lf 15101296848) (lf 990910674673270796) (lf 15101296848) (lf 15101296848)) (node (lf 3260685) (lf 1802302) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384583) (lf 3539277) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 11677319196) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849485) (lf 138552290541646) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 846758097967349780) (lf 811051) (lf 811051))) (node (node (lf 3288473615) (lf 3441021) (lf 3288473615) (lf 3288473615)) (node (lf 3557187603) (lf 112160789856286) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 811040) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587504) (lf 107762474844186) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12416393367) (lf 963865986829303854) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 16107044908) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210438467608) (lf 7969660049559096819724) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543862660726840) (lf 936839987327385638) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10671571086) (lf 13825064967) (lf 10671571086) (lf 10671571086)) (node (lf 15369576645) (lf 1035953265466703926) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 693632412101591054) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 127557308317776) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 15033171975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 117660227125306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 990888684574605326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 1008923970718318620) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 16643981402) (lf 5436465167) (lf 5436465167)) (node (lf 8389533805) (lf 828744798566613014) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 123151744991237) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 126454441230366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352197) (lf 16845766704) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 120958896013344) (lf 2056439) (lf 2056439))) (node (node (lf 86871821664394) (lf 1080962874132037637) (lf 86871821664394) (lf 86871821664394)) (node (lf 33539064504349) (lf 8855464071760653877294) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187843141784) (lf 6936714439023520940044) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436586065756268) (lf 846777889176649784) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 172037) (lf 3227961) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 15436144742) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 113263388508236) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 675621310113693716) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 1135039055815114780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9298276032309361573990) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 846759197478977558) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147957909) (lf 98964972404780) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 6040240172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269451923604) (lf 1859646) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389566517) (lf 15570108448) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020867438799962124) (lf 918836587491065914) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 34638307647519) (lf 8855274923874838855732) (lf 34638307647519) (lf 34638307647519)) (node (lf 5839118367) (lf 990895281510252556) (lf 5839118367) (lf 5839118367)) (node (lf 3416479) (lf 12616974396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3293509) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 1134993975837704220) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1080977167783510094) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 6125057704176870785044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938911371) (lf 3424627) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215841098488869093392) (lf 837756396002263070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573325) (lf 9932922900) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510992464) (lf 10335027226) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 131948911886341) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 126450683035692) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 6493893502061884063756) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 114360215797796) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 1008918473160097797) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 136351522422836) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 14765096972) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 8560226106682844512324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384581) (lf 3244369) (lf 1384581) (lf 1384581)) (node (lf 3020251171) (lf 1026919677798285340) (lf 3020251171) (lf 3020251171)) (node (lf 130306960662733) (lf 123159664394326) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 882786895388983316) (lf 1941731) (lf 1941731))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 9298086841542593069086) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 1022418281489170468) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085497268139327664) (lf 14765211674) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14564139161) (lf 1026916381478387758) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 810743596478529582) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272279) (lf 82472767504396) (lf 15101272279) (lf 15101272279)) (node (lf 136905641238745) (lf 8560226090190170095654) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 53328528777241) (lf 14362386518) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 1117019159478976566) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 792711602964267022) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473693)))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 1080989263820882020) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 8855446063959214129210) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 846754799432466446) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3375461) (lf 13624270987) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 126450683035676) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300559) (lf 125359358771296) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 10066591766) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 229381) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 810743593928343596) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482329) (lf 12348842040) (lf 16443482329) (lf 16443482329)) (node (lf 2056419) (lf 14764458016) (lf 2056419) (lf 2056419))) (node (node (lf 837756402512576650) (lf 12080685108) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860061) (lf 9150620984139798331438) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 6494001588452941152268) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 936849882932035640) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 783718705347707014) (lf 16644087928) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 8412724216084984234060) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803303) (lf 6936669407425293664276) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3457387) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 810734797835304990) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523155985) (lf 138554572243056) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927727) (lf 1044917583901868054) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 102258474057733) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 963872580610506796) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587207) (lf 16845946950) (lf 48934106587207) (lf 48934106587207)) (node (lf 2040053) (lf 91270471270436) (lf 2040053) (lf 2040053))) (node (node (lf 18144022454295) (lf 1026922976333217797) (lf 18144022454295) (lf 18144022454295)) (node (lf 12617973936) (lf 113261777895476) (lf 12617973936) (lf 12617973936)) (node (lf 6510288929) (lf 120955674804236) (lf 6510288929) (lf 6510288929)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335877) (lf 3227975) (lf 335877) (lf 335877)) (node (lf 11342766245) (lf 102258474057756) (lf 11342766245) (lf 11342766245)) (node (lf 12248998395249496195084) (lf 8855446074954330406990) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9150666052578913616040) (lf 747678906165018644) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 8855274911780210950174) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595529) (lf 1130494776001740822) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488242360368) (lf 96767358402586) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 1089580) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 1080987063388209196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 78074720927756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 990888686185218086) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696838159) (lf 13690830853) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953940561512800755716) (lf 1117004865827602486) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892579) (lf 81373390077966) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 14765555780) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3211609) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 102260621656092) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 136353804124246) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 9932619796) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 8925839388) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 117658348077086) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609772716176) (lf 15235055652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 90164114522144) (lf 974947) (lf 974947))) (node (node (lf 50029859676187) (lf 11678031918) (lf 50029859676187) (lf 50029859676187)) (node (lf 94905178124558541550600218) (lf 102266258800686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 7674539165976971395084) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531563521933528) (lf 103365904662576) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10625756950164884652056) (lf 125351037190149) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 98531217821732469624815622) (lf 16643981366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 972855590743441422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 737287) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 8265060181606887161914) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 90169483231246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 927853678659469340) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 1080989262411497562) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 14765162516) (lf 1859755) (lf 1859755))) (node (node (lf 14027202705) (lf 98965106622492) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 9298167906335885885470) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 936839988602601510) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 11811553312) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 837768495663366196) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450858) (lf 113261375242286) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272265) (lf 76969974956044) (lf 15101272265) (lf 15101272265)) (node (lf 1121530463204868280) (lf 107763951239216) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 1135032459483644004) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 126456320278586) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 9529966606) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 24740957888523) (lf 3539301) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637904994343) (lf 15033171996) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 9298194966416557129828) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 7674593214670058078230) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004465171) (lf 1008893184392282117) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 963869282075574316) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832672917) (lf 1022425979681292348) (lf 14832672917) (lf 14832672917)) (node (lf 1728691) (lf 1044943972181000224) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025429) (lf 125353251864630) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107381) (lf 138550143057966) (lf 12685107381) (lf 12685107381)) (node (lf 6510305311) (lf 828739301411323916) (lf 6510305311) (lf 6510305311)) (node (lf 1139548161054572732) (lf 118759604551736) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 9150621000632472748108) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 828743699054985236) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370651179753903570950) (lf 3408241) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071953480082866318) (lf 1134993975837818910) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843418129) (lf 16845471756) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 118757322850326) (lf 16040911055) (lf 16040911055))) (node (node (lf 118208171548823) (lf 6040158213) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 1116994970222805036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 127558584336488) (lf 5839052823) (lf 5839052823)) (node (lf 2007269) (lf 101166076067876) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121431) (lf 1080966174076698682) (lf 34636831121431) (lf 34636831121431)) (node (lf 12617973936) (lf 8855446060660679245876) (lf 12617973936) (lf 12617973936)) (node (lf 123709823844560) (lf 108861046964236) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178765) (lf 120960775290942) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1106053) (lf 3440973) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 131948911886364) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 126457662455886) (lf 121510062301387) (lf 121510062301387)) (node (lf 909387) (lf 7969822183543728963604) (lf 909387) (lf 909387))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 7896125284738862252062) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 16845586458) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 103364428267546) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972959257) (lf 95666571755566) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280873) (lf 1117019159478976556) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882121) (lf 666609714825691148) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 846767993571999782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 87421510402190) (lf 113255738097669) (lf 87421510402190) (lf 87421510402190)) (node (lf 15369543875) (lf 125351037190198) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 990874390923231246) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 8560262142076933308496) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 1135030259721961477) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 8265069188806141919290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 990883187016384526) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3490139) (lf 1812062219) (lf 1812062219)) (node (lf 24741897609229) (lf 1008919572671741980) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1135033558256894042) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023323630321834) (lf 7674539171474529533974) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 112155286536197) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 9150611968144450551838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 11811971120) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 12348489760) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 1008905279020367877) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126002723126591642) (lf 11677679662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711884953) (lf 9395503116) (lf 16711884953) (lf 16711884953)) (node (lf 1007675) (lf 118759067680816) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 1026919682161262724) (lf 1080990363332509798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399367) (lf 138550948364346) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 118756785979406) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 1117019159478976540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656526) (lf 136354743648356) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 15906676941) (lf 7674674279463350894614) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836929063844724740) (lf 10604306462) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 1080962874132037676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990910679371776148) (lf 12617277500) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131109) (lf 14496235552) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477261) (lf 1089590) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150198964) (lf 837768492777685044) (lf 138551150198964) (lf 138551150198964)) (node (lf 6107619407) (lf 846753699920838668) (lf 6107619407) (lf 6107619407)) (node (lf 3227907) (lf 936852081955291196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1026907583170199580) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 138552156323916) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803273) (lf 972858889278324756) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189365777) (lf 6862999530218191224862) (lf 26941189365777) (lf 26941189365777)) (node (lf 101553901350691461298454544) (lf 1022407285298987028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974385) (lf 84666556350490) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 125351036813317) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 13825065004) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 15571116136) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 1044925280483262500) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 125356405981236) (lf 13624713411) (lf 13624713411)) (node (lf 15101264080) (lf 8560262104693537964044) (lf 15101264080) (lf 15101264080)) (node (lf 3162383) (lf 15570108478) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646727) (lf 3457359) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 98959670804508) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1080981565830021206) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 7674692292762348781588) (lf 614443) (lf 614443))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 8265069173412979130398) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 1859616) (lf 132506252353737) (lf 132506252353737)) (node (lf 8892402629997261095088) (lf 114359544709146) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877015) (lf 95663551791109) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 16643981356) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495359512) (lf 990873291277369356) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456473) (lf 120957419634726) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671538318) (lf 13825531982) (lf 10671538318) (lf 10671538318)) (node (lf 15369609413) (lf 1117018059967332406) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132933) (lf 7674539167076483022862) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162395) (lf 14765719640) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1080966172667232314) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 96766553096206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 14362001436) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302181903) (lf 16912449626) (lf 5302181903) (lf 5302181903)) (node (lf 7584194637) (lf 936831191234117654) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 125351036682245) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 131951999451166) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352149) (lf 1022420481854636088) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 12616957984) (lf 2023651) (lf 2023651))) (node (node (lf 102265185853586) (lf 1116991671687872517) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860085) (lf 9150611976940543574062) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 738667308863750156) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675347516) (lf 7674692312553558081592) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 16107044869) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 117661435084876) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 6789077440436839301140) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017453136398098436) (lf 3359083) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524510375) (lf 16107044892) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523156041) (lf 136354877866086) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 103364159832086) (lf 7584211023) (lf 7584211023))) (node (node (lf 810731505810817156) (lf 98965106622508) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 123151745204268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269854576788) (lf 13154148420) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852564533) (lf 6936723459416915230756) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020865789331144716) (lf 963872580610506757) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1432179320012849182) (lf 102266661453876) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1576312651909808158) (lf 103363488743436) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 3514795) (lf 107764756545596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335879) (lf 3342661) (lf 335879) (lf 335879)) (node (lf 3825606697) (lf 10603446300) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 13825163342) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 6936714443421567451156) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955787) (lf 3473779) (lf 113810124955787) (lf 113810124955787)) (node (lf 11216124826914795094032) (lf 1026907583170396190) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595533) (lf 15234924564) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992432) (lf 6936714446720102334490) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 136347495268357) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136281) (lf 136347495645228) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108004270019068102) (lf 7674485122781442850828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798647) (lf 118758262374436) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696870927) (lf 1026932871938015237) (lf 34636696870927) (lf 34636696870927)) (node (lf 11953832472922519257092) (lf 138550545711156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811075) (lf 127552744914956) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 114362363281476) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646725) (lf 3260753) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 1080962874132037660) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 125358687682646) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 972858889278570516) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 136348368306183) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 113260301500446) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 1022420480512458788) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958563) (lf 127553684439066) (lf 958563) (lf 958563))) (node (node (lf 972878684850667668) (lf 1080959577006932014) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576050203) (lf 98967723868206) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 693631310576697356) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238713) (lf 114360350015526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 53328528777233) (lf 14362001415) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687948871) (lf 15435874358) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 828740400520101902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1080989262411497479) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 9298167921729048674362) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 7674692289463813898254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476885643) (lf 3391845) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 131948912263196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967751) (lf 126458870415456) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 6936714444521079078934) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 1089564) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 95661135872044) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836757) (lf 15235219512) (lf 14832836757) (lf 14832836757)) (node (lf 2056403) (lf 127550328651808) (lf 2056403) (lf 2056403))) (node (node (lf 18143888236565) (lf 12080021511) (lf 18143888236565) (lf 18143888236565)) (node (lf 33538661785629) (lf 126455514972206) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353229) (lf 7674593209172499939340) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 120958627594296) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 16643981319) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 123158993305676) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404873) (lf 693635710636474388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112159649513604) (lf 3506539) (lf 112159649513604) (lf 112159649513604)) (node (lf 96218744414351) (lf 86865042833438) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 138555109113976) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 10066837526) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517438318590189256710) (lf 102263507337260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 102260621656108) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401671) (lf 15235416144) (lf 5973401671) (lf 5973401671)) (node (lf 16712114357) (lf 792723698531827748) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 1026922978548154426) (lf 18144022454287) (lf 18144022454287)) (node (lf 12617973936) (lf 9150548929844295155764) (lf 12617973936) (lf 12617973936)) (node (lf 6510223393) (lf 1044912086343729164) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 118759872987196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3260743) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 117653515894812) (lf 11879653543) (lf 11879653543)) (node (lf 100344827885064449117683724) (lf 9298167932724164952142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 91269397528596) (lf 909421) (lf 909421))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 16845553686) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 101165404979226) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 360455) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 1135030259721961516) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270018969750) (lf 5682263784414951669772) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781975) (lf 96768163708966) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080563215) (lf 13691297868) (lf 2080563215) (lf 2080563215)) (node (lf 112713432342723) (lf 13690830902) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 5682272792713718054926) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384601) (lf 3227993) (lf 1384601) (lf 1384601)) (node (lf 3959775243) (lf 1008908577555300380) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629901) (lf 138552827412566) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 95666437472284) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 1116979577060278302) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 16845668388) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 11006148640) (lf 974931) (lf 974931))) (node (node (lf 50029725442067) (lf 11678048302) (lf 50029725442067) (lf 50029725442067)) (node (lf 94905178115550791936065562) (lf 918829987535618094) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 990876589812301836) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933496) (lf 882802288551772208) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10625756950164884652048) (lf 131948912263173) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 16912449590) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 120955808776206) (lf 1892455) (lf 1892455)) (lf 3244321))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 1106010) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 8855355991966666555450) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 747675607630135310) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1006739467) (lf 3391835) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 1008918473160097820) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 1117018059967332442) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 127553281785876) (lf 2056395) (lf 2056395))) (node (node (lf 936845489248256140) (lf 3624108037) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538661720085) (lf 123155906297886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1022435873809694758) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 101159230963744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707979) (lf 918833285130780677) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126003273486450842) (lf 117659421818926) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711950553) (lf 936825693675978764) (lf 16711950553) (lf 16711950553)) (node (lf 2056315) (lf 8560181059691454447664) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3473717) (lf 1597579) (lf 1597579)) (node (lf 810740302977712260) (lf 15301640197) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 9298239979323086733370) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 107761669537806) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 1035953265466703900) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656582) (lf 126459138850916) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980517101) (lf 990883187553255446) (lf 16980517101) (lf 16980517101))) (node (node (lf 29139004497941) (lf 1008893184392282119) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 98962086723628) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482261) (lf 1022431477239513148) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056518695862450) (lf 13288128544) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025421) (lf 131950321729590) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 837768490630168628) (lf 16980091067) (lf 16980091067)) (node (lf 6510272591) (lf 7674674273965792755724) (lf 6510272591) (lf 6510272591)) (node (lf 1139548160517701820) (lf 14765457464) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 918821190502694940) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 126457528238156) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 846758097832902676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071953480082833550) (lf 10603560990) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192777) (lf 1022420479036063758) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 14765178902) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 9060433964) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 12482723884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1802339) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 846766894060372004) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214846487) (lf 1116994970222804997) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 9298167918430513791028) (lf 1597507) (lf 1597507)) (node (lf 123709823844560) (lf 8560226075896518934540) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195149) (lf 14496235582) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187975) (lf 3457357) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 136347495268380) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 131955220676686) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 990893083023835156) (lf 909355) (lf 909355))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 8265060166213724373022) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 124807186710560) (lf 132506252353741) (lf 132506252353741)) (node (lf 132506789224625) (lf 1044919782925123610) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5973155865) (lf 837765197128482862) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280857) (lf 15435874348) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882073) (lf 7231790286609372577804) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164280) (lf 103365233573926) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87421510402190) (lf 13825064965) (lf 87421510402190) (lf 87421510402190)) (node (lf 13758963909) (lf 737334) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 82472901722126) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277079) (lf 118761215164496) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 15033171973) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 8855364999165921312826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 91268994875406) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 1080977167783411740) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 15435874394) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 990876590483390486) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 113254932381701) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 125354929586206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 15235153968) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 103358254252064) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776331) (lf 1026919677798285317) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 6125057699778824273932) (lf 136904298930377) (lf 136904298930377)) (node (lf 2072827) (lf 14765391920) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682362613892) (lf 15435874309) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 8412643151291691417676) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 14765113358) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 3228009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957880799342247591950) (lf 15435874332) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074416623758) (lf 138553766936676) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484301) (lf 990893083158052886) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182836931263069331460) (lf 95666437472300) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9002857885867424759956) (lf 12080021548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 15235252284) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121131061) (lf 127558113624096) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537050976269) (lf 1105974) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148527) (lf 8264979113515059462196) (lf 34638576148527) (lf 34638576148527)) (node (lf 6107619359) (lf 7674692288364302270476) (lf 6107619359) (lf 6107619359)) (node (lf 3293443) (lf 972880879511126076) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1035914782559158300) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 8855401038958056620110) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 120956211429396) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113810124972175) (lf 3539313) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695688749) (lf 9297969747952281223198) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 1022418280415428628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856716849) (lf 936833390257373210) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963857191877664902) (lf 125353251864620) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339772813337) (lf 14362001452) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415255) (lf 16846225512) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 11006361636) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 12483354682) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 126455917625396) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844560) (lf 118756651761676) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211535) (lf 108864805060676) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187973) (lf 3178833) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 837768490630152220) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 14362034262) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 990895282047123476) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 8486430102297896402974) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353681) (lf 2056224) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 118757591285786) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393365) (lf 95663551791111) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 16912449580) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297584074776) (lf 81373255860236) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775456441) (lf 1044926379994890278) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421510402190) (lf 117653784674309) (lf 87421510402190) (lf 87421510402190)) (node (lf 8412634141899923931268) (lf 1135032458745249846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 990876589946519566) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375389) (lf 127557845188696) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1035953267547095140) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 1116994970223067194) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 7674674275065304383502) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 123151745499164) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100949364581849158054887438) (lf 8486529217773582450784) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194605) (lf 120956345647126) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 131948911755269) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 136350046027806) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787653) (lf 1130506872911527992) (lf 14832787653) (lf 14832787653)) (node (lf 2023635) (lf 107756703432736) (lf 2023635) (lf 2023635))) (node (node (lf 102265185853578) (lf 1116991671687872519) (lf 102265185853578) (lf 102265185853578)) (node (lf 33539064438813) (lf 125356003328046) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305037) (lf 7231862344203410636812) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756220) (lf 103366441533496) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 565253) (lf 3309881) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 16107217008) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 1117004865827717196) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 82473304375316) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112709673787531) (lf 3391851) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510351) (lf 16643981340) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 138553901154406) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 936831191234363414) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3624239109) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 136347495350316) (lf 34638441930803) (lf 34638441930803)) (node (lf 1761367) (lf 16845930564) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 747687702258040868) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478020867438799912972) (lf 102260621656069) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1432179320012783646) (lf 8265060178308352278580) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1843297) (lf 882782497342472204) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 108864268189756) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598023) (lf 3162439) (lf 598023) (lf 598023)) (node (lf 7046832169) (lf 95660598984732) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 8412724217184495861838) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 738671706910261268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 3252619) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914660876304) (lf 1035914782559354910) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858316945) (lf 16845537300) (lf 114912858316945) (lf 114912858316945)) (node (lf 111225344864161882050265136) (lf 990882088310046746) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214797335) (lf 136348368306220) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 138546787336236) (lf 66524279119913) (lf 66524279119913)) (node (lf 972895731106496662) (lf 7969633027961332547596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986667575) (lf 14765293604) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595983) (lf 1080976068271767557) (lf 2080595983) (lf 2080595983)) (node (lf 97926681079912863791333380) (lf 12482723894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 7969660050658608447502) (lf 811043) (lf 811043)) (node (lf 3326223) (lf 8560262135479863541828) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253521) (lf 3342673) (lf 1253521) (lf 1253521)) (node (lf 3020251147) (lf 12080021532) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 126458199326806) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 120956211675156) (lf 1941707) (lf 1941707))) (node (node (lf 5436088337) (lf 1105925) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 8855401012569777553438) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966672) (lf 137999715647524) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958547) (lf 747687700647411744) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 95663551856686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 6936669403027247153164) (lf 16711885015) (lf 16711885015)) (node (lf 136905641107641) (lf 118758396592166) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10625473221738958618640) (lf 14362402902) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 98530627489893313900199942) (lf 1135039055815114806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8707908163813707907236) (lf 78069486583822) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522845)))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1117018059967332357) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 123157785346106) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 103363622961166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624369291) (lf 3424613) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 737308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 131956428636256) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 738672806421889046) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 229383) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 95663551791148) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 16845832248) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 507936) (lf 2056371) (lf 2056371))) (node (node (lf 18143888236557) (lf 12080701492) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810925) (lf 9298239972726016966702) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 990883186882166796) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 1044936275599540280) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 16644104312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 7674539170375017906196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112159850864772) (lf 3539307) (lf 112159850864772) (lf 112159850864772)) (node (lf 792729753094504590) (lf 837756396002181150) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434513) (lf 1022420478901846028) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 107762206408726) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 112155286667269) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680295) (lf 1008908577555300396) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401623) (lf 16846028880) (lf 5973401623) (lf 5973401623)) (node (lf 16980549861) (lf 96768029491236) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121435) (lf 1026922978682372154) (lf 34636831121435) (lf 34636831121435)) (node (lf 1540280) (lf 117659824472116) (lf 1540280) (lf 1540280)) (node (lf 53332287299617) (lf 9395748876) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 1044956072446328892) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335897) (lf 3342663) (lf 335897) (lf 335897)) (node (lf 12416524455) (lf 123151745122332) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 123159127523406) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893027) (lf 96766955749396) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 9297996769550045495326) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573265) (lf 846761398985261082) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 846761396502233114) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410069) (lf 1105964) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 15033172012) (lf 12416622761) (lf 12416622761)) (node (lf 1108003719927611542) (lf 666609712812425228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136356019618006) (lf 7674674288259443916838) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 4228112407) (lf 13690830855) (lf 4228112407) (lf 4228112407)) (node (lf 13490495683) (lf 1008919572671742006) (lf 13490495683) (lf 13490495683)) (node (lf 1859747) (lf 675618011578810382) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 114362497499206) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3277145) (lf 1646745) (lf 1646745)) (node (lf 90067113590792198824411146) (lf 1026922976333217820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 1026943867054456922) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 108861583835156) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 95666571690012) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579237) (lf 10603937822) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107619411) (lf 1022420480646676518) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 91263626166304) (lf 974899) (lf 974899))) (node (node (lf 50029725442059) (lf 98964972421172) (lf 50029725442059) (lf 50029725442059)) (node (lf 94905178124557991190806554) (lf 9150503890549486485550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509721) (lf 84671790792716) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521802424) (lf 120958090723376) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10625756950164884619280) (lf 136347495645189) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 118210990497987) (lf 7600977394952135344186) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 1044913185855111182) (lf 57731273252903) (lf 57731273252903)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p33443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ec3edc8e30fb543b627784eb21d943c61ca8b3ea1df2cbc1ca8b46a1db167c6a550eb8ffa08024b2c96509de13842bb90e2a1d30b5406187d59042224c3ea49658ef21b9c327858d010619f40248689009a0b0c0258d1f1a2633746658d0b067a0a9c4b250e7821204f2871d0e321cb43942d085a318a1439662f85ad18e5438e6418cf798de169c62a4b6196c233dc1e1504f82da05223e3c1f7209e1f1a870c4110961437e2c890dd89de020a67bc67d16c21bbc5128cf7148a1a2433e90dd058a03fc81150dd8f22436e5fe8c2d075e2e9267bc9bf0c9e007c1b185e1045e2f545b7821d19ed20b646e882ca1b31cd4469c8dd11a61c1a86bc8d710f943563fc87cd91c21f32869c1f910fa434646b87fca18b32545d8cc6b0b5a31f25b0ca2516c21c4c3858bb10efd2f2e85d883e976329141b5907096c326fc373864f16c2328c64a86870cfa168c2d08c6b18fa129c256858301fa40da5b0ca25137e193c5228c950dce1a1c33e85910afa020c63e80fd095a2d062d68c6a9657238c3e34a61867a41524dfc01f144a19f437586e9137e00f401f8d4f19fa178c69b493387320e5449949bf820a1c2c389877d04d2434438d867d010640fc02786131466353c68585ff1a75007e512871b0e2619f438590d3137e190c37586e90be61df42fa8269020a00fc041801f04d20d8c1134a258e2619f4385864d0dd210e43bd49bf937e43143c88caf1a620d8c5128b41176128961ca8b2a937f434c86287130e161df43268d31137e28941c8839516c126fe3c889bf0789289638f870b16560cbc01d8a61144a41c41e24a6187320e6c5304b2b96562f2a869d0c50e3e1c4c3c8870b21a2190c698836b0efe347c0b8832f19ae0c0c5e58bb116570e6459550d18e261c2c3bd81730ef92d061cf8b40a19f1f1c47187e2a18b1c4c38590cf0efe1634862870b0e26433c3be864f0c9a431c6448a2b14521dfc33e90d120e2326c37784e10b463182868ca2b145219f42c890c720e213bc37749bf937e26f483850cf86c61e441d647bf80c61efc43f50cba1961ef2866c87d2197235c43950c987721baa403c8d7100d431e5148a2b01054316389867d0e16190c37583b90ef9430e07f8082832f05cc0414195832e008c0ca507185c20b7c04145358d860b12296c52d0e1e14d282dc78f20b522d633786d320e222d2860c5e31ea542fe0828082a04f1e340c090269087212c42150bd905e42ee46588aca0c319bc830883ea1731e3417683b106ed34e627b88e4912b23a444a43f587ea34e2832c5d320c942de07e80dca16b0fd430050b38e220bdc29583e1005d1e8e35387a2a02b1a8c0569014a163135425550af888e11fa856c43701051fb647087eca1571ffc854c7bf00c520ce3fe88d71065429e1338658906f224c41b50998ae642623dbc7b7101d429635486e8a1471b0c37748bb917619ba3d9c7b311cd428625c86d8a13f1e441418388a13b0364256509b87da11fa84cc5070ab1425e38887250a5d22164798884912f1b0437447b58f6a225a84ac1170325424e08b8150a1231d04297455d8a12142c017438d8f220e3211bc2370591155e2ae87170aad423e227844d005d18162e98604a11b176c362840b0eba1862845c26104b617d2844c7b7116a19ba843c79b210b19bc47288f31169420e4348899102d420616e83c0911b1ed4446488791d2221a83fc44b089200ba83ec02b032541ee2ee85df005d219e4658866a0f3166c35787a6a0ef1a5c25c8441015a117a83ac7310f2941ce36a906791ce23a4462481b8d2e419c36a881b20e323cc461506f8d5a1a32836c5d90e7e1aac2fa506b9e3e39ec0d48dbea0d3036414182c491572374455506784e20b3c15648b7916e19ba832c3f50c09418e337888b20c3232c45d505f84f20bb41bf505d89661b4a82dc5990e821e8282cc88511e6239240ec8cb1039415e11d86c7047d41561ad8063106a1efe46087bea0a70f2c2074335807a096c103822a86570cac3888334a0a31f6c827c8e30ff5045607781f6822704540898726a09b0bc41c2504b8e321c942aa5049807605bc04150478c1610c481c460d8bb618343465045840e08a2821c04f079e111c20650418d8a111c3465039809a40e281fc04d04be020a81ec111026940ee088816f026940e611f802d082140de0278431010540d679986d11e5502e601c80b8900b238c4025031809a40c2819c25b009a081c11f5031847e0064041502f809a0974120502d801a001c000806307ee1ee442bc8e110ad40ae2718082a0531edc472879aa04f0df43828594a04b1e3c355873f0f45408e1b4836b0105408621d8082a03f407c3cd88e50f6e20e446883770cd61c1a80fc65f0cc61c1c1bb88d311ba20f280ec5870b91406e4098865203340043368460917b21a433787b51179405e36484b089ef23cc41c44f189e201ec27b5015896e110422f5013880a00ba800c6a320013fee2e887350d3a3fea808c791074e1e8c33c8384a01f0bc4199500d8bb217ca805c363065d402621a877a8f4b1e3c3d2500787c600ba802c5d907da17ea801c7330d420e7c3ca483b91d220ea800c0ad053d3ffe17483769ffb1e3c3d14ffb843a17aa7fcc4370cb122de47488b69fef1cac34f87949feb0bb41be4ff385ee08fa329c0ad0365194632880810ca5) (ReplayFast.packedGroup 6 0x4132822c25b208940ee01d903aa08f0984823503d807640f28a0c091017108ee026823a847f013411f4243809a090a208c04f0821103e027840e881b013c2064413809e104a120c04d048108a601e82289fe701347f940bd807202f2109c5df04250f462ee83d0826b00ec09a40df8092037a071c04901c518662ed86188297012c0a5414d809605320a8c04b02a1053e025814e81c3012407040db8092036a06ec04901b902ee01c80ba817f00e405f4149809605222fac5d90be917e62ec85f88c2f176c30b46158bb61852309c5db0c2518462ed8610844f00f4113422f807a08ba115c03d045508b601e822c87df00fc1f743858f220e121c3c791070d0e263c8838887171e441c550038f12400a2fbc5d90bed17ee2ec85fa8f531e3c3d447a78f1e1e9a3d0c78f0f4144de0249136a25b1e24896496b8d4a25aa3d5c7ab002544fe06d80990137026c346513d8a323e3a6b8cd711c66068c744450f8d0a0a2414387270a1b1434287802ea2773c547dd85bf1f7944de07f849b226d126624c9139879e103a89bc09b01b944d6024804d058544ce39c91318c861dea897c69d043a0a62896c78b192944ae0278556a2531cec2c6877ea01338941538f708be71ce480485f2a24f3b6c0cf8da2a23f39a40ce8edca2231d6c2ac870f0efd43863ad873b1e3715dc3bf4e77804e113c8704a258a0e14c23c2c73b14491e0e3c187090f0936ee6dd8e7703523c6a882c42f086a0f424f1c58f13c543fe0ce81a91af941d60b6816b0efd40c62c885cc8a2f1cec28b8726a0531b0422384ac942f3b4474b81cf1bf9261600d801d032525fe36084d50ddd258e39d858b0ef522b636084e10ddd1e6e360864d09b61ba2032c07500e600f401d806f00e2290c03289bf0c7622b43cd838f130a239e1b1832a8f3701944df863b148600fc4b588e70e7a432c172895b14521a84398896304ea1e6a41cc78922211e6e3c4891d0f362394479883906fa0604501496380ea01cc0378071115a2732473c065148600fc4b5895b145226fc30d87310ba21a843c4899b043a43fa456c2dd0d860a0c81882c080cb290c01f896b0076019400c803d00e6258c473873d06c6432c19582e50e3208ec1c7877d2232186c456897312fe25ec1d789ac92e724e449783af127922b63c489510d4225fc13a8377107220fc47988cb11ca22b450b907512e5285e77b89a5142e27062e989c09def1e2483a49c18d761d5477b497f8d421e244de8967134227042e8873104661aec3aa86032052229a4a8c951127224bc49e85d30d761d5411982792209239e4cd803f12d628a45218963130a25fc4d6897b11ce00f410e8f4e92ff26b4497896312fe239e1d789cc912b170444a88e692ff258c4bf4ef78466180a4c2c933130a0e7c49e4e53807600fc88f47b78f6e20e24bfc7330f1200fc4b5892f127a25fc4a74d8f8e1e15243bf497f9ffe1a64888496392c61cf417890ca92c7019403980190476446401f896b12c6019403980190476256c01d8039007a25ec4cd8a29146208741198e531b1e24740d48ef692c726944bf896312721a6410e8271073e44a414c896300ca01cc00c823b007a449c1528f3aa2531e2440c884b11e2400a893c03d1e9d44962e8889b1046179c185861b06961df2891c7310d321e563c48794a233176c88c5121904e20564658814a23f161c296511d807200fc27384888f2f1e243cb4fff84f23ffa88dce510346363288cc63b0eb243e288bce51222b36340d18ed2a2271b0426e86ee9d9718ec35f86ea90db232c4364d839aee360c0d18eca9aef06740d48d76a22340a441c45478a8e1c9a865c03b007a432a887c2fb0e4d44363c68279075e0dda885c30b114322844658826a2130a64883c89f11ba204a882c60317960dda881c6810ddd440640e883e9f3339cc1828f98a1fb1b0426e86e8a1f31afc3094b618eb615f43bd49bf8d860b74375496b8bb21ce432185f2803f007c4df8b6112d5432e1b1833096c31b9c5b04d0b8aee15525b0c95b007200f45b04cfd919622825b0cd1319fa0a3c662496b803e00e401f86870906277401c803f12d528962c3853092d734fc69b8457198925963ff81fe900713340ff887511821ffa3dec8d70f7a018a3c3c87703f22124401471b899a08f68658062803f43e43858a25137e193c33e89650dde007c5b0896b0c76186c2f087870e3e1c6c34486cd0ec234fc67780f721fa1de417080830b0605b40b88cd70066342c69d841922020b74117823d205e084a880c7310d321744198832f042a0e3c87fc5e70f2a347e44f88dd11d5342e66b803301ee104401683cb1a6e107c16e823d99ba010c68f8163047a342c19e824b20a943f669f8cef01ee1d846a1842502ca16fc266887310fb235c43e8570a1f705ac04150f9891626fc4b2896b0cfa1bbc51287130e160b8483890230efe160c2c890e2a1ef15340f650ed90f21f8647087e093c71644041496b8cfa1a1c024804f095625ac3bc90ed13c634fc69d848f1995278e38e804b009e1c4c2ad89e31a86150469d50ed809633724b5c04b135e33744b5833d1a3d25ae0268d0a92cb26fc51290ed0e261c2c4b2877f0dce25ac81150f583f2434686887e492d7350c689871d0e261a2433e804b009201340278cdd1996342c1618d3b0ab60a9c2a0896aa1e7)) (q (ReplayFast.packedGroup 6 0x3c0a91cc08d018948de07b80ed1be522463dd88910c6548d6286855892e710ac4b952338c361e0a918c3a3245f1a843cc522d825248ae3ed87e2a4531b1434652278122064a912c0fb017d09fe056827f0f5d488e412830ca4431d0c1d482f11ffa19e41c5521f871a0be40a8521d84a642a290dc72b0f2d48663e587dca42f0a0c1c6521588861182909d0a924252f165e28c99043a2d6a909c87f0ad9143e2878384a4231a7c3cc520f822e052a607c2e70689301e60784b7180d483610a83d30bf5482e3a48726a4131b143ae840b0c21481e21e865aa40b087439a85e6a4070b9c4695201872a22ea8ffc7431ff947f63a688d2a3f71d0c1d58ffca3f3141c39351f7843a0c2a8fac2f10a1e41328f9c3810e4d47c6847868ca04f15dc39d85070eb643842ac872706d6409a8f7c57d23d146be22386c5235d422e39c908aa3db1a843c951eb8eb218628f4c75b0e7946463999190a3cf0f4c23051e585ce1ccc8ef51e38d420e8c14c473d8e7a0d8c3bf51e182d2052285ed0bd0685477e2e9875511a547761788386a30b01d48c24d8f8d7a363a8edc2890711476614191aca3af0e843998796a3ab1f0c47251d38e0222ca855d0ab03ed47461e58530a39f1cac8a4500b8e7a402a8e6c16d029d472e12f8240a3931d141f751c78a0e14ba8e2c07709f5470e0bc8378a3830bc419751bf84ea0dea8dec6c90d1946ee1788726899709d41be423d847a132a8dcc6990e621e4a071c09901c546de14391b5851215728d9c0930171422e3ac908aa3631fd40d951af8816129a8d6c3a52099451631b9144a357212c43951a1804a0bea845c6370c22185c33886c72116468411d51a98ac21d928d3c6c70c21469639b87590c6e1aac812905f0bea0eac1b491a38416089a8d0c2070be9467e3ca8d3906f1454e2cd91528b1f163c320877aa33b141c295519b83763af2065c28501960b128cccf2b1e4e123c700519784c208ea8cad0e707de14c40b7919382260c6409a519187421e528c7c3d51092018a8c6c6ab0e7e1e822f9c6490be546163ad8581010201fc03d873b0a0e258c81b843723090fa635683e92019462e14182c8a2b31aac8ac5189812e036a8c3c73720be10f43bf51858a62156c0878148a3071ecc46c51818882421a8bfd1770ef545f608b917b82d605228bcc4df0b9945de1368654a2eb09b432c5173858a0b1c140823ea2e320843dd516f82de04d28b6c283070945ae10e88e8a28b1ab48a25169822604d28b3cf331e5a1d8c78651658f76208416a51638b2e173a8b0c6a10f29457e1f6852aa2bb1f843d8515b8e8a40328acc73f2019455e2cb83ed0a0e15cc3a2852aa137134c22386ad0b2e426a8aac6ad2135454e35787a0a2a3025c06e514f89a6453622384a6a2970b6c16c80828ca707c432951498d3e1e4a8a3c6ad0e8a45161f6900ca24b09e4892513f8d56416a892c39b0f2a34e41bd50e98d5e3ff2873c6af0b3a1e8286fc61b07e21802843c78904f20e6c84350b59c0207146f350b384c608ba82fc7370ef941561358654a04f04640a4501f822e052216bc7bb10420b5a7ffc5630ec93fd613586589cef03f40704d8f84e222ca254c67f095135de7bb85ff1fc125ce1e5841092a322dc45448f382c64152474c7352249238e4b9895091c30be485948dd81d643a246dc789203d235e024913e91ab006c73b48d189da437a465c443204d206e167881a8be717642f948c98ea642d2460c7171b1d22fe0d58d7691771e347ff48b98086439a11bc281046d22c61d7905e86f71e341bd45e58ba21792094c033025118062e98600843f00d410f4221806a08821ebc03707ad0f5601b83d487b300dc1ec40b3806202ca057c031015d02c601880b0816b00c405a413f808604fa09ec0430279050602181408277010c09d412d806604b2061c0410185031e02080c6818b010406240c98082032211ac045046904be019812e87b700dc1ed412b806604aa457c78d1fe90fe602383f887f7011c1fd43f7808e0fda1fec04707f9180e2e98602902323a4408486391d2218a44ec8e911391f0e47987c2914f23cc45347cb91821f2a44cc8c111611f4e46087d290eb230443a485d918221723d6c8d70f59216e46b88ae90a3235c42847e591ae1f92425c8d710b520ae425882a9033212c40c47f790961fda434c89910d11fd644c87f49167232c45d489f91962322449c8dd11b5209646e882490ab237444f484990922152441c849110521de424887690bf212442f427f912609fa448c8931165211e44988469043224c410480b9126202a404c8931011213e471884e8f5723843d5484591c22242406c8e110891c1e46a87068f872344383466f917e19ba3e0c8b90cdd09fe406827e80c71f0c03147bb8f82018a3dcc7bb00c51ec63dc806280271ec400947af8f5e004a3d6c7ad00250dde3c6837686ff1e341bf43798f1a0de21bec78d06f91e4e3c487928f331e243cc4ff78f123fda2cac78b0b29179e2e885e68bd317442f445eb8ba217aa89cc04f227112660278498a20b1774882504f8096413a865c73d219542de02490b6a1f3176c87c502989aa40a24bfc6a912fd4476354911c803f1e3c00f47a38f1e1e8a82bc04d20ad450e08080b8a11717648455053809e414a834c6c920d1424e0259092a0f31e3c83c504d8f22) (ReplayFast.packedGroup 6 0x383c0238e29025a183c294929b00a21f7c716405191ea178402880451c1e17b470c8cc91996011c714812d0c1e14a494d860b1c6217f402b80550ec618c444c887f0ada15c40a648f580a2011470785ed1c32332466580471c5204b430785292536182c71883351c0a23d47168763132e4c5c18281351bb5264610782fa91eb01147078cc91996011c714812d0c1e14a494d87de8a53011c71480451c1e04b43058e310c1e01446658cc90e221cec3a285ed066a386470285291c5a49842918e271322376a096c0451c1e011c7148ccb199204b411f8029041e23d40949039029923d60238e29008a383c096823f00521f7c71690331c0a014439d87450bda38642948e310862195a294c7450e76288c3b18e27132e14a41828dda8fbf05b4928412d808a383c8198e05008e38a4040807d025a38b42a6841100560532096c0451c1e097c70c82611c6201f402885610ec61e0c4cb83051bb6014e087813480a3011470780471c52332c66487490fbe014c2a681291c5a083c028823f04c2097c7188e190ec628f2028c0471c52014c3a4854d00a23802029c0451c1e011c714805311ea05ac0b690391c3238b430587631c61014e17e800900a623d409985711bb621ec3ed812c91eb23d43a480451c1e011c7148ccb19924c8a2b8c05300ae05b47008e2d0b7615c23efc8f50e920bf40228e0f008e38a40048053199633243b093251bb604b43ef88830ada411c991816b02da1e0a2b6c0471c52014c02b85370a9a15b47165325821e05a40a693218e9204a418c90e091eb23d40238e29085e10ac03f87490a62141c285814c91eb01fc3a480471c52332c664810f11ea386418c932091eb011c714842f010201fc03d874911e9288e3b185e31445264618285e313214c8e0a6802b2536183c20848f5808a383c0238e291996332447a823f0052083c990c129029923d671680451c1e011c714804b19963324305860f263238c494d8763029a23d42018082825315442a9872680a3011c7148cc91996154c94d85510e4e38b42dd80451c1e002402880530c164c647188a3d0ec638640b585ed02920bf418a83190372387c6ed81ff03561fec3ed8128a63f1ff40ff503980fe01f481c531d84be08fa98dc10f02d2053298cc60b0c1e1dea98bc16902d6376c1828e18a62b081c11350e78e82439a989c25d04d6185a988c2f7050e0e128cbc619232e184279ac5fb04ce403274ecf471e6a0d0474e530f82e240f2959c72d25654c3608283c0a6170404082848287bb1aa427283dd09054c2637286e10d194c1e025804903dd4c16132822ea6071d748fa53018d7e18ec37452ff8bb61d7490552fd8a6211ec29751ff875247fa905c50724151bce83886f18de619c437840139092004a97dc6a909ce1ba2464c5d311914be639b87a2a0b341642ca52f78f26460e8c18764a5eb102c90492ef0abe18648278261005208ea979c16b029d229e45388e4a5e323b444f86d2a5df102c3ae8554a1d71ef487552ed8c561d92975c59d0f4d4ba60488388a083176c82052e78e76439a802c74520094b969588764a5c7224c46352e18eba184296fc6350d7e1ba296ec57f0b99228e43488a2a5b7099c11752d985ce1f0a96bc52b0a5a1c5c28592d5a2de1dfa969c7170a121dec968c43707dd4b3e1e98458a59b0eac3d252cb84ea0dda964c6af23f54b1e13a8a56a58b0fb44b552c38e821e928dac725251e46d41c552c18e320cb295fc6930f314af61f686ad0bf60ca429952bb865214b295cc89d11894ade31585e725621d9a95ac5070b254ace31585e4a563227446c48cf9032233a957c39b0f314ab629587170f014aae3498792a5531ccc1ca8794a54f0fb429951f58f2247d2952c64f00ca020a951c4f109f603fc25852a18232046c91ac7730eda1c9a0a1c0290046050c91a5229882210348219228a53f05ac3bb8771253b053494dc11b02321c9a94cc08f01f602e294bc0110016123c06283f70faf217c3eb5295850208e436382c0a527042409651eb8ce219fc24144898caa47ac32d4481891219dc240529188fa11ac346478781ee1e1c264528f85ee0a1c1c547cb8bfe08d2003c0ef0062057409787dd0f9642a400380b08bdb05ac12f836c88df17b423783eea51b19e43458484a51700a40128198a51306a409552878216067409552858ef210f432b92850bf5017e42787db00c2017c095812f0022086c1ec52858ef249c43528656895f1d1c2fd44a9895212ba941c07d0b254a0608284faa4ff01dc2c94d779aee3fba93ec47509f549ee08184f8882710c420952798e121c5c29752778ce219fc2424ec58a8a3b1293ac08100f213e2939c61d07ad49c63bc8658a4df045c82750738d2641ca936c5bd1f1549ae20e87bca4d30d7c1dd52678e861ea2932c26d087a1de432d52638b261cec3ac8726a4c3144c28f8726a4bf127c06f525d804e02ea92dc11d01220e040cc5259823a1c9a92bc10902554956105822aa4a7096c11d52518a9a0532927c77906d9493604880baa49702740c947cf810e03140588b2b0f9d4926094922b0279491e04380c6a48b023c07d80dca027143491a8555028e404a921c263045541ce8398792a483070c0ab9239021a1f443f2813ca15b00fc8564cdb808a010c66d523f8e921574298523d9a3e179291dc0eb01d2))) (q (q (ReplayFast.packedGroup 6 0x4a5a0a1c0710285478608791e0a57b1d1c95e528584da4a1240dc6b710354f860b593e0a793057c9e4534b81da4d2a150c0f105414c560769314a693108c9a4534182b64d02944c15d25111f3e07387ce8f9709343e5527184da49c22c7c7590b1d4f4e0b693e6a77b099c9e9446f887611ba9ddc43127791ea621d93ba87530ea43d440178262005a927c26d249d4d3621b934ca6fb09849be43dd88920f72959c6912565232635c88c8a5bf1a9496f524781ce491a94fc263045148ee076923aa46f03e491b51458e72451245cc155117122c63c688b0903f03ac16a929f103d4f7e07d93de9abb03f46ae405180820142998c0fb26614bae35792ea893310b424c401f8cea007a829c42b20a5411601e9044a7df1b2406c82c8a7730bd49dc50f382c243ca5fbc64507d12e7e5fb8c27075e2e7a0cbc269032d497692e83eea7db098c11353eb88761b9c9f4c26b0cb54f9e2a7814ca7cb040c05f53e38e8a17e29f0c36d0eb605329efc08f248a1b2406d53dd83c6454202ac53d0b724f7402a856aa7bb14f424683f68c2f1d7430b53db8e7217d29ecc0fd01be357404d40c7801a031a9ebc67709594f562be8556a7a717bc11553d1820245029e7c0fd23114f36340868b09614f2e3739281200a196a9e4c305025d4f1e081847524994f1607f80de99e709ac67953c3813e027434653c18e8a496252bc2a714ad4efe082826b0dce0b8a9dec607093a103a9ddc6e71fe94dfe081937ea7730bcc01753b7805a08a2929c20724a54ed607f84f2a7671b0422393b18d521a329d7c69f088611628ddc79123754eb617982f5211d4eae354844720520adc07e88d6a753110422c53a7a0ce1b628a9c73722a54e968c882e723a94e8e38787170efd23062ab875b118215522d9c5b327432bec57a85ad15fd16ce2d98c510b6231ba2d9c5b30b5e31529cfc0e9263d49fe353905a858f01ec93f42bf858e1a0415f42b18d6e0ac29cec5d30d6642229cdc7a50e6e1d0c5e9456d8d5615b23d4d04d0e8619e43d453998c761e0a53ec39914f94e5e83d873b07961c9c17b802ea72b23b467e85ea8a6b0b7429a539387260de29c8c0b909014e3e38b870f0ef5495e0aa925690e34d7c24688708adf42a443f856ea71b1b1425652598d4a17d208fc11f24b140163569004a6e70f249b9538b884642a29c4c037083e42a29c3c5bf03fd4e162178082a69702349a5535d82ae4d7264ccc9919614e0e216849f08194e0622984c8a6ff11c405d5333a1521ffc0fc523f82064cca00bc023003a005c014923ea49f05cc927537d8c1608fa9bdd0d103fd4de60d19360a6ef10c4208527da4fa07da9bac47109e54d8604480b090e321cc438884b16564d849b9c41907ed43d60ab81bb21ea04f241bc26d01051fa641b87e8a6e319dc258536f810e039c062536d8c864dae35286ea906707dc419835aa6d31fec1005367822e05329b2c1e3241d4d8e1339036925b043c3ef492b925a24ac0415361801a02c2935c04724d50c9e00b801d0105005600a801b01050c5e19383170e4d4d7e20c848d09914d7602181bb21550f361e683eea6b7002c0584113826a1cec08953598eb61d642085357808e0f248c75171838e45c29aac6c50c254a1e0ae9286a6a7047c0cc5351864640ea9a7c093012a1a329a6c5ef07dd4c5624981cb0189096e12d9314a697123c06252438066490a9a4c3c90bfe0fe29a3c5992585483e0b6920e8943141c2af449b893612843465345882e0f241fb83d587aa213c42c53438e561e52252c6a521f90aee25184a50d190ade15b82bb0d194d062a0813c85430a3c0594297852e198c150533f8f7620dc1ac50f3825643cc2b5533d804e037a110c24704060882920c26d04ca17d2810c5070aee1cec298400590ba42a400283f69abb026415b80de9a2b07e4828812a99e704148104ccf806e108485448bf917e35740d08d62913b179c44e88a894c303a4920430782c62982180c30119e634541838ccea6770554084813aa673227c44553378c3a3112921d0a90fba04aa41ac0fb011e036a1aed0a90ec620d41ae4cd18bb2177c9214ccd886a0c0e2ce83ee86030c0c668830119990c0e181830519e904b61e4812ca66b03fc047933388ea02ea67cc037006a33e2998c08f01bd4cbe43984c8a65b1f9c09e532b8dce45da994c8b3107e0df2993c86708bd4c963fa8840a647056c29f9317827a43b6876856a825b14f40964aa78c4618ac553405382d2014a94fc7cd018549f63fc87e1027522662ec85df1131326630f86231931494627b882291bb011415388dca2e3055c09e503981ea0b5a70cc7150e4215626a0cd4d1a821d8c68e4e05819e12b26f3c37d19ab19b42ca49058bb2177c133822a92072cac05748ff9206241404148fd91fa23fc0414ccb9a8234f42df8cec956311b4556c43307dd2aa65548ab10c3a2ab2424c06310920f6a664c433020611c427d4cc388e214aa511c10324f9265e8b882d291eb040c279489984ca08aa3dfc7350bc60c2a175c12505d60c32318c07f00fa1952307ccc3035233522b8c10509f115b639f87a880a3010c0288de68a531efc2b5412d884a16e424683f72356132202bc6710cf20b1202ac85d10fd01466658cc9008e01147148e0f025a182c307852900a21dec3be854d253d01466648ccb008a) (ReplayFast.packedGroup 6 0x102c2af50a58d824292a9cc6a7137d51560c09454aa6f493c1e155359ce239440d081ad1c8649346b751b1a3622102a99c07900ee0db2a98c6a929c554be3ae84030aa954b60d38d8caa57139c37855298d7e1852a93d2dd0b9a15ec83855258c7a1d7435f84030c21548e27385caaa43030402b551f81a607aa177c5d705de1f0aa67c50d20fe533c017551d8d120b12a8dc39d2a3309c41679446981f0d44607481b8c4608cc40d551787462d7aa8ac179233d4b8636392e0a7571b049d55513828a0db285cc3992171536635f94d8a8b318aca2c5511904a0c2aa87c67124ee121c21984f8aa1b09a4824550b80ee0b8a8eac5d123aa46e2a84c1fb09e5488e91188eaaa0b08cc41e882d068507f606c950483f701e4066917280bb07ec02e81fca14b13548525507a5360542a82c6c92412102c80b93cd0952111c162843b05ba4a02a81d47d06725202a80c62311622f2c4e054ff937e53f615f826122e553ee0b5814ca9b31a94a6c54f9a8a223aa66ac18119aa0dfa972c62b25ca4acaa22c78d04ea1104a2254f784c20902a7ac23329010a563118600851b0a3414a88b2a9e74f0c0cc544b872e09d434b944aa9e3176c3288d4ca9df1a44167920529db441c89754eb859653a61a583c2a9cf10b427d54e5843a4814450c8a1062149461748275043a0df49288310a80712cca014e55843a0e7472a54e385ba428aa70d3250369537e0ce8e8285ff179c17f8766a9bb0df4a6dc4f71135536631a86eaa9af1af42209088a9131114a4454d581b207b2a69d0d102815346352900ca99f10241f183d0a8db174ca36541b8c3e481264bc62b192d4aa617491d52551505e113941728355336a0b8e7501054ffe2e993fea997097417154c99f7a3f0c3b18f96a98f02b46d154c5a7ca50ec37754c38d4e1e8285cc2752171530618d87269b6334a46d854bf807a00ec1994db1a93236c2087c169021d52f606882bea97712cc84e46ed8d82135437654b981b240a2a4dc4d529365132a5bcb07190616c462f54b583da07a404b80dea967387c0e58f14a96310c42ab54af8ba61114a3653aba75625faa56cf311d0a06a46e954ab87061a32a07c4d5281d513635484d5289952a626a94a7888e120a916c10902aa48b2a52d3c328c135d60d78d74a75310248cb52d98ea24b6245ec8bd27513c6635585fa9ceb00fc01e85fa9b7336e478c81a91ce9528e091830ca943174c35c8445116547f62e991fca93f187c623549d905623c2a4dd299095552669a780bc8adf10a42b7549789a6171aa25d44b06f91f163d587c4a92b060c0bc8a9ea9271ab424154918e725042a1ec4d32879523e30d948d8d5a4f6aa45c4411165460634f86bd2301522635e88b2a90f085414c5485809a013c30c54438d66510aa41c44308bd520635986230e9a180aa3fd0d503f148b6916813aa8fb188c3a68766a8f71ab42fb5479836a0c4441287f0a8ef1ad436a54518ba651423d7c80b0f5d443e015802d221d51d625c93a8a8e74e744614107819a041aa38c0ad1b6551be2e986b9116551b635c9088a8d700b41f19410a8d31ad4a2d482990d220a2a33c0910331379e44284f71bcd5196439935ea8c71b2425348cf919e1b62a30c11f0331517e34b821d0c564adc2f386ff22155176348862b0da5516e25c86d2a8b34acc95cd2b90da5515e4428594a8ab165433488d2a8a7060457f54518ea6234aa27c8550f81202640487aea00f111c803544d888e1212a25c7031165480e3a89202a8934a640f55447815a1a8c14e40bb820202ea737ce6f1b6606a478954458d4622ca74bc1af1e2537d66fe81dd1d2d37866f08e9303ba37d26f0c1c703963782850c6b52141510e31186d4a00f134c25647478e8e401a659c62b19654ade34892b6a883110c2ca543fa69e02eaa1ec447213950ee08080bea87319c4a1bc67f08fd50d635b86d4a86718dca18c7590c25401e356900d200e17d283ec02720f950be0318877099110260278409005d418e8318594a85b040c8a0542b8c3a32da8a8c2c1057e1b248a854298c46329aa13c6c70472084c96d8612a84b465c33f83d0a847012c02481eca843319ca0fcc910b5a31e2a0ed04b209e157aa0dc6590be9506679a86592019505ea088081086e089c2fa54158bea3fe42fd541381b207aa803c225200d50462fd8f35044d4276364909ca81f111c354902925321212337c4430cde22cc421888b119550363a182f12021502e04880bc905f09e4176823306860ab440e882ea5831c2496054098c361b52a03c2832099052e06784a8821f043c0a554058c36500e16586f0a8031a6439885e6a05713a481550b98f2a34e485c53e7a7ce4a3a9ffc2790d764ca63c69328a7fb09c489753fb8d36174410e8271073a42244079000a7f3187c4e053f78e6a18ac9e553e7804a00a40c952b18d3a1cd431593cb256248126c9c0ad073a364a974c0bd01264ba244ec6910c3a22749f353f5873e09c4167900327e744bc9f8c81911e1437627690dca17b1d5411990bd27cd48069548d3924014f9e30e89c0a5970ba41c892caa7970d443a88766a54b193495252638bb6498a287c7910a1d238639288e0a73f09ac9e5535783924e7a68ac15d1a2921c60798870a5a7105c9ab4005808e0012289c51325a5001e0d48006a1eb043487a529781da)) (q (ReplayFast.packedGroup 6 0x430ab3ccefd1b1a0a3c78256779e6216f47f456759e623fb42df8fe8a7af19c49eb515d88464572911d2230f2959ce07f94fcace315dc3bd566f8d3e1cac31192f12291193e326864f01054dc63389370acdb38ac24a8fdeabdf1cacaf750b18d82013c0248447216159ae6e48eed03463a02b34c61d1849599e2178439094d593684e964d2aed59961d09640a93b0e848eb949d0621580e3509602a6c700f49b1440d885e1f7c2a6802b0819507638c941cacc702b4624566186324bfa9c2c04f27094a3608081052519597e649965d8b4a2c5aaf8c2f12be146c61cb80ad236246fa9c9c2e9272546fe1cb91beacb70b9ca28565987564d1ab2bc3a7268d59568298556818f018c3de885f0fa2031c1fc42ad8d760ab2b29c26905c559460d48dacac9f23944429440919f1a5435b82cf119e511aa70d4e106f959362168410a0cb1d4c83255058eaa54124c8c5db0eba102c362953b0e4e186494d8990ac97113c06a84b0ac930b3c85050858ba21a648429122907320e41be48db8e021bd437d870311b5118e42188f10f31116e231866108b5591e2ed85d90cad591634f9482ac8733f490256418d261e52b1fc3990d4209d442088ef030258f63ca86f906f9132e0c084ca9def1a6c77b510187ca1d14113941127c619dc352865908620f42156c3af221a08cc88082acac771d24929823b04be0cb2b1cc2670451419635c9064ac6f1a7c8c85635842a048c188563383d2025c0f656318e9200f401d8330a6071d2417894bf260533de8728cf6ac5f34e41be5585888e5612b16c61f1191545617695149fff1d3c7ff545b8d6a516ab15c6bf232d58a6218840eac4f1aec30056098ba25822b12c17906f9588e34c923d2371588663585b11929587e1d28194ac3b0e941df561b874a0e2ab0cc68b08fd585e2d08c78ac2b3e142f18f3eac2716ac62a505da0ba4272a2dc62b28b5584636084a6ac1f0a7c0788298ac1b03e4079829cac1702b46e9480382ca03dc40156098d3a363ab03c275115d581663485a31925580e13888b6ac031a2c25182c8abff0b2c162537384f252223f9c8670fe546ae9b991ab26bd2c4630e8b10abfb17441cc955911da448aafdc61d119157e608284f4abef23b48dc55f585c60f0a97ac6c525e957ce371868cabe30e941c355ef8e9a1a4c31192f6abdb1a4ca4088a70f2557ae35a86b7170932ae311861d195557a62c3873b0efd579e173882506215796253842f0821578e3ad8780a90f401440a94868337045c04b819a906f10ec41b55e18f7a1f44ae755df8c364812aeec7450be944c63a2875b0aee44c2aedc4dd0b99576621d9176abaf1ecc3cc55d5880212a2ae9c51923d5574628385770ab1573e04380c28293053c0a4875b2535573639b87a0a3f31cec8fc55cb88861a8c056845f083e485280dc0ad0d46406aae4d06d1555571e2d18bbaab8b111c26a847e92a325444e055c3817a502c144838aab83008c03b8134ab7f0e74885405588360152a88d003073e0874a8888eaa37b0a0c8de55bd842a4f8aaddd4011a3e46e2adcc177242d56de2108425275d56d641f884110ce1fd4ad9c181290616f40d952bba00a0fb495d55b1a62e000c29455afa0a204baac4c6a92b1156b6296850907dd56ae0849242ab53110c45955a7a0da096c30955a590ce4ebaa0dc69d283553c62ec94f0a95f1e2ca574e9783523a5aa35c6ad28d54a5e20c9296828701a40a154a98d5252a2902c69d240949c621e9270ab471a9c8fd55a1a06e020c02484a8a32b1c648ca53a58e664e929cbc04f272d567e21d865b00f213eaacec28f0615566e03c865aa2171a74902821d221518d631a9146ab33187c65455979072470aacad4b501fa07b2ac9c393072e2cbaa82c2ed2a0a4432830c27920c24432ac8c14d0046037aac7c6a50c6a100e3ae86bf24121bac374861105c2100c279558d887213ca963c279258d562e96f8c8eab13139c37755879112223c46988430cd60df2ac2c4d5094d42e635090b8ab070e445b7558183521f3aabfc26307894c9e2599326aafb168464a557ba69e450a933c6af24cd4b362d08c888e871d0c96653258d5639d2329c17923864c9432955798f6e4002a8ac39b07625452abbc0d9202d499e1d59266917b110445e52e38d2218ac97692e32ae555d669c910ca3870bb41d891c2aae71ad425e86d2aae31acc369556f875e2dd2ab6c5a318cd55ae35591faaad318ac5555567a5360522886c2ed221949260849248aacb09e41bb50a18d2a4282a2ec6b5097a5172a9dc75d2a75558e1e583eeaac3130c34a86d8a3531d148a383ed0c3646a429551f18d8247c298bc15b262d554e3a4852b0a5e0f9caa9539383024e4aa45c69f2915557e33f8486aabb1cb41768351043a4b2c1c8951110794f2e39793caa41b4834800555b86aa0d4c85555598f1a09d434b88b2aaaf0f4c2b0852aa5db1cb49764c2f897a130c6174a73872e29caa1bc4dd0b954bee21a853290131aa4273843d086a50dc97d421f9012087aaaac04b028a4372aa9c13301055546396869b0bcd553eaa78b2d07262992aa7c391072e29d2aa6c7410f45552e16e83c2aa63139ca9855498ab21d7482955478d920b02aa2c5070ae6155c2ac87090eba414c29855438c462322aa0c5070ae64bbaa9fc7010b2954f60c09440aa77) (q (ReplayFast.packedGroup 6 0xc0459c869d19f6339c16586730e1a3ff48fd838f074e33c45d58bd7240a09d4884430199ce26b44d7822b0e461c3466c968f05c20c045d5833119961c54386877d0efe05c43274ccb99f6339c1808bab2d1e08ac391870d066233645fd8cf50dce591c21e8ccb0b9a2fa267acd410a3a3512180cd0316f2339c5fe8b3904e20c041c782cb0bb62fd42ec8bf104561c54386821d225e204c42a94012836186c67a4d0399ce0b7466ccce70456334466c4cfb8bb62fd42ec8bf104561c54386861b0c3e33d63be8bfa99cf176c2ef8cf50486339c5bc4cf584561c5433d86850ce61c3416088990efa1bac66c4cf18bb22fc41d58b39043a2eaa180c9ad135e08ac38a87230bb2177c3868cf10efa1dfc668826b0c9a0b84041822902e20cb41808baa99e31c343398ffd17fa176411587230bbe34bc66c82df167208a41cf832d175533662ed8bf50bb22fc4b438bfa99a31c542ec85db0e1a5a143be4cc3ac62266a65fca8315c205ec60c4ab18076177c2ee8097022200ba522d49528a6295251fc22b0e2a19cc386861b137e1df467d497d833a488a44cc5db0bbe098411f482f905e0e841c98c2c905f2ae41ca8a828caf43bc616958317a912ae1218d08848f133c534422b848e353466382470cf6176433985db0cae08ac25586eb19f632c45fc8363046622645198cf0895708ac32b8cbf06961a1439185db05960e14255897d19622fe461487550d760ebc417497d84d22ac40b9836d0e4632fc342838505961c343398ffd048e0d2c33d85d90dd20b84032843920e2431c522895f2d465ab2255c269197e2ac40b982470cf61c8c2ec86730bb61c341b194bf19f61ba4170843920e228fc863422b8cae32fc5588173048e19ec39186730e1a08ac13484ab06c652fc67d86e9137e0b8421c897d010512ae3918cbf0d0a0e1413482cb0e1a19cc7fe8ab102e60d2c2ec8cd109560db46618ca918522f441ca912116d5330e3868673197e3ff455882470cf61ba44df82e100ca10e44be90228457195c3868673197e3ff466382470cf617642ef86eb19f6340c5d0836906c6330c1158bd118520e545198cf48caf50a41b196990bb21c343398cbf1ffa195c34287230bb60e1466c83952cd2308a66ccd2f197f091c6a68cc7197e0ee412396a519b2339e6848ce71a65340e32b8cba99b317642ed8b9d174218745cb4ab1848e1c54386877b1562340a65fc67b0d0a32fa661c67b0d0a1c8c8b68cbf87720b02558c723048e5a9434286730cf61bac1c286e9020a0b7c38687a3137e1c543bd87210bb2176c5588531198633642728d4d2d3a59fca4f80ad099e32fa66cccc72092013c66c4ab1848e19cc33d86e90dd6041416f89bf198e1c842ec85db0bba1c342198ab107de14bc8529049081e3362681ccfb1a9933fe64d861d193d33eea1485d90bb632e4acc8cb0956317642ee8ab099f31a6439893952371331e2ed85df2639195e2ec85db28550fd60c6818f20f5091e2ed82470ef217641fa91770876173432b4a3399525a345e84905aade2ed2255c5d917aa5a6c61643f5848e1de4339870d198e33e41fa836b05c25a9c48243f58e2a19ec34187210bb6012c024804f146612ac2ad89ed07ea27da663c2470cae1de42ed85df04da08fc33991132c52331c67d8cd98bb6012c4d78a3312fa386411989f71a0e33642a08d0299f7091c2ec85dd0c9a195c33d958907de19cc37784ef04da1c848248784998f19ec2ed85df04da08fc34282c08caf19ec32b86850bb6177c136823f0582331c5f485d91936091c30d834b0e4619cc386836307722f247fe838516be0b9c39a8ca321de442a67cc5d90bb633e2663ccc70cad33e621d932a998f176c2ef826d047e19ec34285d90582331c16e95d899cf0a9468749059ffa4a9232bc24706c62414673824706c624142ed85df04da08fc2ec8cf91a1233ec1198657172d33e62ec8bf1048e0d8c4828bab19f6087459c4ce78bb2176c6538bcf2d162d9a663c2470ef2332a32bcb75043a2c8a123c5db0bb2194413696810cae01fcb53836d2b4610f421884150d9a5a842ef823f0d0a1c8cb1c8ccb070a091c43bc4cf16de29a41cd8b46899f5ac461683a31505091e67c8ce71a52349c67a8cff1a4a059407b8045048e018c38d8877091e133c66392991a415ac61cc839715715abe40c829ea9b74814a6d92caad5b267c89089cead570404b54c0150171591e1359646ad3b17642ed969d16c5527e2ec85db293e310ab53c67b0ce60ee437756a58cf619cc86450efa1de5a8e1cf839917695a862ec85db04da5a82690ccbf1a42115c69356a1886e195a661c67b0e4219cc38694c508ea330ab4fc3d30a61527ea4f8c4aad3b2db430f8b66947f28cc30f8a3ea85750ac657569bad362dbc1c88cf4ad3732bc10e8b6ead3317642ed96988c071d4c3015699979a18745e756978d661ad4632569585d20e5418556938bb2176c03d80790ca95a462618b5eac53176c2ee9628a853176ca14862b0c3a32d2a14c5d90bb650a4656568f8bb2177c94f568d843a2daab45c21d19f54486174873504ea0874897912106155a260059288ad0f187ca7856858efe10f482a5683887213e2a77c27129dd5a0621d9646acff2adc555861f155d47d63a494bf23e959f65578ab70c462ad2b3dc0ef02ba06a40fb50c38872) (ReplayFast.packedGroup 6 0xec49c82ed007a00fc3a485f90c36266c39f87891986239c31b88e280e327a44ba873f073201c403a86b7059e5164255c03b21961c641b1874909561b5203ac73f073225d403a8463221901c639f839912ea26a4462807100ea0ebc886884311e21e5439589dd144101d64d286a5134d01c601d874900e201bc03980750d6e0b3c73a90c693531cfc41d87b3221a1e5439589a893d31cfc01d803d007e1a3c257934a93bb00f401f803b0e9217e430d84af0d4a1cfc37c872b2aca32e441f86372176269c4e08a2c9337532c01d497b902a23b43cc495b84e20e5ca2387b722191cfe39f8a4280cb1cfc03249338d16120a48ec2cf27f900ee4cd8933146e256c4f4891d11d6224c39f8a430e6600ec01f8a030b5a27cc81089ad14760d443a894290ecd24764998a370e7e290c4cd87332cca24724adc933146e266c88c8e531422256c39f8a430d26330c4bd86b720064fd44768a29113e1b6436a84c30c3651ec4ee5119998625ec167895a9ca71cfc5218cc312f6266c038806f007200fc03980751ca6277426984470906256c356839f04e2400c9f990c69ca724cc661806f007201cc171895b298e24726c8c69314630ebc900496989fe1652474d2cb043a13dc474493392661cfc03286a9007e25ac4cd8cc300e201bc00c807300ea08ec88c897b1486256c86389dd12d228c2499c99b00e201cc1b6941b00e201bc01c803d00e601d451d89ad12b62474863893306a208746c889dc92ef4fc48004933940600e401f8933295228442d189e892eb330c4bd49698f1209c435d911c855b09e415648fd8e6a47da39fc73f21ce277239fc8fd13361cfc5148039007a256c10e93251b3123f64b48a3b11fa1cfc514806f00e601d4ad192c90cb613ec51b89dd0c564c724b4ca0311fa284401f803b204216844f948fd9ca623f2497c23320c923f639f88fd00e601c40378075218d23f639f8cc300e201bc039807529da25dc47e927f0cb624bc8738968925f330c93f89750c5600e42cc8dd1015a24baa76ca3b24fe28dc9a396590c560e3c4cd94ef12b519be3c5866ea8130e5c10e9579259539d601e803f1cea17e434794089b4b0c146d2500f8e92403aa3dc03d007e51eaa72c4c31fd144761cf869f0ba20874a728ffb200623b440a911d1165539642a88eb2005447622a829e9267165c88e48e7807600f41c788e71265532e01d803d0e920e9480754bf807a00fc35685faa93f1a9cae65495a006347c7fd4e538b32394a687c0431a1d5166aeb88c4a8a71d6431d877aa857067c0ce8d6ea7930b1482b82bea67b0d44173830aa63b00e401f8dd51fba115c7f552b5843a56ea6e3cdb70bc636f23dfc7bf1ff5330e9e492b51b8e2774a158a3b21ce00f48028a290e5a01cc03a865b146e28ec5219429007600f47438f59255623ac449931d1985371e95a8a3700e64f2403a933d0e7e196c51d94291b8e0bf451d807100e626b41b683511f51371e03993c900ea4ad499e873f0cb650ac51d8a290e5a28dc34a8453285201bc01c899b1986237c67e889f2aa2596450884fb0986371c4ad828f0db950ae9e4942b14754cf699e92b5146e4f2451d8a430e5650a48a488eb1126330ca15c7511359330e4cd8749007600fc3b287670ac20d2c298872519854cf695a8a37279228ec521872b285245244758893267950a6038806f007a00fc03980750c3618ac9f190c6a67b4f2451d93cb13594ad695a87490e82266ca148a42a56b4f2401c803f267a2774a5489e914064ad42cb85a314214ad6038803b007e01d42968533223a4ad299ec95b279228ec03880732856290c4d695a313360db41a8933ca857506c5148a032852266c4ad869d279228ec39691d9139a0e64684827511ca221427b88cb123950a69e48a3b283628a4396895b135a0b9c1a89510a83700f401f874528031a942fd53c9940600fc01d902113e64f242d08a10a1b3174486c53cd843a364a9e4c03f007640844f984ff0e76394c3c285970b321c9448e89dd14861a7c9e4888d11de46444cd94bf071e48429e4d53d288256e44e653958e1214c26efc1d31bbd4da638487170a65391e1ce818124a138ee2618f8a9ac7358c723819f1c7539960b18e64a6c303649e693eea6971a64350894ea67b00e401e873f1452247410e8d91815a3642995d205072253b2992c0ad12394c7618287668e7f1cfc99252a581fa532a93ec42b2ac549260c682f9242d490e07f842d093e4cf420752198376055c93e5177a1a207da28ac5150a461c9a884c4d3244943d61e483f680bb4a1c3ed87fb00b943be59587db2d1202c2866c0ef250e48646a0507b883a42a270cc12f0fb64da26a6c19f21e935163dc8b2b1a83067c9b04d338216490a697c26d215934a639a94e49a4f109426490cd0ad534960de934a9a431a44a2c4d1d82aa4922687c1552b5534261cc87949a0f1cc4b114d038096013c2ad481f8552207a67dccf9141133d60b884390b251c36339870d0f4133c60818475017d2ac60248ab08113022407880ae94b30a3c52c4ce78ff61f6c9e44cd9893e1552665c1e3231128fe04791429133187c30e8cb88957186c3be430180920134164422b845634741808d330672176c2ef8899095526be36a90672c8122661158a3f1a9a19ec34285d90bb6226416082dd19a21942180c5d917e2))))) (q (q (q (ReplayFast.packedGroup 6 0x190ca958bf720e216449ed44a58c8612924aac6a509ba43f4889864525ba41c248cc031006e485234dca2f0bd61a6c520491786d60da481585ce8d3700d401b8cf88bd700c401a8037122e44fc50f85eb13b2166c9339079132a0e3c1d389551ff6271c34e88a504ea5aba2f5c91713fe44fc50f869b268e595cb2c838f123217ac4aa4917922e264c89f89fa9327245c4c985d30b3249fc82d93472cae4634347838f1376253450c891504ea1acc33749d584ea232a4c9d153227e275248bd153122e1a6c34e893e922f00c401b8e47122e251490a886510aa49fcb2c8992922f391c0199347071e0eac1d393df0bd6262c4db927f05d2245c4fe45eb806a00dc80d88551bce17ac3f78982a7bf178493f89009c8f454c48689d1127e4d1c01983ab074e261c72389b0914300d40198931129a24ec39a82e91142379a48bc61d1a51240601989171212240448a861d05d234a24c9cde7132617a601a80370c3a17a2916c4c308b5379e01a80370e6a17aa3f7c6f90dee00c40198181036a379c3f74d1f8d32448c68f922ca7b70dac3c153b9806200dc34f9214a45b00d401b87310bd525ee4bd829ea3f34f840b5836d23f20532861c33d2459006600c90c287eb00641fa464f8032193a9c2c01927091bce00c86f2a7630064aa953ad803256828f8c01923e14ea600c94cea74b0064aaa539f80324ea29cbc0192a4d102600c84088e8f00643a3502b803240aa86ec01921b94dfe00c93aca6e700649dc41978032065a9aec019272d33ce00c8cf2a36f00648db51b5803246d2809c0192025143e00c850e8a1b0064286514b8032452a4f1c01913c5234600c88d0a0e3006483848e180322382847c019211d41fe00c907e8abb00642ae503f803240fa81bc019206d00be00c802e81070064041534b8f22065299dd6390f05114604f8450a65b1c8438b871d0e1e541a85fc019087242fa85ad0b503b6072474d413b82b204ea401c4251005330e3508cc2a1df03bc8775219821a4862723c7351c8d4cae13a9408a3eb0bc48fa53258f12580a842c78921094c76392941ca5eb1a44a2d4cf78b6e33da972c78b26e54b663999510a56f1cd4adf518b8e62462a694c69d1a5144de3609136a37b1e448de52a584ea4caa890c391224134263508d08820f0b6c083525f8e665992928c6c92c01487639595eca4070ebca8250c78722431a4eec0ff13b943d620b90f48143113c0504065885e0192900c2b9254947de07395cea3831d248e051bb8e9246ea196c74906590cce3a48332865f1d24197455b8a0e156a8cac741232947563c6944aa3871e249d2518b8f1247528a7c67f2a1d44de223949aa23b00b4a1242818502509a88cc72f28bd442e3ae92f48ca70e5c32950fb8f12522a869c7352215432e39692e4a18f1cd492850238f1652227b6c72f25b13c8639792029ceb1cb495b4e5388764e7a710c03725a5144e38785129c271a54a3a4e0da62a16f486a8a029bcb07740aa81090a8a1f4c99641e19bca3c7c0f08e009bcb07340e58e249b370e8c1cf8a769a8b0e6c8e14d41837a379269cc5070aee26a2699cd8b1e52115c790455b809e012c2bb875b0ab5342e0b281630ed1331e269914f09524f7c93b4cc384ea0e64b1e43318e920cc20c4c08d01d207043ec87db0f9a1fb43fd92390312168c5014bcba1a615aa521c019204528ee89b80e101ba13e427980990d864ec251bc48b296e168c57f4837803220da3d7c0450f5e08d2516c0311a8928a60dd813c9443057c0d48ce7022921766d58dd50ec6373a3e9c7d310ba031400683f6943705ac66381eb029128461e4841707b1280e0e581f893e700c407387b093d34dfc91f852c93bb127c06e49cd81de03dc6e449c98f3e44ea4e2c5070eb6342a4dec79105e24bfa4d9c07b00f219624d6c0d90d92462a2afc0190d921d7420586192aee592c11c908f0a1a051c2af49a98e7614ba4d3c0ef1a81269601980311abd2686124842502ce03e4294499b85520a9c7b649759c2638341528e2092cf1d6c39d967092af1a5c13882cf0531253e1c8827505d2087439a869d11da23ac4728cfd102a209427b8ffb0532583c14f969506220df421182550346057c699494185ce0d4447e493d9ce206a46da4939804e00ac0cc490b81fe497a47dc0970331035e01a921c8073067c01c40a1850a035c05048e7898612e4606473f8e6e186c30e877b0eb23092330cf8f2876374a255c8411086223447885950cc21e6203ac283058101ce00c8083032e09ac3be40718d4a190c9ed406f8032012c87d40658a9a1f7c0158410807f0cec99d403da8760f0201cc03101de4d7200cc9ad00721cfc01e8399003100f600c803911f61cfa00cc03900321cfc89188e509ee44344ba403b93822f2c88640399336273200cc99b00761d24661806f0072006401e803f00e601944b389bd095e52fc2fc86a5047626844d9893d05c627141678071139218dc4858c25015a08cc6cd40719336330c0328967007e00ec4de893d007a12bc35289c5059e1adc3a485f90c361cfc395907280cb25d439f803b007a00fc4f48071095e253c1cc89a5221a20fc421889f11e201d4510806514361adc16784aa80eb4d0c39f407192ea1cfc01d874900e2253ca5f8939128201d44ab88e711f70e6c47d48e7a21a238e69c8ff680eb) (ReplayFast.packedGroup 6 0x1dea415c2fd22de087439a90210a6205343bc8e9d0c260e74535889d155d209e1d387371ffa19e41c282f90e4a0e249888671104e063c41582c10592012401783bf11f245bc1efc3df0b1614c2415c3a70e6e3ff433c83850e320134415825f1fe520ae1d388a111f20f02413c7371ffa19e433889850326025c16282c905b223e4450823e84bf097c130877c8fef0e9c30f873721d2310c97c8ca916c628ac6448ffd0d1e0bf4115934719362aac26180ad290621ac40c85a12a3631d45cb875b0a0e43842bb8967213e0dac81d8531086e23dc697461f874e263c30f8c8919262a7c1ce882b2a9a324230fc98f1146187c65683510ea21cbc1d38aab073a1d043fb87a319511fde34b83a7268e4bac64d8c43098602b44b89483172e2194435909f11261fdc0bb87690b7606ca30fc8a3131e0bf41d3821d268e4bac3a087a30c3e312c55b931125d208b46c9461f85ce0d4430f8c9f12f62a9230fc75106a208741738e7518922ad42d0839d256e31e44a0861b0c3e209c65888672412405463348a397e2263c1d3869d2cae2fec5f492eb0e822f743d18a7908862fe4056862b09864814451845e931f2db44c7965716bd263e59c8b5916c60e9c4c68b6b0d2218ac9fb88df113e51749758b4d1696130c36986dd0b4a1adc1658ac720d22c8a4c6c3a72a99262e2d28ac6930f1e2c83149838d2e1e2c13886b7059e1b6446288872a7e22da415c62b240a2294415894117cd25ee31592b692e309c446749538d5e36d49f28fba87b3290c870401380260f624a6c07f2389251634a84c32ae124fe36181fa92774bec29749378b42324a09dc33b03fe434409d493181e64de248cc5d90e721c9a48ac7372021244e1d291f49223071419d8140921f039ca3f91f6921b0ef4484c2630659241e216849f27690dfe176818106fd24060c091be912f409439b878f06c61cf482f85110a3a225c39348f985b6290c1df48f79ffa1abc812878f0e4e4654013802b005a02f417d909f261a041c83e48a18eb219044b1489786560bccb1c4835a5f21a9c3ac863b1d960ee482f4829a05220d4a264823888641648a448178d821a9c374480f819e07b23f9c6a70ddd1fc62708e048fdf1d0429847ed894e10ec95145eb887613ea22dc0ad10ce2054906845a8b232d3c13a92e720b630d46398c6f094b1a8c05681812b6a0df21adc6a3102a219c056901886270b3ca1a4309815a520a0dbc78b2b51062e22483d080b704d4014822680b300b42ae83d080070cf490c4001945e0a6c184838f0bd60e9452080350066347c00086a111f224c4399893705ce5272000c36f006a00dc01984a50b2200044c689491226274c399901b2bce268a000c0350066266439980010f2a23ac412890705ce0c42000c7330006000402c805b006200d401b8033232223b447588ef10ce20943fa8311062606dc0da82e706b607c441887ed031648544ed45918b2228d2252c031006a00cc366879911da23bc40a87f5094a1fc43f7894d122a263c4ab81b50e6652744b8817705ca485a3f8c79911de1fd44768815006200d4019893f130e243414f87330fe252723f7c7f30d5a1fbc30d91468fe700c401a8033131a25244898733200623b447588ef102a20943fa829f06221fc60da826f05ca05dc1c647ef8d6608ac01a879911da23bc40a889f0fea55cc36987ef11f2243c4ab8447237a29aa3f7c031006616f40db45eb8bd628ba34dc031006653822f5c309071e29044ac85eb04ea272a2f5c6a1006200d44bd4591a58a289a252c031006a00dc34f879911da219c40a84610cda0a7c4a4869b12a511766e18d9f0bfe3742184c38f006200d401983ab074e4b9c184949f2b9a463434788a11202117413a829f1026205c42a87f510d206d40c08591094a27422c8c037131a3fec50444a58d36129222ec9b11372270c22e89ba86131cdc3c7838f006e08ac01a80330f3e16444db89b11212260c49d89b9203620942d089b50eb6141c870872706960b941844591806200dc01985eb0b22262c4c3893103021a8c0da87f3242917ae0188035006e244448688f908861a8c13a829f210611822c8c2e9006200d401985eb0b2225122f5c031006a00dc01985eb0fe2406c0da818113a117ae13a82e9006200d401b803310aa20947fd831106121fbc1a589f913a227ec870900113de205c43485a70d36116c4f285eb0949117622e88a30d3700c401b922c8bd712cc32188968bd31d6c2be91328b2306043f79478894b00c401b89d713fa1a8c90a445d8d2217a214dca2f0bd60a6c520430fa2f226542e6429b94721a6c51780370536289c47b8739061e192c22e89f10afa1d6c8f7877f1332264c2e6836b13ce26ac81582e713b612944148e1288bb11742c889e688bb1ce418785870d26186c32488f70d6611748bc85cd10d2290c25988cd0dae1f0e16583c28b2316b4500430f8ba626ac3aa8b6113e20c3c2c38782861f1e2401a803306960d8c4cc873305ce0c3c41187c309fe2802252c03500660d2c1b189990e660c3a22ed09b140224644ed429b945e174c3c48031006a00dc51388f7146a190c35284a5137e16444ac89e712f2276c35082710882535c40788610536500c22e499589b2290a4c9c7390afa1d6c3bd877f0c92192c1b5899322f240da4c9c57d27aa45e403745918e72)) (q (ReplayFast.packedGroup 6 0x39ec2f092db1e9e3e846df8305131706a453b42cda96e262ca6d898f0599262ea5b898b059922ee5a98b1f24062cca16bc015064e0662166cb5929b62f0a159d2f92b46527c4e3864322b222ec4cc82b312be0b3416b927f2262439245dc6430d824db41dc85190f0522462ce949e85af190c8ac83d300e20854a4f92f9071e0b5c5d492cb107e0d6c2ce8bd885af09d4321915907a601c410a92f9071e0bb41bb883f06b6439c61c42b39332257c97c838f2b460b5c4488b2716660acc45d489193320b5c13c82cd12be4be41c7818106f60acc59c42d7938e0b343538643137e26644af95a316362c7458f9393056726644e386430d4e26fc159827916450ace41f90bb103a271c32186a7137e26644af876125f220d4000838f2b461b345978b6712ba2c8c3aa86bb0466480c15689c1056618141a6834f01d6107416b42cd94d21a9c4e38643137e4be44cc92c712be0e3cad182cd06ee4b2c1768a6c859b271c32186a7137e26643b092f9106a00041c795a30d9a20fc85d8a79155e247c5358a770eaa1aec1199203055a0b344e08605069a0d3c20e8890938f2aac5b1899912be322448088410fea20fc43392f9071e527c35389c720b6326a4e3c9c30b3a310a4e1c0ad0d4656ca4ddc2750d4619ba4dcc9b90bc63e624dcce79060a3e7a4dbc6f10dd61b04ac649b59e6e3bfc7b78f691cb6381c12985e308460574020889093334be41d3899924fe259c60f899d933a30624ccd2f9074e568c4cc89b197ae0b9c5da4999a5f20e9c1c795a324fe2d1c5da8c1f133230624cacc190b4630424afd2f9074e1a9c4ca895f137e26ae5a389a396720ebc5914995a4fe4be41d3838f2b46265460f8bb517ae3064173899912ce26762d08c129333186c3218c2321a60d2c2d090e118252656873927f106a26546418c39153e281c5f38653075e2bfc5c686c32a720b7432681fb14860f0a4cac27521ce49fc97c83a7071e568c3538835132a2f745f48bab14f22fd422186a305d206042e9866f0b424ffc35886b90b222de45f085070eb6259c2bb82dd29c63364a7e4995875e26544b389bf170e16845c74995875e09d430d8643132a24145358b81172e087490291072001265632683b10d860b74a7194fd01fe241c27989c501b22bec2d08b0692bf49fc32692f9074e20d44af8b5f168e2ce45ac83b1075e16845638b23169e438436182dd03f6290a4c1c75d0bb6482c179919692f7139c8b148f784564eaa452c3a7077d228eb288e6a9137166480e486389de13b452187830dce0f0a413c22b0e4d206664d861b0fef022c60f8b5f04ea0ba41c8869d043a4814694889b114a13dc40c837d053e068c55247c18116307c1c882750d66174c34b8aa50cde320a29dc61d24090e263a788ab112647f4300853b0ec9097e1ce8b4681175034045825f175509fe114835f2afd022eb2b808a840b06ac6c6408b84be0e9c3e088f70fee50345e18bc9088626345e884c3040a1c640458a76840b45b41c38b75165e05dc4c1408b8b422efc28384c30d2a110c3c58999133a267c42a931106de209c1c48177031e00bc1e3808b179e10241028b75223a1adc1e983e51a422f32102c99f0abe571a045c69508861e2c2e986b30c461b4c46388c51156221c43188b729ea5204a20845f01160814282827e904f09bc340828305122cbc5ba939f059e1adc5e794730db11fde229882723b20bc4ad195f1122a05dc5b68c93114632e43fb8ba2904f097c1d38bc317922f4c22192f90e6e2f445978ffd098619e41c48177104e260c5ba48f7a81a0e9c12f92eb1771215617c818d070d1f0647b897b074e40944ca91d905e2568c8ff92210d1e05dcae189a30ea221543e08c8316b232446448b8d153e02b4261862b059e37246ea93eb1b4521566218c4917022d2c3158855118e0c4a3e0c78b05e2110c4d58c9f19362e3c5af862b0ba21adc13888550f8126ae22185a5162a2b1c56484c31305268e649965d1941265612f8ad104be2f0c2d28bc892f7097c1d3876127364f9c4bd8bc31792263e2d28ad092f70e9c81282f106c6402c28e933b065925c62d08afa90ab1cb442a88930bce1d9c10a834b065923de1d392ea84bf0e9c812825e9147328465c84c3189522765fc8bdd09862fa230fd28100da187a435caa5156a130c544482b96d65a445a547f78886260a30fc94d19e64a041f59158891339240d68d6487bf0d443a8876886071a5426186dc84bf1fdc30f83a70e6e097c59c821d21d22f7417e9311045a29e49748d9284bf1fdc1d3861f0e6e3ff433c867121d24be417e82e7268e0c0c4af8b6b16962d7c2619311070a0e2441387190e4a0be4591825f077e45bc244818f005e0f7c521930d078220ac5b39055046618747b9482ba32e184c93e92650a6112261a587250e322dac115878f158e41f41d990bd16ce2284309926523290c0e3fb821d0c3e0e9c39b90e925f20bf498892e9045a0c0c55a8d9318910c0e30f8737074e3ff433c9311070a1c6417e882704be0be4392822d0fee19c43d28489004e0efc1b5882b199a0c0c21b877a84bf097c11d448985fa0e9c988822d0fee0874244804b12420e7474e448985fa187c41383a70e6e3ff433c838505f21c9438c9311045a1fdc33890e90f4a4be401783bf05fa0dac1b4916f07be20ac93e85190912) (ReplayFast.packedGroup 6 0xdc441590c088ab0e441cb8a7686e31cdc874803d0f4a00044158fd50a321dec3ac8f2b14c606b46e4430180023d647f58dd5052620aa15cc3c10e6e3ff409688a500c623cc16d82d906020004aa783710f1a0b2c4c490e9007a1a3c81284b3129a4a0421c843313ae1c5c3ac82b91eb23ccc6ea8fdd0dba06b414988c31696298c22a939c857319041b9861d057237047a88f23052606b453142b98bc60ae2320cb63072229ca15cc6531db1018e09683c113121cdc874803d00023d246da8fc3006a094c320928109e2274421c842d0866105424582a31f7a3edc7da80471e2a03bc0b2926b00c61f4442f92472692387c15c8f668c8304b47e1873721d200f46da89891e9240943d280011f76239c7da85190ef619043ac8bc5193a187464d48e788ae178c62146418e6e3ff44e487a4825b22941b783c10e6e3ff4338902521d20004135812d250219543ac948511f20efc93288f322761e6a096c73721d200f403f843d087610c421b86410e2e239c7dd8db51f6a3edc7de80f308ae04b2473c8a50e6e239c329d03d0a61190600083c1138e10dc320843b087a09ac30d88a506de1cdc7fe86790ce619c43c7865311ce51840128097047e0b22473c37313121cdc874803d11ce35fc7758eed0526115c5a54653914a0dbc1e082cb0e6e43a401e913b1f7636d47da84570ca5239e7a483731db122961e087371ffa19e48128001136e0c0447383850e321c9417c88f9114a45bc4b1926513b310dc29849d78bd642fc3bd48e7878226dc16c87371ffa0c048128001077e0d2c1b588e7217e270a473c9890e6e43a401e88e71b923d4c7dd8f2b035a0a4c52d48e7878226dc16d87371ffa0efc1b582d921d219c433b800111ce275c9c284a693af00041df834b204a270a4dbc73721d2409401e89890116274c6058c23136e2d1a4e9c905174d271e03d89c693a34c3494089c781020b8a4e1cc29176a308c5a389b115061cfc95b49bba1c626e63ad95d0936f4f3454148e791ce301c60d48e791ce301425e8bfe936b3b6c77686d11de9267e98684fa933312b4258930d29cd23ce4d1836f11e5263e06c805691e723cc1cb890514d9262e0cc9306931340944c0822f06d255fa4c0c363077d25c625390e292c30e5c4dd495f811630a22d4c95f0b521694637495f92e22bfa4a5c6770ce21604b3390e292871d6c4a149478b7a16ec7f34943a9621dea49fc5bd1d850c0633c8671060123ce1c889a2917700dc01a80311b2d1e6e60f8be9075e2e3a329d0250e6e43a45a58bb7180a4a9461d43438eb2176c3c7918d0c6e469428b915885672d2c329808b0686302c17e86c505661d6439b82e907224b2c27b879b18850d0e45d82e9068522ee0458c0a8687311c0008c49169630f432986970be630d43ad834317b9224630e94da8be7168461c434384564b2c41e882d09ee0e4417e873722d6310c35590250be6082c4f0875506960ee4521920306862e0411894bc8417463435587370f1e1dfc82f85110a3248d4a48820b0bf51e6e34e916a85671d641594653987a30cc2d18c38859b0bf439b86c70eb245ac62182b38c6e569a000d2f92b460e3c4af899905662244000865317720b345a546538f3649fc00087370ca61dfc3ad95a3106b2f243fbcbbf0b422f0a329c79b24fe266497c838f2b461a9c41a834b179e2f2432989bf1756480c5ba4653a5f20ee41b5834b0fee1e6c4cc838f2b4620d45d5899f14ee194c901864f15a224fc5ba47f78f36568c597479ba5f20e3c4af899905660004166927f0d4e20d4479879b0fee259c870864d06960ee45218b5f102e22ec361967329c5205e2d18b4c8fef1e6c93f90e28f370acc000927f13324be41c7895f059a23cc353879b0f06438430d87f68f371e6c40b48f39296251c2ad85a11285205e1dc88ad14851fde97c838f12be26641598001059a49fc5ac87f70f7f16845a742cd85d2536c965861b107e20f43c18cfd104a0d2c3df421b8fea270a000c21b0eda193441a92f90d4e568ca4f895f0566224400088170e6e0f0c16e82e1059a508ca5a907520e118860b681e4859b086c30d8817056626644af95a3059a15f42d9421b8d4e527c448821b05661784ad182df045e20d497c943b12be000428c851d1e9e18844dc89811316371a10dc83525f21a9cad1949f12be0acc448800120be1d6c40b86f10b86438a000c5e10a3214743b080010d9a0da492783b9045e26fc37891cb27ca170c4db80e501fe26d447986211302086c4b085e31efa36dc0d48a5892c336f47c0828f12c1260678e85e31e2d188673c85e31ce5086e10e821b008a05744b085e31efa36dc81c81a90c42298a4b0cdbd1f02388c0d48a5691e701147a68efb1cae3cf47a58e030846095c0ae82a722c9205ead186a725f21b0440b924f2191205e35392f911221b04a62949f0566178428c95a30a3a257c3b088350002263c4df86eb20be40bc16f875b045e205c47f89b91e9a3cdc7a08e571e9636542118259008a058c49a80ef11e642ac19e81b9239a3a7a49ac1a91b4a365247fcf071df60c1472448178d821a9c4c786eb05be205c270879b1312263c36086a70dd6205c27089bf0f36568c4cc858d05be0b2c83888ff126a26044ad896093132244ad189890b1a020a4c7c2b32b461a9c44886c1298a527c28e895f1e3e))) (q (q (ReplayFast.packedGroup 6 0xe9c39a8819903226c41768baa90330ba44d847358696186c03183ab074e0e3c39a87ed21a63224320c14900c60eac32085a118e91fb61c78a77176a09d45e1818106fa2104446953d17711cd603183ab16c62cbc0a48063074e2d2c39a88190fda2cfc42fcb3d0b422cea40ccb33166a168459847ed96ce1e348ef88890fda2d642d0953d14b91fb652f953d16a1145e39b85990b0e4b5a166d0e700c60eac1d380010e6e1e3c15992d10a2600ac16685170b32161caf4852f0eb218c409a42cd8ede0b32325c3af17b9156e2ad8b868b23018c1d5885e8a2f018c87382b3086e0f3493e83ab0292000444d90e32aee1fb433886c50b22206441a42b3856610dc873814900c60eac1d380010e6e1e3c355918d068644fc32585190a4a25cc28b87c1113626ec0ba894b0bd6019c48c85918292018c1d583a7071e000441a899d0b2229ac53c8aaf14d22ad416782ac8b23439c0a48063071e000417486530b42164228bc22b0ede145c44d88e903d1252e0a593ac9287068c0cf8e48923310dc0ba83008f83439c89f8c3d0686018c1d5800117922d7c64e87c1193d240607e808291f339a47288e431ade397471b819f000523a608f88f8914758cc0cc471b815a2b02159c0630756439c0a483a700021cdc3c782b30e3644fc44dc5a911232c1c63985af19051cfe7868fa50b7e3e8a159c0630756439c0a483a700021cdc3c782b30e3644fc871471ba5a2144c01582cd029a1d6431842b3a1ce018c1d583a70e6e1e3c15987590686144c16642b38f1e1cdc0a4822b0566439c00089730e3601f403b889b129a12a406c95f48e37052403183ab009610dc8738737029a00ac014811707de1aac32594cd019e07aa2adc5a117190ace1b5876f2539052603183ab074e1cdc3c7875b0566114c0a4855b0a0e259c870836906d61a6c8108437215a0b341a1891907ca26e40a382fb004a06644e281eb019e103a34dc75b00a65742166d2d10456443a159d0e715121a6c873889b05662d2c0a4875b00c60eac1d3838f00021e3c2ad896721c20dac1dc8c0b187a30e46248bdd04560ba413a81810d2e22bc1d7811309ee2e0481082cd1a5e168c0fd86c9186505263ad80010e6e1e3c2ad896721c246141b58a432d260524ae846cf81fa0f0a34dc0630756439c5dc468f9116223c43388151086117ca2386cf23a912462d28a9e877b013413080828603452c1e14217857e286c0f240638e6e40947fe8001114624040318217268e0c0463f8c8509862a641ce80ad12a50c0610b890100c6228c1de8301007a1cdc7fe8679204a1e94000849126561a3c39f8c148d1f4a3c1c5822d0e320be44a5851d25a9124610b890100c600f439b8ffd0d1e000454e84911122250c3ac8a9a8923022c53d421796b2018e045902511d2308c47480631146110c48083bd007a1cdc7fe868f204a0004174839104ea4b2c41f884110ce20543fa8aab015a06048d890012b96086ca23845f19be1a6c99481b502ba085c07c84910d9e287438d48e980c61e2c48088a3007a1cdc7fe868f12b60ba4965932b11d220f43a5875b21b213fc54a495b9506018c48083bd060200044af873f873a0874812873f1f864b6c7a4473f8e6e3ff433890250f4a186c39f861d0a3a30944a58759208a184a031cb47077a0c0401e806314d2060476f490186022cbc1808bc311460ef4180803d0e6e3ff43478001268e022c4ad8bc914ee130c22180ad08be218427b89011769256e5d98a752a9e0604772494b873a087472a8ed5033a3be2479c22f25b60da43c148a3a68e0c0401e873721d2217e1598bb8877b4d1c42f83bd060215dc41a485f8e6e3ff4338885f077a43a4a05803d0cee00044b893471296256c2bb90e5114623cc1e08197077d25c639b90e9007a4d1c159495b96a22a5c1ce80ad1b59250e17488e9872223a242fc08b0e6e43a42db83bd1ffa19dc3388001032a24e42c6858b0aee33dc451885e922b047c39388f9a342066242fc99f1332129c06783c126b201ca22ac61b12cd0ef61de87371ffa1154451830f10bd23ce4cc80fd0781239e3ad840b080245fa42fc301077a40ec22a88e70966217c1a5873721d20c0401e8ffd0d1e4094000808b138629a45af8b2f16962d649c984430b4220fc5a78867259e408242fc7371ffa115445183bd061e217c1e048e78e6e3ff433b8671204a43a425384ad24fa025c2988725122a4d4a452c4df09b2020a451c6770ce2012402784b0912f49f44e2485f8e6e3ff4338836b06d20d2c18086790cee19cc81290e900021e3c1658999009203f490082e301064fbc0a489430b52022c5e48c1f2242326a22ad34708a9194e5c68c9118722d645f382cf12b512262448d851e1e06bc7244489914606ac244445580021cdc87484f1204a0c0401e90e30eb61dec22a864190322f2222ac9471e3d0ef600087370efe1d643c183bd06024094318903d274627621dec001204a1e0c39b877f0eb241541de4371898612dc547430186c61cdc3d28ffd0ce6225c38c832f0a3a1e0c3ac902500024b041338655087658e4870802d26ee596433b867112e10ae65508a8709722a3201ec7371ffa19cc3d28989007a0d8c9608896825b1edc457403da68e00f2031d59314d100f64c4873721d200f48128001114a04b4031954f0c820ae4180861d08aa) (ReplayFast.packedGroup 6 0x7f416d943b05320dcc1aa80ab062e3d4c1498dc88157568c55a8751060602aa1aac921133213c427d842d26fe55da055c6a31236247c5358999037202ac30f835486070b2c2b4862d0606231c4628893110e1d9437b9441153d0d563968f091bf2361c1a983552bc11cb6aad8e171b4e47dc14987cd1e861fe418f967b1cc5187e1658ab52402036454886b52142110446190891a320ce468240ab8156369c6c3833901d236749008d548533568c4358ab5156e2a9448d891f0e4a1c8c38c871f0532186c316862b2cfa1e0455586c70c260c5c30f92011e221dac0748e1c85330b2c3518275060623144088299042a1cb23b5cf112ab63e52396cfbb1ca63f0a0fed5a3156a2adc49087250e461c6438f8711077649a41a58319062e0d843c081fd118e224c3b3876b0e5a158455585310d5641b4a0a83e5215a1b1c065937283fb568c55a8aa513320bd417887230e3e55cc4a286d315222abc35880d9131e07f4a79899d829a07923c0c61b0c565722195c275151229e401e8ab70ea226641d78a6b06ea06e439591cf073223b44758815113e224c19583c088c7469cb3f432b8d462adc552891b123e0b2c16e829d156a02ac1818f150c5a18bc68590aa807b29e41d78a6b06ea2a9417887190e2200f41b18ab907760b2c16d82d905ba2ad4534869304ea133c2318a8910d61e644768815113e0a6418186d9042a186c359832b0f022abc0b89385234d118e53c803d05e20ebc5358363077629a4267827515720b7455a869305960b94231817705ea2484179907f007a0bc453484cf15720b7455a869305960d8c38c8711153e1e644768815053a0a640518215065640140998aab229625c41f3858b15221e04050843111c70164017446384ea20e41be8731107e521c555437594f2267c4c08ab72cb22ae43958751075e29ac4ce8ab50d260bc439282e508c62a4435a88e31512165c54f844506ea29a413a84cf10710dd6395837306ea42143ca8aab11d6224c8d448e394f20ebc535899d156a118c54886b5133e260455b965915721a4c471837306ea3fdc54f88ed1a5a06da471cab905e20b945348275099e238c1be446394f226641d78a6b133a2ad4b2c8ab90d26504c0bb8a6904ea0bc41728ab9099e118a4cfca7913320ebc535899d156a0b941c783ab14d22ae434b8275133e2a44a09817708c7118c1be499f94f229a413a8999075e29ac4ce8ab50d2e0eac55c831b071e248417982f505ca1c443cc88ed11ca219c44f84f706fa05dc4cf8a89153e16b4a578971152a2abc555951f2751267e35a86970972110470986d32bfa0f4c30d85f915552676aa58315210126664688a5513170ec453c48d185e22a0a431c86309da13bc4688a4305be0f0a4c4c57d0b9925c622286b52109257e3a494c092b7141c2ba85308033012400c43f98792212c428927307f1252e2199280927f0824113416182c205940b38e44858b025c04e82c4927710a40b285bb0a5124662f793b72699233e23893e49143040c21993749113114c866485f81fe01240b988368f8317bc8224737821245c2329c7892551164636394328a2f2fe41a88cb88a2701f4a8543438b5a3042166ce3d1d9a06a46bc4063875e29e2000c0630756439c000913f0b32161c28b82cd0a261e0c4d4916f0b9e00ac5564327826e285c0dd81c31bdd0ace77685bd1da5085e49f8e9a8293060456d40018292000444d4113948a2b82000c2b321ce018c1d3800111121b2406c82170eb20d0c089832722e607ec180c08109f5085e06c86c900c60e9c39b878f0b22176c4509485042e44a418042178772085c02b94a48b2303643648063074e044c193905f06d245ca1a1c2b306862222193c3b905b20b6c3c1858d0b160c9c8a5801513150d0e06c86c90292018c254909d0d16113492882c5208e0ee482f87830b164d62159c2b30b221f02159c7c10292018c1d382b31346217a159c8cf0f82439c0a48063074e0acc60185a118010ace46790e700c60eac1d389d30566018c1d380010ca62dec4af8a8318461e2c22186b727f50ace03183ab074e1cdc355918d06860acc089900d0a321dec3c18369044e0094014819927c207a2467c7c121ce052403183a70002156c1d788cf0ca523a603f81351275233e2d08be29113052487147c180c60e9c3cd90e70f8230f2159c7370d5617ec159906c8f83018c1d583a70f82326c5e48c1f154a4cac5af481984e2130c46746538ca630622c8d0e70292018c1d583a7071e00042c887bf106a2674965883f1082219c40c86538ca62a7a40cc5a104362a5239ac0d921c51c86b0b8c908c830534140c22b2535082e9d185308227044c03183ab059a145c0a483a700021cdc1e1820b0e2e1db4298852b00a61e7c1409491004a00a40cc86408503014c318903d0c81082e1358cd10416461c32a411380c60eac16687370f1e0dac3b78779050214c4115811285031de43b7806306d60da41d582cd0a2e05241d3878f0e4a1c8428591f9022614b43cf8281292200949a9864183d2226a140c2cd00c60eac3b784fd0772145c873873511420a0432081490fdb2d7c3dfc7bf16b1190630d88190ef20d2c03183ab074e0e3c00087ed21a6270c32086531531206603183ab074e2062140c7250d8e0a04a42855d0196290a39ac2cd00c60eac27e851721ce)) (q (ReplayFast.packedGroup 6 0x26a43934b1b84562c6a5ecc62b14a12a762239154951f2a7454749338cf224ca59ec2f12b852cee59d8b3d1b66067c7714b3d83422cf2560c1950ed5076e56081da93e727cc5ec8d69033e38fa5ecc19d035235ea4f9cecf1b0e068c4f94ac5958a3762339c6730d0611fa5ebc6730d06121a18dd07f0636238a5e2c85502992486988885512412ede1558f5a974f4dcc1974ac3a62200ba52bca57158612e45764b8383520ae25a9c2f306612c761938e8e883310642138f868bbf257c2ef486ba1fe39040cf8d6c8f0305cc1b6476b90d61dac3c08d751c712c360409282912b2b5c50f8693112a1e62580d5ef1601145658e8a7a863b145418e8b0c96a309ac3964b3d835a35f259dcf131b16069c768499b933625d259aca470986292a598cc2f18ae30bc25c8c3a95533cbc6e881ad1f7d2a9e736819d1dc12a165538a851c9d2a9e73781ad035635b2542ce971b1528663158623187d0dc63668aa682b328640ac42b98d9a0ae41b884bd15092a9e5538aa8963b07c450f4b1ba4c21202588c19d16112c360b89168958b06a46ac46c7a6ce07b2070c275265103762e885d3194d026e2ed807904c2037407086c7013525c613a839912e12afe55f8395158920464088ca0961327fc573d051250d2b8e0b6936695b71a4c9788ad495af32ac6598ca495ab1cccb20483382c620ca569c047008a01047044acb810208ba55ec43d214d296601980370062359a2efc22724aa177a079c0f31579056652c8e3302b23912561ca5715cd2b060e681c71d7503ce07a80f2957b03cc07c80f11b0d2a8601980350062358254ec61d0c562fca54dd0ef0ff5076e6ff81db1d3129ee53d8b0d0c462c220edc1db1e392a665658ad715a62af456a861d25492a1e5438f9b1d6e0cf47b54a8f97de2facaf78bec950f2a1c75683391d492a1e19d83411ebd187e19d83411ec1077630f81dc94f718ac58844c78cf25862260c4c709822b9a53ac20f005d29b632c865104ce3c62517c04314d9289e07a8a2687b70f6c5134a1982ba28ba4cfc15729a607da2f1c10b1a290f6e07c8a18816b108c2f183db0169240e04381c3022a267c3fd82cf120527ce725851d1e511f2604380310f7a27cc3e482cf015d177e2ef8726909300d42f18423109129ce18290c293e727cc3e6924694db011c0228ea284bb013412e808287b70f6c3e44851a16a389478f81c31d790f6e42883da86bb09641ae4a6382c2399250fca1f19412976043931494b3057c0ae81551d25240607b8f8a8e5b0124480461f8c3e1cb40e481c51bb929065208feb083a3f7a520c42708323f8a079c0f301de03dc6d040f39b0203cc7814a35a11e405a36ec6dd1be6039c6c040ed946a03b45204a57898612f457140ed81e603b46a84a419b0e039c6fc4a3581de03dc0748d54945f058c0ab8e349457012407d8082944f48ec91b8e10943f188c64b4a1d82ba386250dc26304d20cc24d7c6930db2231441d87b3224659045b1872b1986308236ec0ef01d2354a36dc43d0b25197636e865d0db51216349872b135d10de21b83cb24fa18dc20742c38cea1a1c2424285a2461cc491e409b850a026c1614a1981d637e2215c04f0856020a0e9c10d03a64c8a504c1c31d1927fe0ae81f693fb18ac30e8b64816b0a3c05a49fb81d603c46a8413f821204fa0b5c16b26cd27e674389d11d9127c60ae95af2cf527be023907a86bb10a41ae49e58552267a4f0c10309f5276635495c493af1ce480649d3838e27462c98537117248ac92b49c9885e15344e1c16d0b2524361af890c93771c74389843d086215524dbc5a52c2526c669f85bd19dd26a6339868309050c7e3a4831f0e4d17fe2ff8a2e93473d8c1248f78933f07dc86a80c2933305b49c2494584ba08ea3f4c155067600fc3f483589243476c01748c38d961a3245fc2f92639221e52880ad158521ae3b581ad117d204665c84c3097a30c23efc2e907224a94a7590d28f0306940d38d5e8ed7360c6b1472d9d163b340e18dea8c3f07040eec1dd03ae377a0eecde903ba3a222f2cc59181a2e0c9018bde8ad310642468de4891f3fa46e984571fb5118e70a848f1f110f96249848d1c510dd66ad848f1b890dce6ed848f1cfd0d5612882551e7d0cae1b195e886370f84017431786320efa181c23324390a662d08a9e800f001c46841fd828a05d2055c6510862414ca0c400793320b9453c83af14d60dd4003838f063a0c6c1d58a69157209d435080ab156e1d443958795107223b4475817719fa224c0f580d30532186c0fe429992420bcc17a802f156e1d444cc87250e321c4414982990a6215843b2967f234e1f7c0f4429995560f4c1e584630bc90a4e1f285f883fb2ae439587250e221d942b0852f0a620f4c2cf85e5200a2aaa055ca79000e0c541d78a6b12421c6438883c30efa1dfc21e858d229500f621984fa800f29e41d78a6b12420bcc17a87250e461c7c388803d156e1d44055845320fe4bac55c8a690e561a841cc82750f2a23ac449800705ba1b0c35483bb0d1a0d2c18c82850ed200bc2b083e10a61001e55c86a1156e1cac3ca88eb112623b440a82fd156a0efc1e08f1506960c6416587671ce20a74316862f000d02ae5348a8914f200f455b875113320ebc5358375154a1e340dc87250e461c6438f82750d460cac55c95a310d6) (q (ReplayFast.packedGroup 6 0x4894254901f1fd247845db82b89c83380c5234a9d953a38ca28fc117244d0b0e0b6854f09020b0c28f956694a7439c3a084f114a62fba493c927266538f653d89f894c307747988ec71fd23bcc7178a5709162982719d2071c66194271dcd6d077a423271cca611c612f666be81d114a929365268bd913f1240e21c86cd13c22fbca5680ff120538d6328920724ea38ce130908c94a71e8407f937094a32c6c0e089b489231244552431d8a420c743ae8d6c949f29445278a528a2b145444a4a4fabde293a51bca3715e9280e0748a029c1b03dc70648038b7e200a196d1cb065933e60c68cf894c705745314e258f165282142c699050935360778d4c9c47027c0cc47f18d821fc2488c15712210c4e34b83129453055c514419b83c6066a70ec155252504fe0aa813e85271d14149491984ce246270cc6c12b09056e0ad95b092fb1ccc4be4e178a124402516c0ef1459384639992229c131accb374e078f224d72702cc5f097230f2671cce319dd380e79881c11de506f67178f31037a3bca671c1c1039a338a6facdf5039a071c75c4dff839637ba0c8c727023e06426fccdc703292fb64db94b690bf0f0c42f832300a64d440f44b839afa2fb24f2cf27268a3c8a42fc6cd078615d428389e5009205cc42f8df924ca09b46c98a2b0106033c5c14df9878627945f9885f8d9a15dc28381b910be377c07f8bef2412114c6c99299153752b41b88dd51e663a1c54d967a93cb37e44f281eb1ba208ac28383c30d9a496c5f992650e8a352c3934df99bf22796a5681b913c91f3e245920906e21f3c6ea4df9a85a07aa6f9c1ed2846045c01749e58dba3f2c6e98e851e623e3c4f28e2e92071b7448149e582ba27926f6c5231a96352418e470d8f1e1c3418e4de9811e02e26f3d0e7017d370e02390aa959f370c7428acf1f4d379633e868709610f363a0918d0f4214cc1e6867124fa129a3eac37113f10b4e86789a681d7044481e83a50331032607580c90faa0b4a481cf3112063e3a6f1cf831d560cec7bc4d1d9d56347472f4ddf81fe5a0a6eecdc70f1e0eac48a4dd18a9e07b26e3c79123e536f63c88dbc9b8727fc0fb81631ccd36f61c083f50e4d36de5c685a3170936b645c87e10ff227fa6d3caa51522168c54f49e5810e279258ecfdd163a3e126d2c33b06723a9a3e7c7cf1c61368639d877c9b3f26d49438c009acf3cac7408d671dd91e1e2239439094d106620c87869b3b3a147988bb716123bca6cbcf8b091a3e226cacb5f059e2e3a2f3d2b90bcd364e3a292a697af04442908bd703320c7404f8675090d362e5d18c2b075e2fea6bdca95153e16b45484a1998ea4b3464d4683890234cc7978a191af519ee02981e88bbb17742ed86830cf65792160c6710cf20b026c3d31b03cd360e9e981e68ce72a9414c8a9488ff19cc18e86750d0e11fa617d1b307190cb6929824305e60cb2598d3d11509204636682b910222cc43158c2e9b030134107831a94eb013c9aa840714e935f67988dd3033e3bca6bdd337188135e608881989aeb07746104d6d887a50643284d5f8872357a5ffc36307892bbe21e8ff49493317457743e5976e2ffc1f28a489ad3146ca304c5d87ca59b262ccca118ba57bc62c4d6781ea2c22601c0ef01612bce2cb85ca93fb27f45b14af18872300a577caf315e257bc577493d927a3c526b1c0f3163630042f189b49a3f347c58d4d61a22e329ea158ca71c85357e07f84f49ab73f7422b8dd49ab335cc0d48e36991b09441258f3a98c7318c2228c8c93f700041d646dd93f61b726aac1ad035635ba481c9031d8d354e0ae81571c6d3546211841d1f9d325e03c9275192d289e33d9261144d3506000859e9a7f10e42404d2f84d21e02694c5151baa06a47434d218a361c9a68fcc150352300268cc0e901de356a513c7270a22289a682c1a91b4533e60c782f7005d339e9e883c299bf214452b419181220e040c84cd9aba649da666cf2b198737240d48e8097073cc46e98fe917063a1219ecf0d1d360cf47804b1d8da23f52567cce71ead2b360ce81ab1dc92aee5678abb07322b324cdcb1b136a266c0ce8b1c93f703d44fd48f991f232ac88a4cb3834606946da4cab91f20674653c1a91afd32966ea8e871e66433477a4c97aba6453a642cec91d561b447614a278ce2557a1edca2707b531fe79d8e5d1ee23d8c75483050fd1315e1a0833d1f41282675e8ea906723ac20e7c1cf18ae06f45044c579bda06ec6f14bff9e562ffc7764c3f9e623f040d08ef2987702fc3b54a47948e53945254c31a7c60ca4131805a985f30bc77841d1981a3b4c74d81d11e3d30be0cf8dd0984329ec7f84c1b8a460c7260acda31baa1b446e44c0d981a3ba40e28e90981b06fc8cd4c0780da01a42c94c019802397a602c59302e60f0a601c94d0b25300674386d11d0129ce74d8e511e1a3c045398efc97ff2c24740490382ae374c4818e2e97e73fa47c786d11fe12fc6b0a8f9097df10e427d4bed85723fa25f5c10b219a38ec68a4bdf84ce468a039c0fd00e5000e0018f2a839f3a546fc81cf1d9d2c7672f86d11d0d000e7618eed1eea000c7d14a1797be3c12193cb1d064e350450b486b90d63cc25dbce851e620674779499b936a2c6c0ce8e8092eb266c4ba8bb71efd2f7e72f819d1db52c6e81a8f0493532c6c28d85110a32) (ReplayFast.packedGroup 6 0x3c6ef927508e6114c0dc85070a3610e428e8a230966158429b80d703b6153c4e481471b8e1eec0cc8025047e0afc36593c3198a335c0d48da683b710e428e86cd14461f1c00840d7994a076c44a400f88a606e421c851d0d9a288c25985610a6e122c90484190dba1f3c06b8895018a1534007441988a606e421c851d0d9a288c24f841903b6078c3e3c7d5001f3564005c00b001d076e6528ca706e1042e01c8577016610e43668a2302162fbc27880e501fe122c904818903c2076a291d29b263a1c9a0edc0390a3215e428e8a7b0a6e3ccc30e8d290a9a27e20c4c51922b2167a085c0390a32141c28d8577016610e428e86cd144612cc22991470b3a06240ed810b1bf2153c28ac851146d042e01c857701661b3421c8a230a3a146c2ce8519031215e429b810b139214542a78ce32acd145622987bb194e2952085c6cd016610e401c857714461474229859d0a32062436e853703ba042a15cc1911949042e008810b0a45076e1c78561091648240c880d7194a076c2a78df8832314541b84189a28e114c36685371bbe127c90484191a523922008c0111d35042e65380111ae1035e1fc8f32816715dc01c80d70a36146428e81910fae153c4e481470a0e02cc91284a90216371ca33410b98022c6c0ae89b51336367c0858189057238aa059cb1b037214dc07980b303c6317406240b381e6347c60a8c011636057401989b51ac62fac2de80b2832300e428e85070a36035c3eb854f0f8e489442f934b0321217e6008b1b02ba26d4528899b1b3e042c0c48b351c551f1e01c87d70a9e1f1a3ebc0390a3a035c3eb8b1b2816240239bc73707b71f843fc967a816702cc7f540d78aee00e429b83db0a3a272442f81b901ae2c6a42fc0390aee0f6c4e4851d0a9e152429b8b1b0a3637e452880d68f8f305428e8c010a92146c6fc89b5034612421edcc85008615dc01c85370fae0f6c0dc85750af214746008155117227443f387e1007211ec58e851d180200cc28385371636035c4cd87c70a96024407a87c910be095c6a741efa53245040f743db807211ec2bb85610a6e2c6c0e383db194216745828a4d16010f6e58d81c702ae010c2de92991f163fac7ea83db04ae108c01b90a90fce22e428e8c008faf15dc3eb485f90be1ec23ebc039190a15d42bc851d18022c6c68f89d28f93146c6e38d688f773c9c700849513c9106658d86cd1bbe122c4f240c58c3a10646d18f891f0a031470a461d9baa3f8c7ee80c51c61106652c8d5104ae106430e815d1ade39f46ed80c5a1ea021c3eb80c48c3b01443de902d0f621f4442b80c521ea389a20cc0511cfe371408a8e2902ba1f221fccdd51d0e560471842a1839a3f3211acdc1035239f208ace7f03523712059ca410165035e5208c0102ba00cc22980d708f62c7408a8f8b1b2e3e447c480f70b7a0fe4a32411588a603d408a8feb1fc616f424691aa822b114c12b86d125a63f7a06bca41180205740198c1501e6347c06b80b31f16365c2de841881af3fac7f185bd10e102ce12b86d11b863f7a008c9a5008636347288f331e0a3c8c0aa88b904ae03c48ae400f82ae010c72f8da31f223e1445c80ef0352108c3f38d1d01ae343c17e8f3f049a0cd47ae400b81ea055c22986cd1446002c6ea8e870352249a005c0f502ae010c3668a2308da29642298257022a28a46b78e7d08461eec3dc87b110162cac42787e1027a002c007801101660a841eb82cf1cb2187482282351cb928a60ab8043117206a43f3938b1b81045607a81570d9a288c229846d022a249c6b7411584ae03d40ab88b91a1e1f8421187f9022a37023e3cf8b1f2203dc21387b101ae093412c8f3f1eba3de4190825a8a471f1c2918157124f07dc492c7f90ff61f84595935b027924064cd8c01124a03d44804925990a14dc5288dac90bf4e242118fea8a473a446a985228f8f35cc23f8d7e8a471f1c4d3447f82ae04348bb813c85a7353445c84c305a50f9645c90cf26f10c760868a2885872494493420fa1ee12a20dec20f20ad00e66a4803910be1b345f9885f0aee00e41618579037a1b3423f89c91c8a2a7418e924507b6380c1f2447f8a6e217c2bb8039058606f43668c21063a4894530431d8a46148423f87130eba0c743568650984307445db8c20858706f401c843d0aee1b340818cc924f6278423b8e35087a15e43a28e3a837b217c0de85791aea393c161901f1c8135d642f8039037a1b346ba8bf38a0e2fcc1e1875d24e135d66be81d1184359dc5254bf39bf20f0c3a29264837b00e42bb885f0d9a38d42838745037a153c6fc91e11b262fbc0728e031b3906f6366885f0aee00e42bc85071c6a06f47238bd88923124452a49039a96306a0decd93120500e62bb81bd0072217c5f985750d9a49ec4f09209228e147c7018c20837b2fcc01c85750aee217c366810324f627846f49209228e50b46ba40398072217c0de8e4fa3c252b20decbf30aee00e44e4885f0d9a294c72491e10379392636685611bbe48242488a4e837b00e42bc885f0dba407c0de8d9c9c8f587c81e403980722fca526d209146d00e62bc85750aee217c01c819507060e941e1903d295a240c8a38a4d03c203fc8c4903f22a100e62bb885f1c8e14847ed8ff11e623b1c7c78dd31de6108c12b80389c8f15e42ba8bb703a2240c8a38a4c9c8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15dc2bc85750772114c0ed80490d9e2d448a59209228e4a648c481f10a3a07d45ec41f1994a287c53d837103e2445a0edc00b0d9a15dc08581db153a482422381d70006158425484ad03c2152c33e8cd9149e306c9e88bb683b7075c001800b0aee141c2ba810b0a32146c223848b0d9a14dc25484ad03c246bc2a6854b0ce22bbca0c8df914f608420ebc003001615dc2bc85750772042c10780d516a21cb48a1920904c6076c2cf96771fe2075c50f85211861076e00580030aea15e4085820f16a2482406a91430aee141c2238cd9094e15342a581e903b6146404d87c885731e6c50f8fcc8017000c1dc810b001650ec15c86cf009215d42bc914b01be025c2cf8b828573000c005943b02160ae40f08a571e563fa428e8cc314a90ae6005810b21ee167c15c40158aea15e400a42b998ba59dc62f400b8aea000c0058049057239dc2bc914a8573000c1dc800b0d9e012422982cb0d9a0e3c2bb8579229609745a8872d2bd64cc406f9595228e325c04b854f0c260ae428e81f48573329456b8a1f06e206f42de9116801715d400542a186e606a41ba400b801607b428a400b8016078451b400b800605b4025914b0a9a153c08581eb27a231746d3800b0f220e044d4400b80064f442a783ad0e92002c5eb94ac801715dc2a684530ac214dc28c91eb0136279400589830b7a3162108cec91e6638e477a41bd8d264e9c95f410b8d9a000c21c928121ce15e4085419183da0364171410b837a042c0c886cd000610e42b8810504ba42349e892810aee2bbc8a381db032a26141d2914b207a4f3ca5681e11c79076e8a38453037207b454d8111207a0e9447d419182161474366800308724a042368571020a097484681bd27a20ee4259838f0ac214dc2bb8aef228e003c0ed81b903220a820edc6cd15de10e49409147020a09742b8848b08a615843ea8d291ab207b4396849f048a098c08a8c7f268a315c5478fdc837b000c36684392502439c001816d009642fc131810b27a20ee40de81f503af52b46e98fcb1e6203bc0e68ace837b000c0b6804b217e098c2a7854d262633cc21c810b0a924f440bb86cd0ae24a04223848b08a612cc165838f0ac211cc236851d0bee15dc007851b1b8e37e40cd81b909620fe435889af15ad042e366800308724a0487381db021606f40b88210837b000c21c81db020a097400183b903ae0e3c0de4211976e07a424841db82161b342a68a53021607d40ed8f3083eb153c48141db800605b402590bf04c610e42a6810b07721b342b89281020a076c1d681f5185e4a640f588be83eb2edc2488bb70372374c0778ace83b71534025833105ea413c17981eb01aa0c6a085c6cd000610e4940859d0d9a000c21c928108da11cc51185710772114c08284b3071e158428d85770a0e15e428e825d1c7632948469147112a287c15c837103ea07ac06c93071956490c23f854f028e042c39341d783d20cf40e88ad8837b07a436684390ae212cc165908d181a2c64349879911da227c36c86b3162503ce0eb8df6800708ac00140b38bb2176c366837129e100e62618e048023402415282a91c1d002e7ea93451fbd000e008800b087a00e42bb85190a361b340018a6d0b3d000e00880390a0e000c3ae859f0a36377204dc6750d0e120a001c6cd001610f401c8003144608442bb85610a36146400892250136152c2a7875d095207745368a4881371b34005843d0072000c00885190a0e146c2bb859f1bce1064acd40118072146428d86cd001615dc0ed8522800700e428c800b0d9a000c938875d0379000e24d84af007214642bc85070a360844005843d0aee147436685370022000c3ae85df08321e3c3cf865b1c66026c0ee82d2800703cc21e86cd0a6e26cc32c83bd048a23e400181d102b203cc21e83e50166130416145df8022167c01c42d387ca295c16989f31acd004601c85190a3615dc00586cd0022148e32886ad1ad9004601c84af08a6126c005851d0eba004430584a080230564079853711f2074400844fb8eba1062257c6cd0aee002c71a80390a32141c28d843d095e13ec4d9875d0832167a257ce350a32146c3568d6d03b71d740ed449b8a9e00e428d82110aee2724283851d0a4611fe6628ce519de338c66b80ef03462c2220cc78f0f3e0eac3938f35234617ea059c0b3098600421f2ced31ca23a6c88d89d0842308440f442d39d563b6c6d18e5f05a63e2a108c6cd0016153c01c851903b70f0c0ded265249e0c8418a84af0cea482a046c08d1c19062607f8bee821711942368ddf09360f4406a8211005d035e0d48daa818b341472f40b58b7a07e2008c0f3016600440fb87f90ff61f8459580b51c6e24946b740b591723a444988d72816703cc7618f2b08fe3bb2008ce511b1a3b4c1f28e9a801700e42bb80b30216002c36681890b3e1e3c278920909162fbc07f80e500f206e428c85070a3610e428e8a230a6e00442a789c90bbe031430e967913f90046059810b00161b345f780ff03d9003e44a8f328017042c0dc80390a3215e4283851b0aee02cc21c851d0d9a288c1c7853708a6451c2ce800f09f249d407280d70eba06f4008800b1ae63b247558ebf19ba356405a85df1d41002e36684391446002a0dec75d1392184430b867d037a289a06bc6cd01660e3c01c85770af2146408591470b3a) (ReplayFast.packedGroup 6 0x84a0f7d423097a1e449b3814d178a4a6caf8838f0eb222fa08dd42322961e6c552811b03d258cc0f78199023a044450d83ad0911046e9b3814d2636008c08c891080cb438c47c806502e61dc43bb816b00e603644e34065a1c623e449283070f22438c47c880f03d207ac0a680d9138e046c08c838d24c61a043458065094d203ea11830721c623e4571818d031e5354407858b04ba020c13183bf0b161e441c783a507060e0442f821324c600bc14988be860f438c47c8307124b05b4a6a8512860f438c47c942300020c1c0f481eb029a4c6c07e80d901aa04644e3891181062a9405c8a1b075a1daa183d0e311f2508c571963329aa203c3cd80010ec2162c39d825d01061f241228263060e0eb43be87191af2286a183cfad1e1e3d947598f471f623e4c21380f7008a00d4183490385be42fc33f49018b1a162c8a548f9a8460f0c0b590e3019e162c521416b83d605ac0f648e199464afc47284f706fa09d45af47e58e4a1f9245fcc9f171e1fb441a8a19105e53ba065d057019519fe36082b90cee599c37946778cee19fc374489598b631c42d68c8090e31c646d0485f8e1e1c5c3be405780ae428a417ccff193920466508a1f19311fce6418181183d095612582551eb9039e68c80e71c011f968db838c8faf56b484847bf84ca089a3bac07f00ee13e201ec73b0079131e26387748f4f36342df8dc8898f251c2634775928e3cb2323c6470c8a020a104c209253d17ae2dd8ed2873f0e7c55d403d8bd600f4956476f89aa1b049b58aac856b083415a828a8e4f277401393828553106c154470d88ea26c494845b985ba4f3a291c7750ede1c9a263c5b91e5502ee05d802527d907567698e0103aa3c7a1cfcabf07220e7c56f43a98a66131c2b690e314324bac3d38c3d0fda19c433980950a464c441d4822d279a20d2291c67325d61e9c3388c3d0fda307c1cb8522898f14cc3f988111136438c0c787d70f7e4c6ca6a81ed0172226c0c7870d031a4c443f288e106360f841c2890b098d1f963398c3d0fda1f94a3847d79136063c33990e3150a02e43dfc07726ce203a3ddc7bb0fae1efa408cc3f0ce51fce2998c1f0ce6328c1cd8fc08fe310c425447e5954a545c65147d78f760e841d18b288f931f243eac7d507460e6c59f47d596ba0e5c60e47cf993e326c3158aa88f932a8c53e8a5e8f8f1d3c63947bf94e20e7c52f47bb96ba2a8c1ce8bc68f431eec3d0839f21e11eee5e38baf07322ca23d0cb5d07223072391ca19106a08743df42a988523c92152c2a9054a382a386d31110aa00ba376c25b127e4fba367c7170a551a665408ab307322992341cfc10c973cc40d68dd28c3b3cc40d58e848c1f183c53546179572366c53443f9905e2ed41cd8bd480f701ecacd403980720fe2309cb43073e2eca308c26301050d760b3835c86032534a99830106d9183e52a83b314f114d614185348bef1cf438c900a8bbf10cc21683d086cf00e464f40b386ce02ca2edc64f0ef5176627584e5010514ce79885bb1fd9148e3f690e3012a51c433945158d3e467a27dc0ff2b19130633b867f0ddd12f6342872307ea0e3204ad299017a4f9404a84ac896f2d7c60f8c8319462fa413a86a103021cac1768838895f026c8f594a48937167c28c94a888ff2b146fe444b987a02b45af44198eba58aa1fccc49096e319a1f7c6c10fe50f9612b824f04923ce21e6cb810c96302a1bac0ff14750dce36194fe86e31a8419e4365983e2f245af8be92aba326a19ec27510710bce36084b085a710f421c86f0858710d469f42b98092013c25441f588824fea0f8c6a90dd9073e3f886771159042e891869925ca23b2059c3650105003e5f385a317c1002e476894f2c85000e001800b0d9a0e3c1dc8cd10166003c6a440b38bb2176c3668ced29e234f42de8a1e801f1b342ed8cd115de1584259843914464a0428e90e70bb2176c059860f001d002e001800b21ce50ec1d385790aea073c08586cd0572147428c82c303ea456416c872d03e10ae687387410a0e15d43d083cd0ce219dc386854b094d07d600586cd0006042c0e783a721ce50ec28e82c30a32456490487410a0e15dc245853705a637742a581f5057216f426189e485a715dc16989f3222e16f4a158a1f0f363b9a169c57706e232946ad81f483e348242bc85770aea12a4107854d032a07740f842119ab23a6a06bc0d71cd1073e108800b0e8215e428385770aea042c00182cb0d9a0ee41d583a721ce4634a1d93e905a61c34290903d00a604d43ae868303d200740118811229642dc0e7902f150e2a62169c5331b4e0fbc49c886a8423000c005859d2876146428e85790aea042c36683b907560e9c16191592166369c169854f05e60b648a5872d28460842179c51d2b2a065473b8cdf13e50b4e085800b0b3a14740018da728761d042838ddd007227ca161c5190e82141c2bb857515de13ec9f4421183c2295c6e48f2b1d023e8c5108f5283eb3fac6e48f2b1d0206a41b84073809201ca0f8c3e50faa59ac2de942b143e3bd20edc44b01bd00e601c8e05097a30ca0ebc5bd1985002e08580030772002c2ba857903ae076ca1d81f100921b3c8a591890b3e3cc47f48fcb1de635f40df8b3483e3122c29b859f1e623e9c7e58dd31c5e07249b78a470fa2393c3f289111d8d076e0eb80030016)) (q (ReplayFast.packedGroup 6 0x2f0c9fb93cb1912186c8a38c39100741dc5ac47c797764fdc9e58c610c36451c6198b4d04ea232c62a477398d216b464942ff91261cbc348862b05fe43622c7c5ad1921042e2e8810a82d717343ac858f0efe13d407f816a8ca716b45dd432b8ca613fc64a8759065613fc38286f709fa1d6439d85872bd21dec1a587730c3618dc6448bc322460a1447583d3104a528c3c246538e8e1d6439d858706561dec31b8653168216b4633869318221d5c1768181231617745e64653992a194c648477387420e6c5d646538eae30643498bc319121744329474797ce16b45f0466baa86229c9a14661a95225cc70c45018d5a1f1a06ad1ad236e46ea04fc5d50a02234a039c7190efd0196339809f0116027c33095f1013e31cc032866101aa063c0c681771906328c5af83a30d42114c50a81b9193e4afc03985ad11da23942238773102a207444f888512d219b4332829d0db21b5405384b3084e132430d909d10de1d1c5c787cd193620bc9b7862b0d8a0abc6508231286119866518b5f0d4201941158c73013e1e445e48c8309fe46442d68c5f0cd6198464f93b3050e2fa435488eb18e6320c27f8ca317921e243ab82e721b21f1c64d466b8cd62fa43ab91c28cc3328c5af86a1232223b440a83a30ee644bc8f18c9b042a40122eec73307421e548e188e50cd2515a032c09f0116328c5af83a30896198461e8c73013e01940dc8c830b3e200c5e483a50bba57c2401c69f0d9a58dc2d688ed21c6219c3609645242a025425983d31b96200c6994661813e022c04f859f0896327c87187730cc11fb62e991c281ab438c81480d5216213541d29311209a215494c802f07c224ca3e3c3ed0f8d1f5605680951ba51f1e3a29410896f18ac90243939f7a14fc75a409f983e12dc65087c7013e019463987f3190613fc1c98bc907564bac61e9441111e210c5f48b5f072e581a1c9c78d07260ba439787cf2a7a30f42ce8b5f04ea0df441e882521b2326c1f690052c6a14b23e7c78d2b0d1eee27f953c896f000404f435b81b2263c1b942cd85ba419446482310c360b044df409f983e328c1cd809f096e328204fc39b059a1eec476809f00e225ac962821507a630f41ad8b5e813f2fa43dd88eb18e61d5c176878d19361744398809e8f77448c64d92c5242230f23c3c62309091e061e98e128dff014c29846538e66194a325c0d902d50b363ea8c1f193e2fa417687f311c1027e46984ff190501ce2d68c5e80cb2a9404f80730c962634039809f00ca192c37f874105ba530c28e82cc8dff439ca1d464ba892438c24d8d7c80cb01cc03284488adb236c8c043658e56460c90d409f80e6019404f898d08920b743cd806500e6027c4c695a30e82530c28c86a7251650441b28ca088930b4c60242c38e5613fc411409f80ca0b1c8a0809f058601941639141013e52b467a8521091e30f204fc065058e450428c80730b3e52a48714073954a027c0328073161a0e9ca068781077d027e0328073058e027c1c792eb089215b405f8b3a8adb01cc032809f071e112497582c70a3a30ea224c06500e6027c1c792eb058e2c349268449194215b490387ce889301941638073013e0e3c975924d0a3a217a04fc06500e60b1c04f90e7089214746b082c71bcd112605f8d7c813f4a2c0398065058e2c34873924d0e82439c61e87ed015a36d41d5930f044e20d4a568d990a321e7c10e9411143101ce5528073013e1124af887ba8893027c0328c07058e01cc0c7818d071e450498883bf0782192c017855d032e167c2249104891350ac88d42c3a95a0b0c0b88592813f027c0328073161a57c40f481eb02da2724029929900322edc2cf90e319b2453204fc073031e019460383f519420b1c64f8ca30e56590447588932282027ca568cf50a424e44244409f8ac2167c28d85110a3a24f46e3874b0eca4bb430d9147143101ce3ea8065058e2c3403990e3013e35f45db8cf50a4205c46c393850f0e489204fc06500e6307c64f928b1272027c67a942d2959027e0bb90e30916328c0328ca10ac21bfc5c7909d01b2027c6f946ff8e56590447588930d2609e441c8a0f1426320c38286ff10463cc47f487651a1603dc316862f285d01ce0328ca10b3e438c22380731946486c47284f711f210e42c9816d03d123e660f909d171e44345f4407380ca438c03984b30872164c0b6817329aa328c64f8b8f0d6e0f0c16581bc80e7167c8718447213a1e6c2cf90e3088e42740bb8072917f1b143af485faa6a08160d78204901f3fa428e8ccc8eef1d5c17688d28ee70b2c8348d948d8f39c478a819d1dc918768938f04859b1e6c16645dd8896502c6d944bd911a58fa244c59f187a52b4290848e859b0b344a18d85033a35921bcc0c51e090c1e30e8fc084833c5456681ef9ce2064628e8fc080e7328c64f869300e61be45c79125183d01ce3cc88e509ee0de460f4065a84623e403287730eda10f43bc826b077e01cc16e86e7003e190c31d86e30dbe41c40b681e92b2a09042ee811f294a58741c1838125b6084c8f8407380ca23e4039816d00ee09ac0c890e280e7019447c843d0eda1dcc039811b8d8e07aa032c8f92846438c032858d1205019687188f9124a019421c88f9250204148719423000242fc8a5825d04c61cec8a3811b03de07a4b1981ed031a127c18d828705ee) (ReplayFast.packedGroup 6 0xd361a6834f85060b74361954b0a6a44d41b580cd10c61e121a6cb1f12de25b45bb8b7d0d42400c1738441015a23b44758867102a2094230845f07a612d425d896b1712087447e8297069e0d348b247c78eb2165c2c389172bd11f0e35c91d7245e2c9a3c2c64f0de11e06917921b16a91dce30d88a68e0716b45a746fb97aa0e745b746d592ae247410a9005195d1a3e34786b916ae0e745e046b987460e84593468f992232546498bc315aa23ac44988e127962f9a33fc0bd017e4a640118077133919be6358d9b169918fe39584bf97a61ccc65e4057897e015c31f80648cdb1a5c13a81810f76110c056868e8cd7110c4b08397097918fe2cc90e720b619c404a96590b9215b6a56930f1af90a7634b82cf04e20a7225fc06500ae49fc2cc90e70b92172c2c48d5f023512f637a866a83eb31545e18b5903ea322207cc62b0fbd015e07c80571859104678a8db5033e3b92102d535040a24f21bfd031023504b665e8cb70c4632ea02bc06500ae03e40964373a6364a74162c7170a6104b61b986c9287a0364a0994d502ee4a2c49c81171be60b14a7d82cb077e0e3c5fe8c4d025a2dba1b9c373174a09e464a8c7d17fa436c1bf8841111a1eec62643bd9c3240a49d98973253224ca19ec72b0ec903e602b833d01f10ae626e85cd057240c4327867e867b0194a1b84dd0b9a1b0415c83730b0a162428e809520e219fc0e784c1275a129c31f84111272358207cc0f918522fe463c839b1922060427f84ab05da0df413a8b6a81f3019402b80f9139e304c0328693183213fc19e8b7b01b250f4a0981ed18162d1c0bb928b022e110c0569441211e222c993909c867b0cf41d18b46867b01941b98c0b257e23b440a9519168d04b613a812d288d03e634980f917c627dc637833d170e0364a1e941303da30d45a781172516110c056963f211e21a41de433d98de06041cd869304f21adc1d7912511b61cc433781fa81f303e406c943d0d92504c0f6942302ee045c94589390332423cb2682c5213a0e2416584b3097a0bb41cd8693067a13fc25581bd0cce22ba19ecc9316b21cac19e44bd97ce2f7459c84ff097a54f207cc56d097e03e231ec5cd0f064efc1e144bf875e2e3427f8181073612ac4578275164503e625f837301f112fe176839b2422239425f888509ee1bdc8868cd5171903e65c08c3904f203e22b6cbe709fe2f9c0c0839b257e2394442944106e62f721f9c0d90d92504c0f6811711aa06621ded4bb08bd0e262c387590d8a57a4a42830e86e7134c579434391da42ec195c6b30c465204300823107e24d82160c61b09662b6a0fdcc75213630d2085c58722c503e61cd84ff030212ac1bd405781f2019408590c50686015c0c0839b21020b74aa59531075a0d84190874903f60b045f18c35169e31d41768ef704ea58ba160c18109fe16b46198b4d097a510202bcc6f18aa281c84082dd2a960eb41b1836106be2d6464990dd0e56538c37880571a120b0406688ed077a0cac31e8c8e86571ae42e990bb119258b430d8c89228e2d64a228c3883f71b0c35294d924b207ec1b980490c8d042e862806501f20cac1a1839b071206041f98b8718a231ec35e84450e56042c63a866b230215b461a466b8e021bec38187cf0b2915b639584e725be31dc2e990870d422d3a1f9c5ad18d21cac1f98d0916990fce25f8be08713324c637872b0736486c25f8be68657019407c832b068730641a18c1286570e6c1958b8718a21af413c8be3221a0ebc41f88db21f6161c4bd8c3486570cac2d6839b17ce2e34886873b0b0e20fca2990bb125e323a195cc55170a13fc0c0832b11622f82195c39b1082210c44688f12a7a448c61992c518c105ae1d7839b0ad903e60b580f918f231f46098c5118ee5a5c1cd8c6f088a174c95f88ed2ab22d3a07cc85f02d60194417883d07360cac07c83890d2616b43358c92871316b464740f98d265a5c3c48c6513d6279c63487530e56188c242879511da23ac85d889f11260e24a4086010da651f43b282e905da092c1f980f90ace4cfa312c5870e761a4cafd88c91912186c8a3877b0f0630e438b834b2c6e3844476812310ce1e043c2432b8ec20a6cb4b832b0b5a323c34985ad0b0e2f9c3128bc306c61e0c30d88c91156231c3e186d48c4b0bb41cd85ad140a1ccc6c88ad511da23ac43390bb113e2094afd88c91912186c3138625228e1e0c61c834b1072049c186432b8736315427f8181257e12ac47288850b2a19b44578be082d701941958c7918fa304c6288c6f0d6a0e6c0c0844502d631ec90d88ed11ca13dc8ea8b4e8e8f1ad425c92f51c26284424b416b8b0e1cec0b585970b910cae1958064897f0bb43ab839b11ca223c27b910d17190cae19587470f8e217c41e839b05da1d5c3b9872b097e3244447921a897f1d5c176872b07365904447878911d6027c44988ed113e219c3498a01140a315435a88031872165c47084850eca1b4c3b382cb0ac2159c2b284bf06960d4c8c783bb050a4aec64448e18c3618ac453d1471911223e472888511d61e2427f94548f8f1f1c42fcc6b0b5a32523e3c7c7107b30442d68c188f8f0cac3a387730f8e20be2c78c668f8f1cac1cd964111d62394449888509ee20bc3e348398d26110425c90a120ee117c0548996905f0e6c2d6872b2c8223ac44988ed10ce))) (q (q (ReplayFast.packedGroup 6 0x44b437d8b6f059e074c6968d1b077234320e9c2710d2e1adc173872f1e421c1c40981b70daa31320e7cc7d192a13fc0928b6f19761a5c0e780d920d250f4a09817d0c9605fc1bf82cb189a05dc65b878309665104359861b26721b5a0e7c58728460c3c31e40a580ca07d409280a482ff504c57194d4824b508c26e85cd0b0a0d32052c1cf03ea015c1b780650372029463c81d318f62efc5f1869324be0d441d0875105ce23ac708882d1126049c09293cb07be18b42b5931711020d140bf8847076d02960e781f504722f4c5e8872b0e9e029495581fb06862f3a11cc29d09fe073c3c483a123ae239411c8cb917f20d443a782e71eda197c31242398e660a7427f81cf03ea019434980a5047207eca1e941302ee17744118bdc814b07d40528056853b073c02b81f5192231bc5e18c930f862f9c399835111d6224ca3e8c8f014b05f405241cf80ca07d414e82b905c2073a14ec06503ea508c1c4829d18ee31e45df86b30742161c18787830582173214ec06503ea0e24a11829d17a22f3c3598587061e17341e183bf09660b2c1c781bc853b0a7427f806503ea0e243c4873323ae23b4475889f055e2fe4b2d8cb0855f01940fa9423055e12cc26f84d309b2290c05f83c30596197491985c30ad90abe03285870b990a76648805700ca1f0c47690bb11d62f0c1d08c6f03ea2f9c14e8b8d01b241a40be837f0596323c25986b303790a7617387570e661e2435b8389191e08cca2885430c0908e63a9874f1969087eb27963683f7015c24581fb043e2dd45e98bcf17560c0c5e8421fa3ae23b485d821f18f22e1c5f18c7b29ea31da10fd1d711d61ccc3c484ff043e2e74b2d8b78843f13fc8eb88eb0e661e240dc821f28a208e210fc36f05ce2fe410f8bfa84730dbc0dc8cb1043e32d20fdcc911926323c5e18b8d0d66188c1d08485059e2d620e9c72b0e662ef20bfc69309761cac3ca88ed102a2efc5a793f52a3607ea0bed423249203644d694130472063c6f984071469029603286930bfa1e240fa848b00ae0dbc0dc834f0e561d3c05284ff0f2623ac472882d1126087c4bc8b7516f20f7c17385dd05de4f2c1a88565013e05fc0be81d30c5e1ebc1a3421f8e561a4c3c988eb112623b444f874f043e1d9c1898b2f06a22ce210fc6b70e561a4c3c988eb104a23b444f881d102a239427f874f0c5e18b4315821f074609c4167829d12ae546436c80a7099221cc43788070f9a20349b782b1055e0ed419c833f044217740d1830c843f209427f874f0e561e24597895d12b22ce41d082e706a21774177809f05d60c2c0bf821e814b1d3c39586930bfa1e2435c879511da23ac4728867104a20b4449848916ee2dcc4b68b1f25620f7c1738351279614e429f8b8911a6027c175830b0c3618bc17783470e8a19a410a91470f5e17e45be80a523cd1226349872b0d721e54475889311da20542448bc316b2546c9e588e118711226349872b0d721e54476881517522ccc9fa951b17ca426c61c434f8d261e242458c9309fe2e8c35b8bd3147228f425f8bfb16da0e8492f875705ce09c416781bd11da23ac47282ef0bba027c839881502fe05f4213951b2c1a1eb499741f5869e2ec40fa434f80ae12d48ec8057096a07d403285910b5a2efc5a7900311da33f4433834f18f6122463c953105ba30d405696450966538c37886a50c36481463a4489977e2d3c80188e5110a23ac44988ed10ce33f43999077096e30d463a848909fa1bf42cb91a8891311142ca817703d607a494c805309110d3e5a789f7069e31e483b84e31869194e8019637169516463c58bbb18a219bc5a6873309fe400c475859118d21d3c5dd8b4d200623ac35084ff0f162f8417383511e4218962ee897d19d516465dd8be10eae0b9c8ef90d918ca318484585910e72161c98c44bb87420e8c59244b580ae12ec25a45358dea261a25ac1f500ae0194115878b0f2214d425a8bbf18a22e1c5a784450d42400c13888ed11ca408c7129609110a1c0463b8c750b2a1afc35294d902ee4f640f544b58ca616b44f68b85169a09c425a900311da205443386a1074230cc05690012c8a485410a821d09660f4c63085cb0b9a146ca0045358f1614d45df8c51170e31e41d08733088a1a4c3ca88ed11ca20544428703053a363c3808ceb033e165229ac78b09fe16b45dd8b8518ce1a4c8c888ed11d633f440a889f0c4a31a43a782ff18c214d48a3861b06262d32312cbbb0e6627b43128be105ce477c3e38c648c4b2e145dd85359866546c5a644e9842a523a0fac1f51929138e2cb95310b0e1cec3e385cf09d2138c52183c30f064e8c16c915f0ca907d602b81f5097746b41d2961d07820d846ae811a896b165c273897b10120d362c486f320e254da166c2e70d3e38420fac06500ae31bc5f381f50f860d345c6953119221a3c3e188eb112623b485d8c6f03ea2f0c1738733074231541668625191d0d366378be703ea2f0c3998c5511da23ac85d8893125e323c166ca0717861f1c649868f07be15844bd41f597860e8462a878918721f0c34f844116b223b447580ad10ce209422f9077096632440fa8b8d059a538c4a086a5191107d65ac8c5508821af413881f528de562a166c34d186e2e2c5aa869f088258dc05682dd11da33f443390bb08be0b342598c8b0de24b7c30d9205190d) (ReplayFast.packedGroup 6 0x4c3c283807f0aae156449c81990e2a1d749e186c1081d132e2b995db2a8912fe0f59299097719ec6b044b5833e459a258c04b274a4e5a252c145205e549412e448f8cf2440a244c6c127ae1bba240c00119422f241a88be888d34a646b044579dde067c6e74449a1ce05fa203cac303310fee39d92fc87f3094c42443e98c3e369475743df9b6e2e3a1eac3c9082e0f541fd43d18af205d21e7c647228d0f3622b8d26877b1d345fa43b78a3259521dac79129550e765e4879b11fd0e261c183ac86ff24145b843678802155a1a7c48128724a64803434d8e121c3c2ac415b8086056a145c0ff03c60a2a1a3c54b0a8d0a2e1458556868b03fc1454303a53207b20b0c16106063f942118fd0856307ac0a39423042637cc28683d10aa60ac21a1c47908d20aec3069052867f141c9ca9098861b109c21282b914ba3732158d423057e084c6f9901308120f3c461429d853a0ac20b0c4250619057e531816102bd0ce686b931e862700b4014840f00fe04d20edd4a703b6120a145c49f0445058e1e6879b113a130c61483af1741037e06f828b0575057e785815f02c6393215ccd57057237ea186c41f084e3f5a181c42108523f4a175c5830b02020a160c63713ad0ae60d48dd685632a9c788429f80d601a41b6403980720d9a14ec29d034206ac71f429d9d9e069472542978aee141c3ad8555031e381a12fc6230c562e4211bc4250a51089e988928a844710b427c421b8a5e11a429841f5843a1a7414f41bd8b4631b2064c2750f1a51b2005c0c90b6e002c87140c980ae022c0058cf703e901c616781bc807b1cbc1ef400b807a002c0388bbf01922d3c87380d5131a0e7461a8c1318de0ba413a84a4819303542db883501aa2d3c63d808b18f208dc60982e904ea31bc0c0837d107e210467e8867113e086c25b80c9186901c601e800b01aa16dc63e8bbf23ae23b41118071177e475c4768cfd169e025433094a90c6a0f4c7fd8a1880e331bc43380d518fa2d3c35085b70b3e30d4056921529060f4c2598071091d088e06a8c7d177e475c476889f19fa31ec5a78c79056212dc064cc75169e451c28090050c36088c18986ed170d002e11390e701aa16dc41a80d5007a089c12f80c90c36002c0f882cb0b420abc5ac8c9518321f0c13a88ed102a451c8978c8884bf035401e822704be1e44157822b27664294143861b052e1cbc7ff88df11b233f43d9879716de48142808cae852f32f45b6900311da33f490285011959097e06a803d055e089c49b874f0ac61cbc2d08c91192a1e044709182844f00f406a85b704be20d40458937046e158c3c7822b0b6e0ae411387410f4616846488c39053a130c5c689530d9252646d88af11b5d089e2db82970e820b1c05f8b0d01160b04a61851d1ade358494582271b320c146d583b908910b062db82c7017e2bc46e485f309861c8214bc9370ac60ae46e7940b02fe3bbca6f8f2c84bf035415c80710b6e167c6e94237ab26097a064c3f901922f545e9921b0e9e158c395918281930fe449b874f0ac61cbc3b288d90f661e5cabe4071a81619fa026c2a7019100f61158001007a007c02684d50d524c041de404d855e013463e8bbf18de2d3c61a86530d42110c05688ed19fa219c40a845f08c212cc1e9896b046e31d2026c2af01aa1fdc03885a1183232545ac8c3904ea194c026897680e301c4abe4237843a4814a02829680e3194c47688150b422d6461c812d009a400414b8271059641a45c6404d842a08740388c88807b000415780d5007a013411b8c7d177e31bc4fb8b4f18f2400c47688e5102a227c27b8303170e0b0460982e909950b06988909f249241a44d6916d031e0b6467c8ff3080e0c6a11bc00105d6002e2d08c19192a2d645e18a051922400c476889f05822e3406c86c9001632242809005046e1bb2175c0012622168442a8c9516b22f0c648900311da33f444f8501058232245c692050a76427c4d6916d0c36323c0c7871914ea3602026c44700020abc11583ad05d631f45df8b4f18f2400c4768815113e0c0c5c39069135a46f41dc86ad00990c0e9fa8957062613a463a42eb81aa1684175404d809a1cec480877f0f061d64823863119e6518a175c001075a111c1158c9516b22f0c5038c91200623b467e889f05822e3483491bd0772240435687832bbe3222160d3f50ee60c4a01ec001055e03542db859f056200f42d08c91187204b42618db327ca3ee215cc5a1025b04b45ac403d81aa0004158803d07590ac663e8bbf18de2d3c63c8c350d26194c05684c311da219ca4142af8df6366c1d08b2e807b03542db80010b3e0abc83482db28760ee42b6803d2ce90abe1c780d50b422e3414ecb591922206461c42398e7219241f441fb833a37620e9c6910bcd073ea1d8d60836f05740ff417f817a570405f417d804a140206ac065019f0294b2b8056814b015c0fa80a528460e9442a91ad05120a1c01789810d161a1434082f123b258ec067875f01a9033ea1184070c32185425884a70e2e033c9df83d124d20eec1b090ac812b1b0494c9029012904b60568c38824b174c35d81b6814b07d402b8065014a04940e78cbd17aa2ff41a881d3249241a4a1e86c902fa05fca6a8c4d012a2dbc09685cd29f602b43d48da883a72e945ea81cf197a2ff41a88125197631f43a78c9509fe)) (q (ReplayFast.packedGroup 6 0x5428d857502e654cc1b6903f04ca0eb43c8818d07ea0e041c1859f04260d1c18d401187a2002c06f85cd002200541b583691372012c187902b20760134042d021086e2712026c00b12ce004600883d101be005481d81e3001617342ab849f2a89004600a800b002209a4a8981ec8023037c2e4804d0b3617341e8800b07820e9c94580150f7e1e74a99829f03da051441b879f0bea24e4556836d048a051c0cc80850bda0afc1c785b720760c341a581b900a241ac1bc8011022a362c4d58b9722320dfa08ac6dd06f208f411a8165036d013600a800b2a660a7c06f85c90b9a16dc1e8903b061a14dc0dc81ed028a17b41b688370102091413482650782058c3c8818f07ea0e0c1c082131be6049c14984f50916101455086dd00a2013408a81fd02ba59e2149c46d08e61194158412781be173436684e70526049a0dbc2b91b720a9440f82d5010e20846b58d89100206da093c0df002a0f4481d830d15420afc36e85b7001614dc0dc805106f200440fe8b75024e08d493e811482c700540f6800b028a0db413483ad0781013636e805106f2058c02681a903f9037e1e8800b052e078c4dc83d1002a40ec18694ad00160f4414b81e30aae0d3404b8049002a40ec186803905521e440c683f507060e9c1c0859f0a0e037c51283ff06860d9c01742a9802a002c18683d120760a5c01c83b903c6155c1a683bd0f3e439c483822b05520aec1db875d07de4a2c9209416877b0c341e8801520760eb401c429787be00541e8903b00160a5c1ef89fb07a2005418683bc87bf00541e8903b061a52b400a800b2a660f4481d830d03da05141b6808104da09a41f283df06021204353859e87bf439c00a800b03da05141b6826d04ca0c341e8903b04d217b41f2846d08e611941e0829f075a1e440c783f507060e041da82b10d820afc1bc801107bd0f962638d1f0de2327a1e8c4bb061b4a6400583d1002a07ac8a0940b061a54ca1e8c01500a640ec94c81e6846b2a8436e8379046a00441f29165084610847f743bda07600e21b3d30504250a5e0c6829720410c3628383fa85f71d441de42bb8aae141caa487ee85531e3c2838914846b08d4791428b806600dc73e422386823d8a10dc21b2a5a3b4a10dc1a1035a35fa102cf0d1dba067c6d541fd80a239447418e871a3224ea0d7c0f72711035e0d793d101ae3c320d7d11f1e1906969e3803882bf2b340d28ed281db4f4401cc93d1aaa36340d78e50802b0f0c00a800b0a6e06e401c85b70ae617342e481050b2e166407681fd02be50ec1028d61284633cc0b095f904ba020c1d6824504c606340c7838107062a84109802f01be10140f18051022a34640738d8c822b058c10d81ff022a06a43fe926b1d0d086e79682a90a51058e6c68dcf127637520b0c507085a10cc2aa870912b503b601c800b0ae617242cb83c30b9a00540298557085a57e424f81ec81bf141c1a691d10aad00e6005850707860054a1183bf02c20a2c67394ad00721e441d3818d031e0e041c183f50b3e037c0a281e301da374469040eda95a167c22990e10a0e14dc0dc83ff043603b4082846d08e6119429883b50e12155424e822281db131c66680ed02c6328210dc26b00f6196c81b840082c7057c8b381ff0ff21ff43ff87cd21ae21d4186856b0992124c71640dfa84607b41e880fd2402037c2ba851b068e1cb418d82630425037e283834d0aae1564298821b0eba11e415d83668073002c00a83c302c20efc1458ce70a0e0eb43c787412516037c0a381e305f600e46e8882680731d04873878f0a0e08ac3f78129129612a401c8ccc81bf0efc145928b19ce52b43cf90e720d6508cb1981ed07a203f406f857517de203c8a5816281bf03f43c785070aae08ac3f780df05b210aa189c42d098d0a2e6b08a3f03d5058687085070a6e06e4029963303da07a48a1930f207a155c2ac828b00fe01f40a9875d098e3fd46509167139a07fc3fe90d70a265354189840f20a6385c0b088110ad63fba252c8a303d1128e0d48e828943068472143ff87da1d1429843b78a0e155c93e87ee86cf0edc111848285433a1477981a51f810136700804d1e0108f670088dd1e01005600584bf06ce012c0a2805307860efc16f82dd05c241c425083ff002a15442a6842b0fdd005625f8367077e002c67383c305be0b74170804b028a41c425083ff074e1a9c20a84a503c6014c0a386cd251624e40cc93ed05422b4c00590e7002a057c11e43ff801612940f18053028a0eb40c783810706100481b842b07fe37cc10990b30d4a456a250c2df0961100628385750aaa1c2493c895b07ce167a1b3c401001612fc1e182df05c20b74aca83bf074e138c1b3439d966e2d1459082ad16c90d9e1e882d7073a0d9a240c6f10dd61b042794401897e002c200930f0902013c21783c307a241c2240c3c3001612fc200930f07a215d416f872d1ba21282200c4bf0016155c2408175009e0f0c16e9595080241c2240c557009e04441e183bf03da58cc28382dd2b2a2ac42ac83ad0d8254ec25184050e320e0c1da902f005e1a948598212873b0f442ba82d685430efc1d383c305ba2f243cd8481073a24d4730423d8016141c3a087ef299a2ab439f906b047a26ac05687a71b9d08f60768aa1199a323411e82a1233113a62cd952289c71a9c3c7903d0222) (q (ReplayFast.packedGroup 6 0x2c54119c2371625087e2e684dd09b2137c00983d90a0e069c10f88ed10ce4bbc25985b7057e312411983d3275d0afe28385370d260f4422193b90676117a0d3c22b09be13648dd81a306be0d8445241a3874a0f7c1e292c102661842009c0130b99028e5a783091869004e25980130686028c5728af90d3e110c395879311da219c38d845e814713fc5758b170d3e110c3958793104623b40bb886708be028c0d181a703fa0e9415f434389be136452187832bd20b343a5875915f613fc5758ad115b22c4c34f87ec802705ec26e84b3002616bc61a8c7918f61a7c39587930686101e476829b87a6569210fc63f25563124b1b8bd0802705ec26f84dd09b21e2c3b08a430f0657a43ac829b059a16bc5df8c3518f227d463b96370d3e110c10f85d30d6623b445985050a0633f44338013169d0b3616683a517fe04cc679440194d2400c53b43fb8e5645244768867123614dc11b8e13155e4bbc54842c3952a2ae45448a9f05862ada02ac055156d0e361c68a5487eb19e434086e887df060433543e98a6e30a460589cb046e384c61292ef182106fe0df8b1487cf0e9459e876a87cb0d8c3c1873d06c61c6448c833087bf0e948e043d18372312c1dd848b04e616bc61a433b815a0cec11b8b66859b0e942fb4011a622004215fcb1915d62b4415f82cd15b10ef657d8b19162e2bfc57584ff0e56044c411430b98fa16bc64a42ff87462b1a13ed5ef0a7a0a5213dc72b255623ac41288ed113e219c3498a9114ee29e453484b921420d441738d9b2b3a117a0dac22b0e564aac476889f0a0e14dc34987490a6206d448d8a91151208dc97a9469155e2aac30d875d27c6456c33a831e836b141c29b92ef12362abc11b8a8883631cac95588ed088623944428cfd11d61e2454a8a7709fe1d3c4b482ff02ee2aac0f487e50e8a1bfa061c72b255623bc3fa88e509ee2214475889311da227c436886700161d2451281230a0e14dc00b81b90b6e110c18593b9046e0ef41e8839b030254f446581b503621bf4282850304f209ec13e80a91a1607fc3fc87fb0f9a1eac42780c30e8e27aa1e8c72b255623b44338c1120ee2d1a1dec72b255623bc3fa88eb112614dc0dc85b709164bbc17d8c25073606040da81b10152342c0ff87f9074321142da42378e564aac475889311da227c34995ef243a3824a21947d008a09242628236867f57c41d2818f080d0c2e221869323b257c48d683a502ee063c113826f0d1600bc47184052bd60c2c37b85348617110c34987892556208c8e988ec846705ec65c872b2292208c47588e511de13f437e870509fe209441684f70fea16c463c8c6725de32c45fc8cb90e5635146148233067e478451287490e8a0d245e88a330a2e0c2a19fc33f02460d240d84233839a071c119434987462daa119c349181e08cc5e891d91741015639585b110462a4437e850325de015455742958e9a0a5202ac72b255623ac44988ed217657bc704829528fa059c02a42779a8a2f9a139c72b255623ac44988ed113e14dc34989df13b630cc9778c470d66188caf7921d288651f44d086d2846f059c11b4013888602b4ae5853b04ee09cc009846086871cac4118705255623ac449882506862efc1d08be327960d449fb861b061656f463a43bb95d60ede2d88c328687005c1d283432be1044e0bd811282df08ac0b791930a450e3654a85af153d0a563598294817b02fca1d807901790afe5688b1706a22b62065d1751fea0eea05ed225017a02fc15f8025019506fe57584b915e903ce0df838d01e63b321c6c1c1039637aa1c0c98b150501ce38880728387055c0e14015802a43821a7c4d3069d0cfe2b9833e84ff0e5c33640278ede1bc2010c027004104ee0ab813a82c310e40b040e78146039a063c041018d07160b28bca80b337cc0f540218042016209dc1c5027508b613f822c86ff2cc461f41a9835227c210bc4b3042d082e39d820a86f3041421c819686d30e341b4436d8872170c940436986620eb21b3c3630f41070e0e181fe85af135c26882d686870654925904c86772db40568c4a8477494c5a9823a861b3ba478f819f1b7d0c0e9158e1c86031b7caf942d587d23f2a162c2df0bb1088e504833b04450aee1f3853080f701ec4cd42b985c21a0433c90710c8e1ba421994d08563115c79642a98aba14ba12accd7198a06a467741d58e3e0474a7941c984aa268a0dfc1d5039206fc6f842a595b21d4458b429f88e611941da42979f923f143b18f9c8527060456e423d9ee2315c75e423594f63fba0afc6c702be1284728422f88ea23d208ac11515b9086e6ea8f33033e3bd2026c04d0b3d07f610d8410836f221c574418d8e120b120b1c1951ac1049e2ae83fe822b060457e40df927e41bc117404da9521494a2640159372259c4e2843100dd0046490818f005d002e00580110ada013406f80148017002c0088573009a004428e81150f3e0054005800301be000469781732a66493c1b6808104ca439c2408301193e203c0eb96791055045600a804d0072037e00095331bcd0136026800b0aee0042026c0150022002c6978573009a014c06f811503c6358208ac0df002207ac2b6804d078200440058549028e4f4c025851b1b7a0eb206fd299002a54cc8a081ea809b004402683030ad901360f6804903d2025c1e080110016) (ReplayFast.packedGroup 6 0x110434f84b302722f0cb1b88ed10ce028a070c50709ce13740ca80e1034645f481d84ca81c303840ca4139874a46d40d140e1a0fa0f0c22886e10dca0ed41df40858b9a015426e80130b6e038202ac5970186015400985cd096630e46488139010a324a09cc72b1c12452464788ed2a82219c4018c5480ab004c2e685b700aa134c070ca9f014a16ca02ac0550187004c54f407580ea084202ac5b7014a01542d9408987720e1202ac5b7014a004c02a85cc80eb077c835405595fe31bc6488c3900aa30e4649872b2292239427b88eb112620b4476889f10ce31bc3a7869315fe12cc5f381391a8a306404480750cca028e096845e80eb1b4c36c861b059601d2044c74f06964bcc3b488510a7a1c9c7604075a2ce0f140e683a5181e2f0a02ac69309be13642598a4317ce57a43c187590c36323c35980550da63064462883b1a89015635986930966087c5e1963711da42ec44f89c10c061b5c5c6823105961b2403a401592ce438413680148027004c55c85970026173405180550112021425980c309da060c08980e083072a2434f8a79150629dc5188a6b075a4202061cab71512110c28385b7156a030c1fd954107a606d413d4085a3d20212044c0550146004c2e682bf1512110c34f8a83123e246c3c584b3156a060c55b872b1af60b0c3c98177030a061c476941310ce227c53596450d6e09e436c88b3059e02242ea85d70f89060e54484430d3e1e2c6bd8a791506136418795e90f061d6430d8aaf0d66060c1f98a6a8307174c13c895080ab028c00985cd071a2954541818300aa137414f405594aa2a242838ab500aa1cec11b89c521c2264c47340a38026173425980a3034e141c13980850a0e0b32042d0e112ce1a6c187808483630e941e041a7857e2a5427f8a890f1612cc55a8d7b034e2adc161872b02ee4524af888ed053606c20d3c21f061e29e453b95e90e660b9c3ac8aaf29f21002051c0130b9a12cc0d382bf0a0e028c0d182cd95122adc53c8a7706a20b9c34f8a7714d2100430b92d911da3844555886702461d14b4f93ae857f13746bd41a7834e295414fc5b11521069e259838d01465504061ca89156a2adc7048aae8027165c06180130b9a16dc6268c2d034e002c0528113053e31ac16682bf19750b3635a82cc853f16dc05284dd2a820cea0d3c01316320c2c0d3422b84560a7a180c22b0601075611581d481bf08ac06f43b584560ed21a3c22b068d0dce1158372896308ac386431f84560c7a257c22b095d128611594a4893b08ac4af4481845653ca23cc22b287d118611591bc86eb08ac1ba4459845655ea22bc22b23e110de11593c2882308ac9ec440f84564eca203c22b23750fa6115934e856f08ac15b411f8456047a1efc22b261104a6115812887b308ac99043d18456482a1dec22b24510eee11592a0876f08ac91a43b18456235a1a1c22b0d190c2e0098b19018631342e684dd06165504616833b997632dc35982cd87de2dba061c5cd018616dc00580a50a0e09ca061c0130b9a2c6406184dd034d030e0098b190186069e2d88c6a8187004c2e684b3189a2c6426c84df018632f465d869508861e2c16685072a82069c5fe8cb717aa1acc311835105ce0cec1a18745144a0f4c22c886510c221a4455939d119a52044e0826f0dae08c45d282cb2a8d0d0e65e8cbb196e188c65792b716dd0cee8f08557093e378481d81dc859b0c2c58c40c387b20c2a009c5970025028e1158791204d004e2e685b700260294051800b0a0e09cc08984b301860afe27680e1a1ba41c41af83c28187002c8f482cd01c206040618c2881c3002c8f482cd0e560cec34980c307360afc6198bdd088a1ad417684bd01c22d2a15fc72b057d030e39592ab11da219c28385b718160fa41e980c2867730a4624839b0d3e1e5447688672c8a02b45b542cd9856312c6348cb90d6a0b32139c2f1074a47640d183c1261a05d648682e28147002c8f48507096613740d380a282270514099836102e9028e28392ef0146141c24585b70e56044c13982bf8186101c9554113985231241cd869f0f2a239444284f713aa2daa051cc2b18960cec65c40138146004c2e684b302262b845758b1707361a7c221872b06861e52089c0130226028c15f872b0b622f846198c110d3e545215fc5b118d1044e05180130b9a137425985b7022614dc28392ef057e0ec46148cb918922fe41cd872b0d3e565a1d8c69307621cac3c983d111ca382427b8c251a8a2fd21d8cc2b18960cee65a86b3059b0fbc5b6411382260ef42d78c1318f62f8c61a839b0e560bb41d885148147028c2d982379372259c8f080848147173426c84df07b2137400980a315c22bec5758b1504fe2b1a051c0130b9a136426f83d909ba12cc2d78c1317c631e46a2883f10ce1a4c05140138b9a004c1668236834708ac27684ef034646ea11bc5b3096608dc575869f08860cec5689637068723b4433845f015a2b1a19dc22b0a0e14dc2db89bd23760cec15f42378b6612cc11b83b70d3e110c2d88bbb232223b4433845f015a2d3211bc22b0a0e14dc2db89bd237608dc19dc4ef09da068e0d1830986be0d8486e4237877616c46348c6713ce08dc63242cd843e16cc34d808512cd087e1b182cd0f05004e2e684d909be004c1ec850725de14dc26e85b7043e0afe5758929162e))))) (q (q (q (ReplayFast.packedGroup 6 0x397c02080e90372153428c8f891f0a125420b87d30ffe27fa057c087040e3b6c1618ae31d55021e7828f8d02ca010402785bb14061ff486b8087084a06b2043cf0500823e340b285bb14061ff486b87fb16561fe43e682071db63e3c07481b9009e34446868f8b278e368c04380b1015e243c9b786a304e21af445e8421035b15ac060c53700c901061038edb1e0a03a402081b9009e3e3c0058f8301823e340b285bb00ca14dc1078f8b278e368c06284c9035a3de47bd852503fe0ca47c287ff06aa333a107c5bb02ca10942b590d726ad03061038edb1e0a3e3c060804f0a3a03149e38f8b0b7a124c032820f18bd0b0e060813703d905060ab81b90b7e1094032853721da0502136c34b044304dc6f1420782ee03040f54203837227fa0d7c00b15690236103937c810314dc00582fd058501f623a8f8e80f311d423d8f8b035e3e12013d4e900fa01e40408f79207e09941368f5d1e7e3e441018f05098a009c0468f8b04423e241c184531f1e11ec7c28bf107920f5c429884d1016215c3e593490546122c998846287073e2c136802704ca3cfc03c808100fa40fc7ae8f8f048a01e49268edb083a05940ae8382883b03dc01a80450f621f3469284bc8443131403c80bf1ef2099413684c51f1e3e44110847b2c2908867bc826d098a009c1328f3f006a01e4040807d207e3d740228f05011a3e2c07b8245083a1ee440281b904420bf400590aa883b055c0b2815d1d563e344968e5e811b1314040804f011a08bc7c7408d9ef213144678081009e06e4782808d14463e3a046c48b04ca09b45f88f85004e3cfc01a8079010201f481f8f5d008a3e44122804f0d9a25fc926808d244a3b6c70a92390fa2212c42d87bd269218cc0ab81651f121d8475589c91f19009e7c8804f084e108c20e8f8b1f0a3e244508cc90796009a262cf79098a13266d18f05018a18740d693511ef513167bc8f051b4603bc1328f3f006a01e4040807d207e3d74022826d1f2209140dc84c51f1a1324211913d1f0913260dc82451ef201e4040807d207e3d7402282651e7e00d47828da301de42ac782816502ba3e3423e8e5e898b059421485bb26650ef629f814087073e3428e8e5e809f013c7c743578ffa0d5c43e42bf84b227ba046c0ef01d212f46d1404f857e3e342b9804f1d560afc7c685c31f16147472f808d1c2a4d9450b85b71e0a03dc22d85e31db50236782804f1d5605b404693671db502360ae819d01190afe0278eab00961584009404f826e3c147c7845b009e3e2c2e18f8d0a7e004c02482bf03da248a027c3831f1a10941de8e151e0a116c7c785b70026013c7c48541252e4c5a1c1c38308fb14747c7442fa70a3e221dec04907063e3c28e801287073c1407b845b0b6e397c0848383018a34521c1ce5f02123c1407b845b0b6e13147c68383033a34521c1d2991db6042478280f708b616dc68a8f8f099215147c4842f0a6e3c1409b85b71a2606ac7bd84cb03da0e0ca05847d20fa0ef2265c0570329132678280f702ae116c2db937b117112fe2b484bf26bd131625985610b9912fe70a84532449047e08f946688134a5420444bda44a385225dc7fb0fb6495a23cc0f701d23e2c00c8e1488b7116c0e38eaa805b00b49de445fa532368a22dc1b903823b6c08b917b0785114694c8e1487f711e4352925c87e72fb451b43e78496484a126c24b049a3ea21dacd8d0b76373a1a8c6e70b9d042e2be875b02162d843878d030f060d4437884ed09de290a1a8c57d02161e0c134875b16c21c3c681836b002643742e7410b8bd21d6c085801f2bd2225c283873b0eb615f40b78a248217139c085433b8b7e03dc21291e103720ce619c856a861f15cc166430b938e57e2181c5890b0a41c2177c281209d0b3600985c885870c0c45c42bf809644aa152c2ef0f550a6e3c690608193111435080c911ca3422149d02516c509ee359878684ef004c2e3427385d209d4b12417f8eb61cec2838826825b174431588b481f30d4453c40c38d6a422203dc5730b0e166489f90e70e821e9407c9657075616dc02b927f0186065403d817f025a374a0bfc19504e6302cb058b4680f74f94a1d817f00f602fa139c1811de5030e0ca8c9101863bca07cc5990e821e9489f927f0b0e595c1d58ab7156a29a45558a8301f229da12fca950e9e2ada11bc23711322e643158b9a846f2e5412f8b92846315cca4b421f8e921d6c1b1873d0efa160c32742118af615fc83841b58e564bda0d3c0130ae601d20d2ca45197d068e21e86772ccd01d60d180130292165c28e80750ac22bfc57d8a55162e2b6457584ff0e56452441188eb02ee224c1f3803d15a101d68e6838d10a2489403a41a3802605240d18b1715b2295457d8ae115fe2b1c152872b05da223c68441a3832a47340e8405580aa07420c1cc79162a16bc648406394d6018c541416b9e3e071c75e41498b0e004a09cc0d902ee07aa038c6b700e1004e2cc801281c31bbc259845a818705ec0a440a382f60a4a042c1a502bd005604b93c4802700540098c9480ab462442840158186173402a84dd002a02142738013001647bc184961d2a96324c3958be718aa30645c6816b187100560098a9f010a173402a801309de005407084e7192630e457f872b0d3e028c60c839b0f2a239427b82768147137462a84e71872) (ReplayFast.packedGroup 6 0x414037426b84d6088205ac0f7016911068f089b911350ece0e88b0685232fa41d98b8e810f021c23e8a92851f1d6431d8da0829312e454881d302922ae422086b50d2a2adc54f8a790e5645242d68e0911da23ac54a8aaf10ce21b444f8825275e591497a86d30db20f4c555861b059629a4b248291051e29ac99e92e114ee0fc43a484972a4240320a4cda7029240746d344bf8b3e14b225ed06725e9074e0e993471b4d074e6d381d3002615cc6bd41d380022a4435a84b9074e0eac8c68ab7097a296c53781d314fd12f622086b50d2a1e345348a77155609d42e8944f096d12e625c8a90897703dc246800489132a7c541912311d61cc42e8878909fe1ddc53c447d8b5e2a5a0e9c72f0c5608740e9401190aa0042061c78b088a030a23cc14b25dd118e2d28aea85f3142c17c882688c3111c230445f88a2226a22dc10f239a05440a7932d0a5e14b4015807f2391115e029909884f31adc13c812c88a3002c33943c985ba0f24378414b8816052a227c6810cf203fc1d8444d85c20cea1c1c16d06a90dde2c38759070657a20b7c75b02de259a0d0c2ed06ed05be283873b21c205bc69c401b80360682181c01b06050c3e00d830e815f006c057443f8036244a13bc01b04ed0b3600d82cc834f006c0d3421f8036087a184c01b0611084600d821080eb006c03a40138036004a0a4c01b0291004600d801086f3006c1bc433f80360cfa15cc01b05710b1600d82c4824f006c09342a980360aa21e7c01b079d0bae00d82ea885f006c323442780365432211c01b0bb502ce00d80b28753006c1d4441d803617621f4c01b174d0f5e00d88e28637006c18d43c98036218a1dec01b12a90e0e00d891686ab006c85f434d8036157a19dc01b0c9d0cae00d9302863b006c9d842ef803640aa161c01b21b90af600d9372832f006c0cb429f803633ca136c01b236d098600d91b48443006c856420f8036143a103c01b0a19080e00d914a8327006c4f14085803641c2041c01b211d01b600d907e80d7006c2ae406980364122017c01b005d019e00d80828097006c5214049886e064a00ec085060d006e024801b003a508c0c94049a60e01a40338049009601ac03681dd125507e60328b0683ef0b3c01341c984e204920d6d279238e14b42aa874524f906ae78f81c11dd1052eaa09209087a4234130875d0d8a5214283953b02da020c0d584a90296034488541ab8a0e54ec0b692090aee1d743629485087a4234130808309c2135c00c9207254637943a2844d089e209c14081a1005e0bdc4c841a18e924dcc413419d8b3e14aa0a0c39b2aea4aba086c32b1156231c06c810d288609bcaff413b8d5a5062086c5d30d66188c19588a9115622dc463843f20b903162ab834d0a0e55248ce40c19dda3eec0d08f2a81430fa405040b18a0e555a057c78f0d4e115a047c2ef0a9e4732043c065149501f638486ce80f3332436088f4809f295414f8a9e808319dcb0840279e0a01e476d80411f1a009c027926f1d55013e0208f8d1f1e147472f804f1b4603bc03e845b097627fa027cf8f00fa01e476d845b004e013c9e38f8b0b7a292a03ec0791db601047c6802708b6013c7c7851d1cbe03140d593c725323dec7c58e15092616f457684891606000c44d407980fa03bc074807880fb3e3c0208f8d0a3a116c5888e5e80f311446d14041809e116c2dd8b07004f013c68981b91e0a010470a80871d56010c0ab80271f1a01e46d1803101de01f47c5808f1db6025c7c785bb0a7e02bc4838345121611cc232846d0d863e141a18421057a07142b584c910fe072485440af804e3e340438f050b76013c2ab8064811f010470a807d1f163c1403c8da301de023c59580271f1a021c75581570372013c086819f134e114c4838f8922ee4d0203ec0271f1a109478285bf00f2368c07780871d5606e4027853f038a1324110814080f3009c7c68f0500f23e2c2df80ae80f3010470a8079004e3e340438eab0a823e24027807d120d02be02780c100f3010470a9225015e1fac44187e7004e3e3478280871d56055c0218f8f00f216ec030856a815f010470a80fb010e3aac782831d22823b6a047c0411c2a02bc04787fb004e3e3478280871d56055c0dc8f8f247e3e2c07b9386815f1f8c0138f8d1e0a021c7558157037202bc7bc826d077902be7828da301de1fec0438eab02ae06e426481f6804f3c14057926d1e0a021c75580411c2a009c0dc801902e205cc72f8f791f0600fc3f087f92cf6117a057c0411c2a009c0588f8b003205c40b98e5f1ef2010470a8f05027603bc057413b810e3aac0848f0502763e0a058cf05010e3aac0ab80411c2a009c0dc80f708fa397c0848f8302763de40b980b111721f9c3f088750ff207e406280fb097e10ba058c04f0181021e0438e5f08fa3e340588f8b1e0a16ec0438e5f009e05940328537067502c605880411c2a3c142dd80871cbe05a40f18049004e06e407f8083082a10b47c4853d038a3e3c99a861c8163010470a8f0501ee03bc7c580af9b46023c91f8f8e810f010470a8f050246021c07b80ef1f16368c04789e91e0a009c0b68478810f021c0208e1503c63b6c782819d0405021e78280411c2a078c5738eda808302bc29b8f05010e3e3c28e8e5f008203a40dc80b11b5a3aaa058c087015e14dc7828f8f0a3a)) (q (ReplayFast.packedGroup 6 0x71c0238e71021215141ed9170808f3c5425c8191000a0e4c7de8eb51e2a071c0ab8fc1008e3eec2928cf11f6a36d421080ef0671011e0028eb5038e3ef41c98157001303dc2128338800b001402f8009008e043c1668064808f002402f8005008e00740af85cd025e52cc0fc404780120b3402f8005010d002602f80051e2a0024023931b15c639c402e8ee480bf3c547e085bb1f7a16f47dd8439000a16dc0b6851d1ce2057428c828b13861cec0a98d3115c605343208ee500560eec3b8928726b23f0c7cb87dd057e3eda023c0051e2a06e40e0920f1dc9003607b820b1f7500260028ae3048100160238fbd1e2a059429b85bb00123ed4210856b21ae1ff40e28005001a3eec07b8d2708a64894a5981fe801b001408180bf000a011c0048475093214b2002cf15008e3ef42dd822f02ca14dc0048fb5084215ac43c87cd000a3edc0e28db501de0f347dd800d093e03fc54693dd03f900360e28e1f29664dba004cf15008e3ef42dd822f0a6e07140048453001a3eec238846d0d062a92006c16501ee349a004c0051f6e154c78a80471f7a05942dd85371a6249f43a2828100be3eec212856b10f221ec86b800d0fb61ff491284251e2a03dc0b285bb1b6a3f042928e7100724a2405a8009037245ec100405f800a3edc78a80471f7a05942dd822f120e387c00687f910f2280c00e81270a4a1a0a006cf15008e3ef42dd94b30a6e07141d040059e2a011c7de81650b7608bc29b81c507e2106c2b5887910f6215c59590f507ee3ed4006805f1f7602dc00289c5194102de78a845308e211b46da86831805001602f8fbb0a6e011c7de841b038a3c540b285bb0ad621e442b83f7078e43d47da83fd10fe02dc00280ef01d236d49128e1e816f091431480b708fa3f0c013934d049e3d2202fc537038a011c7de841b1e2a05942dd856b10f2215c1fe85fd21ea3ed443f887507e2412c69880f70976133412286270d9a3f0c0bf8ff8808f3c5402f8f15008e3eec2de80f7079e15347db822f0a6e07145528241025e387ca5987d312c904be0f191e1253200e2023cf15025e054c023412f9e2a017e0ae81ee808f0f3c2a68fb7008e15242a78537038a34c47e0851d0a32146c738801d1f6a0a2c41390f510b2215c3ed884f0f6204bc508824500be0bf42f092551e910f3e2a68fb7082e117a0a9c0ef02a636d2117c22f06eb15cc2e643178b863f02105c0ef01d20c5c6da91091c3d07160e2820b045f09647e0420b838a122c7dd85cd091a0f3a0e2c1c504160194117820b838a082c78a83750b7a16ac7dd801d14a90dd678a8b070382424c77241c59e2a07141ba8fbd0b762c1c1e2c1cd1f650dd60e2848b1a6215347db848d092a3eec70f843906e907160e2822f841639c42458f150b7a16ec7dd8fc11f7a10e4117840d1b6a387c0f184fb11123b920e2c1b90a6e082c78a83c51f7a0f647dd8493038a387c0f1815e87b3082c00e8aa4878b06e41058e7109163c542a6840d1f6e387c24681e31f763b940af83170bc5082e0c8820b00a50c5e69880f501de03a47bd8db51c3e4894998846708ee0ada0e2c0f7084a0712105d31b1a621d241058fbb091a3edc18b812884170b3498d84c50e92141c29b8fbd1a62082c7db855302520f6418f83191942532472983c4841713145528f1502ca47840dc841b092a15ac70f90d703c61ff410581fc898b3c5425cc5bb1f8214747de449980a61d248ce449799e232ca22fcfb50a323f02206c48b092a0f3e2068fb686af168454a40b79f2e094405b42019e2a00cc0b290eb1f2e3c540b2820106ae287205bc0b71e9109662e18012841707fc0a9c0f701d23f047dd93351c3d049e7e085371f7a049c2b58cf12275049e2128cf11f7503ee0369492816f3e5c12582591ece1f047e140b3a6de387a03fc00b1581016e1f6805b012a52a202dd14700b61d141f6807f0e3a14c421e867d0d5a3cd422386590b1a05f403394a701f612b203fc127016e01fc03b91470d5a1d141f68f3502a61964059805b0b1a082a0a9d4a92366103a093c0b700fe016c356874507da3cd484d9147200a24fc20786592042117a05bc05b0d5a1d141f68f35228e40140be94a7253202dc49f946b0a02103c01280b9136640849bb84a88203100455c40b787da1ab48a387451e6a05f4a539299200a08940a987f107da1ab48a387451e6a05f4a53805b00ce02dc0938779020105f621d84d700cd054e1f686ad294e4a648a387f107da1ab4a539005044a016c3a28f35228e019cb5580b7024e01ac080876d093a0f12080c6ad294e025409d405b8d5a1d141f68f3500b62fdca54817d079e5aac456405b892e14742ce86ad0e8a0fb479a9147200a114c02d843b09ae11d432c806900ce054c09981690a02096c080879119b60eb494586571a5633a468b8d011a463384660824b084228b2080d005228e10ec356874507da3cd426b806702662f7c84d817f08bd016e1f690050d5a1d1479a94a702fa016c8a3849902020c9419483c489334a649b184a882fb01dc099817d0171125e356874507da3cd48a38447090e42bc4ec8103017210ecb5480250cb21634a4881330a590f462a783d088df1b3493a43fb99a634d42928d46879711c4219810300f20fec66441ad8a0e06b2106c3cb277611bc9be860b041a12641a1447d8866) (q (ReplayFast.packedGroup 6 0xb7400f82cb037907168f08054815f131c1df838907bd009601281b905ba02669e781e0804b03cc0e181b905ba0b8406d8e77004a008c04c80af0b3e338c20741c38606004a0e0c0b71b7e06f61ce80ad188a2f6c5bf82ad181106ee64d879b194630f489188ed11ca205427b944706f62cfa0c9c4c71c460f7a0c8c2df05c20d8411086e88313062462985a1189d06262d381bc82eb451c1f686ad22aa121c21d927a82032a7c0ba836f020223443c8818914d2064c0bf81911529064e2cb8aa5156e1cac8f688ed217647645358a7905322a544de8aaf1382186c8a3967e8203165c552835702ea062453b8a691b3616740808193156e23ac41287330f2205fc17282f70a022aaca4a821d07a60c440919020832723ac449882503262aac0cec94114f1064e8a3861b279629e20c8c5970b422a920c4c59d157105d62ce8ab90b2e369c541859702ea29a42458aa508a60e642d28a55156e486c14c88ed152a42ec2838479155e016c3a6967f1556341c9a282952c4e2ad4a5c8a6a82eb057c555859d10ee00141d6800d09122a520afd14500b5052e205814b0aad05762b985c882af15f4166413f954a131c299841d0b3d04262298743021235f43a192c3001602d2084d40b08922eda07bc27502861edc0fa40b5874e0652043c5b7032a24e402b85c5155a4672041c0030a6501ce1d680b480772a0c53c803b155d00a61b183c3003f00040418073003e0eb41df401f82121aa4014808305be0b7400f813f010e03dc37093bf083a135411584110c421e0a07bc073027e002c17082df010603dc552812f098d0556646824d1ec5042601482e105be020c07b8d4080e7020c084807305c20b7c04180f7000204bc0aa407385be020c00f815700e60b8407b88f721c5042616f82e1026604bc084415785c20b7c09782e105be020c07b807300ca1e0c37384c682ab0f9425f408181021a62095c7450255054e397933c814310dc050407988e201e20a1c39104e5044e2bc8112827b1a24227410b8f220be2014c029010f020c1df4029810e020c03982df0002042c09e838315c605b4042844d029a10d41fa8029023225ac1148368827b04f40858083027e050ca5682d514f1050e08582e105be020c07b807305ba08ec228413f85c20b7c04180f700e6226a09ec2e105be020c07b8073003e46cca1d840f21c504be2c5858d00cd042e04381710b160212043c0830f061b9cb3a86e30dbe0b8416f80f700e6007c16e8459010e01940fc8291088236ea07bc19300260d443c1408385c2012c326808307ea0ee407b83850e32258a07bc363077204ba041c2e1009619341b58363077201cc00f82df05ba00041aa84db0dca1b84219841101061cec4b18373031a40ec0f281dd073e011a041c963031a1c6481d838680e70b7c170875b05d601cc025864d271e020c216855481071d6c17082df05d601cc1b584230e220b740259525205e19341dc9133043e23cc085853700020fd41c280830cae44ea041c7610f360d9c7d68f0f1f5e3d1c7b28fb102ca03dc01a8253008a15ba039c2e105be0bac3c1833b27320b74a7b864d0dc61b9c36f80730eb644cc10f88f30216007c88888c1028605141d880830d1612b41f940838602084c0419138825f000405a412b87d610bca684127aad22ada08ac5750a0e575421984d10339043e1788174821311343c140e9844608f205fca6b075e2a0a05bcfa11f8e1d8c7e640b58cae0012051c115014605e460b40b3899e2d1c1cd8b6e811b0abc30b408181020e6c1cb8b6881032d0c1d18c2680c3165c1f691550d5a3cd4177405fa53235f202ec5730189010e3ad8f1a801b15dc8f44005801a3ef400285bb1e29001600680050726010c0068fbd000a3ad40238e710212017402f931680bb00347de8047084a00747dd4043808600347de80051d6a011c738810902aa34c4879812b084a1084214841b0fb23eec7da8fc31f6e1f8409f820d1ece0d047d94043801a00141c9400d800a3ad40238e71021201742db8f15001a017c68a804301023eda021c05d008e00747dd893d0086018402f8f15001a16dc0028eb51ce204240aa848d0a8a15a409e8e1f0fce489443a93808103011c0af893d27a2010c013824904ae093c7b38fc3011a3d22021c05d1e2a00342db80051d6a011c73881550066010c0408e1f016a00747dd80b30f7a1ff40e140b580be017478a800d0b6e001475a80471ce205540198043016a4cca040c05d010202d605983171f7502ce02f805d1e2a00342db80051d6a011c7388109083e3ed468a80470a320c1a040c05f00ba3c5400685b7000a3ad40238e7102aa00cc02180b32665017602e8fbb008e39c40028eb5016a3c540dc810901ee16f468a808103f102d602e8fbb000a3ad478a81c70b7a2c1a059c047253224f202ecf1500ba3b947e08cf11b6a02d40028eb5008e39c40848155037604ac86687d908a61f34059954d0b3d02d677280471ce2125c150405d80ba14dc0028eb5008e39c4084815500be04f43f087f91e2a02d4b3d8db4816b4f1c7e040b38872278427881891b6a122c059405f878a3c5202ec047003a3f0404393c71b6a001475a80471ce204240aa8f1500ba017c0e38fb70b42169c09587d90f9a4dbc70f849f1515017e78a80051d6a071c02387371ce1017678a80051d6a) (ReplayFast.packedGroup 6 0x28e87380a324fe2a2405195a3187a04a60058aeb0b4a30e2051c07b21ce2a2462481291772002c575817901462d2a094d0e7187259648738a890302312403d8c3d0b4630cc2d08c3508c61a442838bdd0ea204ac2b087510f1a4bbc623950102522e02095c53721964bb4971934511be30cc85d829508f2311a051c2e9096e09d41c894dc810f1dac23a829c80f7439c0008ab70116000403d8ca1010e002cb2f4087800204ac615839716d901ee3a080012cae59642cc807b227e2f4c0aa800b0212052404380a318123104863821d02463b5c56587d682ab000455b4149800204245a4412b87560012019c033156904a6364810c81db3d147aa87631eb1031e33e951c81772d7c40b8b58815f5814650400f801e2fa2052c17502fa4552050c29b14f1025636480a08113161c166407f872e0012017c0210032123c8264021877e0b84010801905e2109c04486790d020fd48ee81910862044403c402185e21d24197833301120d8415c820880331d243d1802f00320bc41df890d06c20c24010403586c20d7c0334021883a0082017d04d00fe0bc43a4868b05120a1c10383c1020a00d415c80670452177c199802f0222477203fc361077d014e04b89dd0aad00862cf83a880330bc4029900b08720bc4029832f02e60ccc1328019058600843c8859307a200740244053804210e40b8805300ce0b0c27083f280f31a2c144828707ad014e178890c80430bc43a48791280e4134008868b0512014c0b885210042242c1a3811a80a74134340931108720bc43a4832f066605cc1bc826505860064114936d0b263744107403584d22422019c149151100b6019803100a60a2c6b7807f006600d40298e59051600b42f785f1012a00c46b780bb015e1bc4375843300f100b604a8033006a014c72c80311ade0a2c19a8e5d014a02ec01680af24fa3a1ca9485ff1cfd0296018803300a635bc03f828a812b00c401980531ade0a2c03f8095014a02be019803500a639640188d6f0516282c66489191801029604a8033006a014c72c80311ade0a2c66b80372b46283467d85ef07961bc204ac0310066014c6b7828b287601fe23d8e8480a701fc01a803700a60c947a883250149014e04a8aa52076014c0058b072532077204ac0350062366419280371b821494552903b1af901fe5528095006201fc0298d7300162c1c0e38d8c812b01fc04a8aa480ff00d401b807f1ea202962928f5680ff2a94194800500fe14943a18a0d0746252203fc031006a00dc6e08f51154a01fc04ac05300162c1c94c885080ff0ca41df406facee172c5834069a3c22eda016c02d2699015e366877480ab35bc1828d988093214452a404183d603cc58340258d52120a00fc041004a0b7400f93cf00bd007e02a8041003e0b7c170804902e24e141aa84a907e50126024802529590156181801e8083007c00595a3008216dc10880a48083007c16f82e1004a01041dc80490016587402a8057070626640f184a900dd015ea56811109490156012804d80be07aa024d3d1253207aca1d8025012a548c1f94041803e0b7c012837f02e20d54042843d05c24e142c280b50082438a00fc01f004a17242998ca105ba0b8402483b9009a1d24ad183a500aa04cc0348057233a1e6c135829680d307145834055a38e029444d404d8a6617240058b0700aa014c44d83f3105206b2024c0250b9214cc1d4850706fe0b7c17083bf00920c74a1d86828093002c029903b07650096034804d004a16dc024849b00df02d48714049809a00942db859f098e13548718049009a00942db859f098e11b40c684e508ca01fc16f82e10a0e28942ac870b0e9201bc0574025809a012401281c3160e07e42cf800b0a0e044c05a87490576021205bc38303d102d62bc8575010901fe03480491ac101a6034929927a207aa034c095009a00941f981a716310136ad1800b00fe0134ad1800b00d20e9c024816280ff01a4ad1800b009213a405a81ce80d3568c0248069011641e4a1d807e80d3012407695a3001601243b5804d812a0fca024c025009a002c28e8013160e131c012804d001614740098b0700920b7467893bf00d242941f94069804a007c1da82b103fa06dc2f583b909690136ad18025009a070c28e8b070266167c16284c6809b0124af8804d0b6e004c1088056809b568c034804905ba02dc67886e50dc207ac0268410816f012416e82e1289207ac292859f0d52076a034d5a3004a19d433e859f0266021416289b103f226ec3744049a7a2147400980490f1e4d2c2cf800b0a4a04cc162809a8093147400993d105ba0b840248ccb279e565400595a30099012628e80130222009416e8049160e07e400585070226149cad180852a5e02dc1a583b9063207b403481290f92388c3cd82f31f56386c24a85e4816f009428e801300922c1c00581f905ba007c6508113010a0b8409595a30a4a04449e8817705960efc1c783a51c461e6c05b843b0dc60c04241826f037501a628e801327a207b40b4808500220f742cf40498a3a004c16f82e1098e012481d80692b4613942cf4049803e147426386e50dc210dc16e93bf02224f4416583bf071e1494024800b03da5874194816903260ad445d8085058a1054216861503820ed40738155037a459c2dd81f31c5a3f846bb8f77092a0aac06341bd871e)))) (q (q (ReplayFast.packedGroup 6 0xb547638f311ba603bc4cf40bf85be007c05f8145010a15d409f40bf85c20b74665801f03c22952016c11d017e00b4583812703c100b60f1802c817f4f4407b8b0703da03f4b198aa500160e940898c9f094a000c09880170aae02fc21541db8626155a08ec01f154900b602093d1026e0ee41c78aa500ca007c005961d001a327c0018009194206f4552801f243623ac44988ed113e0b2c64f827b16be1a840288537008205c494581db005a186ca3b8c5e805b32840de872b005a2d7c8a3885d22ce003c94f8c9b01de1d4407692ed1a16086408e852883b7141c23c8c9c837f000c0c3cc9103b62c520c2c1cf000901be03785c909ba15cc2d9415b87320dc2054c3632c39000658a8001030e000434986b5091615cc2db8537037e2bac57f818504b229547f3816511da219c44f93af2c8a56dc36986d907a602a430d82cb04ae28940ad91e11909061e394873b0e8a2c5c5758b0f097a4522000c48b000106162b991c723c20172050c573137226242698259014105ae2cb837682cb48c456340f781ee05aa093c0972129047621484210509030e06a809f813e2a5205fca1b1ac204740cc40bd803e0b8a019c09f152a00cc0068ab6806706ec34986cd013e2a54541872b14d2072413a81df22c229ac47688eb11ca42ec44984f714f206842839503155e07945488033153e25c4061810115564af4696409f94f229a40dd81c9017e027c55a8089156e1cac8b088e509ee2a0c13a90b9034202f452a409f817e02243668a8314d209d40e481bb156e1cac0ef916114d6239427b809f0c36049c53c90b9115e451c52a8177282600ca04fc1bb156e1cac8b088eb112623b444f88150a6e097c13a86a1123e246c19e87670ace159453c8353013e1ec4168960d0cb9027e0dd8ab70e56458447284f711d614dc12f8275123e246c3c682ed115e027c54f84ff030a061c15240bf85322a9205ec0bf05ba54c4aa59081017a06441af830904ee1bc4083816483cb0d341c08a5483bf07240dd8a830e56458447284f7221a29e20dbcab7036e2c5c5d182cf013106de0db82cf174506de0db800b074a362c01383b91f96077ca24830c83bf339c835851d03a604a465041b7800a0e8c0db4099804e02640bc408f8e92023a0eec2030785076e2d28c9e8313062444a41d38b2e16dc0b880d481c70a0c0714165887a05cc03340099d8e3f2c0e9800b0e923fb429981450a6e06e42e48f3102ca141c297919d03b600247f441db886607641e1961d04061e6a0ecc323261a00d20e9c5330b922a92086c78923c90006000810c80e7000403941cf800221da09fc001027d073600084be83930004123411580020452059c00101650236000808c838f000486d4081800202020e2c00118c5070e0008b9e8383000489641bd8002328a0ddc001157106de0008cbc8357000465d419380022dba0c8c001075905f6000859e82f306ac0e681d91da5032e21d80ca82e300042cf8573002505a60008b1882ab05a46fa91e102a905a66fe83271bde47840fd402f874a00ba0b1c05f064d055628f847e829316ec251414384b64b6c87c412d8d460722043c087187d04aeb318b6a82533f1c2dd8f1e821b588458c4109ac3a06c421f835f0e5a374207cc597046103de0ef81cd1d35038693782cc81831e5c3cc86f70df2198c255837c8147017c6ff8ed0814347840d6845a8117002c552407f82e61de436d407b800204042cf403b87c603ea000c03b00fe028c0e980010d56416c55280a10d9201ec060808b15061d043c686950f1e2a7c2d085a5152a29542838991155e0bec08640a180fe29a401d8a6b059e1adc0608a7701162a0c0519561118a20ec03192ca8003022c03f8a8300f6030453b803b000229a4555812705d20e4407c90d28077030403f80a308a6022c00080e10d4e49fcaa68aa5150629dc534838f153e1a8c22180f70b422a54ac7803b155e186c2e9953914d61aec050403b8002022c051807f0d4e49fc0608a7714d22a7caa6838f154a169452a80f708a6563c045807f0d4e028c229803b14d654e436182dd29c60d6c322950881ef2a0c55284531556168454a87df0c36100cb3f40e180fe2ad2060c07f2b462ad41d590252cb201fc552808b014601ec5558a9f1506074c2d08a9514d21a543c684c3088609e453582750b4a04b452a86b3069a2aba03fc0a30252030405184530116307c3a0807f160e320c0848c9f2b461a9c00f8bc92b262d7c22580f7028609d41f78c9b107e1ac407041098182320c0458c1f01462d7c1f7827f0d661ad46398c9d18be141c23c407f801603041d5808b183e01fc5af40c182120304ad1800b0146114c04581a5032a4f9415941098146030408495a30016022c0d281950bd60ac428e8d60818303045b580c10146130c03d869501162d1c5ac878d088616842d28b4f158e141c00583ab23f62ce414986710ea2168c13c8b4d164611e40868b668183028c08485b708a6022c03d8001015a04ac261814900160eacab5800501820e5c6788c230c56567c6ea4149834a06547768cf11afd04ae0458c29072e324400285a50756002c58a40c188a6130c060940b1b9104a62cc81088147028c8738c43227e028c8738c432ad6439c61e81291511028e04580a3181604ac357905a8257022c9648c1f18322a0c00585a515c1) (ReplayFast.packedGroup 6 0xac011803707da4014356874500b61b14033853100fe01ac12a849c80d70cbc0ea808680cf016c362806108ea165c03d802b00461ab43a2871d09423582030d005044a451c13383ed0d5a01846c9852d0e3a142c035843d00da45542438103012604bc0338abd0b1241043ba4061a00a08948a382670e8a04c4099806d00c20292015c02307da451c040802b200a01e6194800480571d2c30d81ab031a15843b683651971008e8028225006e451c1f686ad0f22008c8a2815f082600ac3b6801700da01e41a191d90d9500ae1d29005044a008c8a28037228e057c209874502160c6c1f6806d080e1ab41308091090e165c0c440238f2200dc8a386ad015618e401186092086181c203826d0685008e01b914707da1d141d280af0056008c0858131002e0fa49b4859700fd02be80283ed006e08941d282f100f20c6c1c5818f030502ae1789005044a451c13383ed0cb22af421d8431002e03ec03c831b0122586a01bd005228e099c1f686ad0e8a00dc3c880af05e208944de817f00b6196455e80ab12b610ec00b807906360ca407d8091071500de01b80afa2ae01160d78186806f141c1f69005006e01143ad831f204101160579005228e099c1f687450cb2256c1948044815f00dc80285070eba1274022c081000900de17e91570a0e0fb480286ad035619f43438689015e05d40408037058232e4002921b193e0ca447789b109620ffc66b87b5096633142b089b70352170201bc0af0e26141c8a390050d5a1d14819803701562af42aa40378a6e40148a3826707da1d842bb9021047204cc192832900ce345c6918d2b1a02039401b8167084201141f340af8a6e0fb4229805b081617f469d83d51a6d00ee082803b253d018e00f9407021d011e03e852d080e04d2010c01f008e00141df80af04d2018c01082e3138e02d41b1808c816b05cc2c981092a65011e1df80af02e609a41aa80470b9502be0238021077e007c2998aa504ee0414b294063808e00840318fca808f00841df804700ee03f408081710235011e00f965280430efc16d8021008e01ec0098585032d011e008885522da501c284916f0e22425c474819680430724002401f803e003c18182cc803f007c0468004803f007c16f82e1077e00841b08035015e02d41bc841d086607340e48046816b008400f80b7016a027a05bc3bf015e007c03d9675154902be181830904ed029e21d84c6813350b4b3b408580fe01561df8051801e0f0a024c1910009010601180da807f078c093403180a2307a016c6930d2e064a007c02d0082003c2d4402d801e00b400f8672805b00c404281e927a207b407e9633001e06e402083b9240203a401f807b2cee10e45f78ddf005a0a7c057859304c61d84438948d01d6098c1228a1b14e6012441980ef00aa20d201fc3b903da480407481e927a203f4b1981b900160bf41d28d7901ae41ac01f8263017a03646ef8ccd03ae085c7288f0104961fa201fd4ad01ae056417e8331191a1c9415e835910621f8401f836d068a11b40c5403f999a075c10b803f1ca100c604281e927a207b402083b90a66131c03d801f00164804016834505fa0e9414f8a2f01d20ed459c8031014e0264045811111f5022e0a483b4810b003c020808501162b8c299807b00160e94571853300f6131c0f1811727a20ed408d931b0a2625343ba86c908e60524677848081333c34796835d1e65022e020801f05be01ec299816d01150216007804103d602140b684c7005a438c02084c70dce14cc852817c805b00b43ba408583d6003c042814d2636046404c872d1436114204cc00f03d61cd44e3408581fa010400782dd010a564436084db0346131a045c53306aa59da024c7231e8901060078065112100b606c8512801f003c0168041009205140f44041801e00b4020804982f22c1a020c00f154a007c00783b921c232840248051193e06f4283802d00820b2c1c78aa525320c3415882050f361d8c10180d9090a54bcb4b4051874a022a024c00f000602d464f400f801e01240df8049001e14cc2638cf100a202644a6877508e611840ca807b032204cc6b0409980a2131c007820303b647840b0405180920ee42638051053e1e0c0828533001e0b2c0b89147138e026412e8571162e42348b381870b7608d2028c5130093007c05a807b0a65003e007800b00f60122007c04907720e940068171001e01ec0f59299061a08146b0851d06520ac426383b51ca617ac23284730436067c3b18cef056e362a024c05100160122057c10505c60e0ca6a40498a66000c02440518a66000c2bb83b9074a0144024cab52cee0b7c02480b680a3007c65c8c911f963e9c0d5872b17f22dac61483370302056a007c04927a205dc1dc838f21c2003c001851d0af215d465c81dd00f6002c06b906b074a070c4d58bf90e560cdc1b88c28801f01241dc90e102e2114c283802d27a205dc1c784c702520ed4236847300f6002c3a483a50226005c298928b11f60a7c0cc832900a2039caee809d017e0b6410182d72a5e10b411f82c90d6207044ca800f015e02ec13a80dd115e459c076883f108616ec14688f11aee486c0e240bf898e041405e8945038e362c93a908d22ce03b417d81f30b760d941fc8fd880934f441dc801f017e01ec08e85b90091047616e9595029640bc0dc801f0a6e)) (q (ReplayFast.packedGroup 6 0x342447688e51c4a13dc5488093154a01ec2d2800101ae2a2453c8125115e04e45354029804200a453b8033155e00c430d806115564ad45344033804229e40148a7705ce007c03b8aab14d201bc96c403180422a7c0188a6b018a2a944b383568063008400f803b00522a7c0108a6900561a8413888ed1c4a04945488047151100860188673009e00cc051809b007a0efc010826900021cb40f0403d8062027c044804f00fa29ac1c783a514ee06ec5348ad511d601c444984b3007900ce019804f809e00c41c6806929a9013e0188d7a806729ac01382cf14d100c6018803302ae021a018c03103762adc534806d14ee400c475889314f24f2c30d80812412013a036c03314d22adc01883a523b229e4535860f10360cac557403180660dbc036808d000a0c3c018807b010501b60368033806601ca043c79100f605ba03ec1b714cd00f613b8561007a29e2034c09f249205340b682cc80c7018c760853f1fc1010e0dc806902c501060ca80238002338c00080f300824784011404180860104043825902b9010e0208375010d01060218041010e473413b4041808201cc393807d243e010a020c043011e4a64435809f23b20102047c00103a2021c0478012814311b42634087810e01ec01191e1000211a407940879c06000203fc46d02f901f6340868b01c60a0c09e84a680eb33bc2dd8d42809703c407a8d8c808707440f4800080470744000c04302d200040d38022800305a452a804b15d6059447588e5110a000457d8aff09fe1eec570807d162e02a456c8ad1021a01d203eca5502d205940008afb11da42ec13e8075962629540258aeb000201d49d086c50faa2b1a03ac00102d201d4021400182d2012c5758929008616dc29b800115ea0284aa08233162d012e52a804b02d2010c03e816511da33f49d0909b161e165c663834f07a625cc959816b162d01f602580430b2e29540b49157161e352c0b288ed19fa01f41e992b302de2c5a03ec573233a01f4296874908ad018e29e8ec48097010c2cb8086808705a456c807f15a22bfc563900311d6224c41288ed10ce0324007838f004e010c58b815312824f2c10a8b0f0c3605a49f180d3200a0f4c36893af15d5010e064800f004e05a4583807f15a22bfc80185a115f623b467e875b0aee036c39c80630ef6010c16785a30c6e19240258ac915ea034436494fc81b72b445878455240901fe03f8ae1074a03260b4800505fe295203fc36f15b205a452a839b158e09d491888e509ee0694457406f8696032202ec01f00ba01fa000c6cd0001008e037802281af503c01140d3a782008a014c029004500be01780228197050c01140198032008a012c025004503261478022818b0f2401140c38d9a04ea00fc01f004503063668236817f123c01140bd8d9a0d1205dc4c1004502de20c8022816b0b4c01140af83e2008a055c6cd1bbd02963668abc81471b34289409b8d9a271a049c3bd0045021ea91802281031b34b3e407fab12008a03cd137004501dea6c802280cf444c0114063a266008a030c64300450176360802280b71a9401140538d9a1b2a024c4eb0045011e26a8022808b1b34328403b8de2008a008d5f1235a02741d2885500224c440d8804522861a0c0be868b0cf20e94946803b261614948074041829e054403b8040808b0e940314019874a0062015c4010375008e01181b919222ad40bd85af18f200ac2b9804908a601140e5801304ee028c0aa81ad23c2014a022c04908a60114023802319222ad40bd88ef0fea04ac0d94049804632442d78c790b62319c01580f9189100ae0158022808b2ad41a481aa8047012458a8ab500160bc43a480450b6e03543c8802318ce15ccaa0817f1962074c8e381312be247641d28277067e08c4a05832d01961014095845c809301141878b15008a16dc06140238046011458a85b7061e035453240478356448c908805a8047008c022858f162a122c0d58c79174215cc00980c502ae2fe40a2814719721cac0238c2923b206ba023c507192206ac176815b019205dc65881eb0eba54bc2aa80d304061022011d41f1922111402281ab0f12011c000802316165824afb4047808a15cc283848b02ae09dc009805d028a051c02381af035632e439585730d7a1a8464884450e92471c8ce8ab502460f4c1fd90871851011e1518047035e57c417883a5067e089c00a963b07c20c2c4ba4045830e06bc55a8049030e0114033806100d715e42ba810880cf061c033806b00db0e9401081b080d706ac1d281b1000a018c08283a3098e2d6a033c045156a01860d58cb90e5632446148bf907360604176837116d5011602480450a0e1d6c20385770e7632440d58c9f185201844e292ef07e232c45fc875505da2ad41cd8181018223b44728363217613dcaf1837d0c36199c3004061aada3242024cc9100c2012458340618e42019202dcc49004632a2024c5a115ed00de187809e805706e40c34023806e057c01b9147200a099c02d86590d8a111c01181ab01be1e44015804880b700dc8a3863900b500de01b94208057184c1ca83991659008e8028023010201e401180610056019c035846b253201b49c6805a80db01842cb8037031101ae802822507da1ab43a284af01f6026c17a850b05020482033c0610b2e00dc0c4806108ea451c259859700f6) (q (ReplayFast.packedGroup 5 0x155c0318055006a134461a80ad1355006e001801d012e011c01e8073005a147449c817d26a6008402a89b106be0d8400d802d008e00c4998846b145615d445f96668007007404b80730e92011c01e802d01b200e428e80ab136224e4945817d0a324d4c15e801b21c615d4001875d018608b419940398336011c01e84c7017a155c871401d92724a2c00e802d0a3a07b402c8ae30122000c01c401d803a00b4023803d02fa010c9458073098e01d400b84730332027404a846f00aa4f241dc8184803b00b4023803d02fa010c9458939003a011428e8021009e00c601c8003006101160168047007a05f402180730e92131c03a801708e6120436281ed00aa015c1b996611449010e28c80a0803b4a2c121802d02fa01cc3a48047007a010c02693c708e6008403a80170902007409980550236076408a8052803b011c022801d0116003c7008f331e02009c15380c0804300b428e801d001e000c01081f70ab501369458939008e00f42638037136201340018039009f024402c404d80e61d2402380310ebe047a021c0c30d5a17ec8ad80a5014d00b6021800b008e013c016803d00d60192016c04d013200b2027c533009a010c005802d008e00f49e881b0809b010c00580470d0601341d2803c809b14cc02386830086000c03294ad19ea00da021c0430002393c07b404380024a640f0402d809a010c0004021967200840c98b23168e00b40a040478056002c1b1805100562604005403f800633d201ecc1f194206f43958be905da1fcc0ad8b5e806f131c28e96768063001c01c800f010a00c2019c321250900c668f803a80430e94010402f801600ae000802303c2000401f80f68053000407080f68043002c003c1bb005200840188aaf003e01dc55591b911ca13dc015809f150601cc534807b039e09d46a58a790342001c97f402b80422a9454f807b005e29a4010801f00ee2aac53b821d0b423d5c54a875d019500a60108031155e00a455b801f00ee2aac5348037005e29dc046802b11d620940ce403180522adc3a685fd153e29a43508031155659fc95a8a770e9200cc552807b0b42341c0da80b1152900ce5348031155600a42fe967f256a29dc2e98ab7153e00840198a6b0d76011c548805d1512110c01e40478d7629a40188aab0052174c55b8a9f088a00f699288a927f229e2019d1d9006d00c654f8021003e016c0188067152216b41878a94806300c401588ed00e6008400f803314d612448348da6806700a403d8aa5217629a455b874d153e008400f86bb025a168c5448a91015e437c03c4031804200bc53486a100522adc3958a9f00422a0c04f81cf04ea) (ReplayFast.packedGroup 4 0x380010006007c0178019017e46b2000c00d00e6002c01580050006007c3a48001251600444d88009001e0d8418a803b016a59dc1a380150a3202dc0194009802200340058009000a000c00f89b10002000c05d803b2cee05f428c8511004a024492d80b9076e0b1a008c073001a10e40018009002205f4024803500a900460028001285a003c00093512959003603980090e9200049458011012e0664088800d055205f42368016802301cc005802b001200143a48001001e4d441b0811b0a66131c03f8a24801f002402a400d898e002e015800900e600f40068064800b02cc0024009800200a4187801a800300046b094490045000600080090026147400040098046002c02a83232be20612000c0012636003c01140018002017c0f38137001604c40048d830021000600091e102c5006e2db80ce802b01cc3a4820303ba00d4066810703d63744063811e800700ac00185b701aa0c3c0014011976e37b461f400f80be079a001c02b0006004400540038006008c023803d001e00dca248d60801f000c0118047007a01cc016817d08a611b423a81fd1ac20ca401f8323076a0ac410285eb02ce067c7918efd04a207ac05e8f271c42012c0078026800701040398047007a00b400e819b0006006c2638129278e02f407f8015076a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33443 : (runProg 6 (evenMask 217) (s33443,get4 s33443 0) p33443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33443 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3473,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z784 u32 32),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1796,Z5523,Z1796,Z1796⟩,⟨Z2634,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z173 68),Z3730,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R Z4822 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,(R Z5819 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2745 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3985 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z5037,Z1299,Z1299⟩,⟨(R u57 Z2097 57),Z6412,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z609,(R Z4256 u91 91),Z609,Z609⟩,⟨Z1479,(R (R Z5257 u63 63) u127 127),Z1479,Z1479⟩,⟨Z2276,(R Z6781 u80 80),Z2276,Z2276⟩,⟨Z3102,(R Z7658 u95 95),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,Z4682,Z888,Z888⟩,⟨(R u4 Z1833 4),Z5574,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R (R Z7005 u46 46) u95 95),Z2669,Z2669⟩⟩,⟨⟨Z225,Z3780,Z225,Z225⟩,⟨Z1102,(R Z4885 u78 78),Z1102,Z1102⟩,⟨Z2013,(R (R Z5851 u63 63) u127 127),Z2013,Z2013⟩,⟨(R u53 Z2762 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,(R (R (R Z4048 u63 63) u78 78) u127 127),Z436,Z436⟩,⟨Z1325,(R Z5070 u86 86),Z1325,Z1325⟩,⟨(R u106 Z2177 106),Z6538,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),(R (R Z7464 u46 46) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z655,(R Z4314 u91 91),Z655,Z655⟩,⟨Z1519,(R (R Z5309 u63 63) u127 127),Z1519,Z1519⟩,⟨(R u47 Z2402 47),Z6823,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3205 u128 128),(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4729 u63 63) u127 127),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),Z5695,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,(R Z7064 u46 46),Z2700,Z2700⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R Z1177 u95 95),(R Z4912 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2042,Z5992,Z2042,Z2042⟩,⟨(R u117 Z2835 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z518,(R Z4142 u86 86),Z518,Z518⟩,⟨Z1358,(R Z5109 u86 86),Z1358,Z1358⟩,⟨Z2198,(R (R Z6686 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7513 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u47 Z709 47),Z4402,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z5395 u109 109),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3357,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z4762 u78 78) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R (R Z5742 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R Z7119 u95 95),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨(R u96 Z1228 96),(R (R Z4978 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2066,Z6256,Z2066,Z2066⟩,⟨Z2895,Z7356,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z561 4),Z4192,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1432 96),(R Z5181 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,⟨Z3052,(R Z7584 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4512 u63 63) u127 127),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u106 Z1743 106),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2560,Z6906,Z2560,Z2560⟩,⟨Z3422,(R (R Z7826 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4649,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5529,Z1805,Z1805⟩,⟨Z2647,Z6964,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z180 1),Z3737,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4848 u63 63) u78 78) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1976,Z1976⟩,⟨(R u117 Z2750 117),(R Z7173 u80 80),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3993 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1309,Z5042,Z1309,Z1309⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7438 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,Z4268,Z621,Z621⟩,⟨(R Z1497 u95 95),(R Z5286 u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2281 106),(R Z6788 u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7672 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u86 86),(R (R Z4690 u63 63) u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),(R (R Z5583 u63 63) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,(R (R Z7021 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z243,Z3786,Z243,Z243⟩,⟨Z1137,(R Z4891 u78 78),Z1137,Z1137⟩,⟨(R Z2025 u111 111),(R (R Z5859 u63 63) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2782 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z461,(R (R Z4117 u63 63) u127 127),Z461,Z461⟩,⟨Z1331,(R Z5081 u86 86),Z1331,Z1331⟩,⟨(R u106 Z2182 106),Z6550,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R (R Z7475 u46 46) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z663,(R Z4358 u91 91),Z663,Z663⟩,⟨Z1533,(R (R Z5319 u91 91) u109 109),Z1533,Z1533⟩,⟨(R u47 Z2408 47),Z6837,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3209,(R (R Z7732 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z4740 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R (R Z5704 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R (R Z7073 u80 80) u95 95),Z2706,Z2706⟩⟩,⟨⟨Z306,Z3829,Z306,Z306⟩,⟨(R Z1181 u95 95),(R (R Z4936 u63 63) u127 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2052,(R (R Z6098 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u117 Z2848 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4161 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1367,(R Z5135 u86 86),Z1367,Z1367⟩,⟨Z2219,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z713,Z4410,Z713,Z713⟩,⟨(R u1 Z1663 1),(R (R Z5402 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R Z6873 u64 64) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3375,(R (R Z7792 u46 46) u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,(R (R Z5751 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u53 Z2731 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z4999,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z6312 u80 80),Z2071,Z2071⟩,⟨(R Z2906 u128 128),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4206,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1438 96),(R Z5188 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,Z6742,Z2259,Z2259⟩,⟨(R Z3075 u64 64),(R Z7597 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z754 u80 80) u95 95) u111 111),(R (R Z4550 u63 63) u127 127),(R (R (R Z754 u80 80) u95 95) u111 111),(R (R (R Z754 u80 80) u95 95) u111 111)⟩,⟨Z1750,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1750,Z1750⟩,⟨Z2583,(R Z6917 u80 80),Z2583,Z2583⟩,⟨Z3428,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4670 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R Z5541 u63 63) u127 127),Z1815,Z1815⟩,⟨Z2660,Z6976,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z206 65),Z3750,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,(R (R (R Z4858 u63 63) u78 78) u127 127),Z1090,Z1090⟩,⟨(R u47 Z1985 47),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2754 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4017 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,Z5048,Z1313,Z1313⟩,⟨(R u106 Z2163 106),(R (R Z6491 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2934 121),(R Z7447 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4291,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1505,Z5298,Z1505,Z1505⟩,⟨Z2287,Z6795,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3581,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R Z4706 u63 63) u127 127),Z917,Z917⟩,⟨(R u68 Z1854 68),Z5660,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,(R (R Z7036 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z250,Z3797,Z250,Z250⟩,⟨Z1153,(R Z4898 u78 78),Z1153,Z1153⟩,⟨(R Z2029 u111 111),(R (R Z5865 u63 63) u127 127),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,(R (R Z7247 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u106 Z476 106),(R Z4125 u86 86),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1338,(R (R Z5093 u86 86) u91 91),Z1338,Z1338⟩,⟨(R u106 Z2186 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4373,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1565,Z5334,Z1565,Z1565⟩,⟨(R u47 Z2416 47),Z6843,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3327,(R Z7739 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3635,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z4748 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1919 u109 109),(R (R Z5724 u63 63) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2713,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨Z1198,(R (R Z4951 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2057,Z6130,Z2057,Z2057⟩,⟨Z2878,(R (R Z7303 u46 46) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z545 u91 91),(R Z4170 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1398,(R (R Z5165 u86 86) u109 109),Z1398,Z1398⟩,⟨Z2230,(R Z6716 u80 80),Z2230,Z2230⟩,⟨(R u57 Z3003 57),(R (R Z7545 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z717,(R Z4481 u109 109),Z717,Z717⟩,⟨Z1706,(R (R Z5414 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7803,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R Z4792 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5009,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨(R Z2910 u128 128),(R Z7393 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4229,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1449,(R Z5193 u91 91),Z1449,Z1449⟩,⟨(R Z2268 u42 42),(R Z6749 u80 80),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3088,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z762,(R (R Z4617 u63 63) u127 127),Z762,Z762⟩,⟨Z1765,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1765,Z1765⟩,⟨Z2605,(R (R Z6931 u64 64) u128 128),Z2605,Z2605⟩,⟨Z3454,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,Z4677,Z877,Z877⟩,⟨(R u4 Z1825 4),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R Z6991 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R (R Z4877 u78 78) u109 109),Z1098,Z1098⟩,⟨Z2004,Z5839,Z2004,Z2004⟩,⟨(R u53 Z2758 53),(R Z7200 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4037 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R (R Z5056 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u106 Z2173 106),Z6509,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2938 121),(R (R Z7456 u80 80) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4309 u63 63) u127 127),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1509,Z5303,Z1509,Z1509⟩,⟨(R u106 Z2386 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7697 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R (R Z4725 u63 63) u127 127),Z956,Z956⟩,⟨(R u68 Z1862 68),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,(R Z7053 u80 80),Z2695,Z2695⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3805,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1161,(R (R (R Z4903 u63 63) u78 78) u127 127),Z1161,Z1161⟩,⟨Z2033,(R (R Z5870 u63 63) u127 127),Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R (R Z7261 u46 46) u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z512,(R (R Z4130 u86 86) u91 91),Z512,Z512⟩,⟨Z1346,(R (R (R (R Z5101 u63 63) u86 86) u91 91) u127 127),Z1346,Z1346⟩,⟨(R u47 Z2190 47),(R (R Z6650 u64 64) u128 128),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 Z2974 121),Z7499,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z705,Z4393,Z705,Z705⟩,⟨(R u96 Z1643 96),(R (R Z5362 u63 63) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u47 Z2459 47),(R Z6851 u95 95),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3351,(R Z7755 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3644,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z990 4),(R (R Z4752 u78 78) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),Z5733,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2717,(R (R Z7094 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z327,Z3859,Z327,Z327⟩,⟨(R u96 Z1213 96),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2061,Z6182,Z2061,Z2061⟩,⟨(R Z2883 u64 64),(R (R Z7319 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4185 u63 63) u86 86) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),(R (R (R (R Z5171 u63 63) u86 86) u109 109) u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2238 u111 111),(R Z6727 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z7566 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4501,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1736 u42 42),(R (R Z5446 u91 91) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R (R Z7811 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4812 u63 63) u78 78) u91 91) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1967,(R (R Z5813 u63 63) u127 127),Z1967,Z1967⟩,⟨(R u117 Z2741 117),(R Z7143 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3977 u78 78) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2081,Z6370,Z2081,Z2081⟩,⟨(R u57 Z2918 57),(R Z7401 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z602,(R (R Z4249 u63 63) u127 127),Z602,Z602⟩,⟨Z1470,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1470,Z1470⟩,⟨(R u106 Z2272 106),(R Z6770 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3098,(R (R Z7642 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z780,(R Z4621 u109 109),Z780,Z780⟩,⟨Z1788,(R (R (R Z5505 u63 63) u91 91) u127 127),Z1788,Z1788⟩,⟨Z2610,(R Z6940 u80 80),Z2610,Z2610⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R Z5524 u109 109),Z1799,Z1799⟩,⟨Z2635,(R Z6950 u95 95),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z174 68),Z3732,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4825 u63 63) u78 78) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1973,Z1973⟩,⟨(R u117 Z2747 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3986 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z5038,Z1300,Z1300⟩,⟨(R u57 Z2100 57),Z6422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R Z7428 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z615,Z4257,Z615,Z615⟩,⟨Z1481,Z5261,Z1481,Z1481⟩,⟨Z2278,(R Z6783 u80 80),Z2278,Z2278⟩,⟨(R Z3103 u128 128),(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,Z4683,Z894,Z894⟩,⟨(R u4 Z1834 4),(R (R Z5576 u63 63) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R Z7007 u95 95),Z2671,Z2671⟩⟩,⟨⟨Z228,Z3782,Z228,Z228⟩,⟨Z1129,(R Z4887 u78 78),Z1129,Z1129⟩,⟨Z2016,(R (R Z5852 u63 63) u127 127),Z2016,Z2016⟩,⟨(R u53 Z2763 53),Z7220,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,⟨Z1326,(R (R (R Z5072 u63 63) u86 86) u127 127),Z1326,Z1326⟩,⟨(R u106 Z2178 106),Z6540,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2943 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,(R Z4341 u91 91),Z657,Z657⟩,⟨Z1520,(R (R Z5311 u63 63) u127 127),Z1520,Z1520⟩,⟨(R u47 Z2403 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3206 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4730 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5697 u63 63) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2703,(R (R Z7067 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z302,Z3826,Z302,Z302⟩,⟨Z1178,(R Z4918 u86 86),Z1178,Z1178⟩,⟨Z2044,(R (R Z6026 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z523,(R Z4156 u86 86),Z523,Z523⟩,⟨Z1363,(R Z5111 u86 86),Z1363,Z1363⟩,⟨(R u47 Z2200 47),(R (R Z6688 u64 64) u128 128),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u121 Z2979 121),Z7516,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z710,Z4405,Z710,Z710⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R (R Z5396 u63 63) u109 109) u127 127),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨Z2491,(R Z6865 u46 46),Z2491,Z2491⟩,⟨Z3359,(R (R Z7768 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3672,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4763 u78 78) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),Z5745,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),Z7122,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R Z1231 u86 86),Z4991,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2067,(R Z6260 u95 95),Z2067,Z2067⟩,⟨Z2898,(R Z7358 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z563 4),(R Z4194 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1433 96),(R (R (R Z5182 u63 63) u86 86) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2248,Z6738,Z2248,Z2248⟩,⟨Z3072,(R (R Z7587 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z742,Z4520,Z742,Z742⟩,⟨Z1744,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1744,Z1744⟩,⟨Z2576,Z6911,Z2576,Z2576⟩,⟨Z3424,(R (R Z7832 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4657,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R (R Z5531 u63 63) u127 127),Z1808,Z1808⟩,⟨Z2649,Z6966,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z181 1),Z3738,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1070 u86 86),(R (R Z4851 u78 78) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5829 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2751 117),(R Z7179 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3994 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,Z5043,Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7439 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z625,(R Z4281 u109 109),Z625,Z625⟩,⟨Z1498,(R Z5289 u109 109),Z1498,Z1498⟩,⟨(R u106 Z2282 106),(R (R Z6789 u46 46) u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7677 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z914,(R (R Z4692 u63 63) u127 127),Z914,Z914⟩,⟨(R u68 Z1848 68),(R (R Z5585 u63 63) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,(R (R Z7026 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z244,Z3787,Z244,Z244⟩,⟨Z1146,(R (R (R Z4893 u63 63) u78 78) u127 127),Z1146,Z1146⟩,⟨Z2026,Z5860,Z2026,Z2026⟩,⟨(R u117 Z2784 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4118 u63 63) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1335,(R Z5082 u86 86),Z1335,Z1335⟩,⟨(R u106 Z2183 106),Z6552,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2947 57),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z664,(R (R (R Z4365 u63 63) u91 91) u127 127),Z664,Z664⟩,⟨(R u96 Z1539 96),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2410 47),(R (R Z6838 u64 64) u128 128),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3317,(R Z7734 u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z4744 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R (R Z5706 u63 63) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,(R Z7076 u80 80),Z2707,Z2707⟩⟩,⟨⟨Z310,Z3830,Z310,Z310⟩,⟨Z1182,(R Z4937 u91 91),Z1182,Z1182⟩,⟨Z2053,(R (R Z6100 u64 64) u128 128),Z2053,Z2053⟩,⟨(R Z2857 u127 127),(R Z7297 u80 80),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z541,(R Z4164 u86 86),Z541,Z541⟩,⟨Z1394,(R (R (R Z5137 u63 63) u86 86) u127 127),Z1394,Z1394⟩,⟨Z2223,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2223,Z2223⟩,⟨Z2999,(R Z7531 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u47 Z714 47),(R (R Z4417 u63 63) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u65 Z1689 65),Z5406,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6874 u46 46),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3376,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3679,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4783 u63 63) u78 78) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1959,(R (R Z5752 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u53 Z2732 53),(R Z7128 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1245 57),(R (R Z5001 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2072,Z2072⟩,⟨(R Z2907 u128 128),(R (R Z7376 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4220,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z5189 u63 63) u86 86) u127 127),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2264 u42 42),Z6743,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3077 u64 64),(R Z7599 u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R Z755 u80 80) u95 95) u111 111),(R (R Z4551 u63 63) u127 127),(R (R (R Z755 u80 80) u95 95) u111 111),(R (R (R Z755 u80 80) u95 95) u111 111)⟩,⟨(R u106 Z1752 106),(R Z5494 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2585,(R Z6923 u95 95),Z2585,Z2585⟩,⟨Z3430,(R (R Z7842 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R (R Z4671 u63 63) u127 127),Z859,Z859⟩,⟨Z1816,(R (R Z5558 u63 63) u127 127),Z1816,Z1816⟩,⟨Z2661,(R Z6978 u46 46),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),Z3756,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1093,(R Z4869 u78 78),Z1093,Z1093⟩,⟨(R u47 Z1986 47),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2755 53),(R Z7191 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4021 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1314,(R (R Z5050 u63 63) u127 127),Z1314,Z1314⟩,⟨(R u106 Z2164 106),(R (R Z6492 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R (R Z7449 u46 46) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4297,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1506,Z5299,Z1506,Z1506⟩,⟨Z2293,Z6796,Z2293,Z2293⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7688 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,(R (R Z4708 u63 63) u127 127),Z935,Z935⟩,⟨(R u68 Z1857 68),(R (R Z5662 u63 63) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,(R Z7038 u80 80),Z2692,Z2692⟩⟩,⟨⟨Z251,Z3799,Z251,Z251⟩,⟨Z1155,(R Z4899 u78 78),Z1155,Z1155⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R Z7248 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4126 u86 86),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1339,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1339,Z1339⟩,⟨(R u106 Z2187 106),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2953 57),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4374,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1570,Z5336,Z1570,Z1570⟩,⟨(R u47 Z2419 47),(R Z6844 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3331,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R Z4749 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,(R Z5728 u109 109),Z1924,Z1924⟩,⟨Z2714,Z7082,Z2714,Z2714⟩⟩,⟨⟨Z321,Z3837,Z321,Z321⟩,⟨(R Z1203 u32 32),(R Z4952 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2058,(R (R Z6165 u64 64) u128 128),Z2058,Z2058⟩,⟨(R Z2880 u64 64),(R (R (R Z7306 u64 64) u80 80) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z546,(R Z4173 u86 86),Z546,Z546⟩,⟨Z1403,(R (R Z5167 u86 86) u109 109),Z1403,Z1403⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R (R Z7556 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 Z718 47),Z4485,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1712,(R (R Z5416 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z7806,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R Z4793 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1964,(R (R Z5801 u63 63) u127 127),Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R Z7137 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3881,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5010,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,Z6358,Z2078,Z2078⟩,⟨(R Z2911 u128 128),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4230,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,(R Z5200 u109 109),Z1450,Z1450⟩,⟨(R u106 Z2269 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3092,Z7621,Z3092,Z3092⟩⟩,⟨⟨Z771,(R (R Z4618 u63 63) u127 127),Z771,Z771⟩,⟨Z1773,(R Z5500 u91 91),Z1773,Z1773⟩,⟨Z2607,(R Z6934 u80 80),Z2607,Z2607⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,Z4678,Z879,Z879⟩,⟨(R u4 Z1827 4),Z5568,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R Z6992 u95 95),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),Z3775,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1099,(R (R Z4878 u78 78) u109 109),Z1099,Z1099⟩,⟨Z2007,(R (R Z5842 u63 63) u127 127),Z2007,Z2007⟩,⟨(R u53 Z2759 53),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R Z5057 u86 86),Z1319,Z1319⟩,⟨(R u106 Z2174 106),(R (R Z6529 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2939 121),(R (R (R Z7457 u46 46) u80 80) u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4310 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1510,Z5304,Z1510,Z1510⟩,⟨Z2388,Z6806,Z2388,Z2388⟩,⟨(R Z3183 u46 46),(R Z7699 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4726 u63 63) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z5687,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2697,Z7058,Z2697,Z2697⟩⟩,⟨⟨(R Z277 u86 86),Z3806,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1165,(R Z4905 u86 86),Z1165,Z1165⟩,⟨Z2034,(R (R Z5871 u63 63) u127 127),Z2034,Z2034⟩,⟨(R u53 Z2819 53),(R Z7263 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z514,(R Z4133 u86 86),Z514,Z514⟩,⟨Z1347,(R Z5106 u86 86),Z1347,Z1347⟩,⟨Z2191,(R (R Z6652 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7500 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z706,Z4397,Z706,Z706⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z5372 u63 63) u127 127),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u47 Z2461 47),(R (R Z6852 u46 46) u95 95),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3352,(R (R Z7758 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3645,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R (R Z4754 u78 78) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1946 u46 46),Z5734,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2718,(R Z7098 u95 95),Z2718,Z2718⟩⟩,⟨⟨Z328,Z3860,Z328,Z328⟩,⟨(R u96 Z1216 96),Z4975,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2062,Z6184,Z2062,Z2062⟩,⟨(R Z2884 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4186 u63 63) u86 86) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z5174 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,(R (R Z6730 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u121 Z3028 121),(R Z7574 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z722,(R (R Z4509 u63 63) u127 127),Z722,Z722⟩,⟨(R Z1738 u42 42),(R Z5451 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R Z4818 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R (R Z5815 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3978 u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R (R Z5028 u63 63) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2082,(R (R Z6398 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2920 57),(R (R Z7402 u80 80) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z603,(R (R Z4250 u63 63) u127 127),Z603,Z603⟩,⟨Z1471,(R (R Z5234 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2273,Z6773,Z2273,Z2273⟩,⟨(R Z3099 u128 128),(R (R Z7651 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z781 u32 32),(R Z4625 u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1789,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1789,Z1789⟩,⟨Z2611,(R Z6941 u80 80),Z2611,Z2611⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z5525,Z1802,Z1802⟩,⟨Z2639,(R (R Z6958 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z175,Z3733,Z175,Z175⟩,⟨(R u117 Z1065 117),(R Z4838 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1974,(R Z5824 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2748 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3988 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,Z5040,Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z6425,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨(R Z1495 u95 95),(R (R Z5267 u63 63) u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2279 106),(R (R Z6784 u80 80) u95 95),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3104 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,Z4688,Z899,Z899⟩,⟨(R u4 Z1836 4),(R (R Z5580 u63 63) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z236,Z3783,Z236,Z236⟩,⟨Z1134,(R (R (R Z4888 u63 63) u78 78) u127 127),Z1134,Z1134⟩,⟨Z2022,Z5855,Z2022,Z2022⟩,⟨(R u117 Z2780 117),Z7221,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z446,Z4093,Z446,Z446⟩,⟨Z1328,(R Z5079 u86 86),Z1328,Z1328⟩,⟨(R u106 Z2180 106),Z6542,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2944 121),(R Z7472 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z658,(R Z4346 u91 91),Z658,Z658⟩,⟨(R u96 Z1527 96),(R (R Z5312 u63 63) u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2405 47),(R Z6830 u95 95),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨(R Z3207 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3606,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z4732 u63 63) u127 127),Z970,Z970⟩,⟨(R u53 Z1885 53),Z5699,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R Z7071 u80 80),Z2704,Z2704⟩⟩,⟨⟨Z303,Z3827,Z303,Z303⟩,⟨(R Z1179 u95 95),(R Z4919 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2046,(R (R Z6028 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2844 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z526,(R (R Z4157 u86 86) u109 109),Z526,Z526⟩,⟨Z1364,(R Z5112 u86 86),Z1364,Z1364⟩,⟨(R u47 Z2207 47),(R Z6694 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z711,Z4406,Z711,Z711⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5399,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6868 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3372,(R (R Z7787 u46 46) u95 95),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3674,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R (R Z4764 u78 78) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,(R (R Z5746 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u53 Z2728 53),Z7123,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨Z1235,Z4993,Z1235,Z1235⟩,⟨Z2068,(R (R Z6292 u64 64) u128 128),Z2068,Z2068⟩,⟨Z2901,(R (R Z7361 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z564 4),(R Z4196 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1435,(R Z5184 u86 86),Z1435,Z1435⟩,⟨Z2250,(R Z6739 u95 95),Z2250,Z2250⟩,⟨(R Z3073 u64 64),(R Z7588 u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R Z4521 u109 109),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨(R u106 Z1746 106),(R (R Z5482 u91 91) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,(R Z6913 u46 46),Z2581,Z2581⟩,⟨Z3425,Z7835,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4665,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5535,Z1813,Z1813⟩,⟨Z2658,(R Z6967 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3739,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1082,(R Z4852 u78 78),Z1082,Z1082⟩,⟨(R u47 Z1982 47),(R Z5830 u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2752 117),Z7182,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4001 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,Z5044,Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,Z4285,Z637,Z637⟩,⟨(R Z1499 u95 95),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2284 106),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7681 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u86 86),Z4694,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1851 68),(R (R Z5586 u63 63) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,(R (R Z7030 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨Z248,Z3789,Z248,Z248⟩,⟨Z1151,(R Z4895 u78 78),Z1151,Z1151⟩,⟨(R Z2027 u111 111),(R (R Z5861 u63 63) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2785 117),Z7242,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4120 u63 63) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1336,(R Z5084 u86 86),Z1336,Z1336⟩,⟨(R u106 Z2184 106),(R (R Z6565 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2948 57),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z666,(R (R (R Z4366 u63 63) u91 91) u127 127),Z666,Z666⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5332 u109 109),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 Z2412 47),(R Z6839 u95 95),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3321,(R Z7735 u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z4745 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R (R Z5707 u63 63) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2709,(R Z7077 u80 80),Z2709,Z2709⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨Z1185,Z4938,Z1185,Z1185⟩,⟨Z2055,Z6114,Z2055,Z2055⟩,⟨Z2859,(R (R Z7298 u80 80) u95 95),Z2859,Z2859⟩⟩,⟨⟨(R Z543 u91 91),(R Z4165 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1396,(R (R (R Z5147 u63 63) u86 86) u127 127),Z1396,Z1396⟩,⟨Z2224,(R (R Z6710 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u57 Z3001 57),(R Z7537 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R Z4418 u63 63) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u65 Z1692 65),(R (R Z5407 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6876,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3382,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,(R Z5792 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z7131,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5005,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2073,Z2073⟩,⟨Z2908,(R (R Z7387 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z581 68),(R Z4221 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),(R (R (R Z5191 u63 63) u86 86) u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2266 u42 42),(R Z6744 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3086,(R (R Z7601 u46 46) u95 95),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z756 u80 80) u95 95) u111 111),(R (R Z4552 u63 63) u127 127),(R (R (R Z756 u80 80) u95 95) u111 111),(R (R (R Z756 u80 80) u95 95) u111 111)⟩,⟨(R u106 Z1755 106),(R Z5496 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2598,Z6926,Z2598,Z2598⟩,⟨Z3441,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4672 u63 63) u127 127),Z864,Z864⟩,⟨Z1818,(R Z5562 u109 109),Z1818,Z1818⟩,⟨Z2662,(R (R Z6981 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z208 65),Z3759,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1095,(R (R (R Z4875 u63 63) u78 78) u127 127),Z1095,Z1095⟩,⟨(R u47 Z1995 47),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2756 53),(R Z7196 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4025 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,(R (R Z5053 u63 63) u127 127),Z1315,Z1315⟩,⟨(R u106 Z2166 106),Z6494,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4301,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1507,Z5300,Z1507,Z1507⟩,⟨(R Z2320 u46 46),(R Z6797 u95 95),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3180 u64 64),Z7691,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R (R Z4717 u63 63) u127 127),Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5679 u63 63) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z7042,Z2693,Z2693⟩⟩,⟨⟨Z254,Z3801,Z254,Z254⟩,⟨Z1156,(R (R (R Z4900 u63 63) u78 78) u127 127),Z1156,Z1156⟩,⟨Z2031,(R (R Z5867 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u53 Z2809 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4128 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1340,(R (R Z5095 u86 86) u91 91),Z1340,Z1340⟩,⟨(R u106 Z2188 106),(R (R Z6625 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2955 57),Z7491,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4385,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5339 u63 63) u127 127),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R (R u47 Z2426 47) u63 63),(R (R Z6847 u64 64) u128 128),(R (R u47 Z2426 47) u63 63),(R (R u47 Z2426 47) u63 63)⟩,⟨Z3337,(R (R Z7747 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4750 u63 63) u78 78) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1931,Z1931⟩,⟨Z2715,Z7085,Z2715,Z2715⟩⟩,⟨⟨Z322,Z3839,Z322,Z322⟩,⟨(R Z1207 u32 32),(R Z4960 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2059,(R (R Z6166 u64 64) u128 128),Z2059,Z2059⟩,⟨(R Z2881 u64 64),Z7310,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4177 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1404,(R (R Z5169 u86 86) u109 109),Z1404,Z1404⟩,⟨(R Z2236 u111 111),Z6725,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3014 57),(R (R Z7560 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z719,Z4489,Z719,Z719⟩,⟨(R Z1734 u42 42),(R (R Z5417 u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6883 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,(R (R Z7807 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R Z4795 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,(R (R Z5806 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R Z7140 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3963,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z5011 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,Z6362,Z2079,Z2079⟩,⟨(R u57 Z2916 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z595 u80 80),Z4238,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1461,(R (R Z5207 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u106 Z2270 106),(R Z6764 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3093,(R (R Z7622 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z773,(R (R Z4619 u63 63) u127 127),Z773,Z773⟩,⟨Z1782,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1782,Z1782⟩,⟨Z2608,(R Z6935 u80 80),Z2608,Z2608⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4679,Z882,Z882⟩,⟨(R u4 Z1828 4),Z5570,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6995,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1100,(R (R Z4879 u78 78) u109 109),Z1100,Z1100⟩,⟨Z2009,(R (R Z5846 u63 63) u127 127),Z2009,Z2009⟩,⟨(R u53 Z2760 53),Z7205,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5058 u86 86) u91 91),Z1320,Z1320⟩,⟨(R u106 Z2175 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2940 121),(R (R Z7459 u80 80) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z653,(R (R Z4311 u63 63) u127 127),Z653,Z653⟩,⟨Z1517,(R (R Z5306 u63 63) u127 127),Z1517,Z1517⟩,⟨(R u106 Z2391 106),Z6812,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3203,(R (R Z7701 u46 46) u95 95),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R (R Z4727 u63 63) u127 127),Z966,Z966⟩,⟨(R u68 Z1864 68),(R (R Z5692 u63 63) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2698,(R Z7059 u95 95),Z2698,Z2698⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3808,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1167,(R (R Z4906 u86 86) u91 91),Z1167,Z1167⟩,⟨Z2038,(R (R Z5872 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u53 Z2822 53),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z515,(R Z4134 u86 86),Z515,Z515⟩,⟨Z1349,(R (R Z5107 u86 86) u109 109),Z1349,Z1349⟩,⟨(R u47 Z2194 47),(R (R Z6670 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2976 121),(R Z7503 u95 95),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z707,Z4398,Z707,Z707⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5387,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u47 Z2463 47),(R Z6854 u95 95),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3353,(R (R Z7762 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R Z4759 u78 78) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1947,Z5736,Z1947,Z1947⟩,⟨(R u53 Z2721 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z329,Z3861,Z329,Z329⟩,⟨(R u96 Z1217 96),Z4976,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,(R (R Z6232 u64 64) u128 128),Z2064,Z2064⟩,⟨(R Z2885 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4187 u63 63) u86 86) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),(R Z5176 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2240 u111 111),Z6732,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3039 121),(R (R Z7577 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4510 u63 63) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1739,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6901,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R (R Z7817 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R Z4819 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1970,(R (R Z5816 u63 63) u127 127),Z1970,Z1970⟩,⟨(R u117 Z2743 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3982 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5033 u109 109),Z1288,Z1288⟩,⟨Z2083,(R (R Z6400 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u57 Z2921 57),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z606,(R (R Z4252 u63 63) u127 127),Z606,Z606⟩,⟨Z1472,(R Z5250 u109 109),Z1472,Z1472⟩,⟨Z2274,(R Z6775 u46 46),Z2274,Z2274⟩,⟨(R Z3100 u128 128),(R Z7652 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4633 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1790,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1790,Z1790⟩,⟨Z2613,(R (R Z6942 u46 46) u80 80),Z2613,Z2613⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5528,Z1803,Z1803⟩,⟨Z2645,(R Z6962 u95 95),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z176 1),Z3735,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z4842 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,(R Z5825 u109 109),Z1975,Z1975⟩,⟨(R u117 Z2749 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z3989 u78 78) u91 91),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1305,(R (R Z5041 u63 63) u127 127),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6430,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),(R (R Z7435 u80 80) u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z619,Z4265,Z619,Z619⟩,⟨(R Z1496 u95 95),(R (R Z5284 u63 63) u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2280 106),(R Z6787 u80 80),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3105,Z7671,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z911 u86 86),(R (R Z4689 u63 63) u127 127),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),Z5582,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,(R (R Z7015 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z242,Z3784,Z242,Z242⟩,⟨Z1135,(R Z4889 u78 78),Z1135,Z1135⟩,⟨(R Z2024 u111 111),(R (R Z5856 u63 63) u127 127),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2781 117),(R Z7223 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z452,Z4095,Z452,Z452⟩,⟨Z1329,(R (R Z5080 u86 86) u109 109),Z1329,Z1329⟩,⟨(R u106 Z2181 106),Z6546,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,(R Z4354 u91 91),Z660,Z660⟩,⟨(R u96 Z1530 96),(R Z5313 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2406 47),Z6833,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3208 u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3611,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4739 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R Z5701 u63 63) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2705,(R Z7072 u80 80),Z2705,Z2705⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨(R Z1180 u95 95),(R (R (R Z4920 u63 63) u86 86) u127 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2047,Z6062,Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z532,(R (R Z4160 u86 86) u109 109),Z532,Z532⟩,⟨Z1365,(R (R (R Z5114 u63 63) u86 86) u127 127),Z1365,Z1365⟩,⟨Z2217,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R Z7522 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 Z712 47),Z4409,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1659,Z5401,Z1659,Z1659⟩,⟨(R (R Z2502 u80 80) u111 111),Z6872,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3373,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R Z4765 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z5749 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u53 Z2729 53),(R Z7124 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z4995,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2070,(R Z6310 u80 80),Z2070,Z2070⟩,⟨Z2904,(R Z7368 u95 95),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z566 4),Z4198,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1436,(R (R (R Z5186 u63 63) u86 86) u127 127),Z1436,Z1436⟩,⟨Z2252,Z6740,Z2252,Z2252⟩,⟨(R Z3074 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4549 u63 63) u127 127),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u106 Z1749 106),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,(R (R Z6916 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3427,(R (R Z7836 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4669 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5538,Z1814,Z1814⟩,⟨Z2659,(R (R Z6970 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z202 65),Z3741,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,(R Z4855 u78 78),Z1088,Z1088⟩,⟨Z1984,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1984,Z1984⟩,⟨Z2753,(R Z7184 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),(R Z4005 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,(R (R Z5046 u63 63) u127 127),Z1312,Z1312⟩,⟨(R u121 Z2125 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R (R Z7444 u80 80) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4289,Z639,Z639⟩,⟨Z1500,(R (R Z5297 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2285,Z6793,Z2285,Z2285⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z916 u86 86),(R (R Z4705 u63 63) u127 127),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),Z5657,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨Z249,Z3795,Z249,Z249⟩,⟨Z1152,(R (R (R Z4897 u63 63) u78 78) u127 127),Z1152,Z1152⟩,⟨(R Z2028 u111 111),(R (R Z5862 u63 63) u127 127),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2787 117),(R Z7244 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4122 u86 86),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1337,(R (R (R Z5087 u63 63) u86 86) u127 127),Z1337,Z1337⟩,⟨(R u106 Z2185 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2950 57),(R (R Z7484 u46 46) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z669,(R (R (R Z4368 u63 63) u91 91) u127 127),Z669,Z669⟩,⟨Z1564,Z5333,Z1564,Z1564⟩,⟨(R u47 Z2414 47),Z6842,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3325,(R Z7736 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R Z4746 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z5721,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2710,(R (R Z7078 u46 46) u80 80),Z2710,Z2710⟩⟩,⟨⟨Z316,Z3832,Z316,Z316⟩,⟨Z1186,Z4950,Z1186,Z1186⟩,⟨Z2056,Z6126,Z2056,Z2056⟩,⟨Z2869,(R Z7301 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z544 u91 91),(R Z4166 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1397,(R (R (R Z5164 u63 63) u86 86) u127 127),Z1397,Z1397⟩,⟨Z2225,(R (R Z6712 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z3002 57),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,(R (R Z4420 u63 63) u127 127),Z716,Z716⟩,⟨(R u65 Z1698 65),(R (R Z5411 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6877 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3384,(R (R Z7802 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R Z4785 u78 78),Z1023,Z1023⟩,⟨Z1962,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1962,Z1962⟩,⟨(R u53 Z2736 53),(R Z7133 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5007,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2076,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2076,Z2076⟩,⟨(R Z2909 u128 128),(R (R Z7391 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4223 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R (R Z5192 u63 63) u86 86) u127 127),Z1447,Z1447⟩,⟨Z2267,(R (R Z6747 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3087,(R Z7603 u95 95),Z3087,Z3087⟩⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R Z4589 u109 109),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1761,(R Z5497 u91 91),Z1761,Z1761⟩,⟨Z2602,(R Z6928 u46 46),Z2602,Z2602⟩,⟨Z3451,(R (R Z7848 u64 64) u128 128),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z4674,Z875,Z875⟩,⟨(R u4 Z1822 4),(R Z5563 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6986,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1097,(R (R Z4876 u78 78) u109 109),Z1097,Z1097⟩,⟨Z2000,Z5838,Z2000,Z2000⟩,⟨(R u53 Z2757 53),(R (R Z7198 u46 46) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4033 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5055 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u106 Z2167 106),Z6496,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2937 121),(R (R Z7453 u80 80) u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4303,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1508,(R (R Z5302 u63 63) u127 127),Z1508,Z1508⟩,⟨(R u106 Z2385 106),Z6798,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R (R Z4718 u63 63) u127 127),Z944,Z944⟩,⟨(R u68 Z1860 68),(R Z5684 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R (R Z7052 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z258,Z3803,Z258,Z258⟩,⟨Z1158,(R (R (R Z4902 u63 63) u78 78) u127 127),Z1158,Z1158⟩,⟨Z2032,(R (R Z5868 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u53 Z2810 53),(R Z7259 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,(R (R Z4129 u86 86) u91 91),Z493,Z493⟩,⟨Z1342,(R (R Z5099 u86 86) u91 91),Z1342,Z1342⟩,⟨Z2189,(R (R Z6628 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2973 121),(R Z7492 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4389 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5356,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2454,(R Z6848 u95 95),Z2454,Z2454⟩,⟨Z3341,(R (R Z7753 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),(R (R Z4751 u78 78) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨Z2716,(R Z7086 u95 95),Z2716,Z2716⟩⟩,⟨⟨Z323,Z3854,Z323,Z323⟩,⟨(R Z1208 u32 32),(R Z4961 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2060,(R (R Z6168 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2882,(R Z7316 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z551 4),(R Z4178 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,(R (R Z5170 u86 86) u109 109),Z1409,Z1409⟩,⟨(R Z2237 u111 111),Z6726,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3015 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4497,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1735,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6896,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3390,Z7810,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4798 u63 63) u78 78) u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,(R (R Z5810 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u117 Z2740 117),(R (R Z7141 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z3970 u63 63) u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5025,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2080,(R Z6368 u95 95),Z2080,Z2080⟩,⟨(R u57 Z2917 57),(R Z7398 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z599,Z4242,Z599,Z599⟩,⟨Z1469,(R (R Z5214 u91 91) u109 109),Z1469,Z1469⟩,⟨(R u106 Z2271 106),Z6769,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3094,(R (R Z7626 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4620 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1787,(R Z5504 u91 91),Z1787,Z1787⟩,⟨Z2609,(R (R Z6937 u80 80) u95 95),Z2609,Z2609⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z4681,Z887,Z887⟩,⟨(R u4 Z1831 4),(R (R Z5571 u63 63) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R (R Z7000 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1101,(R (R (R (R Z4882 u63 63) u78 78) u109 109) u127 127),Z1101,Z1101⟩,⟨Z2010,(R (R Z5849 u63 63) u127 127),Z2010,Z2010⟩,⟨(R u53 Z2761 53),(R Z7206 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4047 u63 63) u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5065 u86 86) u109 109),Z1322,Z1322⟩,⟨(R u106 Z2176 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z654,(R (R Z4312 u63 63) u127 127),Z654,Z654⟩,⟨Z1518,Z5308,Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6814 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3204,(R Z7703 u95 95),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4728 u63 63) u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨Z2699,Z7062,Z2699,Z2699⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3809,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1176 u95 95),(R Z4907 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2040,Z5990,Z2040,Z2040⟩,⟨(R u117 Z2833 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,(R Z4141 u86 86),Z517,Z517⟩,⟨Z1352,(R Z5108 u86 86),Z1352,Z1352⟩,⟨(R u47 Z2196 47),(R (R Z6672 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2977 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z708,Z4400,Z708,Z708⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z5389 u63 63) u127 127),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨Z2472,(R (R (R Z6855 u64 64) u95 95) u128 128),Z2472,Z2472⟩,⟨Z3355,(R Z7764 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R (R Z4761 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R (R Z5737 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2722 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3862,Z330,Z330⟩,⟨(R u96 Z1226 96),Z4977,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2065,Z6253,Z2065,Z2065⟩,⟨Z2892,(R Z7353 u95 95),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4188 u63 63) u86 86) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z5177 u63 63) u86 86) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2241 u111 111),(R Z6733 u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3050 u91 91) u127 127),Z7582,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4511 u63 63) u127 127),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u106 Z1740 106),(R Z5457 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6902 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R (R Z7822 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1044,(R Z4820 u78 78),Z1044,Z1044⟩,⟨Z1971,(R Z5817 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2744 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3984 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1290,(R (R (R Z5035 u63 63) u109 109) u127 127),Z1290,Z1290⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),(R (R Z7414 u80 80) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z608,(R Z4254 u91 91),Z608,Z608⟩,⟨Z1473,Z5255,Z1473,Z1473⟩,⟨Z2275,(R (R Z6778 u64 64) u128 128),Z2275,Z2275⟩,⟨(R Z3101 u128 128),(R (R Z7656 u46 46) u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4637 u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1793,Z5521,Z1793,Z1793⟩,⟨Z2623,(R Z6944 u80 80),Z2623,Z2623⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33443 ok33443)
