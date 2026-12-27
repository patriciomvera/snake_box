import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s14166 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 11811930160) (lf 155659) (lf 155659)) (lf 8389107765) (lf 1859787) (lf 136351119769646)) (node (lf 1243022086067363858) (lf 14564335817) (lf 8121131061) (lf 131956428636256)) (node (lf 1351717) (lf 119311441748167) (lf 3227913) (lf 15235153968)) (node (lf 132503030849681) (lf 123709823844560) (lf 3375461) (lf 7010510426915794632724))) (node (node (node (lf 1384601) (lf 118760007204926) (lf 1384601) (lf 1384601)) (lf 12819341497) (lf 16175194343) (lf 7896044232040197341236)) (node (lf 5972893719) (lf 44535523106831) (lf 7986798679) (lf 117660227125306)) (node (lf 1384489) (lf 136904298930391) (lf 3195173) (lf 846761401736724506)) (node (lf 103916265447603) (lf 9003074085041039229124) (lf 3457393) (lf 120956346138646))) (node (node (node (lf 1179789) (lf 15570108510) (lf 1179789) (lf 1179789)) (lf 1613893) (lf 132507192074449) (lf 8412724202890844700724)) (node (lf 12550627475) (lf 6510223439) (lf 1121531563521933496) (lf 8412724217184495861838)) (node (lf 15637815465) (lf 14765605018) (lf 3309881) (lf 12617613372)) (node (lf 66524279119913) (lf 66527500738633) (lf 3441021) (lf 12348489760))) (node (node (lf 11879456911) (lf 1035945575865450695) (lf 811059) (lf 126457662455886)) (node (lf 12819062935) (lf 1080987069898670224) (lf 139104597278908) (lf 136354877866086)) (node (lf 105015240155303) (lf 53332690051153) (lf 3490125) (lf 936826793187606542)) (node (lf 94905178124557991190806554) (lf 9150666052579048063144) (lf 123156980039726) (lf 104464611000356)))) (node (node (node (node (lf 1161964990027153418) (lf 8560145035292481929272) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 139100906021045) (lf 16175177957) (lf 9298122879135705120814)) (node (lf 12080816274) (lf 647243) (lf 16980582645) (lf 139653278580836)) (node (lf 99517145063587) (lf 135804250415255) (lf 3244303) (lf 15571116136)) (node (lf 1466419) (lf 1876195) (lf 3359079) (lf 7231979442191768993812))) (node (node (node (lf 1812062219) (lf 114362497499206) (lf 1812062219) (lf 1812062219)) (lf 104466222612656) (lf 17114718439) (lf 113261777895476)) (node (lf 5972959257) (lf 100949364644900102929432590) (lf 17114783975) (lf 136351925076026)) (node (lf 3825541157) (lf 136904298930377) (lf 3457325) (lf 114358605185056)) (node (lf 103916265447573) (lf 108203214782563847118798918) (lf 3424627) (lf 101165404979226))) (node (node (lf 11745239183) (lf 1630279) (lf 132506789224625) (lf 9372080995515052818484)) (node (lf 12550627475) (lf 53331750412305) (lf 1024123) (lf 136353804124246)) (node (lf 3959808043) (lf 794717) (lf 3473723) (lf 104463000649790)) (node (lf 11511308765289616048152) (lf 132506789404901) (lf 3359103) (lf 13959299104))) (node (node (lf 14027202705) (lf 5436416069) (lf 2007251) (lf 1753174)) (node (lf 12751945878) (lf 5839151171) (lf 14093884496544902529086) (lf 138554572243056)) (node (lf 105015105904807) (lf 53332689952801) (lf 3244369) (lf 96766553096206)) (node (lf 105015911211163) (lf 9150666052578913616040) (lf 139649654702126) (lf 7231979452087373643814)))) (node (node (node (node (lf 1335443) (lf 12348801080) (lf 1335443) (lf 1335443)) (lf 69823216705583) (lf 8523751535) (lf 9298239972726016966702)) (node (lf 152837887819799) (lf 1663171) (lf 16980549813) (lf 139653412798566)) (node (lf 125356406538405) (lf 1108004270018969750) (lf 3162391) (lf 693635715870965780)) (node (lf 12148170899) (lf 1876069) (lf 3342697) (lf 9932881940))) (node (node (node (lf 13624254603) (lf 118761215164496) (lf 13624254603) (lf 13624254603)) (lf 12617973936) (lf 17114718383) (lf 125356405981236)) (node (lf 14563877015) (lf 113813078204559) (lf 66527500640313) (lf 8412724206189379584058)) (node (lf 11342766245) (lf 1117015867454570648) (lf 3375413) (lf 855774098549620772)) (node (lf 103915996881045) (lf 9076870068535266394310) (lf 3424633) (lf 10335535130))) (node (node (lf 1187857) (lf 118211393167559) (lf 1085498367650955440) (lf 123157785346106)) (node (lf 6241394715) (lf 123709085573321) (lf 1711436586065756220) (lf 138553498501216)) (node (lf 12550758539) (lf 16913268957) (lf 3547567) (lf 114358605299792)) (node (lf 16711622825) (lf 132506789404841) (lf 3473791) (lf 15570108448))) (node (node (lf 1812127763) (lf 7047094345) (lf 2023603) (lf 1966192)) (node (lf 6509830161) (lf 14430134419) (lf 140204243271870) (lf 139654889193596)) (node (lf 8781505959233624260750) (lf 53332287299617) (lf 3162463) (lf 9530228750)) (node (lf 855786745484361882) (lf 13355992208999971373098) (lf 9297996778346138517550) (lf 120957419880486)))) (node (node (node (node (lf 1188989886728962064) (lf 118759872987196) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 1564847) (lf 7449927759) (lf 117659824472116)) (node (lf 117657945956498) (lf 182525104881738) (lf 8121147495) (lf 139654620758136)) (node (lf 1035923583082487970) (lf 66526963769431) (lf 3326231) (lf 81373256466452)) (node (lf 1482805) (lf 13134604253569890156580) (lf 3285391) (lf 96767089967126))) (node (node (node (lf 11476885643) (lf 1044953867785846872) (lf 11476885643) (lf 11476885643)) (lf 13624713411) (lf 62129454063665) (lf 138550545711156)) (node (lf 972878684850667668) (lf 1071971074416656526) (lf 136905641238745) (lf 136353267253326)) (node (lf 11879653541) (lf 14832787611) (lf 3178809) (lf 972878683977744440)) (node (lf 9002839869819446395028) (lf 1908841) (lf 3219847) (lf 855775192826560544))) (node (node (lf 3288604689) (lf 127008023109831) (lf 958515) (lf 136351925076026)) (node (lf 6241394709) (lf 132506252353681) (lf 139104664395965) (lf 136354743648356)) (node (lf 164930771042340) (lf 69825364418639) (lf 3342663) (lf 14765097052)) (node (lf 94905178124558541550665770) (lf 136904835899561) (lf 8855247898978539700270) (lf 96768029491236))) (node (node (lf 14161191059) (lf 15638012103) (lf 1108019663920054450) (lf 126458199326806)) (node (lf 12013838499) (lf 52232775720983) (lf 3416479) (lf 1859724)) (node (lf 11879702697) (lf 123709890961617) (lf 3375457) (lf 84672327663636)) (node (lf 499771) (lf 1941675) (lf 9371873826633658515502) (lf 108863462883376))))) (node (node (node (node (node (lf 286731) (lf 127555160834096) (lf 286731) (lf 286731)) (lf 1024061) (lf 1859755) (lf 138550143057966)) (node (lf 98966248267922) (lf 15638077641) (lf 8389566565) (lf 136354475212896)) (node (lf 55528894275619) (lf 119311441748119) (lf 3260681) (lf 15235219512)) (node (lf 16174686377) (lf 827491) (lf 3424613) (lf 96766955749396))) (node (node (node (lf 1646745) (lf 12751454270) (lf 1646745) (lf 1646745)) (lf 12819341489) (lf 17114734831) (lf 8412553066105004310580)) (node (lf 2214797333) (lf 52232238784527) (lf 17114800375) (lf 123157785346106)) (node (lf 3288670247) (lf 123709622509721) (lf 3227943) (lf 10335911962)) (node (lf 101716973740197) (lf 9003074085041039229092) (lf 3482023) (lf 10067099670))) (node (node (lf 1171471) (lf 13423386818) (lf 132507191877809) (lf 9298194940028278063156)) (node (lf 1269907) (lf 7583965263) (lf 1121531563521802424) (lf 9150611994532729618510)) (node (lf 15637881001) (lf 120960373571738) (lf 3359035) (lf 882809989965054014)) (node (lf 66524279119897) (lf 66528037642313) (lf 3473789) (lf 12616957984))) (node (node (lf 14026940559) (lf 1035945575865442498) (lf 111830139851395718072385586) (lf 131955220676686)) (node (lf 12819062927) (lf 8855446076609906933904) (lf 139104060407996) (lf 138553901154406)) (node (lf 97318524477583) (lf 53332690051105) (lf 3408207) (lf 9529720846)) (node (lf 105016045559987) (lf 8855486620552901755048) (lf 131953073193006) (lf 96768163708966)))) (node (node (node (node (lf 1204363) (lf 104465953177656) (lf 1204363) (lf 1204363)) (lf 16980091061) (lf 16980517101) (lf 8412724199592309817390)) (node (lf 12080840853) (lf 5302214667) (lf 16712114405) (lf 131956831289446)) (node (lf 125906229436579) (lf 1108004270019068102) (lf 3260687) (lf 78074721075214)) (node (lf 3959857203) (lf 1892579) (lf 3424615) (lf 8560145015501272629268))) (node (node (node (lf 9597722763) (lf 972886377472131142) (lf 9597722763) (lf 9597722763)) (lf 12752224440) (lf 16040911055) (lf 9298086853637220974644)) (node (lf 5973155865) (lf 114912858300615) (lf 17114783959) (lf 138550948364346)) (node (lf 7046766629) (lf 136904298930329) (lf 3522861) (lf 120955675050016)) (node (lf 134702859493557) (lf 108203214782563297027211302) (lf 3252619) (lf 103364428267546))) (node (node (lf 13892722831) (lf 56630687948871) (lf 1085498367919587536) (lf 113262180548666)) (node (lf 12550627467) (lf 7584096337) (lf 1040507) (lf 139652339056726)) (node (lf 11745452195) (lf 8389402717) (lf 3522875) (lf 1044939576550686782)) (node (lf 12416622761) (lf 136904835916005) (lf 3383707) (lf 14496235552))) (node (node (lf 936845489248256140) (lf 5973286981) (lf 2007219) (lf 1835104)) (node (lf 12751945870) (lf 5839151123) (lf 14093884496544902398014) (lf 139654083887216)) (node (lf 7010555477762724118670) (lf 53332555800657) (lf 3260753) (lf 103363622961166)) (node (lf 855787295844221098) (lf 909355) (lf 102266258800686) (lf 8560145025396877279270)))) (node (node (node (node (lf 1597587) (lf 107764756545596) (lf 1597587) (lf 1597587)) (lf 174826577149998) (lf 7584211023) (lf 102266661453876)) (node (lf 118207768879251) (lf 1663115) (lf 16443547829) (lf 136355548954736)) (node (lf 1368103) (lf 1108003719927611542) (lf 3227927) (lf 81373255958548)) (node (lf 12550824099) (lf 57731139018789) (lf 3359083) (lf 127553281785876))) (node (node (node (lf 10403045515) (lf 120960238452816) (lf 10403045515) (lf 10403045515)) (lf 1597507) (lf 16040714415) (lf 126455917625396)) (node (lf 12416393365) (lf 131405532684431) (lf 13872496543863466164312) (lf 9298239979323086733370)) (node (lf 11879653543) (lf 1117012018962432152) (lf 3424565) (lf 936845488912203824)) (node (lf 6936804533563976614036) (lf 9076870068535266394278) (lf 3449251) (lf 127553684439066))) (node (node (lf 2214731791) (lf 118211393151171) (lf 1085497268139327664) (lf 125356808634426)) (node (lf 4093861909) (lf 132506252353743) (lf 14020088513050675216444) (lf 139653010145376)) (node (lf 837765199679471754) (lf 53332690001999) (lf 3162439) (lf 13959790672)) (node (lf 16711622809) (lf 136904835915977) (lf 3539327) (lf 7010510435711887654948))) (node (node (lf 10134659219) (lf 13490512069) (lf 1859795) (lf 2031736)) (node (lf 1297089471455625232) (lf 1728707) (lf 17114775742) (lf 9298239994716249522262)) (node (lf 1450033) (lf 12986944728738600517712) (lf 3244383) (lf 675621310113693716)) (node (lf 1548349) (lf 1958125) (lf 113261375242286) (lf 11140841510)))) (node (node (node (node (lf 1253521) (lf 120958896275516) (lf 1253521) (lf 1253521)) (lf 17114325167) (lf 8523735119) (lf 131953475846196)) (node (lf 1677910037) (lf 182525104881732) (lf 8121147479) (lf 139654889193596)) (node (lf 126455112851618) (lf 53332287348761) (lf 3178785) (lf 9933258772)) (node (lf 31339638464533) (lf 134706081112293) (lf 3375473) (lf 7969822184643240591382))) (node (node (node (lf 13624369291) (lf 14496284760) (lf 13624369291) (lf 13624369291)) (lf 14161584323) (lf 1657386792662138960) (lf 139650057355316)) (node (lf 1269787) (lf 1071971074416623758) (lf 136905641107641) (lf 138552290541646)) (node (lf 12416524453) (lf 14832722075) (lf 3211577) (lf 12349177912)) (node (lf 9002857884217955877012) (lf 62129454243941) (lf 3375485) (lf 11140382752))) (node (node (lf 5436088337) (lf 963883583378350274) (lf 974947) (lf 138550948364346)) (node (lf 6241624097) (lf 1080987069898670280) (lf 139104127525053) (lf 138553766936676)) (node (lf 26941189316623) (lf 1576312652513853518) (lf 3375437) (lf 1146974)) (node (lf 94905178124558541550665754) (lf 136905372803273) (lf 9297969756748374245422) (lf 103365099356196))) (node (node (lf 10403111059) (lf 14027399365) (lf 2007157) (lf 131955757547606)) (node (lf 11476983971) (lf 52232641372183) (lf 3514795) (lf 15234924564)) (node (lf 132503030849705) (lf 15101296856) (lf 3408225) (lf 828743699054985236)) (node (lf 8389107771) (lf 1958115) (lf 117659421818926) (lf 114361021104176))))) (node (node (node (node (node (lf 548875) (lf 103366441533496) (lf 548875) (lf 548875)) (lf 12685107381) (lf 1663147) (lf 139649654702126)) (node (lf 10201768082) (lf 15638143177) (lf 8389566517) (lf 138553498501216)) (node (lf 6778429477) (lf 135804250415303) (lf 3293449) (lf 15235416144)) (node (lf 16174686353) (lf 843875) (lf 3457381) (lf 101165002326036))) (node (node (node (lf 1646761) (lf 127556100358206) (lf 1646761) (lf 1646761)) (lf 12819308721) (lf 16175194319) (lf 8855274923874838855732)) (node (lf 3825410069) (lf 52232104501263) (lf 16712130791) (lf 125356808634426)) (node (lf 3825541159) (lf 136903762043081) (lf 3260711) (lf 96766418878496)) (node (lf 101716973740181) (lf 9003056068993060733092) (lf 3539313) (lf 10335027226))) (node (node (lf 1215997189231337482) (lf 125357748953282) (lf 132507057856721) (lf 9298239976024551850036)) (node (lf 1269899) (lf 53331750412361) (lf 1121531562716496056) (lf 9372026966613175435342)) (node (lf 385067) (lf 14094516378) (lf 3391803) (lf 891817189219811390)) (node (lf 1405154423310975000) (lf 108807456308923179341512744) (lf 3506557) (lf 13153894432))) (node (node (lf 11879456909) (lf 4899528773) (lf 2023669) (lf 136353267253326)) (node (lf 104463940632718) (lf 1080987069898621072) (lf 69826438225983) (lf 139653412798566)) (node (lf 105015240155279) (lf 53332690018385) (lf 3440975) (lf 7010501416418004992014)) (node (lf 105016045559963) (lf 9150634525732254580904) (lf 136351119769646) (lf 101166210285606)))) (node (node (node (node (lf 1335435) (lf 114361557975096) (lf 1335435) (lf 1335435)) (lf 138551150198964) (lf 16980484325) (lf 8855446057362144362542)) (node (lf 152833727062034) (lf 13893198019) (lf 16712114357) (lf 136354877866086)) (node (lf 98967322140834) (lf 972895731106496662) (lf 3326223) (lf 792711609138413582)) (node (lf 12550840499) (lf 1859779) (lf 3457383) (lf 114359142055956))) (node (node (node (lf 10403029131) (lf 120959567364166) (lf 10403029131) (lf 10403029131)) (lf 12752224432) (lf 16040911023) (lf 117659824472116)) (node (lf 10268893333) (lf 131405666967751) (lf 16577781975) (lf 139650460008506)) (node (lf 3825606697) (lf 1117015867454570696) (lf 3260721) (lf 9396011040)) (node (lf 134702591025317) (lf 128108608413863) (lf 3375481) (lf 114359544709146))) (node (node (lf 13892968591) (lf 12027664488512367419458) (lf 1085498367919587504) (lf 1523770)) (node (lf 2214813717) (lf 7583965201) (lf 1007675) (lf 125359358771296)) (node (lf 12550791339) (lf 1024093) (lf 3244351) (lf 12751831102)) (node (lf 12416622745) (lf 128108608659625) (lf 3408255) (lf 14764703776))) (node (node (lf 1204243) (lf 7047028805) (lf 2023651) (lf 1867876)) (node (lf 12751913102) (lf 1761491) (lf 115457101795695841518534718) (lf 138555109113976)) (node (lf 8781505959783715651726) (lf 53332555800609) (lf 3424599) (lf 108861181181966)) (node (lf 855787295844221082) (lf 811051) (lf 7896044228741662457902) (lf 114360350015526)))) (node (node (node (node (lf 1597603) (lf 108864268189756) (lf 1597603) (lf 1597603)) (lf 12819325103) (lf 7584210991) (lf 113261777895476)) (node (lf 14429659287) (lf 6241787973) (lf 2023543) (lf 138554572243056)) (node (lf 1324083581899038754) (lf 1777753) (lf 3277079) (lf 846758103201841172)) (node (lf 12550824083) (lf 13134604255219359170628) (lf 3457387) (lf 828744798566613014))) (node (node (node (lf 11476787339) (lf 13959413840) (lf 11476787339) (lf 11476787339)) (lf 4765294659) (lf 9372026984762097385646) (lf 131953475846196)) (node (lf 14563877013) (lf 1071971074416656582) (lf 13872496543863466164280) (lf 117661569302606)) (node (lf 12416524455) (lf 9150593986187843141784) (lf 3473717) (lf 11812306992)) (node (lf 9002857885867424759972) (lf 9076843046387410583718) (lf 3506553) (lf 855774093314916384))) (node (node (lf 3288473615) (lf 127007486173379) (lf 974965) (lf 126456320278586)) (node (lf 6241345557) (lf 123709085573265) (lf 1711436586065559612) (lf 126459138850916)) (node (lf 1351112876781551652) (lf 69825498701911) (lf 3227975) (lf 14496661592)) (node (lf 1116994424494424216) (lf 136905372803301) (lf 6862999539014284247086) (lf 91270471270436))) (node (node (lf 10403094675) (lf 14027399367) (lf 1859763) (lf 2064508)) (node (lf 11208532131) (lf 1728659) (lf 17114710206) (lf 8486529217773582450784)) (node (lf 7583703087) (lf 12986944728738600517664) (lf 3318163) (lf 6789077440436839301140)) (node (lf 4094124085) (lf 1941731) (lf 8265069182209072152622) (lf 101166881374256)))) (node (node (node (node (lf 1384593) (lf 12617236540) (lf 1384593) (lf 1384593)) (lf 2089151) (lf 8523735087) (lf 138550545711156)) (node (lf 2214797335) (lf 1695823) (lf 8523800679) (lf 113262180548666)) (node (lf 126455515512999) (lf 12691792317210438467608) (lf 3244321) (lf 10067476502)) (node (lf 93091568025198314593337380) (lf 130307766132933) (lf 3408241) (lf 103364159832086))) (node (node (node (lf 9664831626) (lf 14764720220) (lf 9664831626) (lf 9664831626)) (lf 13624729795) (lf 1657386792662138928) (lf 9298122882434240004148)) (node (lf 3959644179) (lf 1071970524325265550) (lf 136904835801273) (lf 139651802185806)) (node (lf 15637749925) (lf 14765670602) (lf 3227961) (lf 990895281510514748)) (node (lf 9002857885867424645268) (lf 66528037642343) (lf 3391869) (lf 936845484885409824))) (node (node (lf 5436219409) (lf 1035941177416278210) (lf 974899) (lf 1687630)) (node (lf 6241624085) (lf 1008921229322158224) (lf 139104597410012) (lf 139653278580836)) (node (lf 97318524510375) (lf 1843297) (lf 3391821) (lf 15570403432)) (node (lf 94905178124558541550600218) (lf 136905372803241) (lf 102266258800686) (lf 7231979450987862016036))) (node (node (lf 12013756563) (lf 14564270277) (lf 8389599349) (lf 136353804124246)) (node (lf 12013854883) (lf 103367511432038939215151174) (lf 3383707) (lf 1859616)) (node (lf 11879702673) (lf 15101296848) (lf 3490145) (lf 9932374036)) (node (lf 8389107771) (lf 1958091) (lf 123156980039726) (lf 118759067680816))))) (node (node (node (node (node (lf 286739) (lf 7231979461982978293816) (lf 286739) (lf 286739)) (lf 16980091067) (lf 1071986468854513834) (lf 8855401021365870575662)) (node (lf 98966248267922) (lf 1663051) (lf 7852564533) (lf 139653010145376)) (node (lf 10773348927599102173218) (lf 119311441649815) (lf 3326217) (lf 1859678)) (node (lf 1080961229026295952) (lf 811075) (lf 3539301) (lf 103364025614356))) (node (node (node (lf 109962438312080) (lf 120959433146436) (lf 109962438312080) (lf 109962438312080)) (lf 12685090993) (lf 16175194287) (lf 9297996781644673400884)) (node (lf 3825475609) (lf 100949364644900102929465414) (lf 16712130775) (lf 131953878499386)) (node (lf 3288670245) (lf 136903762043033) (lf 3375405) (lf 103363488743456)) (node (lf 103915996995749) (lf 9003074083391570215076) (lf 3359091) (lf 96767358402586))) (node (node (lf 1216014781417381898) (lf 15302459589) (lf 132507057660081) (lf 9298276004821570879540)) (node (lf 1532059) (lf 62128917192783) (lf 1121530463204868280) (lf 9372062995410194464846)) (node (lf 483371) (lf 1810525) (lf 3440955) (lf 936853185493598270)) (node (lf 1405189058262794264) (lf 108807751488355205353373736) (lf 3539325) (lf 13288128544))) (node (node (lf 14026940557) (lf 5436416071) (lf 2007267) (lf 138552290541646)) (node (lf 10335993998) (lf 1728595) (lf 14093884496544902529118) (lf 136355548954736)) (node (lf 131403519221903) (lf 53332690018337) (lf 3457359) (lf 7674638246268285353998)) (node (lf 103916399648923) (lf 9150666052579047833768) (lf 138550143057966) (lf 103365233573926)))) (node (node (node (node (lf 1597579) (lf 120958627840056) (lf 1597579) (lf 1597579)) (lf 1564735) (lf 7584211047) (lf 9298194936729743179822)) (node (lf 1252047977019793426) (lf 1695947) (lf 16980549861) (lf 138553901154406)) (node (lf 125355601207458) (lf 1108004270019068054) (lf 3195157) (lf 972855594233561102)) (node (lf 12148170915) (lf 1859747) (lf 3309929) (lf 120956211920916))) (node (node (node (lf 11476770955) (lf 13288325190) (lf 11476770955) (lf 11476770955)) (lf 12752191664) (lf 17114718415) (lf 123157382692916)) (node (lf 12416393367) (lf 114912858267791) (lf 2039929) (lf 8855401027962940342330)) (node (lf 7046832169) (lf 1008925627905540248) (lf 3309873) (lf 1146912)) (node (lf 134702591025301) (lf 131407143297191) (lf 3408249) (lf 120956614574106))) (node (node (lf 927837190414786698) (lf 12027736550504854519879) (lf 1085498367919390896) (lf 117660227125306)) (node (lf 4093911067) (lf 101553901350691461298454544) (lf 1711436586065756252) (lf 131956428636256)) (node (lf 12550758563) (lf 16980386013) (lf 3350935) (lf 13154484292)) (node (lf 16711622837) (lf 136905372803303) (lf 3441023) (lf 770080))) (node (node (lf 1543675923) (lf 5973352521) (lf 2023635) (lf 1884262)) (node (lf 6509830169) (lf 14430134467) (lf 17114775790) (lf 139654620758136)) (node (lf 8781505959783715618958) (lf 53332555735073) (lf 3178841) (lf 114358739402766)) (node (lf 855787295844155546) (lf 614443) (lf 8855274920576303972398) (lf 118758396592166)))) (node (node (node (node (lf 106663500726410) (lf 114361826410556) (lf 106663500726410) (lf 106663500726410)) (lf 1564859) (lf 8523735143) (lf 1474612)) (node (lf 14429642899) (lf 182524299526212) (lf 8523817079) (lf 139654083887216)) (node (lf 95668787273890) (lf 53332287348809) (lf 3293463) (lf 990873291277959188)) (node (lf 837768498751226002) (lf 13134604255219359170596) (lf 3506539) (lf 10066591766))) (node (node (node (lf 13624270987) (lf 120960775323736) (lf 13624270987) (lf 13624270987)) (lf 13356277955) (lf 1974385) (lf 136351522422836)) (node (lf 14564139161) (lf 936862535504150670) (lf 13872496543863466033208) (lf 131955220676686)) (node (lf 15637749927) (lf 1117015867454455960) (lf 3522869) (lf 855785093665898552)) (node (lf 9002857885867424759956) (lf 9076870067985174806694) (lf 3187075) (lf 11006148640))) (node (node (lf 5435957263) (lf 127008023044291) (lf 958563) (lf 131953878499386)) (node (lf 4093911061) (lf 132506252353737) (lf 14020088513050675216444) (lf 131956697071716)) (node (lf 164930771091498) (lf 69825498701903) (lf 3260743) (lf 120955675066460)) (node (lf 1531963) (lf 136904835899593) (lf 7896017207143898185774) (lf 7010555471708161441828))) (node (node (lf 12013707411) (lf 14564270279) (lf 1728691) (lf 2080894)) (node (lf 11476967587) (lf 1761367) (lf 3195139) (lf 9298194966416557129828)) (node (lf 11216124826914795094032) (lf 12986944728738600452128) (lf 3342687) (lf 6936669407425293664276)) (node (lf 4094124085) (lf 1941707) (lf 9150512897748741242926) (lf 103365904662576)))) (node (node (node (node (lf 1646737) (lf 127555966140476) (lf 1646737) (lf 1646737)) (lf 12819325103) (lf 7449731119) (lf 102266661453876)) (node (lf 3825410071) (lf 52232238784583) (lf 8523800663) (lf 8265069188806141919290)) (node (lf 126455515504802) (lf 123709622509769) (lf 3277089) (lf 84671790841882)) (node (lf 93091568025196665124454420) (lf 128108474179749) (lf 3441009) (lf 114359276273686))) (node (node (node (lf 1155210) (lf 127558113624156) (lf 1155210) (lf 1155210)) (lf 8338874188302428700867) (lf 1657386792661942320) (lf 9371909858729212428340)) (node (lf 3959644171) (lf 1712209) (lf 1121531563521933528) (lf 9371909873022863589454)) (node (lf 12416589993) (lf 14765670554) (lf 3277113) (lf 103363489022012)) (node (lf 1515577) (lf 66528037642341) (lf 3416479) (lf 11811553312))) (node (node (lf 9731956877) (lf 1035945575462789314) (lf 811091) (lf 117661569302606)) (node (lf 10403111055) (lf 1080978823360086160) (lf 139104597409980) (lf 131956831289446)) (node (lf 97318524510351) (lf 53332690051161) (lf 3457357) (lf 792711602964267022)) (node (lf 94905178115550791936065562) (lf 9150666052579048063176) (lf 1425454) (lf 8560145024297365651492))) (node (node (lf 14161240211) (lf 15638012101) (lf 8121131109) (lf 138552827412566)) (node (lf 12013887651) (lf 103367511432038939215052822) (lf 3211529) (lf 15235055652)) (node (lf 16174686383) (lf 15101264080) (lf 3514795) (lf 7010501419716539875348)) (node (lf 499765) (lf 1958059) (lf 131953073193006) (lf 120958090969136))))))
set_option maxRecDepth 524288 in
private def p14166 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23ee248820b09bd23e6267887f09d523de19088f091eb12b423c43b589160ed2479c4a309e513be25288ee842b085427748f1894e23be24681cf098513be0a684ee91db080424284d28dcf11f437348eb804a23a6010833691cf239c32281f70d65239e10081fd0c49239609a811c8b6b13ec2da48e380360b920c6c18d036d23860c581de912f120c26743b5894a0ed2277c205048912a623c823b8476090a214c4a9085213ba2b4c5510ad115ee2bd84f9099d0f4e1dc824907610ed61e583b1076a0fcc216889707a6045a456c87f09a1213621683b08fa303e408643d381ea0e8a194c32907a612fa2d6c137022d15ae206848f09b90f5e2c884b30ad616b21d0c3d7074116de20685b68e4312242d58285098516be27c85ae8b970b541bf45bf82da05bc0a5811a8a63041429845b98fa21f2c25887c08a0f13fc28381768b6f123c42b45b387ee13720bec17d02f2009a10dc21b086213d21f0c2c107c116c618c883a8b57122426045a782820f8a2d1c319096507860a481e08b4304e4086459982820f9a15bc3fd056d165e40884b11075165621784ee8a63121c29843ed89920fb21d0c3890741164625088ac87c310641f0458981ae1c822bfc4cd1099077626681dc872b0e0c1ca43a9870a0ea2275c4cb09d515762df855c88c7172c231456b8b961622292c5990a4914b62cc852c8a17166428545578b3215aa2aac5990aad148e2d585228a2716ac28945518b56155229bc5510a6d14ae2a8852a8ac315fc2b0458f8b4616522bbc5a30b4115d62d985b08a6716cc299454f8a9e15da2b8c54f0b2115662a785588a5f15d42c745078aea14ba004c5b9001114162db857088c7169c23143f18b2e0fc200cc507003113fe282801889ef13fc00c400989ee00220ecc4cd03b1078626681e083b713340ed41df899a077a267c4c9099d135626484d489db132c276439787060e5a3abc38d0ead237e032803c912f0e2444b488b8836222a0b4c03902d1233e016803c847f0e3411f43b787160eda1d1c38907450e961c483a4876b0e2c1da43b387160eca1d8c38b07610e9e1c483a68b1710242c548b183e608c242ac28f080d201e01b84069007200c3fe84b10fe90bc617782f1002d0aae155886082ab04140aa47a987060e1437b43a1891621541d047858f0a03343d444c7894e0c3c23484c2898b131423284c68eaf09dc13e823e8e330ca446745d38eae036438c454b8a9615442e945bd8992201a2a1c8b10b7914fe264853e89fb13f42a14531870616042988397033a0ee40df84c091bb120c268c4c909a1235e25188d68a6b14d4294c5a30a51134e26484d2909b052442648db884a0b4c22748d9879e1726210844c8a7f134429f85c88acf168c2b3489f8e4e1c860668720900f227c2a14301860211e22e9c5d311311e263c4819b100d235e21184f091ab109c0bf844c8b170e2446a45658b1616cc2b248d589160f541d045858b461612469c51f01e514062d585010031230e16788c30031160e2c185b30b81234618380ec8adf15bc288c5b70a21233e19580268a1f16e428748cd80de023a465c2d9004d232632d88c7918e1a6a2d4c5b30b52118a463c2110bcd2316107822e918714042d585689183089c22648bf816e009a45ec1850306009a45dc4a9085213c22b6c5b30ad922e603480268b1b168c2c645c98b92150c274c4cb09d211740ec48b7857e0c4245ac85f0b7522ce2ae88b18b7e15ea1d5c385075522be24e841709cd22b612583a89157102c26f48a9869221720dec1bd003114f62d5853c8a8315d42a044fd89fa149a453c41109cd2296213844e8b2b16541f844e3869e22941fb84e2914b0d3c27088a388d20cf2450c4ab09dd224623b8193032a22441a244f989f216f244fc4fd0b76134244ec14d080d15f602682b88a07108c27a44fb89f615f2198c0190a060722196c32d00460cc244dc0c7108d0c460b9843e861b0c44237830c9133132c24e841709d1225e09b8131074522561c5838f0231164e27e859307e1224e14988918522005a447c38d071e005a446c21703e1222e24f835909cd157e2d1855e9113031c0f7485b8586216a443c43d0b7a16fc2ce48858822220e26584e891030e24247840d074521fe29f85c890fb16cc2c543ab84960eaa43dc2ed0679139e26584e690f30afc21d453f8b9616ea281c53f037b166428141b3836611ac0de407985da0cfa03bc07900ee11e2122c18d03d507a61c4838d048905a60b481e901f6054a43bc135004d020e03a808290eb04b40e2487380ea02cc04148718fa210e43e445218b7214820b0c161026604722a9c5b70aa521be206848f09bd21b60e881d3004d135e141802687db135c2dd84fd0a86169c0ec83ed08c521ae039808890d3006c197486788660af2432c0c3018a005a431c2ed10920d14430c29104b9217e2e5854285c315e41b942db85b6007c170485d8582216e144829890b30fe423584de82a307c4202814f02a20bd617a834487330e0c243839882cb03a40b280e690af0e241d0485584fa12fa2bcc8430af1214e1768851851e0cf2427c28f068915162e685bf0a8921360c581d8873304141cc484b85820dca424c28f108f0bb41a24845843a13d2421c5cb0b910bd617982f5002d08f611e826287c30d4c144824b054d0f7e1ef802507c1) (q (ReplayFast.packedGroup 6 0x7dc2ed43b3895a10b41d949e5803a006c0ea49db8042276a4c7c37b131e0df24d0c93506fe0c7c45e490f82fe243a185c2191341095e17684ad11ea095c18549e383fe27860a2817502ad277e0fe88ac84ff1024249827e93bb05240fc817503b213f40ab48f5871623d2451c8a309b922d60ec88b509a5276e00d818693b3094c11f49d786a20cf24eac4f308ca137c1f984f484af063c4cf825710c923d617688f493a70ee446a43d3851210ec1e982a691fb007402485be848b0d4403c4209841209141fc88fc912304dc08e4405818e224420243a9877a0ea24e8c497114d244e1c583df0e1122960bf88a48b27084420e81491225160642f8580883f107c1448592939f013407649cd87d607724d7c385135d272e475830e9393062c0a481de8deb0efc37a44ff825a13fa4e3c133030d228643d83fd114127164c889a9089d270e06380789383102c26e49bf834e11e2293c8430a4d26f620d8289122926ee20e88829373104445649b781da03a4019804e913b109c44e49a384fa0cda064c0cb0192223a1dbc9a5076d0fa64cc828507d1171e13e824684ff268c13f45378a6e171a4dac40108f1267e0c7899e9223261c23c45258642129c48842418772090442b43b1894a0ec208ac1150a4a14524d9c413087926c61478340843f0a3c10f49af8832164a42ac43310a91436286843e87d300841f449ad877e10ea1d1c2c308750aee05680e884ff0aec1d1827f048526ae02f80ea805f00bc01e49a980ca01024d3c3cb094a0eca4d1c10b002d15f62be89a3048508e611c8242874b122c1e583b504e60e924d2c257002d111e22383e710ad268e2be802504fe04341d149a1809a03aa2bec3a7088e043210fc4330af905360a6821f03e100b6016803e92131194484499f88ee06444498344933b0bcc148833c852b0efc2c28577072a0a5421d456f899a15ba278c4a309e122b6456888291970b5c465490f843208b2059c18b03ea243a043c0b3010d0f5e25083d692f3125c4bc492d828624b2014c0570051248614289208653129419449938162264a48bc143122d25fe09b897e933709f412145918832164249bc409126d1ef602b87bc8a5f017429748cd813623320f4c27d03d10aae13a82aa930f06444c34999850a0cda45fc13f117d265e1418449132b05041f44993861202624c8c0670081263e1408332900f122c1d1471180c2013c3888806931b0fdc15c439f84fe0e7a4c5c065119d262603388ce89af018c027403b8282135a01cc03b0072101a4c3c18f002d261603182dc82df09d412e416b82de0ffc0b5497988fa114a4b8c269046a0a7c4bc42b5848609cc11c82b4923b096c4b8825e80ff01fc48e4983846a1502159c277004d00a601482b29303019c01e4917816e245a4bfc3ad023509ce11b827304851506133824c8a2f150428b497d87aa1024226497b80f602624bcc2fb049925de21784f4835b01d44b4407780ee02120d1c1ad034611e24bac01b003e0cda4b9c4a7094a097a0d2c14307c9021e04381a5035e11e24b8c42b076525260d48872805f00bc0188406826304c44a442b38542011a158c15b0089059e15882b3080d057e0af8167080d25be018803c92db09e41d6886092d7003c0274969816a0212434c01f10d1259e0a1813b07451c4601a815f009d135e03484d68b13162438880cf0e2901c6029807092cb026c037808c92c702d419b40ad815a01cc042408f8a2a023a2b7c58f0a92077a18ec08f0ade0c724b0c0750111257e04e808e92bb11b4239830e92b702cc045495980ce0b924abc0c50186223a4aac487072606724a9c3890716008c01083e290eb104424b888289ff13fc2a0887492a30fcc1fc816c923702c448d494f84ee0cca4a6c219045d04d609a811a929701cc0568098929303d408645ad8326053c0f543b7876e16b41d84447874e04f442b4083816a020a1cac47f0729110e2238443080d05460638891018e0542448c4771121251e436802707ba131247ec20911f9114e45684e688a3114c1f984508b230e142c84945891222aa4a1c4cf0b5f16bc2594941895613ca1ebc413070a0ef41eb493f8b8615dc21d4891868a0a4c448493d85da0c2a44dc259095a0c2a202c89b018e10140f8493b877e12ca49cc0c703d924de1e48421089524d6191837e9267108c4504931827a0442497c411059610ea487c14703b1242623881b48b9f0d3448445a5921e173a1cac3bf0729143629585a485e30bb423c40938022002c04982f0888b15642864441888a1104203492d897a0a141f283a7124312f4490840907c924ae1bc844e8577124c1d342b7856e0aea494c3711075249e03482e4924b02340038114924709e41304921897a0f9a48fc907010a0cdc2468076923b01f423c491b860e026248cc0750109245e25e81d489d3210c42f84e8922b133448a858f0a921744274491588b61184489c883110f15140ec475f910e133a038c09d0ebe01c42848513011d0e7e1cf824692230bb4187490f8aea12d23dec05500a61ef23afc029008d14be02d80570ebd0f1e27f852f078d24362d784d285e30bc4187490b8aea173a484c20309a9241e05a808a920b21fc26a405f80be0102481c41d09d9240623e84d28203040412083a691ff006c0424397820a121c1cb445d88ba13b247ec49109bd) (ReplayFast.packedGroup 6 0x142c2aa8047000a09322c8c01f003a0f9a2c3c47d090a18da03bc0b500ed160606482f087a7104c2bb856705860f4a0e3c125038e145c048452b8b0e14ac0ac457988ee276400b456585960b0c34f4557804e22fc0a084c0826310b44d381310749152e20483d5100d097e183891b0026097a29fc9a9045914ee29485c309a913f60fc810509fa02ca290c1f70a4114de0cd87368a43062c2c9419f8842067a1d5c1fb0755139643f84ce8967102c50a41ab83562122229c84b0af2096a1ccc955073110661ab825a875b0d5c20d8452871f10241d342798a9602ca0cac061138d053609b8279075a0f8a060c0c1032a05321c6c06304ea0abc4b5825c80ef241c055807682df0c4c157838b071a05ba11ac2350499045608a808c833b1c240ce8704850711b4239847508ce10620b8c023010905b605a8281066904d61c4838f032500ae01588de823705c408d816c82330fec1fa8119026a13942264135826a0fd446a88a5026e0a0a09ac46d08ce04d429084c0826711b41c4838b08ce12cc260411b87160e3c099811a8a6b051c45a452187160e3c09b811a826b0e2c1c781348a1f1b4c286c34b0de106a60d4895a89ff0e5c2c080b282330e2c1c7818302fe0462276c6ff0e06066c37d44e5826e225225ac3890716007c00e83e2833b10e438041558316121c0a3810502aa14d40ce44b389860a142d343bf85020b8a141c283077d127639780d10e45124e38d80d90e5d12463e6883306d220f21b8c7cd106e0dc4419448d87e6263223fc36f06da20c223dc3e10aca1642232c47d077a24fc26743dd87b60f7401344618ede0a94414445f88fa250a1d8c835105e0a843b8425b883621520cfc3cf0761041e10088ed0a6e067a040c27712360c1c009825a800f02940e4853b0a1e14840408007020d116e32b8151042e195a22cc3ef02b106ae176828f0355115e2e88529028e07d4082815888ab07ec20ac147042210741d54157882a05d42868156874715841d1443d82e605aa1cac4a1072910ee05584010526244220cc9b506890fc624e84ec87db16f40ef43c188be115c22d846107d90efe1c5838907c90eae29f83ab08b2221a1d5c88308aa14fa1d1c383099a051c1f841f187060a241f84193827a043a0a7c193029e07c21cac41907550b7e148823e859b0d3447640ab88ca13cc0558676852b126c2d1426b869a133a07bc0f702a509661028217045506be225844d00d20b720d5c42b04b224ec06f82bc815706ac055835706ba124423489ef0cb902ae51780ab0bbe28ac24b8a2508d610741358883042206ba135c5cd09f20d3444b40ab892219d405582150c9a28ac24b847b04d6197420d89de84d728ac512849708f611a4428884f068e02ec44b81fd0b7622b442f89cc815728ac10a82df035613941078497144a066423d83a30b8617042c285770aea288c3388295077e1d7c1ca847f096a10ec13580ab059a13fa1d1ca2503fa237216fc1ab09ca083c3518a2514560d3444b85c30aee0b7c34e83a314461a9a1d1c3bf07450b7e10f82bf05a626b435341af944219320d5c1ab144e177c20e8a2b092e2894248847b0cea114c27385cd09f2225c06d87ce835719c424881ab1456125c512847b08d2274420883bf0b4a17440df8577087610f40b989ef13ee22c422941ab86ba28ac24b8a2508f611a448587cf10f206ac18a81af06fa20d41a3805b112e17042dd8575108612dc27380a7083603cc28f855709660f0416741af86f20a04428833f05be006c03389190ba506ae5128a2b12161f3c24b8493091a11ec1bf837b068e225c47c85c1041e15d44208597035606bc4ff881c908312d442081bf132e08ba43cc9d108220efc43c490b94562894249848d09221ba450f89d1082221e648585d1062a15dc43c837e945f124433a4a2d882210742ff490b892e2744485847e8b1f0f94228445d88d2119418941d98996106c144858f0a92174422e81d8945712343394a2980d20b7a513c21914452896249866c918709a44614939842e24e2511c90f035605fc117494389320ef44a14a21842e081449c45a5892e16944e845f9882610542fc4a1f8dd21bb41df86da85c3274416582e0943b09dc12f4a1b851e2812217c42f10892866196883a942f21a450748a786aa127c4534925858e15ec1b94867843a23ca42ac49709cd052e0a588548a470134147886504a6219a0aec13301f6057408b45138a26148c4924339867211e250ac48909b9284e18282b692270e2448948fb881623ea396c9b700c203b22e9c5d30e59275610e89d494230264005804e80f70264005807b009e03aa281c21d0a05283e14082dc9407008c5014a0d827208c2505c20b09c522ce459837289fb13f40ac4a0980360b72503c02d007e0a4c4234a05809a219a501c01b05bd27c620982c7087512ae25584f3843a13ca486c90d096d26c64d08450927712b44f8431d86a226c214bc41108750286050831c848310ec1208296820304040ac447f88fe24ea500c2190bfd27fe06b879093fb02544654921828624824fdc31906e527e60bf894c93ef0b0c35d49f58816236a4f9c34f0c5d212e1ab884a93e3096418949ef86a221422d9c40b11a90d0619f834108d216ca4f6c21901d127ae3c3877d019e1de4467871a931f263c05b837a93d30fdc1fe844c93cf))) (q (q (ReplayFast.packedGroup 6 0x81c0f9848903b21a8435686a50ad60d1c2068411069e1a8c16588a70ba2157c2bb810107de09020ecc67700a2000c00881f309120764335834f0ad619b20ecc1470cda19a420688a706920762028c0510ce1066e028819b0ce1076616581010ba106a621981f483370044110819b11e619da0cdc3d10022066c26d83470006082c0f984890cd2185c0a3834f0cd6229c16585d108ae0404336419b8022081c326848909ba004411083f309e219dc2b5819b08de0b9c26680030022082c0f984890cda19a430b8383093e121c0c584630a61065e00681968337122426e83f70679055e1c88796828b0514165815682ab1eb4088c0cd0f19001e094819b000d000e14d83d1094e0044105820703e6014424481550352000c088866b0ce20b2c336861705a2041416180cd0f6d05562558677094e16ac1dc872107a20044105820703e60144244825f041e086451681d907c618d427f86d7071210340aa43e3925e166c0a384e883b318bc36781d90bf9097e25385ab07720f44008820b040e097c317824700061b3212fc4a70912130c193872107a20044105820700a2108c1f186350bfe084412f80030dad108e253848909860c9c008872103e60b2c1f186590bbd0f8e0be822e87a31bfc0084003881a000a1d0c061045d0b5610885de832f002c0cb42d18316051c0ef885f0a6219b2088c0110416044449881d10b550b0e38d89910f190a6e19080f9869e0dea001c2ed094e12241d080f9000504de09b802684a31e4406687ce83eb01342df415585e203e614d857d048603e2008c48909c20d3c0aa81f50b4a0044128825f0d450946028815503ea1694008825f03fe0b0c353401184a2169424484e10022187c0fc89f305870b2c28942518022014430d422983ae116a0fac1f502aa085c28541f590de014436b801110de08a4128886f03ea0f4428941f583ea144a128c62303f2144a114c48909c20d3c008886f04520b2c3204229857e1224270834f02aa21bc16582c30d621b040c589dd043e182a0ecc18b13b906de1288a048327038c116417185aa0b44013413d925220d2087c60d058617d2008c1cf0912137c1fa886f00a206cc0ec81b7021e13bc2628193027a0f8c008817083b311c40c781930b55043e0d989690022043a0d9c1cf121206cc03b88ee82ab122426f83f5045205540e78909036601dc26141558846083c11581bf03b205cc437815483b321bc11481d90912137c1fc820f111107663098653020a0762226c01f004a061a211c20f0459105e3d387ad08721eca1e3c04d12a108a6107886f078e04440e88228878f083c1ccc1cf0455055633681550c2d0e4e1b4836710610e461b4879e84db1a1c32882110bc1091e0a381f5020a14ac1cb41d983fe1f6a07cc0f9074d02ce1ab81d880a3128c02882470e02150c4a281f3031613fc05983b90a92151c26285850a6606fc1cc405191f6105c226870100a212cc31486330512051c26689af0ab622a44f9405188460144123839111f6060c08889451352088c2a185c707261f82095c379141d014620b8945081623ec2598543048e01442d584a708a20de443483c680a30e442e38907095e10dc0e889170442089c08888d508a223944c88379078e0144031812b04da0e4e3a583930e8509b63ef87b50efe1f5c3ee876504da04bc051815b0a0d113647d840b128a10942268917118111362058945084a271412383910b8e23ec48385430b2a11340c182230222128c2d0877f0a6e1cc22cac423094723ec30b44238772091c380854309fd0a6e0098015032d09e607389ed009d091e13c83d5048e152a13cc2790dba12cc1a78489128a128c46b84231266165411082230986285c14d4279882e150c38088fb0daa09e431845a18b420e4c3c445a18f16066c40443c788a211342128a0e848f102c244824710ae12cc1a788fb0222009400e802103a2251c19784a70b5504ae3e987b90fd61fa43c0812b072609b405183c6848f12cc1a788fb081625142d088810b8e091c262827b044e11422d0c6fb044e1684262801513351bee228844d04f6109412182dd002a00740864543841e105c37d87010422150c2ef4701928a1bfe103864c8df7083c46b86768a87109c2d9817f07b623f4436822e81ff03fc20341dd829208440ee443b852210ea1bbc3770a8613521ddc3bb072d043e08781cb14191a7e06b872e8413085c10445b58b6a0dca32cc14502ad144e3a08991102d139601188e288a704f40a181b8822b1394453404586ae114a001c389091611e2000c1230a2614240228001000604522fcc2111205179625283cb091613022e9c275055e261220bc945081612941e788d9044e16aa1f8c41707e114ee210840b080d0a6e205844e82b3080c1a6853b02b104062af852902020a6a2e5c03f0082002c47f4107890a041a2e4c905114d16f603281868b4f172c1bf82d110d9169610b81508b47179410886588b2f120c269459385e60bb413144fd850222e2046c09f0119097e0a384fc82ab07d40aa423584ca08d20cac27704bd058e0b1819485df0bbc4ec453f882217e20c6c0ab031906d605581b4837702ac0dd41b7815606da047c09b00de0bec002808e845304e4114450b8a7e1d321e8c1ff0c45093605a8963049a129c197424d816a247a0dcc0ab0371011e1e885c8800b) (ReplayFast.packedGroup 6 0x2ce1ab8662814b0294001835111410296001813306a202cc05284b9097a129c17881e3045d02ce4f4887a814b0534253813300ee000c19281f306a214cc0e7811b016619ac2e38199095e0bdc1a587ff104e1e3c407812d014a072429c85530a221194183883d033a20b2059c4a70156073c26083cf00060d4436886ab0f52051c0bc80b310a61aea0cec357046905e60e788c482df15142fc414d894e04cc001832503e6143c0a682050de205bc22882bf023618ec36e88ed020a170c2af852908b20a6208dc48b0812046c4b3823a82df000c287863b11da160c1dc83d5072e1b720a6c0030a1e129c09981f3029a14cc05581cf09820f541a886d30dba165c2e1855f1152214c35e414d80061a6a099c03d045204cc01e8533029a073c117865708aa28020a6c03d00061a52099c03d0d2d046e2a5848b0b16069c254403d807a053421b8227044604cc08d8389071610dc37e89130e0a0eac1b48706823710dc099828108da11cc19b80b107d205bc08d414d86de00f4105890707ea0dbc0018437007a0fa40ce84db029a058c0af805f02f208e41d985b7081905e601e843706de000c1f48179050a26641d88995016212b41d3414d85da00f40ce89a906de136421b800307d205e41058975044603b40f380b108f2009c4cc814d053610363a9840d0eb90fd61fa849284a7094c00b436186c21d4a1fac98b01a90fa622689db066d0dbe01e8223135214dc05a80ad123203a21b0c3690eb507a624881e90f920d8c41a41e986c20dbc3e7419d886e00f41408926807b00f40f4819d050210dc4ac86f883d310dc01e81e908ce0fd41c5846112a60a1425a802708da11d400183e9035a114c2c0820c87d310dc01e81e908ce0fd41c5853f08c10646133853a821f064447a403d821e142c01e8285086e26641f4802101620f9c2568351074f071c17684d909b615941d3456f908e2124149804e8ad70ab407f857880531f1401487c68acb0bc400887d08a7f000c122403d8a1600f4140843712ea0b9201ec50b12ea10e4467803c8a7723340028514807b00f4291c031108d142e27f810e89c3234415b44658f1e23343d043fb8a46212208dc3fb02350f661c5853a85df11bc03b428d851a0bba1dbc40f08c90a1e25683b684af02ac12b41e583ca08ba13ec027130e114a087c10f04fa252403c427d821e02dc13e8999066e0a04270427d84fa043c25e84e084fb10dc42982da821f043c03c423b89160f6426041c7847609cc189414d8b6e220413e88e90fa1043e08780e3045d043e25581ad086e0bdc0f982ed10a621ec4e1899d07ee0a1c16d856b119e007c4ba84af094e2854117820f01c208641e8831304ba1794087850b029a071a087c53f0a1e10dc16d84e1029a14bc2b2810f122915ae0d68492838f203c3d081c70fe10efe03183be8aaf0adc180840107f60ae20f3c30901d901560f380c908f100063df876300aa00022a4c8cf0925151e2d186988a8721ac07444f193160fba24ec49d0eb111861428447888e0f7a1d8c2850b3107d60fa84610761037606e84f10ef9037606c80dc80f7219c10d801b043a25dc4db80b100f504a609481250fa914de1a884928a67000c106438380b20e0a298c0d70e3514ae1bc82da8a2704fc120410f8aca052408744e18a16138406c851289e3036c3c340dd81ba1f0a249c4930eb100063df87630f2e00043dd4417931608ba06ac53101aa1e3c068877885bf033406b87aa8223138420b8111019a13c202cc05905bd137e06a84df0a5514c606a80cd01b21eba06ac0d50f490eee397871b019a1c8a173c3bb05cd14be3fd87ed101a1e7c3b7809f80aa027a295c81b019e1eba28bc0650aad10e639a875d08721d4a289c7830f2610e43c6450b90661ffc21c883e8a0f0a0417244ff80060d42278c78308721e4a0aac1550f9113a627487be8223105c08884e089d31e0c06687a689c321c43df44df81b2036c0688776834f069c3e8409f813e000208dc403023508e613e82388967063c0dc401b803e006c1994241816e07520adc58902b6090438f44a383ee080432d4331814e0cc21f7c4a30e4e0fbc38944a38946035c06d871689471cf406c871487df037439543d187a20fba244c27704c1121e4bd80ec88c7051c2b74445816225ea1f1c93f090a134202ec3e300b90fbe1f78773013e1dea1f1c05907c501761f1805d0e510eee02c83ba85cf0b9c1dd43d181460f42173c05d05cd0e4e086801501ea247209ec3930279108e02d872e881b0b2c1d5c3ab0d050fbe05280a301361e521f1c72500b61cca1c1c3830e49042608481b887a3029c04e877487771ef4297876687570ef437a4391827204fc0dc438380a61c3219ac36f0ff506460c78191130e269411f410f886e0b2c08742e780aa1d8216fc0550e1502be057897a85a323540bf8950858702c419a4029854200a4222823485671f9409187f485370acc142884c84bf188431f82110bad091e04d89650a2e0712120c0d30e25056e44f87148003056c000408f84ce0a7c04741f587620a8c14f876c83b304a409687d8833711f418c892482030b7c00b40d58f9a03543be4051828e0eaa008c0ab137d000e43380030022082c30b400387a2066c0288003002204042528147020a07cc337852b077504062d583b9048d000e02880030022)) (q (ReplayFast.packedGroup 6 0x102c18c85b3114a0ee415f85b50529087e1ae832d06aa087c1b2883a843f0d7419683550b6216941aa823d043e26443ad425f8d5e1484303423d893e1aa42908600847708ec11e835f040207f42ea423d8712180c2e485fe8477127c12f823b047a0be431c425f869618e429086aa847b08ec31c849f0b9208f4353423b893e0d5420e84e70b9a13e429088ed0d550376188832b01b9080e25181f90c4d078640087f310221dc404f87a281bb08ec001831106ba0c7405d80c7005a0d3406e82030822078431e862104be0142101c6070de6115435741e183c209ac0a2860883c3080424282cd0b8614a40f0818b028e0fb20f0c9e10bd903760f0820311ce19141a580dc8407229c2e885290406176c31381f913c1080e1a582030b9107861aa849f06b207844538527041a0dac0fc873e86d7278c2f840dd893e172431280dd0bb107863598611031607821acc355093e0d2c100848511da04542dd884310be139c1f5841d11c217ba185c20306150cae00185a5041a0ca41ae800306560c721a6c04d04320d0410f432b86a20caa11dc31106ba000c11d831c86831394226423b86220d74286835112c208ec4348548835306a42734031807e01044c889a9138a003c006801f003a1144210857d07c9006e018842b00350cae4b083ee8037017c4c8802d00360dfa194c425006106a624f81a886231694003430b83fe1922135c1ff0c79020e249808309390956281866283ef065433540078cd6065400341a9892e19f20cac34f14160d044b0802d092502be4f5869f0e81008605683ba800f001c33a401b856e06540734007803610bc33b864d0036001c33582d3043e0ca2003c6770ce2006c003801b0c9e02bc1018263093e104426889b90b86083c2bb831104c613442e18529004102be20880af090a187c1a681cf040613542e185290aee27842f5821f116e2532057c49f015e07cc13585bb108622141078399072d02be24f841109a226e42e1820f0a5215dc188802193c21772003c66903fa104424f800703ee26e42688329015e083c2e1830b043e273c2bb82bf12f610fc0108173035107de23e8672815f0e2c24f81fd082226e4268820f0b8615dc194830b1436087c06180c504aa0afc00b843f029605cc1e34007893e12bc195848303ee10cc10c89cf015e00c44a5814702b21c6c003873a8657127c0fe84111372134410785c30aee0ca4188c21f015e0afc188822e865307f420a85de83ef0b540fb426388fa1aa211ec5210c69006e00d8503003619ac33a864d0cd208f433b826303fa27e44c783470cba0d64339825b84b621fc4804263921e27e40e7820c84c3125c4dd423d8bbe115433b413b804e22f4023401b8cd604ec4338845043a13cc11e83fd086211bc00d840d068908f6422821d09e60dfc1fe843108de07261a280c509ae03b4501897a827719a433b866b027607243338359047a1a3a0e4c66b0276072432a864b06b208f6125823d105d07260e4866a847b1224131823d04c2164c1b5837e839307f432e835911161f3c2e684f909aa0d1c06c837b039206b43c8413b8cd219ac33b813b0432083c194865b0cce179c0fc814913790ca624f867103ef22142e684f90b9d05be0fb816e827719d409d86770c9a19c40fe841106520d6432e432992f219ca17cc1fd0c3d04ee252865d02761a6c34a865b06b2222c41185d10422179c21683d28277129409d80ab0732073c2778329098207cc2f2822f065605f41dc817305f226cc34b8657082a178a17cc59d0b3613e442188dd11161a2209dc13b05f20dbe0fe83968277129424583b507960e942f2832902760e4a17cc36f09a216ec421888b0ced0ba61c382e90b5107b606381ec81bb084406e41ed842e081c0f6846b11550b4640c879d05f220720cfc17f033e0f3c16885d308a102be02680ae88c311f42d7890088b31e1c3e180cd0f5505be108816f0afd094604e80f283c317e42a281e083bb09443d840dd937615140ee40d781ba035c40d445386a2137a0edc4d50b76217c0ed8650889b121c075415182a20832057c0eb015e03b2206c445136d100e1fb83fd08950cfe1a8833e880311a423784c087d3049409687e287ab1ae418c86b487671aa418c86a086cb18b418c8636827b0ecc09e8364876704f43e543658f9e0d943e443b1845219aa1d5c0a7013a1e6a0f0c21103c10e9e39780db0eb1035e06e87cd01ae1e3a147c28f05b50e5e251861287130d2c30143718c020c642fd436f89061214318436d889a249a1b5c27b04ea08fa1afc9e70be10c9e36582bd86321bba11ac23506e108a6114823a85730f7425f42998046282211dc7cd106e0d9c41e423588fe1f2c1b587c8845308a43e7836d107508a61af83630f9504260e58108821f02ac176810e83c70fdc1fe844e8193100c23a80c9111900c602f803f132200c415c4109831e04220e4c7b1107a03443e741a785821b120ceca130aad06060a6858e82f3109415e414d850a0a0422840a58006029209ac40112ae211a052c0a508ea119c09a84a70b02091209ac20d039e029423a8467094e09140d681b9026a1302052c179014a00f411440a5829a0294111894082f705ec0c08026829b05340bcc0a5064e0c9445e414d800602941938325007a1bac37486a702fa11542ff4133869623b208dc2ed13ad) (ReplayFast.packedGroup 6 0x11e01a811700620384004840b11b60d3c07c89c106fa228c0a6832308ba0b6409d8860806b002401880e1022e258410c80af006a088c278816102ba0cec1ec40358232102c1188035008e03ec07e811d1382228c429845d12da27a208ec40b09b20cec47a8407023a1094012801d05b902be018896102560614111898b015d04ae004803101c2045c4b080030816038c118866b0262053c06180c5026a09cc1e8875b0002124c39a871d006e0d9c26c833b013e25d4060856b0255027e3f7870f013e1ce20a7c8cf1312052e4ba813c8263002408b80030cd600c4070896107a2102c071830d08ba053419b84dd067605e414c8036822f085c09880930062262c1118740822b02942634037800207841b4852e80630024018817f030a15bc01b40e593fa268201bc03113520454111803701c904560ad886b01cd011e023811681ff0dec1d84031801200c403c4035889e11442108890806300c4483800901fe0452018c22f043208c400481330816000c26c814913ea0dfc01882d9006a00de43583ba806b039c1868279071a00dc01a4149801205244358a0707750526073830d0ba6051a01ac03507b1051e09e866a826708bc098c231042e083208ac1e3108d011e023811e81ff03fc1dd402f80ce00ba089c4a700f5041e09a814b07f50416176830d061e12b4431410389321a4207fc523130103c6435815a81df076c34240dd90d6258407340c984a60ada031c2ad080d011603180df008903061828300817f140428e4045808a0c3205ec8eb0481024e1b782028073047c25683af0071011615780448113013c0a9816680ff178c34a88ed0b76217c4e4865680730e2c01c807f06720a1c19d80fe80f7022c04489070125011613a82e280130c4403d85030182011406e865f008a00241ab86ca8013002400180bd043e106205ec349064e02f203dc07b017e03060228009000619f205fc4af06ba0cb406e80c8808b02fc0048003008a18da046c147099a26ba022c00900f6023406e8045017e140c00183530d260b1c10e835d09e613d423783fd05b60d140168750817f002403d808d0632000c1a9835d14310116004800300f6011404680bf0d260be437740bf8012000c03d835d065a011404680dd017e0c641ae82db10620b1c0d340bf80f602fc0464045801207b4004807b011a0d7406e80450182000c33b84cb083602fc35486d9028e22a42b081f08183108420583c9126e123c0d7827b10ad0116004800300f6023402286e10dca02fe18c80c0808b0024205800300f602341a984a10692011415e83b302de11ec4e98370808b000c02286a901821ab2022c4a106a6102c00180450dde05bc23d89d30c0101161c28481008a0d4c11e4045808a02fc302408d80120234001807b06ba0374196850301930d7416d813c811b023406e861501ba002403d80030692032400186bd0d3a1ae424f835502de120411e85f281930d7416d86b706ba0cb416583d51061023610b8009040e24e442c888880f707dc004c08d0c5a023400480dd06220324214862b0c86092c1a9821d0a0623cc322864700f60c641de882b124620e2064c08d00120c44064886701de140c31a40ef86a60d2c0cd8636811b023433f800901ba023435a831101de087407885030cf503c61008413058e0f8c45d8679077a19f2077c867001102360048103011a219c21480ef0a061ba2077c3110dda120418c83d70dc502361888009020604cc2e085c509f615d42b685c3040212141a5821d06a6140c47988bb01e21a4c24d831906e60dd425b86df058a0b2407781c104960bf417f82eb011a06f428a40f1917615dc1a5835308260b1c4f88925087e27ec1bb8317063604bc07886e1020a140428441058b1a159c1258395054e0aa414582b08207037435d80c98012037412a8311043a23cc45d834b0d720c6422f86608013002430c80090c3a037400483110c2a032444585d10abe0d2c42e40c98c2a0c441a5830b04b61352004c0090cfe0374089800902060c4409985bb1086197c1ab80c882070c44099825b0d7d032620d81a88013002433a40c18692011205fc4cd0292107c2ad885c817b0b0445988a88013044c06e831109920d2c24282010cee127c1aa81150af604cc2e085bb0aea210c42f888b115e139c27583eb083a03043328319052a12dc1ba83730382070c07882710c96062c0ef82e9017a02fc0668107003213dc2b8800902060f12060c485026617042ba8663041e0d2c0eb80c106320a5425b837506e607040e1821301e209c4280854c818317dc06480c70182053c4498159020a227420486c2822719a406e83110b4a19dc1358355093e0b34355816f022604c41888355093e05bc135841b0512067c0bf842712fa097c45483a30ded067e1aa860f07c2159c2e888c707e104c6188835d0c0608640cf41138d2a0c4409888a70ba215dc2c68567058e106c1aa86e30476092c1ca82190552044c021843d087d04c618881310d550be6453821f843e1742098c8a7047604c422b86da859b037418886770d7609ae09985bb1086222c32e425f87c2158c2ae88a884b7170c10fc55f115105161a5825a81bb10bc06e821f028a0c44194835d065a07fe3ad875506ce1cba0a2c6190cee0c440ff85a506ba0d34364849704be05142fd421f81ba0c4410f8676847b)))) (q (q (ReplayFast.packedGroup 6 0x7600e8034802b0054281837f002a086c10e84f3095621144bb846f07fa072200ac67506fe008416c82d705a601fc21b835d068e002407d825913f2264433b8257011a0cec0628025005e135c00a847d023e054c082807b045e08c41c180470b72200c10780e103e602a407984d30a3e16ec296884304c205da046c0cf001e211c05680af012a0a4c13e89e8805f002447b8672804b095c16982d710ca097418680ad021227f2010c07f06fe02dc08e80bd0012280c1a380211312246402c84d50b76095c012808d08b5009602c84d50b8615dc2af82bf052e00941de866e804302ac176899f068a23d41fb83fd055600bc010830c817b02dc08e807f06fe0d1c00482ed109e226c15f80e501f219c420880c10b8616ec2bb8843087e037405e40b78d2e01fc1bf82bf068e047407884cf0b86157c098800904ae04ac05b4131868e047403f82ed06fe0afc44d869902570edc348411d80fe23c400440e581f2039410a811d13b6246208ec1e5046101ee03d8440805f01ec017408980f60222008c07b0021046603d81b2822f01ec177411580f6093203bc07b00ed044e03d82f0822301ec388410d80f6057a085c07b0345021e03d8086820b01ec221410380f6101a07ec07b08f103ee0e581cd119503e60e581cd02e103de055810b071d03c623e86ee81df0fe41ff844a801f003c00a829105e90396102818c81bb05cc46240d78932103c1d440cf908e21240828293003e09e2060c4d50182133a046c6630d160a2404640c183fa098a05ec87511321a3205bc85b0d8d009642d86648047008c01240b3892e040a054c0a907550096012829a814b0afc0ab407b80f61be204fc1fb0a69022e1408379124d020e19080a480ff0d74188407b805a0a0a033c0f70966054a023c3e9056501161d38740806f15a4167403588b2011c01b877c80630cb41d8400d808a1d02004c0090062022c041400980120d3c0048031001a000c05e4009801200d408980310642029406b8035001a002408980310642029419284bb094e02dc0338517007d019e018803500120c8408980a5007e0024018803506420294116820f001a12ec19284a70b4a044c22980c3018a223c178818910da0d1c05d806701261f0c40b80ef06d2207201ac03100f600d4041407b806a00c4004800d0a2601ec1bc834712b612ac18a81bf122e114421c80cf045a07cc03f403580be00d203fc6930d2e1a5424b8587121900d6018807f010601fc06080bb001a00c405b80090a2601ec18f89e510ee245c4ad834706f2114421c80cf045a05ac0f985a5006901fe006807b12b6027c1be898900fd027e018800d00f60de404f89e5119d027e00680310a26256c0758917042e0884228811111ce116203dc00d017a00c6006800901ca0dfc03d84a703a214944fe85a7006228a413a893c806300c400480e500f6000c059852480f700340188873011601ec07280f9013e00c406e8192813f039407c809e81cb022c069c1ff0cd5027e006800901a602540ea803101c204fc04f40dd8b4a0832069c00d006221cc04580ed019f088401f40318012022c0a483bb10d627b401840c1801a03ac073822101e102ce070809f8b4a0834116408b940e002203fc0eb0442137a03dc227007d018e213817b1255011639780cf0e4500ae015898b0e7500ae3c287c0803b262401f400d801a0074015804512c2262c1a78492808b002402289a90775011e16f80d30f4901164358165006100ae006802b12c2010411181508083262c01fc0590e8100ae006803f0446150c015403f803a00241158217043200c40498458806321ac04580dd120e01ec49a807f061900760068031001212ac01f8041008a025407080df0456105c3ad80c7041a000c335804711a200f419b8281056e0072023c00909560034018803f00820114070822b082e124c06380950e9a0834001866b09b61d6c09e803b008e16e42a3810705b5011e1b38754808b00340048031007e011c02c8741044603b403081150eb60104255866b008a00f44758187139e0072022c04502790166298872e808f0024018800d007e262c020c3bb01aa13fc02f89910cd6045c00d403f90d6022c4b0816513b500e613a813c80570eec01580ea806f033c3bc401d81661a5a00dc991027900360728133001a124c1a7801b026608c4072800d0926136c26c822f0776038c0708003043200c4004803d0d0200744ba8506803b0f4439a805909260eec17b8361006e1bf404f803901fa030200dc13301f208bc072800d07760384004830d026608c424984db01c61d6c018814712ba007400d866a803b05a419d806305b5006e1e880470e69003607282310266000c11782170062002407d81191322017c1be84d9008200b401f801b003a039c006800b032e0c0c48d8993021a11e40fa84ed0c29046602f803d0d02053c4c8811785ee039c0ee8155012e025448d8369134600a207dc0fb13220dfa07dc991028d0396117821912c221ac00480e700f6241c256830d071a0dfc0a340d98f061efc06c87fe813f1f243be87c70ec61e5c0fa819080531e94014876280ff12b41c6404780020d9c04f871c806b01fc30d4031806a00c411580090956105c117817f01ca081c02340e5818e0832057c18301c9011e3a686770bbe08443264035822e00d4023822309c5) (q (ReplayFast.packedGroup 6 0x12c00a80c7018a0df419d8025035a0c8c18f8525086e002401f84ab043208841118067087201ac0818053004e0f3421a40538b8e043c1ef404980960054062837d067600940d68323063e003c29280e300a6012408680270872050c1174053807e00240558437009e1cb41d08439034223d42c8404b802a031c06280c306fa0d3c1a38025035a0c8c18f8315001e14941ae82f7053a10bc0d58107001201bc071804b004e002402c87530eb61d34211835b1192151c2b985050166118422f80530212154428d83c3049e0f4404480f30f8d01be05580c9031e067200ac2ed068a01e421b801504720c7c1fe83f7011a213c007852501ce017c0378439001202ac4cf88f5088d01be07381650221003e007887b012e0bb4004843b13260092007c08d001e0cec06f80e1002e234427081f50cb9003e4238293001e0bb404b8015132601c4004401b822e0cfa009c01b0775000e00482090006004c47d866b0ce20d24326806f13a20b842e88315063215dc334892f077a095c337406f892e0d541ab86690cba06ac33783bd125e167c2cd887d1086035c442824914360b52009c06f0b4a004c10580088027004c0fc86ac80df002410589d48007000c037800904121aa2037c00903f2082c009406d88e211dc4e54053839a072c01340478196232a00bc01510f5001e00b80070306011c05a8117117a13f414284030679011e4d480070925005e07f80079352011c1dd8009008e0314029800706ba005a003c33b018a05fc2d280470012014c1138067020a001c4d0866a80a7011c02080471352056a023c04713520aec111800c808f06b400a866b035a262c0ff4017844e05fc10280670cd6011c00b832d044623ec0bf818505da014c4f789b680a7005c19688fb061202ba023c13d00e608a201dc20d00a5008e179823e802f00ec0c28183002e011c27f401f803e008a02dc09d017d00ee1fa805b0306005c05a80a70076100420181ad0685016e00b84c5089208d40c281830cd6011e38c8015008e131200bc18510da0f6c03680ef0806074c112822700b616b40f581ef08d611c423b807d05721d5c00b405b839e089c02d406d83a6060c00188cb09fa0d441d8405b8006014a01dc03b09fa131202bc80b104212c441240538126004a00ec4a70106130a00cc285026d004e00e8819002620741b387c280270064009801d05a1004e00e881900321e74009878700de028400e8819002609bc07d401d803a015c40a401d8026207400e88170e821f0c02980190f3a1e1c04780da80af004c01a87411316015c0028123025e049c3f3881f010e1f6a02bc0570f86014c1ae80190f3a004c3c3809b003a205c02d85010a3a094202dc26704d2205440982371335015e02b87ab0f861d0440e80d90cd5015e3e18013019a1e1a009c7c3103a004c1ae836906ce205c40c82810229004e335805b016a00643ce87c3103a015c17b8085035a01dc009806d0f560c144af80d1102a145440d855506f2266c40b8813053e260a02bc05b103a02d400c879d0f8602140d680770026002c0368057102a0bec006895f130214544cd88170aaa25c4409405784ee02f450e40198032015c02dc0250cd500663e1881d06ce20641b48817050200641ae80fc80af006422280e4803320743e1801910320d9c02d4019860e205418480b100321f0c40e805b06d20d8c40b881b05020cdc029805704ca03744094057895e02c43e18057103e12f401d8805000a04b403d833080af02c4056880500ae0072056c3b9037e1304051c0ab0011016e335801985ee02b43e180cf102e0dfc02d8307102a099c07a87870146046c00c855901f1046e067837f063e02c4090802701ea039401f80e100ca08b207cc9830a82204c119899a81eb033c1bf830900ed033e0128379103602c43e180cf003902b6056801d01f20a7440e881706fe0a7c07a40f98cd603e43e1881d06d20d9c40b8819050203f6058832e81f7007440b40f9853a1f0c40e80950cd60da41b18367102e206c40c828101f20cdc3b583bf128a0d42029c05301b61d0207cc81d053a0a9407ac08110290396056803481bb171c437835081b7017c3b540d986d2262440b40cf81a224643d540cb839628340da40c1844603b205ec4a5095a0cca00bc0cb002d02de16d852b002901fe017807e815f0bb421d811a81530bb403c834506f2078a053c18507b901ce19d810480e302ac4c380fc80af01cc0388098800b001402b87688087038411640058f7e001405380bb0086039a053c0ad017613a2043c0f512fd00163d38801000a19ac1b487fb13121cd203dc199001101c61848303010d001603d80710f320d7405387fd06f202b43df87fb0f06016c05180af09d2037c3b480a9060e1fe4133800511a502be17b80a70ffa01c43cc80ad0f0602a63df80710f3202c4066897b0f4d029e18a801480e301ec03887fb011b0de400a407180e2005403d407180ae1da404687bf035a02d440087a7054601c417b82fb0ff225a403b8277129e004c4b9408d8e6a1e0c3df80cd005a1e9a03dc7bf01b21ffc06887a701b61fdc4a487f5001206c40ec81990e6a017c3b480530fea029c0e2853d0a3a262419a80f280af017c39a404788920e02017c321002a0c841bd4025802a0dea002c05705420012010c31f064622f200ac34f0029) (ReplayFast.packedGroup 5 0x4433582230016001c222813d01be0d02005c00b016200ba005c0110132252c005801a8023088c00f80e9002a004400f801d003206b409e803700d2001c172401d803e088c074801d0d06004400f8227044603b4202806104da00840d6814100ad0046111802313160044202826d0e99008e17683450526006e46f83ba8023007c00e8023002200840368390802b007c00e8227044607cc0bf8033007202e401e866b0d2e1a4c00a89cf0036198a01cc01f02fe05f43358037007a19c201bc039061900ce03a8085016a00be335802d801e08a2008c5a50021008e034814a803f0bb4011834505262124111801d0cd607cc04a80eb00c2013c0bf817d051e04f4184803d003e1a4c00a86970dce02cc1d68662804700743358223000e008c114813d067601a41b680b7036e0b92011c009018a037c04a82ed060e079c21d80711346008a00ec22701460072013c4ab0a06276c226400186ba00041884021800e061a00dc3570289000e0d68003003500660018244802f000c2f3401580061a52008c0030419003e1a88003832a000a000c00105da0d7417b85a50956003c0178025062a0c7c1918021001202a450580c5018606b40088471092a12b4182801503e6281c00b82390b8e090c43d8233068e023402e84091362018c1dc839f0372088400c87470e921d14133829f006e150200cc54708c2232200bc10101ee04244658180802b00bc0238231037626c40f181a5073e008c13f4011801e00940048015004202a40d680c5141602ac18f802f0956169400082ed06ba0c4c0e3843b0226043c43d8189031e02344d8897f002e038c0088231021624b2008c20f068e02ec05581f304420044016838f07ca048400c8289004e106c33a864d0782118a013c69b0d5a03c404f401987a20b9c29788c30e9d005e11781a104590056055802101520c2402180e102260684117400f8ce2000600b8323063e10dc01383f710f602341a78015001e1494024802d003201640004019835a0fcc0d5848d056a1644019828d04fa031c01d4001886e009c1fb887b011a005c0078525002a0124016805d035a0c8c18f834f06ba1d4c01f80c500960e6c1ce874f04d2014c490859107ce0f4400c8121045e038c00080f300b61c72029c2ed017a043c02a820c8097014c0044049802a00b400a802707ee005c0d6887b063e0234007835d05ee012402c804b0e39016600a8017035a0c8c18f800f007e0304071806102fa26da025c29d091a018445f83d1012214642a7835b0eb5012601383f710f6023421c4017804e0fdc00b4027802a00940d68027011a26242494027802a00b4007804901da))) (q (q (ReplayFast.packedGroup 3 0x10440ba85dd00a2005a00fc1750bd1001e003867080370ca4338401988a219c2006c2310456002e111800b001a001c10c80090036088c08c80188017088c0058025035a0102005c033001500764c481e8803704e42de400b801600fc4c580348033000400a8045006201944b7887a802b00040074011845e002e111800b1282140c10d89770e5a009c4ed80611421002e0038011001619ac113822301da058c074898b00c200240cc81ad0eb600ac00a8139004201341df875306c202943be87bb024a091a00ac49300560f440cc8129038a14e4288808b0eb61d4c1b080a512ca1df2008c223001603a44c580d28017) (ReplayFast.packedGroup 2 0x6c073866b0032004c0ee815506d20a1416180b10102268c17b802880172644004c3bb000b000400785cb0939000e000800f0cd6000c00e8004800719ac1148009008a00f4335849302da000a002c49d000a26aa004c0050012073c008800d039e0022001c0030279001610b8219001608741078005003e)) (q (ReplayFast.packedGroup 1 0x5424981ad000500060028001001e07a2003c005000200b2002c0010cd5000e001800501a9000e001807f001d000e000800b0012017c0018007000a) (ReplayFast.packedGroup 0 0xc00380011312)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14166 : (runProg 6 (evenMask 217) (s14166,get4 s14166 0) p14166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h64 h78 h80 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z4329 u27 27) u42 42) u91 91) u106 106)
  have u66 := (R (R (R (R Z4330 u27 27) u42 42) u91 91) u106 106)
  have u3 := (R (R (R (R Z4331 u27 27) u42 42) u91 91) u106 106)
  have u67 := (R (R (R (R Z4332 u27 27) u42 42) u91 91) u106 106)
  have u79 := (R (R (R (R (R Z4956 u15 15) u27 27) u42 42) u91 91) u106 106)
  have u22 := (R (R (R (R (R Z5092 u27 27) u42 42) u86 86) u91 91) u106 106)
  have u38 := (R (R (R (R (R Z5444 u27 27) u42 42) u91 91) u102 102) u106 106)
  have u6 := (R u38 (R u22 (R u14 Z248 14) 22) 38)
  have u54 := (R u53 (R u38 (R u22 Z2763 22) 38) 53)
  have good : Claims4 f s14166 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u14 Z1519 14),(R u117 Z2747 117),(R (R Z5274 u42 42) u106 106)⟩,⟨(R (R Z464 u2 2) u42 42),(R u68 Z1862 68),(R u57 Z2950 57),(R (R Z5490 u27 27) u91 91)⟩,⟨Z864,Z2217,Z3353,(R (R Z6490 u64 64) u128 128)⟩,⟨Z1218,(R (R Z2506 u80 80) u128 128),Z3775,Z7098⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7790 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u96 Z1633 96),(R u117 Z2833 117),Z5331⟩,⟨(R u4 Z555 4),Z1984,(R u57 Z3013 57),(R (R Z5542 u42 42) u106 106)⟩,⟨Z970,Z2274,Z3489,(R Z6769 u6 6)⟩,⟨Z1315,Z2607,Z3829,(R (R Z7289 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102),(R (R (R Z7852 u64 64) u111 111) u128 128),(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z280 u66 66) u78 78) u86 86) u102 102)⟩,Z1712,Z2891,Z5397⟩,⟨(R u79 Z637 79),(R u38 Z2032 38),(R Z3100 u128 128),Z5732⟩,⟨(R u68 Z1015 68),(R (R (R u109 Z2345 109) u111 111) u125 125),Z3586,(R (R (R Z6847 u6 6) u64 64) u128 128)⟩,⟨Z1409,Z2680,Z3876,(R (R (R Z7443 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z1816 u67 67),(R u57 Z2927 57),(R (R Z5459 u27 27) u91 91)⟩,⟨(R u79 Z743 79),(R Z2080 u102 102),(R (R Z3207 u125 125) u128 128),(R (R Z5780 u42 42) u106 106)⟩,⟨Z1160,Z2456,Z3677,(R Z6940 u80 80)⟩,⟨Z1473,Z2714,(R (R Z5215 u27 27) u91 91),(R (R Z7538 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z7703,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1533,(R u117 Z2780 117),Z5283⟩,⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R u53 (R u38 Z1874 38) 53),(R u121 Z2973 121),(R (R Z5498 u27 27) u91 91)⟩,⟨Z892,Z2225,Z3385,(R (R Z6710 u64 64) u128 128)⟩,⟨Z1235,(R u121 (R u117 Z2538 117) 121),Z3784,Z7137⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z7822 u64 64) u128 128),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R u96 Z1654 96) u128 128),(R u117 Z2843 117),(R (R Z5363 u42 42) u106 106)⟩,⟨(R u4 Z564 4),Z2002,(R u121 Z3036 121),(R (R Z5548 u42 42) u106 106)⟩,⟨(R u4 Z984 4),Z2285,Z3531,(R (R Z6787 u6 6) u80 80)⟩,⟨Z1326,Z2634,Z3837,(R (R Z7352 u64 64) u128 128)⟩⟩,⟨⟨(R u79 Z315 79),Z1765,Z2904,Z5417⟩,⟨(R u109 Z644 109),Z2039,(R u57 (R u53 Z3110 53) 57),(R (R Z5758 u42 42) u106 106)⟩,⟨(R u53 Z1038 53),(R u38 (R u14 Z2363 14) 38),Z3594,(R (R Z6853 u6 6) u111 111)⟩,⟨(R Z1420 u32 32),Z2693,Z3880,(R (R (R Z7478 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R u4 Z1831 4),(R u121 Z2933 121),(R (R (R (R Z5464 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R u57 Z2097 57),(R Z3233 u64 64),(R (R Z5784 u42 42) u106 106)⟩,⟨Z1166,Z2463,Z3691,(R (R Z6981 u64 64) u128 128)⟩,⟨Z1487,Z2718,(R (R Z5221 u27 27) u91 91),Z7597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1568,(R u53 Z2808 53),Z5308⟩,⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R u117 (R u109 Z1914 109) 117),(R u121 Z2979 121),(R (R Z5502 u27 27) u91 91)⟩,⟨(R (R Z916 u66 66) u86 86),(R Z2240 u111 111),Z3422,(R Z6732 u6 6)⟩,⟨(R u121 Z1271 121),Z2560,Z3800,(R (R (R Z7171 u64 64) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z7836 u64 64) u128 128),(R u65 Z208 65),(R u65 Z208 65)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u117 Z2847 117),(R (R Z5376 u42 42) u106 106)⟩,⟨(R u68 Z581 68),Z2016,Z3072,Z5566⟩,⟨(R u68 Z999 68),(R Z2291 u106 106),Z3563,(R Z6797 u6 6)⟩,⟨Z1331,Z2660,Z3860,(R (R (R Z7396 u64 64) u111 111) u128 128)⟩⟩,⟨⟨Z334,Z1796,(R Z2910 u128 128),(R (R Z5424 u27 27) u91 91)⟩,⟨(R u14 Z656 14),Z2061,(R (R Z3180 u54 54) u64 64),(R (R Z5772 u42 42) u106 106)⟩,⟨(R u117 Z1069 117),(R (R (R Z2400 u78 78) u102 102) u106 106),Z3620,(R (R Z6871 u6 6) u111 111)⟩,⟨(R u96 Z1438 96),Z2699,Z3884,(R (R (R Z7488 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R u4 Z1837 4),(R u121 Z2938 121),(R (R (R (R Z5469 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u14 Z773 14),(R u121 Z2125 121),(R (R Z3259 u125 125) u128 128),(R (R Z5788 u42 42) u106 106)⟩,⟨Z1181,Z2472,Z3750,(R (R (R Z7035 u64 64) u111 111) u128 128)⟩,⟨(R Z1499 u125 125),(R (R u53 Z2736 53) u54 54),Z5233,(R (R Z7629 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z7762 u64 64) u128 128),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,(R u96 (R u79 Z1587 79) 96),(R u53 Z2818 53),(R (R Z5318 u27 27) u91 91)⟩,⟨(R (R Z543 u67 67) u91 91),(R (R u38 (R Z1948 u6 6) 38) u54 54),(R u57 Z3001 57),(R (R Z5507 u27 27) u91 91)⟩,⟨(R Z966 u67 67),Z2248,Z3430,(R (R Z6745 u6 6) u111 111)⟩,⟨Z1288,(R Z2585 u54 54),Z3823,(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z7846 u111 111),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u65 Z1692 65),Z2878,(R (R Z5380 u42 42) u106 106)⟩,⟨(R Z595 u80 80),(R Z2027 u111 111),Z3092,(R (R Z5714 u42 42) u106 106)⟩,⟨(R u68 Z1008 68),(R u109 Z2328 109),Z3581,(R Z6834 u6 6)⟩,⟨Z1338,Z2666,Z3868,(R Z7414 u80 80)⟩⟩,⟨⟨(R u4 Z351 4),Z1808,(R u57 Z2918 57),(R (R Z5428 u27 27) u91 91)⟩,⟨(R u14 Z665 14),Z2076,Z3203,(R (R Z5776 u42 42) u106 106)⟩,⟨(R (R u22 (R Z1101 u6 6) 22) u54 54),Z2418,Z3651,(R (R (R Z6880 u6 6) u64 64) u128 128)⟩,⟨Z1469,Z2707,Z5204,(R (R Z7511 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R u68 Z1854 68),(R (R u121 Z2945 121) u125 125),(R (R Z5476 u27 27) u91 91)⟩,⟨(R u65 Z845 65),Z2196,Z3331,(R (R (R Z6026 u6 6) u64 64) u128 128)⟩,⟨(R u96 Z1213 96),Z2491,Z3758,(R (R Z7067 u64 64) u128 128)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R u117 Z2741 117),Z5267,(R (R Z7672 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7687 u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u22 (R u14 Z1520 14) 22),(R u117 Z2748 117),(R (R Z5275 u42 42) u106 106)⟩,⟨(R (R Z487 u66 66) u78 78),(R u68 Z1863 68),(R u57 Z2951 57),(R (R Z5491 u27 27) u91 91)⟩,⟨Z873,Z2219,Z3355,(R (R Z6530 u64 64) u128 128)⟩,⟨(R u96 Z1226 96),(R u57 (R u53 Z2512 53) 57),Z3778,(R (R Z7117 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u96 Z1634 96),(R u117 Z2834 117),Z5334⟩,⟨(R u4 Z557 4),Z1986,(R u121 Z3026 121),(R (R Z5544 u42 42) u106 106)⟩,⟨(R u4 Z976 4),Z2275,Z3501,(R (R (R Z6778 u6 6) u64 64) u128 128)⟩,⟨Z1316,Z2608,Z3830,(R (R (R Z7291 u64 64) u111 111) u128 128)⟩⟩,⟨⟨Z281,(R (R (R Z1760 u66 66) u102 102) u106 106),Z2895,Z5410⟩,⟨(R u109 (R u79 Z638 79) 109),(R u38 Z2033 38),(R Z3101 u128 128),Z5740⟩,⟨(R u68 Z1016 68),(R (R u109 Z2346 109) u125 125),Z3589,(R Z6848 u6 6)⟩,⟨Z1410,Z2683,Z3877,(R (R (R Z7452 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z1817 u67 67),(R u57 Z2929 57),(R (R Z5460 u27 27) u91 91)⟩,⟨(R u79 Z745 79),Z2081,(R (R Z3208 u125 125) u128 128),(R (R Z5781 u42 42) u106 106)⟩,⟨Z1161,Z2458,Z3682,(R (R (R Z6945 u64 64) u80 80) u128 128)⟩,⟨Z1474,Z2715,(R (R Z5218 u27 27) u91 91),(R (R Z7577 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7704 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1539 96),(R u117 Z2781 117),Z5292⟩,⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R u53 Z1887 53),(R u121 Z2974 121),(R (R Z5499 u27 27) u91 91)⟩,⟨Z899,(R Z2236 u111 111),Z3386,(R (R Z6716 u6 6) u80 80)⟩,⟨(R u57 Z1242 57),(R u121 (R u117 Z2544 117) 121),Z3787,Z7143⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z7824 u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u117 Z2844 117),Z5371⟩,⟨(R u4 Z566 4),Z2004,(R u121 Z3037 121),(R (R Z5549 u42 42) u106 106)⟩,⟨(R u4 Z986 4),Z2287,Z3534,(R (R Z6789 u6 6) u80 80)⟩,⟨Z1327,Z2639,Z3854,(R (R Z7361 u64 64) u128 128)⟩⟩,⟨⟨(R u79 Z316 79),Z1782,(R Z2906 u128 128),(R (R Z5420 u27 27) u91 91)⟩,⟨(R u109 Z645 109),(R u38 Z2044 38),(R u57 (R u53 Z3116 53) 57),(R (R Z5760 u42 42) u106 106)⟩,⟨(R u117 Z1062 117),(R u14 Z2364 14),Z3596,(R Z6854 u6 6)⟩,⟨(R u96 Z1431 96),Z2694,Z3881,(R (R (R Z7482 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R Z384 u80 80),(R u4 Z1833 4),(R u121 Z2934 121),(R (R (R (R Z5466 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R u57 Z2099 57),(R Z3234 u64 64),(R (R Z5785 u42 42) u106 106)⟩,⟨Z1176,Z2465,Z3692,(R (R Z7000 u64 64) u128 128)⟩,⟨(R Z1495 u125 125),(R u53 Z2729 53),(R (R Z5225 u42 42) u106 106),Z7603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7747 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1574 u15 15) u27 27) u32 32),(R u53 Z2809 53),(R (R Z5313 u27 27) u91 91)⟩,⟨Z523,(R u117 (R u109 Z1917 109) 117),(R u121 Z2981 121),(R (R Z5503 u27 27) u91 91)⟩,⟨Z917,(R Z2241 u111 111),Z3425,(R (R Z6733 u6 6) u80 80)⟩,⟨(R u121 Z1279 121),Z2576,Z3801,(R (R Z7172 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7839 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1659,(R u117 Z2848 117),(R (R Z5377 u42 42) u106 106)⟩,⟨(R u68 Z586 68),Z2022,(R Z3073 u64 64),Z5582⟩,⟨(R u68 Z1002 68),(R Z2292 u106 106),Z3566,(R Z6823 u6 6)⟩,⟨Z1335,Z2661,Z3861,(R (R Z7397 u64 64) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z1802,(R Z2911 u128 128),(R (R Z5425 u27 27) u91 91)⟩,⟨(R u14 Z658 14),Z2064,(R Z3181 u64 64),(R (R Z5773 u42 42) u106 106)⟩,⟨(R Z1070 u86 86),Z2406,Z3642,(R (R (R Z6873 u6 6) u64 64) u128 128)⟩,⟨(R u96 Z1439 96),Z2700,Z3886,Z7492⟩⟩,⟨⟨(R u65 Z415 65),(R u68 Z1848 68),(R u121 Z2942 121),(R (R (R (R Z5470 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R (R Z783 u15 15) u32 32),(R u121 (R u109 Z2126 109) 121),(R (R (R Z3260 u111 111) u125 125) u128 128),Z5812⟩,⟨Z1182,(R Z2475 u64 64),Z3753,(R Z7038 u80 80)⟩,⟨Z1500,(R u117 Z2737 117),(R (R Z5258 u42 42) u106 106),(R (R (R Z7631 u64 64) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z7765 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u96 Z1588 96),(R u53 Z2820 53),(R (R Z5323 u27 27) u91 91)⟩,⟨(R u4 Z548 4),(R (R u38 (R Z1950 u6 6) 38) u54 54),(R u57 Z3002 57),(R (R Z5508 u27 27) u91 91)⟩,⟨(R (R Z967 u67 67) u91 91),Z2249,Z3469,(R (R (R Z6747 u6 6) u64 64) u128 128)⟩,⟨Z1302,Z2597,Z3826,Z7243⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,(R u65 Z1694 65),(R (R Z2880 u54 54) u64 64),(R (R Z5381 u42 42) u106 106)⟩,⟨Z599,(R Z2028 u111 111),Z3094,(R (R Z5715 u42 42) u106 106)⟩,⟨(R u68 Z1010 68),(R u109 Z2330 109),Z3582,(R (R (R Z6838 u6 6) u64 64) u128 128)⟩,⟨Z1339,Z2667,Z3873,(R (R (R Z7422 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z1813 u67 67),(R u57 Z2920 57),(R (R Z5429 u27 27) u91 91)⟩,⟨(R u14 Z668 14),(R Z2077 u102 102),Z3204,(R (R Z5777 u42 42) u106 106)⟩,⟨Z1135,(R (R Z2423 u15 15) u45 45),Z3671,(R (R (R (R Z6882 u6 6) u64 64) u111 111) u128 128)⟩,⟨Z1470,Z2709,Z5206,(R (R Z7530 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R u68 Z1857 68),Z2946,(R (R Z5477 u27 27) u91 91)⟩,⟨(R u65 Z849 65),Z2207,Z3337,(R (R Z6166 u64 64) u128 128)⟩,⟨Z1215,(R (R (R Z2503 u80 80) u111 111) u128 128),Z3759,(R Z7071 u80 80)⟩,⟨(R u22 Z1509 22),(R u117 Z2742 117),(R (R Z5268 u42 42) u106 106),(R (R Z7677 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7696 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1527 96),(R u117 Z2751 117),(R (R Z5276 u42 42) u106 106)⟩,⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R u68 Z1864 68),(R u57 Z2953 57),(R (R Z5492 u27 27) u91 91)⟩,⟨(R u22 Z882 22),Z2223,Z3357,(R (R Z6670 u64 64) u128 128)⟩,⟨(R u96 Z1228 96),(R u57 (R u53 Z2518 53) 57),Z3780,(R (R Z7127 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z7796 u64 64) u128 128),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 Z1637 96),(R u117 Z2835 117),Z5336⟩,⟨(R u4 Z560 4),Z1995,(R u121 Z3027 121),(R (R Z5545 u42 42) u106 106)⟩,⟨(R u4 Z978 4),Z2276,Z3503,(R (R Z6781 u6 6) u80 80)⟩,⟨Z1317,Z2610,Z3832,(R (R (R Z7306 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z1761 u66 66) u102 102),Z2897,Z5413⟩,⟨(R u109 (R u79 Z640 79) 109),Z2035,(R Z3103 u128 128),Z5749⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R (R u109 Z2347 109) u111 111) u125 125),Z3591,(R Z6849 u6 6)⟩,⟨(R (R Z1415 u27 27) u32 32),Z2689,Z3878,(R (R (R Z7467 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R u4 Z1822 4),(R u121 Z2930 121),(R (R Z5461 u27 27) u91 91)⟩,⟨(R (R u79 Z752 79) u80 80),(R Z2082 u102 102),Z3231,(R (R Z5782 u42 42) u106 106)⟩,⟨Z1163,Z2459,Z3683,Z6950⟩,⟨Z1476,Z2716,(R (R Z5219 u27 27) u91 91),(R (R Z7587 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7722 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1551 u78 78) u86 86),(R u117 Z2784 117),Z5294⟩,⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R u117 Z1909 117),(R u121 Z2976 121),(R (R Z5500 u27 27) u91 91)⟩,⟨(R (R Z911 u66 66) u86 86),(R Z2237 u111 111),Z3390,(R Z6719 u6 6)⟩,⟨(R u121 Z1268 121),(R u121 (R u117 Z2550 117) 121),Z3789,(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7829 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u117 Z2845 117),(R (R Z5373 u42 42) u106 106)⟩,⟨(R u68 Z574 68),Z2009,(R u121 Z3039 121),(R (R Z5550 u42 42) u106 106)⟩,⟨(R u4 Z987 4),(R Z2289 u106 106),Z3548,(R (R (R Z6790 u6 6) u80 80) u111 111)⟩,⟨Z1329,Z2649,Z3858,(R (R Z7387 u64 64) u128 128)⟩⟩,⟨⟨(R u79 Z327 79),(R Z1787 u3 3),(R Z2907 u128 128),(R (R (R (R Z5421 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u14 Z653 14),(R u38 Z2046 38),(R u57 (R u53 Z3123 53) 57),(R (R Z5768 u42 42) u106 106)⟩,⟨(R u117 Z1064 117),(R u38 (R u14 Z2368 14) 38),Z3609,(R (R (R Z6855 u6 6) u64 64) u128 128)⟩,⟨(R u96 Z1432 96),Z2696,Z3882,(R (R (R Z7485 u64 64) u80 80) u128 128)⟩⟩,⟨⟨Z387,(R u4 Z1834 4),(R u121 Z2936 121),(R (R (R (R Z5467 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R u121 (R u109 Z2121 109) 121),Z3237,(R (R Z5786 u42 42) u106 106)⟩,⟨Z1179,Z2467,Z3719,(R (R Z7021 u64 64) u128 128)⟩,⟨(R Z1496 u125 125),(R u53 Z2732 53),Z5226,(R (R Z7622 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7753 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1581 96),(R u53 Z2810 53),(R (R Z5316 u27 27) u91 91)⟩,⟨(R u79 Z526 79),(R u38 Z1935 38),Z2999,(R (R Z5504 u27 27) u91 91)⟩,⟨(R (R Z938 u3 3) u27 27),Z2242,Z3427,(R Z6738 u6 6)⟩,⟨(R u121 Z1280 121),(R Z2581 u54 54),Z3806,(R Z7191 u80 80)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u1 Z1663 1),Z2857,(R (R Z5378 u42 42) u106 106)⟩,⟨(R u68 Z587 68),(R Z2024 u111 111),(R Z3074 u64 64),(R (R Z5708 u42 42) u106 106)⟩,⟨(R u68 Z1004 68),Z2293,Z3568,(R (R (R Z6828 u6 6) u64 64) u128 128)⟩,⟨Z1336,Z2663,Z3863,(R Z7402 u80 80)⟩⟩,⟨⟨(R u4 Z340 4),Z1803,(R u57 Z2914 57),(R (R Z5426 u27 27) u91 91)⟩,⟨(R u14 Z659 14),Z2065,(R (R Z3182 u54 54) u64 64),(R (R Z5774 u42 42) u106 106)⟩,⟨(R (R u22 Z1098 22) u54 54),Z2407,Z3645,(R (R (R Z6877 u6 6) u64 64) u128 128)⟩,⟨(R Z1444 u91 91),Z2703,Z5194,(R (R Z7500 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R u68 Z1851 68),(R u121 Z2943 121),(R (R (R (R Z5471 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u65 Z840 65),(R u121 (R u109 Z2128 109) 121),(R (R (R Z3261 u111 111) u125 125) u128 128),Z5838⟩,⟨(R u22 Z1186 22),(R Z2477 u64 64),Z3756,Z7042⟩,⟨(R u22 Z1505 22),(R u117 Z2738 117),Z5261,(R (R Z7642 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u96 (R u79 Z1589 79) 96),(R u53 Z2821 53),(R (R Z5325 u27 27) u91 91)⟩,⟨(R u4 Z551 4),Z1977,(R u57 Z3010 57),(R (R Z5532 u42 42) u106 106)⟩,⟨(R (R Z968 u67 67) u91 91),(R Z2264 u42 42),Z3471,(R (R (R Z6763 u6 6) u64 64) u128 128)⟩,⟨Z1310,Z2598,Z3827,(R (R Z7256 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z7850 u64 64) u111 111) u128 128),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,(R u65 Z1698 65),(R (R Z2881 u54 54) u64 64),Z5388⟩,⟨(R u14 Z605 14),(R Z2029 u111 111),Z3098,(R (R Z5716 u42 42) u106 106)⟩,⟨(R u68 Z1012 68),(R (R (R u109 Z2342 109) u111 111) u125 125),Z3583,(R Z6844 u6 6)⟩,⟨Z1340,Z2671,Z3874,(R Z7428 u80 80)⟩⟩,⟨⟨(R u4 Z353 4),(R Z1814 u67 67),(R u57 Z2922 57),(R (R (R (R Z5454 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u14 Z671 14),(R Z2078 u102 102),(R (R Z3205 u125 125) u128 128),(R (R Z5778 u42 42) u106 106)⟩,⟨Z1156,Z2454,Z3672,(R (R (R Z6883 u6 6) u64 64) u128 128)⟩,⟨Z1471,Z2710,(R (R Z5208 u27 27) u91 91),Z7531⟩⟩,⟨⟨(R u65 Z430 65),(R u68 Z1859 68),(R u57 Z2947 57),(R (R Z5478 u27 27) u91 91)⟩,⟨(R u65 Z851 65),Z2210,Z3341,(R (R (R Z6346 u64 64) u80 80) u128 128)⟩,⟨(R u96 Z1216 96),(R (R (R Z2504 u80 80) u111 111) u128 128),Z3762,(R (R (R Z7081 u64 64) u80 80) u128 128)⟩,⟨(R u14 Z1510 14),(R u117 Z2744 117),(R (R Z5270 u42 42) u106 106),(R (R Z7681 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7697,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 Z1530 96),(R (R u117 Z2752 117) u125 125),Z5281⟩,⟨(R (R Z490 u66 66) u106 106),Z1871,(R u57 Z2955 57),(R (R Z5493 u27 27) u91 91)⟩,⟨(R Z888 u2 2),Z2224,Z3359,(R (R (R Z6706 u64 64) u111 111) u128 128)⟩,⟨(R Z1231 u86 86),(R u57 (R u53 Z2524 53) 57),Z3783,(R (R Z7136 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z7814 u64 64) u128 128),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,(R u96 Z1643 96),(R u117 Z2836 117),Z5338⟩,⟨(R u4 Z563 4),Z1998,(R u121 Z3028 121),(R (R Z5547 u42 42) u106 106)⟩,⟨(R u4 Z982 4),Z2278,Z3527,(R (R Z6783 u6 6) u80 80)⟩,⟨Z1319,Z2611,Z3833,(R (R Z7342 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),(R (R (R Z1764 u66 66) u102 102) u106 106),Z2901,Z5415⟩,⟨(R u109 (R u79 Z641 79) 109),Z2038,(R Z3104 u128 128),Z5751⟩,⟨(R u53 (R u22 Z1032 22) 53),Z2348,Z3593,(R Z6850 u6 6)⟩,⟨(R (R Z1419 u27 27) u32 32),Z2692,Z3879,(R (R (R Z7473 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R u4 Z1825 4),(R u121 Z2932 121),(R (R Z5462 u27 27) u91 91)⟩,⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z2083,(R Z3232 u64 64),(R (R Z5783 u42 42) u106 106)⟩,⟨Z1165,Z2461,Z3684,Z6976⟩,⟨Z1479,Z2717,(R (R Z5220 u27 27) u91 91),(R (R Z7596 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7729 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1553,(R u53 Z2807 53),Z5305⟩,⟨(R (R Z515 u3 3) u15 15),(R u117 (R u109 Z1911 109) 117),(R u121 Z2977 121),(R (R Z5501 u27 27) u91 91)⟩,⟨(R (R Z913 u66 66) u86 86),(R Z2238 u111 111),Z3413,(R Z6726 u6 6)⟩,⟨(R u121 Z1270 121),(R u121 (R u117 Z2551 117) 121),Z3799,(R (R Z7169 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u117 Z2846 117),(R (R Z5375 u42 42) u106 106)⟩,⟨(R u68 Z580 68),Z2010,Z3052,Z5555⟩,⟨(R u4 Z989 4),(R Z2290 u106 106),Z3550,(R (R (R (R Z6792 u6 6) u64 64) u80 80) u128 128)⟩,⟨Z1330,Z2658,Z3859,(R (R Z7394 u64 64) u128 128)⟩⟩,⟨⟨(R Z330 u67 67),(R Z1790 u3 3),(R Z2909 u128 128),(R (R Z5422 u27 27) u91 91)⟩,⟨(R u14 Z655 14),Z2055,(R (R Z3179 u54 54) u64 64),(R (R Z5770 u42 42) u106 106)⟩,⟨(R u117 Z1067 117),(R u109 Z2377 109),Z3613,(R (R (R Z6862 u6 6) u64 64) u128 128)⟩,⟨(R u96 Z1433 96),Z2697,Z3883,(R (R (R (R Z7487 u64 64) u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R u4 Z1836 4),(R u121 Z2937 121),(R (R (R (R Z5468 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u14 Z771 14),(R u121 Z2123 121),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5787 u42 42) u106 106)⟩,⟨Z1180,Z2469,Z3725,(R (R Z7026 u64 64) u128 128)⟩,⟨(R Z1497 u125 125),(R u53 Z2735 53),Z5231,(R (R Z7626 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z7758 u64 64) u128 128),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u96 (R u79 Z1582 79) 96),(R u53 Z2817 53),(R (R (R (R Z5317 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u79 Z532 79),(R (R u38 (R Z1947 u6 6) 38) u54 54),(R u57 Z3000 57),(R (R Z5505 u27 27) u91 91)⟩,⟨(R (R Z964 u67 67) u91 91),Z2247,Z3428,(R Z6744 u6 6)⟩,⟨(R Z1282 u91 91),(R Z2582 u54 54),Z3808,(R (R (R Z7201 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7845 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u65 Z1689 65),Z2859,(R (R Z5379 u42 42) u106 106)⟩,⟨(R u68 Z592 68),(R Z2025 u111 111),(R Z3075 u64 64),(R (R Z5713 u42 42) u106 106)⟩,⟨(R u68 Z1006 68),(R Z2294 u106 106),Z3570,(R Z6830 u6 6)⟩,⟨Z1337,Z2665,Z3866,(R (R (R Z7410 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z1805,(R u57 Z2916 57),(R (R Z5427 u27 27) u91 91)⟩,⟨(R u14 Z664 14),Z2073,(R Z3183 u54 54),(R (R Z5775 u42 42) u106 106)⟩,⟨(R (R u22 (R Z1100 u6 6) 22) u54 54),Z2409,Z3647,(R (R Z6878 u6 6) u111 111)⟩,⟨Z1447,Z2706,Z5199,Z7503⟩⟩,⟨⟨(R u65 Z421 65),(R u68 Z1853 68),(R u121 Z2944 121),(R (R (R (R Z5472 u27 27) u42 42) u91 91) u106 106)⟩,⟨(R u65 Z843 65),Z2189,Z3319,Z5855⟩,⟨(R Z1207 u32 32),(R Z2478 u64 64),Z3757,Z7058⟩,⟨(R u14 Z1506 14),(R u117 Z2740 117),Z5265,(R (R Z7651 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R (R Z7768 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u79 Z1593 79),(R u53 Z2822 53),(R (R Z5330 u42 42) u106 106)⟩,⟨(R u4 Z554 4),Z1982,(R u57 Z3011 57),Z5535⟩,⟨(R (R Z969 u67 67) u91 91),Z2273,Z3472,(R (R Z6764 u6 6) u80 80)⟩,⟨Z1313,Z2602,Z3828,(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102),(R (R Z7851 u64 64) u128 128),(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102),(R (R (R (R Z279 u66 66) u78 78) u86 86) u102 102)⟩,Z1706,(R (R Z2883 u54 54) u64 64),Z5389⟩,⟨(R u14 Z607 14),Z2030,(R Z3099 u128 128),Z5724⟩,⟨(R u68 Z1013 68),(R (R (R u109 Z2344 109) u111 111) u125 125),Z3585,(R (R Z6845 u6 6) u111 111)⟩,⟨Z1394,Z2677,Z3875,(R (R (R Z7433 u64 64) u80 80) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z1815 u67 67),(R u57 Z2926 57),(R (R Z5455 u27 27) u91 91)⟩,⟨(R u79 Z742 79),(R Z2079 u102 102),(R (R Z3206 u125 125) u128 128),(R (R Z5779 u42 42) u106 106)⟩,⟨Z1158,Z2455,Z3675,(R Z6934 u80 80)⟩,⟨Z1472,Z2713,(R (R (R (R Z5212 u27 27) u42 42) u91 91) u106 106),Z7537⟩⟩,⟨⟨(R u65 Z431 65),(R u68 Z1860 68),(R u57 Z2948 57),(R (R Z5479 u27 27) u91 91)⟩,⟨(R u65 Z854 65),Z2214,Z3352,(R (R Z6398 u64 64) u128 128)⟩,⟨(R u96 Z1217 96),(R (R (R Z2505 u80 80) u111 111) u128 128),Z3763,Z7086⟩,⟨(R u22 (R u14 Z1517 14) 22),(R u117 Z2745 117),(R (R Z5273 u42 42) u106 106),(R (R Z7684 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14166 ok14166)
