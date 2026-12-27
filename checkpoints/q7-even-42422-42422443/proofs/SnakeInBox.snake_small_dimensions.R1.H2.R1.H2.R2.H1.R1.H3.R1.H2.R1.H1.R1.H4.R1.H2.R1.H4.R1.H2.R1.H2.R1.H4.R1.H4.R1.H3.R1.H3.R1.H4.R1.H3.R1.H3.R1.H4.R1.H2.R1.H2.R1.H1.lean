import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s32738 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457387) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 837768494790950964) (lf 3959791659) (lf 3959791659)) (node (lf 100344827885064449117683724) (lf 1130504671874973722) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994217999302828) (lf 8117450180428713984022) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11476770955) (lf 1144013270325116980) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 981884782378696758) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 127558583386172) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 882796790993616934) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838921751) (lf 139647037456468) (lf 5838921751) (lf 5838921751)) (node (lf 101717107974313) (lf 9371927886321861476428) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376087639) (lf 990873291412176916) (lf 6376087639) (lf 6376087639)) (lf 3293461)) (node (node (lf 2617548835) (lf 819749695819005996) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 124803965255692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 114358739402812) (lf 62129454243941) (lf 62129454243941)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 963869284357554228) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436432455) (lf 124809334456352) (lf 5436432455) (lf 5436432455)) (node (lf 1085498367919587536) (lf 8560289133987883630618) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13758505101) (lf 100064484589622) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 8486421110491804434490) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 1022435876628267088) (lf 135804653068439) (lf 135804653068439)) (node (lf 8120901689) (lf 8560280143281303289912) (lf 8120901689) (lf 8120901689))) (node (node (lf 5972893717) (lf 119854821228551) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078634) (lf 1026940568519524436) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832836817) (lf 84671925059610) (lf 14832836817) (lf 14832836817)) (lf 3260709)) (node (node (lf 125905424130211) (lf 918828887621337132) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023060679) (lf 137999045214234) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 972886380693356614) (lf 132506789404901) (lf 132506789404901)) (lf 3211601))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 7527109351664846848054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948553) (lf 1022421580158320678) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 127550328635424) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 102263642062906) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 9371909862027747311674) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 891790800940744716) (lf 119311374549144) (lf 119311374549144)) (node (lf 140203773386943) (lf 8560280149878373056580) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738707979) (lf 1144039658738401380) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341883) (lf 8855419057754612645974) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 104463134605344) (lf 59930430971941) (lf 59930430971941)) (lf 3522863)) (node (node (lf 88859811120682653817520134) (lf 9371909854331165917228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 118756786069592) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 972858889278324756) (lf 614443) (lf 614443)) (lf 3211609))) (node (node (node (lf 1187973) (lf 981879285692973100) (lf 1187973) (lf 1187973)) (node (lf 11879686313) (lf 963870381587464246) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369429) (lf 1022431476971077688) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 7674638258362913259556) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161207443) (lf 1144026464598868044) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 963882476215369804) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029609626) (lf 7969822179145682452492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3514795)) (node (node (lf 14765162636) (lf 1144046255204073479) (lf 14765162636) (lf 14765162636)) (node (lf 1507504) (lf 1035947769116541018) (lf 1507504) (lf 1507504)) (node (lf 1892455) (lf 936839991488282662) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 7046766629) (lf 7527091336166825705524) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 1044959918052671508) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 972859988789952534) (lf 7584194661) (lf 7584194661)) (lf 3424613)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 3959775243) (lf 918833288083767348) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 1130522264061280282) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 8117540252421261557782) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 918834388467810358) (lf 13624270987) (lf 13624270987)) (node (lf 12550856883) (lf 1026920778652483638) (lf 12550856883) (lf 12550856883)) (node (lf 122610110882003) (lf 1044959920871243838) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 8560118009296671146032) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 1080981567239487574) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622761) (lf 9371972922318135263308) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 747680011045355542) (lf 8523604055) (lf 8523604055)) (lf 3408159)) (node (node (lf 11476967587) (lf 8486322023603420708908) (lf 11476967587) (lf 11476967587)) (node (lf 918844288368394372) (lf 1022418279878557708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 127552879132732) (lf 62129454243881) (lf 62129454243881)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 981883682867068980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 183624750727242) (lf 1022408385884373028) (lf 183624750727242) (lf 183624750727242)) (node (lf 1085498367650955440) (lf 999889283538255904) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 79174434898054) (lf 918836583665713157) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 963872580610719802) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1022438076188426328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 990899676335603772) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1144034160575987796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14899970256) (lf 84671925288986) (lf 14899970256) (lf 14899970256)) (lf 3309863)) (node (node (lf 125905692598437) (lf 918828890037256236) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 91268995375142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 990906276761010256) (lf 132506789388457) (lf 132506789388457)) (lf 3375445))) (node (node (node (lf 1368199) (lf 3277185) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 8412553067204515938358) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1022435873809694758) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 972885277557686304) (lf 2056439) (lf 2056439))) (node (node (lf 936845489248256140) (lf 963882479503720524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730989123407757334) (lf 981886981401952314) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765570287955625001034) (lf 999877191997833228) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1148555359906676926) (lf 8560262142076933308496) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14698111115) (lf 126451891093509) (lf 14698111115) (lf 14698111115)) (node (lf 1040447) (lf 1026938370838528086) (lf 1040447) (lf 1040447)) (node (lf 107598678076771388835266596) (lf 118756785979424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413)) (node (node (lf 819747502366670982) (lf 981879284820557868) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270279) (lf 122055320952926) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 747678906030800916) (lf 2056429) (lf 2056429)) (lf 3342681))) (node (node (node (lf 1253521) (lf 1026915279751708679) (lf 1253521) (lf 1253521)) (node (lf 132503030833297) (lf 1080963973643927606) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 104460248924220) (lf 48933972254741) (lf 48933972254741)) (node (lf 958517) (lf 8560118002699601379364) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 125353251864660) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080976068271833164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398294605) (lf 7969885229540465754124) (lf 51133398294605) (lf 51133398294605)) (lf 3211529)) (node (node (lf 4228128791) (lf 139646433427463) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 1144034160576233562) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238713586335782) (lf 936845489046421552) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3506491)) (node (node (lf 11342766245) (lf 8412535051706494795828) (lf 11342766245) (lf 11342766245)) (node (lf 14698520779) (lf 82470016352278) (lf 14698520779) (lf 14698520779)) (node (lf 893029) (lf 7231871356900223533078) (lf 893029) (lf 893029)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1026919677798547508) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 124806381305888) (lf 121509793800333) (lf 121509793800333)) (node (lf 7583965233) (lf 999883785980084250) (lf 7583965233) (lf 7583965233))) (node (node (lf 1155085) (lf 981884783385329718) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9371981917422762115126) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1022438074846249028) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 972878680487854136) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 1144031962022789206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064422427) (lf 1080976068808933452) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070935) (lf 855766402102444054) (lf 14967070935) (lf 14967070935)) (lf 3178785)) (node (node (lf 8338730055520019054755) (lf 837764094328520748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878649892996) (lf 1022424876948422668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738633) (lf 972881982646845502) (lf 66527500738633) (lf 66527500738633)) (lf 3490125))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 1026919679140855860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448841) (lf 124805576097828) (lf 5436448841) (lf 5436448841)) (node (lf 974947) (lf 1044926379994693664) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 981886982408585274) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 1080966172667183162) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777753) (lf 1022439175968505948) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 1044953867785797692) (lf 893021) (lf 893021))) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 4094074925) (lf 1144039658134208596) (lf 4094074925) (lf 4094074925)) (node (lf 843875) (lf 936833394418515994) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 8412490009117514285188) (lf 1080958476085788716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 9530269756) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 999920073085534300) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490133))) (node (node (node (lf 598033) (lf 9060679685) (lf 598033) (lf 598033)) (node (lf 166030416936998) (lf 9371783759039157452854) (lf 166030416936998) (lf 166030416936998)) (node (lf 6107586627) (lf 124806381404208) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 972891874627551264) (lf 2056419) (lf 2056419))) (node (node (lf 3422724115) (lf 1035940073541779532) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091751) (lf 1026922977675739194) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 76969840738316) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 991345)) (node (node (lf 10403094669) (lf 1144040758115811430) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 9371981935014948159574) (lf 140200551866551) (lf 140200551866551)) (node (lf 134705812644037) (lf 90169483427876) (lf 134705812644037) (lf 134705812644037)) (lf 3424567)) (node (node (lf 1035927981061849222) (lf 1026915281094344748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 124804502126612) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 8117450179329202356244) (lf 2056431) (lf 2056431)) (lf 3473755))) (node (node (node (lf 1646745) (lf 94567060668460) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 8412679167994082541622) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 114355853721660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 8117540260117842952228) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 126452897726548) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 8486466156383682871372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567303803656110156) (lf 675621317495668756) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3326217)) (node (node (lf 6375563287) (lf 810742496564248620) (lf 6375563287) (lf 6375563287)) (node (lf 14161600707) (lf 9372026978707803340900) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 101164599705656) (lf 128108608413863) (lf 128108608413863)) (lf 3350935)) (node (node (lf 11879653541) (lf 9371765743541136310324) (lf 11879653541) (lf 11879653541)) (node (lf 981896882577490058) (lf 990874388038123542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 892973) (lf 8191147084731138834454) (lf 892973) (lf 892973)) (lf 3506535)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 1144013269855010868) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707800064226900869260) (lf 124807723647008) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 936833390257602586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887797121270329483268) (lf 1035927978913873974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 918836584202731578) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 1022435875957178438) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147497) (lf 8117450199120411656248) (lf 8121147497) (lf 8121147497))) (node (node (lf 3825410071) (lf 1080983766262743130) (lf 3825410071) (lf 3825410071)) (node (lf 11584825526706189451290) (lf 1026938369496236116) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139652943790294) (lf 972859992414289942) (lf 139652943790294) (lf 139652943790294)) (lf 3326241)) (node (node (lf 88253503491431971867082756) (lf 8486340038001930223660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912794691) (lf 1044959917515800588) (lf 6912794691) (lf 6912794691)) (node (lf 108807456308923179341512744) (lf 891820487888912452) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457359))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 9371981916323250487348) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 1044959919126413348) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 999900278654697504) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1080966172666970119) (lf 5436088337) (lf 5436088337)) (node (lf 1098977826827436180) (lf 8412679170193105797178) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900403601495359512) (lf 78074721075212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 8560181070686570725444) (lf 2089087) (lf 2089087))) (node (node (lf 6107127827) (lf 125353386246244) (lf 6107127827) (lf 6107127827)) (node (lf 4228341815) (lf 131949449314388) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 91268994875424) (lf 1892579) (lf 1892579)) (lf 3408175)) (node (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 107761669791812) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003)) (lf 3473751))) (node (node (node (lf 1187975) (lf 837764092583575559) (lf 1187975) (lf 1187975)) (node (lf 3288702993) (lf 8486421108292781178934) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 1044959919931719728) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 1044957166320730144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 112159246712908) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 9371981919621785370682) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066907) (lf 7231862344203410636812) (lf 122610245066907) (lf 122610245066907)) (lf 3227907)) (node (node (lf 10335977612) (lf 131949449314311) (lf 10335977612) (lf 10335977612)) (node (lf 12752191664) (lf 8855464095949909688410) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229092) (lf 828753600431194150) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227961)) (node (node (lf 3825541159) (lf 1080958476622889004) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 124804502355988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859755) (lf 8191048005539336503318) (lf 1859755) (lf 1859755)) (lf 3318163))) (node (node (node (lf 1812045835) (lf 1080962875541815348) (lf 1812045835) (lf 1812045835)) (node (lf 3691405347) (lf 9371909859828724056118) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 120952923586620) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 828753594928267302) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 9060679764) (lf 3691192343) (lf 3691192343)) (node (lf 94300641405253634983526424) (lf 8412697194487219961932) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810637) (lf 81373390405652) (lf 1810637) (lf 1810637)) (lf 3178773)) (node (node (lf 1288081174635479062) (lf 810742498980167724) (lf 1288081174635479062) (lf 1288081174635479062)) (node (lf 46734412161093) (lf 1144040757646000230) (lf 46734412161093) (lf 46734412161093)) (node (lf 8781695141208057757862) (lf 999900281876234296) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195205)) (node (node (lf 15637815465) (lf 8043618184630142189620) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 124804904779802) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 8560117995003019984918) (lf 16175177901) (lf 16175177901)) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 352291) (lf 9371783757939645825076) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947084) (lf 84669039607834) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 8191246163922941165590) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 1144013270459334708) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 9371927874227233570870) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1022424880303865918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 1044926379994873894) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546404981246148614) (lf 1026938371845161046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 8486529206778466173004) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604059) (lf 1044916486940721172) (lf 8523604059) (lf 8523604059)) (lf 3326229)) (node (node (lf 2885984291) (lf 7896026213243641315372) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 1022407284762116108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 118756785979452) (lf 66527500755045) (lf 66527500755045)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9371909858729212428340) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005703) (lf 124809468690464) (lf 6376005703) (lf 6376005703)) (node (lf 1085498367919587504) (lf 747687700647411744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13758734477) (lf 100064618807350) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 8855355991966666555450) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1022438075651555408) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 8560289150480558047288) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 119855828107354) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 1035947767908483156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122060556402896) (lf 747682210068611098) (lf 122060556402896) (lf 122060556402896)) (lf 3309861)) (node (node (lf 99517413499043) (lf 7896125292435443646508) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023044291) (lf 9530269728) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404873) (lf 990900779202871366) (lf 132506789404873) (lf 132506789404873)) (lf 3244369))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 837769591886659638) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948497) (lf 1022424878693253158) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 999903577189629984) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1144016568860000314) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 8412697184591615311930) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 936826797214531596) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 8560226107782356140102) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12550627475) (lf 1080990361923141637) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 981902374564741206) (lf 516151) (lf 516151)) (node (lf 57731139018789) (lf 107761669537824) (lf 57731139018789) (lf 57731139018789)) (lf 3211569)) (node (node (lf 100616656707747) (lf 8412697176895033917484) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047159881) (lf 124809066430552) (lf 7047159881) (lf 7047159881)) (node (lf 1630362445313294378) (lf 999880487445200916) (lf 1630362445313294378) (lf 1630362445313294378)) (lf 3227993))) (node (node (node (lf 1253509) (lf 981879285827190828) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 981884780365381686) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 1022435875017654328) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 8560081973902582349860) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 117656804573268) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 981896874993287244) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 8117396131735627300876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 2214813719) (lf 1144046255808168048) (lf 2214813719) (lf 2214813719)) (node (lf 1597507) (lf 9371981937213971415130) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 972868788507312166) (lf 57731273252903) (lf 57731273252903)) (lf 3391803)) (node (node (lf 3825606697) (lf 819754093865517108) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 124804636344342) (lf 5167996939) (lf 5167996939)) (node (lf 925805) (lf 999881586956828694) (lf 925805) (lf 925805)) (lf 3457381)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 9371864822732938641460) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323589) (lf 1044959918455324698) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584161873) (lf 8191345243114743496726) (lf 7584161873) (lf 7584161873))) (node (node (lf 11476885643) (lf 918834388602028086) (lf 11476885643) (lf 11476885643)) (node (lf 12282388643) (lf 9371972910223507357750) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 1022425980218163268) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 990888681219260464) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 1080981567373705302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 8855473095452583051340) (lf 12416622745) (lf 12416622745)) (node (lf 778327) (lf 792716007319142422) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 76972458213388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 882809990099271742) (lf 66528037642341) (lf 66528037642341)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9371927873127721943092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 183624750727238) (lf 1022413883442593828) (lf 183624750727238) (lf 183624750727238)) (node (lf 1085497268139327664) (lf 792724797103849504) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9664848006) (lf 918836583665713159) (lf 9664848006) (lf 9664848006)) (node (lf 134702591025317) (lf 981886979388637242) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1022439175700070488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 1044942872669356092) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 1035953265466703877) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 1035953265466703956) (lf 33539064504365) (lf 33539064504365)) (node (lf 14899937488) (lf 855768601125699610) (lf 14899937488) (lf 14899937488)) (lf 3326247)) (node (node (lf 125906229469349) (lf 9371864818334892130348) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789254) (lf 124805710987302) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110461640) (lf 999913476015767632) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3391829))) (node (node (node (lf 1630343) (lf 3309953) (lf 1630343) (lf 1630343)) (node (lf 1360121175547920422) (lf 8486340043499488362550) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 6107603027) (lf 1022438072832983078) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 990899676335603744) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 981896878013235276) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 9371927876426256826426) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287955625000986) (lf 7231790286609372577804) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9408965512754617893054) (lf 8560280160873489334360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698373275) (lf 126452763656294) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 9371972927815693402198) (lf 12819325111) (lf 12819325111)) (node (lf 134706081112293) (lf 120955809267744) (lf 134706081112293) (lf 134706081112293)) (lf 3424565)) (node (node (lf 1035920284480454790) (lf 9371927868729675431980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 124809469083742) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 882786895388966932) (lf 1941707) (lf 1941707)) (lf 3359067))) (node (node (node (lf 1384593) (lf 1035922479140667397) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 100063611879478) (lf 16174686377) (lf 16174686377)) (node (lf 51132995510293) (lf 107758783856700) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 882795691481989156) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182836929063844724740) (lf 125353386082388) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 112158239785036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 8560181039900245147660) (lf 6241869909) (lf 6241869909)) (lf 3227913)) (node (node (lf 6375612439) (lf 139647037456504) (lf 6375612439) (lf 6375612439)) (node (lf 13624713411) (lf 1035953266674679908) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 990888684574965808) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522875)) (node (node (lf 11879653543) (lf 8486322028001467220020) (lf 11879653543) (lf 11879653543)) (node (lf 13758980235) (lf 1022424877619511318) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 7674593214670058078230) (lf 7315693645) (lf 7315693645)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 12550758539) (lf 1035926877187506228) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 124806918242336) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192074449) (lf 6789149501329412243482) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887652990688889487364) (lf 1026920779524898870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1482805) (lf 1080963974181027894) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1022439174357893188) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 990893079265771576) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051498) (lf 9372026965513663807564) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 17114587355) (lf 882787999866716182) (lf 17114587355) (lf 17114587355)) (lf 3211553)) (node (node (lf 1351717) (lf 7896044227642150830124) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1022431474018287628) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 990896381156360254) (lf 66527500738601) (lf 66527500738601)) (lf 3359055))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 90673421238059478307602444) (lf 9371972909123995729972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965261) (lf 1022424878559035428) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 936845484885409824) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319140) (lf 102262635135034) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882133) (lf 1044959922884509788) (lf 66526426882133) (lf 66526426882133)) (node (lf 892989) (lf 999920069864292412) (lf 892989) (lf 892989))) (node (node (lf 14564139161) (lf 1080989262411497479) (lf 14564139161) (lf 14564139161)) (node (lf 1423171021246464044) (lf 1080990361923141716) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 811075) (lf 972862191437545498) (lf 811075) (lf 811075)) (lf 3506477)) (node (node (lf 8412526037914533249156) (lf 94566053740588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 15234875452) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110232232) (lf 1044956069359321180) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3359063))) (node (node (node (lf 335897) (lf 139647037456389) (lf 335897) (lf 335897)) (node (lf 166030416887846) (lf 918834385179476022) (lf 166030416887846) (lf 166030416887846)) (node (lf 6107586579) (lf 1022424879364341808) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 990906273405468704) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 1080976069681348684) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 9371972912422530613306) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350227) (lf 882782497342226444) (lf 122610379350227) (lf 122610379350227)) (lf 211114689233008)) (node (node (lf 14832328853) (lf 1144040758250029158) (lf 14832328853) (lf 14832328853)) (node (lf 139650796044470) (lf 1080981566367072342) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 936838891976654884) (lf 134705812644005) (lf 134705812644005)) (lf 3473719)) (node (node (lf 1384489) (lf 9371972904725949218860) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 1022407285298987028) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 8117540251321749930004) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 1646761) (lf 1144008872278605868) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 124808529051708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443539636) (lf 8191345250811324891172) (lf 16443539636) (lf 16443539636))) (node (node (lf 12147957909) (lf 131950321729620) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 8855401037858544992332) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 693635716005183508) (lf 14832853197) (lf 14832853197)) (lf 3195149)) (node (node (lf 6375858203) (lf 7896017206044386557996) (lf 6375858203) (lf 6375858203)) (node (lf 14161633475) (lf 1144039658134372452) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 855785093800116280) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 12416524453) (lf 7527109350565335220276) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022438071759241238) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8560081966206000955414) (lf 7315497005) (lf 7315497005)) (lf 3539303)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 8043744285419708792884) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 124807857881120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 8191210137324945391642) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11610988683) (lf 1080963975053443126) (lf 11610988683) (lf 11610988683)) (node (lf 33538661720085) (lf 7896125300132025040954) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 1022438074980466758) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147481) (lf 8560181064089500958776) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972893719) (lf 1080983766396960858) (lf 5972893719) (lf 5972893719)) (node (lf 11584834533905444192282) (lf 1080981565829988436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967087321) (lf 990874390923804694) (lf 14967087321) (lf 14967087321)) (lf 3178789)) (node (node (lf 88255274378863047984037892) (lf 8855274919476792344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912925767) (lf 82472902352918) (lf 6912925767) (lf 6912925767)) (node (lf 108807751456828358694338600) (lf 936856484162699332) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490127))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1080962874669400116) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 1022413883576811558) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 1044936275599491104) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1080966174210916410) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296204436) (lf 8486466146488078221370) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691900403601361141784) (lf 792711609138413580) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1720444884563509310) (lf 8560226106682844512324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6107127819) (lf 1144039658134208517) (lf 6107127819) (lf 6107127819)) (node (lf 69823216705591) (lf 1144046255204073556) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 96766553096224) (lf 1859779) (lf 1859779)) (lf 3440943)) (node (node (lf 3691323431) (lf 8486466138791496826924) (lf 3691323431) (lf 3691323431)) (node (lf 5973286981) (lf 124807724253252) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 7969669061156398088212) (lf 892971) (lf 892971)) (lf 3490135))) (node (node (node (lf 1253511) (lf 918828891043889196) (lf 1253511) (lf 1253511)) (node (lf 7583703085) (lf 8855355989767643299894) (lf 7583703085) (lf 7583703085)) (node (lf 14698569923) (lf 101161714024504) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 747687702123823140) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1144026463994478597) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1080966173204283450) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 7674584201973245181964) (lf 122610245001371) (lf 122610245001371)) (lf 3293443)) (node (node (lf 120956615032972) (lf 131950456012912) (lf 120956615032972) (lf 120956615032972)) (node (lf 1556664) (lf 1026940569861783642) (lf 1556664) (lf 1556664)) (node (lf 8707908163813707907236) (lf 91268995055654) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277113)) (node (node (lf 7046766631) (lf 9372026947921477763116) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1022424877485293588) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 8559982887014198624278) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 2885787659) (lf 1080962875676033076) (lf 2885787659) (lf 2885787659)) (node (lf 3691405331) (lf 8412697182392592056374) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721031) (lf 124809334456380) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 8191183122324250886182) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 139646433132549) (lf 5838675991) (lf 5838675991)) (node (lf 11511308765289750265880) (lf 8486484170782192386124) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826911) (lf 882786900355088404) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 1288081174635429910) (lf 9371756731943835041836) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 55530505183301) (lf 1144046255204139120) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 1044936278150021176) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227973)) (node (node (lf 15637881001) (lf 8412553066105004310580) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 137999044313114) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 936831191234347030) (lf 15906676941) (lf 15906676941)) (lf 3359083))))) (node (node (node (node (node (lf 548871) (lf 3539307) (lf 548871) (lf 548871)) (node (lf 483371) (lf 918833285667848244) (lf 483371) (lf 483371)) (node (lf 100344827939107644646129676) (lf 124804905009178) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 8191291199919214952470) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403045515) (lf 837769595174993974) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 8486529194683838267446) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1022431477373730878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 8117423167627042734118) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 1035945568885194757) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 8855464088253328293964) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 693636815516811286) (lf 778331) (lf 778331)) (lf 3162391)) (node (node (lf 3422855203) (lf 8043600165833586163756) (lf 3422855203) (lf 3422855203)) (node (lf 125907571876035) (lf 1022408384273760268) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 120955809267772) (lf 66528037642343) (lf 66528037642343)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 8486484157588052852788) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375956551) (lf 138003608223776) (lf 6375956551) (lf 6375956551)) (node (lf 8892402629997261095088) (lf 792723697592205344) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7527046280383705464964) (lf 1144014369836744758) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 918836586618650682) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1044959922079203408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 891817184522125372) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5972959257) (lf 1144034160575987717) (lf 5972959257) (lf 5972959257)) (node (lf 1126004372998013082) (lf 1080983764853276756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122060556402896) (lf 792718206342397978) (lf 122060556402896) (lf 122060556402896)) (lf 3162407)) (node (node (lf 125905692565667) (lf 8043699245025388494892) (lf 125905692565667) (lf 125905692565667)) (node (lf 963880284776317062) (lf 15234875424) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404841) (lf 999907978457628742) (lf 132506789404841) (lf 132506789404841)) (lf 3260753))) (node (node (node (lf 1171591) (lf 3178881) (lf 1171591) (lf 1171591)) (node (lf 1062946280693907596) (lf 7896044233139708969014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823225868432) (lf 1022425978204897318) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007251) (lf 891820483057057824) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1144016568994218042) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 8486484160886587736122) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52233044189267) (lf 972855594233561100) (lf 52233044189267) (lf 52233044189267)) (node (lf 1148555360443678910) (lf 8191327255104513048646) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698111123) (lf 1080990363332509798) (lf 14698111123) (lf 14698111123)) (node (lf 8523341879) (lf 9371927891819419615318) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 108861181181984) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721)) (node (node (lf 127005875314855) (lf 8486484153190006341676) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 120955809325148) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 1044916484389994516) (lf 1958125) (lf 1958125)) (lf 3277145))) (node (node (node (lf 1384581) (lf 1026915279751708677) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 1026920777310175286) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076869) (lf 1022438074040942648) (lf 51133264076869) (lf 51133264076869)) (node (lf 958565) (lf 828752495416639524) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 119855693643860) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 1026932871938080844) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 7969876222341210996748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707)) (node (node (lf 4228128795) (lf 139646433427461) (lf 4228128795) (lf 4228128795)) (node (lf 4765294659) (lf 1080983765390327898) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 990883187016826918) (lf 65427854647335) (lf 65427854647335)) (lf 3440955)) (node (node (lf 7046832169) (lf 7896026217641687826484) (lf 7046832169) (lf 7046832169)) (node (lf 745547) (lf 1022408384944848918) (lf 745547) (lf 745547)) (node (lf 7584194637) (lf 738672806287671318) (lf 7584194637) (lf 7584194637)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 963869282075836468) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 124805575901216) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161841) (lf 8560289131788860375062) (lf 7584161841) (lf 7584161841))) (node (node (lf 13624369291) (lf 100064484294710) (lf 13624369291) (lf 13624369291)) (node (lf 12282388627) (lf 8855473083357955145782) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 1022431477776384068) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 8560145030894435418160) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026202252887867526) (lf 117655797940229) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 1035940072535146572) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604055) (lf 828744804338171926) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 11476983971) (lf 819749698234925100) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 124803965485068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 891817189354029118) (lf 62129454227529) (lf 62129454227529)) (lf 3440973))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 90673421184014633310388236) (lf 8486529193584326639668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 183624750678086) (lf 1022418281489170468) (lf 183624750678086) (lf 183624750678086)) (node (lf 958563) (lf 828753594659684384) (lf 958563) (lf 958563))) (node (node (lf 9597698182) (lf 102263641767994) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025301) (lf 1026922976333430842) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1044959922616074328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958557) (lf 990906273405468732) (lf 958557) (lf 958557))) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 1080989262411497556) (lf 4094124085) (lf 4094124085)) (node (lf 14765719760) (lf 882790198889971738) (lf 14765719760) (lf 14765719760)) (lf 3375405)) (node (node (lf 125906229502117) (lf 963864884029325356) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 124806382075952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 990910674807521368) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424597))) (node (node (node (lf 204817) (lf 3342721) (lf 204817) (lf 204817)) (node (lf 1360121175547920422) (lf 8855274924974350483510) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 5704933395) (lf 1044959919260631078) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 1044942872669356064) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1026932874287022156) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 8486529196882861523002) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955624935450) (lf 6124994649384040972300) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1040505) (lf 8560289168072744091736) (lf 1040505) (lf 1040505))) (node (node (lf 120409073868939) (lf 126452897874022) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 8855473100950141190230) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 122055320911904) (lf 130307766132933) (lf 130307766132933)) (lf 3473717)) (node (node (lf 8486322021408760414342) (lf 8486529189186280128556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 138003608617054) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 972858889278554132) (lf 1941675) (lf 1941675)) (lf 3391835))) (node (node (node (lf 1646737) (lf 1035922481355735084) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 1144014369366638646) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 124807723647036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 990882084149493796) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981044251920580612) (lf 126450682986501) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076626847213796245654) (lf 1144026463994544204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869901) (lf 8560262104693537964044) (lf 6241869901) (lf 6241869901)) (lf 3260681)) (node (node (lf 6375858209) (lf 6715425585324827770924) (lf 6375858209) (lf 6375858209)) (node (lf 14161584323) (lf 9371981942711529554020) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 999895883829723184) (lf 131407277777095) (lf 131407277777095)) (lf 3195197)) (node (node (lf 12416524455) (lf 8855256909476329340980) (lf 12416524455) (lf 12416524455)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 8191102048734865047574) (lf 7315693613) (lf 7315693613)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 837764100167843978) (lf 1080962874132299828) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 6644269088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 7674638252865355120666) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797105876965343236) (lf 1035927976698888197) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 9372026953419035902006) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1044959921273897028) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 1044936275599523896) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 1035947767908483077) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455804051482) (lf 1144026463994839116) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 17114587351) (lf 891795199121473558) (lf 17114587351) (lf 17114587351)) (lf 3244321)) (node (node (lf 55528894275619) (lf 8043618180232095678508) (lf 55528894275619) (lf 55528894275619)) (node (lf 5839069255) (lf 1022438071088152588) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642313) (lf 999903580411117630) (lf 66528037642313) (lf 66528037642313)) (lf 3408207))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 8855473082258443518004) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 1022431475628900388) (lf 5436448785) (lf 5436448785)) (node (lf 974899) (lf 1044931877552914464) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1080966172666970117) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319124) (lf 1144016568389894202) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426865689) (lf 675618018826567692) (lf 66526426865689) (lf 66526426865689)) (node (lf 761917) (lf 8560226103384309628990) (lf 761917) (lf 761917))) (node (node (lf 972878684850667668) (lf 1080989263955099748) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 126451891093588) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 990876589947060250) (lf 811043) (lf 811043)) (lf 3522861)) (node (node (lf 8412526040113556504708) (lf 1144008871808499756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 104463134908478) (lf 5973286983) (lf 5973286983)) (node (lf 1080992018976014504) (lf 1044957168870948958) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408215))) (node (node (node (lf 598057) (lf 819749699107340332) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 7896125297933001785398) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1022431476434206768) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 1044949469739221024) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 112158239719429) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 8855473085556978401338) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 936825693675978764) (lf 122610379350219) (lf 122610379350219)) (lf 3162371)) (node (node (lf 14832328845) (lf 131949449314309) (lf 14832328845) (lf 14832328845)) (node (lf 12819308721) (lf 9372026971011221946454) (lf 12819308721) (lf 12819308721)) (node (lf 128108474179749) (lf 999889286759956516) (lf 128108474179749) (lf 128108474179749)) (lf 3522871)) (node (node (lf 2751782949) (lf 1035922480349102124) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1022418280415428628) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 693636808134836246) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 7379454317793767374980) (lf 1144008872412823596) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 8855401025763917086774) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726246480931749908) (lf 118753900298300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 8053751813) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 963882478497087564) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 81373390176276) (lf 1810651) (lf 1810651)) (lf 3244301)) (node (node (lf 6375858199) (lf 8043591158634331406380) (lf 6375858199) (lf 6375858199)) (node (lf 8338874188302428700867) (lf 1080990362460094566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 891813890819145784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359043)) (node (node (lf 15637749925) (lf 837768492375031860) (lf 15637749925) (lf 15637749925)) (node (lf 42336231399437) (lf 1022439171270885398) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 7674674279463350894614) (lf 16175177957) (lf 16175177957)) (lf 3260777)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 8486466143189543338036) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 124808529051680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 7969885237237047148570) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758472331) (lf 1080963975187660854) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 8043699252721969889338) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1022439174492110918) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032793) (lf 8117540271112959230008) (lf 8121032793) (lf 8121032793))) (node (node (lf 2214797333) (lf 119854821228549) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 117655797940308) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967087313) (lf 999881590178562070) (lf 14967087313) (lf 14967087313)) (lf 3195173)) (node (node (lf 88255274414891845003001860) (lf 837764096744439852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 124804637245462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 990899679691243588) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539279))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 9372026952319524274228) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 1022418281623388198) (lf 14027432081) (lf 14027432081)) (node (lf 13651122103079349665842) (lf 114354578489376) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 9731956877) (lf 102262634921989) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 8855401027962940342330) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 855762003921715212) (lf 14564384969) (lf 14564384969)) (node (lf 140204310388959) (lf 8117540277710028996676) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6107389979) (lf 1144039658604183652) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 139646433427540) (lf 516155) (lf 516155)) (node (lf 1859747) (lf 101164599672864) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 6912548903) (lf 8855401020266358947884) (lf 6912548903) (lf 6912548903)) (node (lf 7047028805) (lf 124807858470982) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 828743699054985236) (lf 811083) (lf 811083)) (lf 3539287))) (node (node (node (lf 1384583) (lf 94566926155820) (lf 1384583) (lf 1384583)) (node (lf 7583703057) (lf 918834387595395126) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 124806918275128) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 8560036937906308562980) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 9372026955618059157562) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 7969741114352389636108) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3416479)) (node (node (lf 14765211796) (lf 1144046255204073477) (lf 14765211796) (lf 14765211796)) (node (lf 1556656) (lf 9371972930014716657754) (lf 1556656) (lf 1556656)) (node (lf 9003056068993060733092) (lf 855775198195466278) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309881)) (node (node (lf 3288670245) (lf 1144008871808794668) (lf 3288670245) (lf 3288670245)) (node (lf 630859) (lf 1022435872601735188) (lf 630859) (lf 630859)) (node (lf 9224444023323630321834) (lf 828744798566613014) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375461))) (node (node (node (lf 9597722763) (lf 98964972961844) (lf 9597722763) (lf 9597722763)) (node (lf 3959840803) (lf 8486484158687564480566) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 122052435230780) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 8560118003799113007142) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 139646903238740) (lf 3691175955) (lf 3691175955)) (node (lf 11511308765289616048152) (lf 8855419052257054507084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087639) (lf 891794099609845780) (lf 6376087639) (lf 6376087639)) (lf 3227925)) (node (node (lf 158331889188880) (lf 6863008545114027376684) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042086981) (lf 16845135932) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 104463134605372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260741)) (node (node (lf 1400875) (lf 8486340042399976734772) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1022408385213284378) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 7674701301061115166742) (lf 15906676909) (lf 15906676909)) (lf 3391851))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 352267) (lf 7896125296833490157620) (lf 352267) (lf 352267)) (node (lf 114912724082829) (lf 1022424877887946778) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 8560226081394077073430) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 837769595309211702) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 990896378270679102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 8117540261217354580006) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1035945571099918422) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1026932873280389196) (lf 12416639129) (lf 12416639129)) (node (lf 8523604059) (lf 82472901804054) (lf 8523604059) (lf 8523604059)) (lf 3211543)) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1022413881831981068) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 122055320911932) (lf 62129454243913) (lf 62129454243913)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8855419039062914973748) (lf 33538124849165) (lf 33538124849165)) (node (lf 1504253957957566534) (lf 127558583386144) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 1085498367919390896) (lf 990882084149297184) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 79174434898054) (lf 1144014369970962486) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 9371864826031473524794) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 990910671921840216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 972885277557686332) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 1126002723126591642) (lf 119854821228628) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14899970264) (lf 828747003361427482) (lf 14899970264) (lf 14899970264)) (lf 3211559)) (node (node (lf 99517413531813) (lf 8486421102795223040044) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 124805576769572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 1044943974731415622) (lf 132506789388489) (lf 132506789388489)) (lf 3342673))) (node (node (node (lf 1237127) (lf 3211649) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 8043618185729653817398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1022431475763118118) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 936856480001851424) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 112159246417996) (lf 14027202705) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 8855419042361449857082) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909905947) (lf 990869992743075852) (lf 52232909905947) (lf 52232909905947)) (node (lf 1148555360443547838) (lf 8560289158177139441734) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12550627467) (lf 1080990363466727526) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 8486529212276024311894) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 114358739402784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 127005875298467) (lf 8855419034664868462636) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 124809334866012) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 7231862348601457147924) (lf 1941731) (lf 1941731)) (lf 3293529))) (node (node (node (lf 1646725) (lf 1026915281966759980) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 1035927976699134006) (lf 16174686381) (lf 16174686381)) (node (lf 51133264076821) (lf 1044959920468590648) (lf 51133264076821) (lf 51133264076821)) (node (lf 958549) (lf 7969822192339821985828) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 119855827861588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1035940071327039564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 8560172032700990390284) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 6375612443) (lf 139646903238776) (lf 6375612443) (lf 6375612443)) (node (lf 97322144410151951708749891) (lf 9372026973210245202010) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400238713586335814) (lf 1044926382545371174) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3473723)) (node (node (lf 7046897705) (lf 8043600170231632674868) (lf 7046897705) (lf 7046897705)) (node (lf 13758980291) (lf 828744801452490774) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 6789149499130388987926) (lf 7584194605) (lf 7584194605)) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 981883680853753908) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 124805710135328) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 855768595756744730) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 963870384875814966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1035927977907241014) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 1022435875822960708) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 8117450194722365145136) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870386017198214) (lf 117656804851798) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1531963) (lf 9371981929517390020684) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 82472902033430) (lf 1040479) (lf 1040479)) (lf 3522847)) (node (node (lf 12013854883) (lf 9371765739143089799212) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 1022421578413490188) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227497) (lf 936853185627815998) (lf 62129454227497) (lf 62129454227497)) (lf 3457357))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 8855464075059188760628) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 90166597746724) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 999890383049900064) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 963872583899070522) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 1035930175722389562) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 999920070199853148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958525) (lf 990910671452045372) (lf 958525) (lf 958525))) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 125352379449428) (lf 4094124077) (lf 4094124077)) (node (lf 827491) (lf 891797398144729114) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 6641602578041397330052) (lf 981879282807242796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 124806918946872) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 999917874062278744) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749))) (node (node (node (lf 335889) (lf 126452897726469) (lf 335889) (lf 335889)) (node (lf 166030416937002) (lf 837769594302578742) (lf 166030416937002) (lf 166030416937002)) (node (lf 6107619411) (lf 96763667513392) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1044943972181000224) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1035940071326973957) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 8855464078357723643962) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765561280206010400794) (lf 7969669056758351577100) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1040497) (lf 8560289170271767347292) (lf 1040497) (lf 1040497))) (node (node (lf 981886983751221386) (lf 1144040757645852677) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325175) (lf 1035945570093285462) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132901) (lf 127552879132704) (lf 130307766132901) (lf 130307766132901)) (lf 3408183)) (node (node (lf 1035927981128999046) (lf 8855464070661142249516) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270277) (lf 127558583697512) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 990873288056471572) (lf 1958115) (lf 1958115)) (lf 3440987))) (node (node (node (lf 1384601) (lf 94566926450732) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 8043744286519220420662) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762089264516544363790356) (lf 108858295500860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 8117450188125295378468) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645284720644) (lf 126452763508820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 8043744298613848326220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 8560280119092047478796) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 4228079639) (lf 6862999537914772619308) (lf 4228079639) (lf 4228079639)) (node (lf 13624729795) (lf 1080989262948466788) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1044931880103510064) (lf 131407277777063) (lf 131407277777063)) (lf 3244349)) (node (node (lf 15637749927) (lf 819754096281436212) (lf 15637749927) (lf 15637749927)) (node (lf 14698504331) (lf 1022435872735952918) (lf 14698504331) (lf 14698504331)) (node (lf 893005) (lf 7674638250666331865110) (lf 893005) (lf 893005)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 98964100251700) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 15234203680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 8560081968405024210970) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000834017446539126980612) (lf 1035927978779656246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538930286613) (lf 1144014369366933558) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631495) (lf 1022431477910601798) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050110474928310) (lf 7969876246530466807864) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2214797335) (lf 1035947770123173978) (lf 2214797335) (lf 2214797335)) (node (lf 11584834534455803985946) (lf 981902372551442516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202699612375) (lf 936831195395260438) (lf 140202699612375) (lf 140202699612375)) (lf 3277089)) (node (node (lf 55528894341157) (lf 8412553061706957799468) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839052867) (lf 1022439170599796748) (lf 5839052867) (lf 5839052867)) (node (lf 66528037642281) (lf 1044939576684904510) (lf 66528037642281) (lf 66528037642281)) (lf 3440975))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 97318390292621) (lf 1035926878395613236) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226405969936) (lf 1022438072698765348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 101159096746016) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 8043744288718243676218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 693632417336082444) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1711431637323710524) (lf 7674737355146901635140) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 125353252028516) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1144040757645852756) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 999883789201817626) (lf 1876195) (lf 1876195)) (lf 3359023)) (node (node (lf 8412526040113757855876) (lf 8043744281021662281772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 124807321600062) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 675621310113693716) (lf 893027) (lf 893027)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 819749699241558060) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288703017) (lf 8043699250522946633782) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 1022438073504071728) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1044956066809085984) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 112159112495180) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1035930176930496570) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 990868890009731084) (lf 122610379350171) (lf 122610379350171)) (lf 3195139)) (node (node (lf 14832279693) (lf 131950321795184) (lf 14832279693) (lf 14832279693)) (node (lf 12752191664) (lf 1144031961552978006) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 1044925283033743396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211577)) (node (node (lf 3288670247) (lf 9371981911925203976236) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 81370504724500) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7010456384819777716246) (lf 1859787) (lf 1859787)) (lf 3195229))) (node (node (node (lf 1138699) (lf 1035926877187244037) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 963870383869182006) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 124809065988156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 8560081975002093977638) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 8926462036) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 9371909871923351961676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853197) (lf 747678911533727764) (lf 14832853197) (lf 14832853197)) (lf 3260685)) (node (node (lf 1288081174635479066) (lf 8855247897879028072492) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 1613893) (lf 9372026979807314968678) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 990893082621476920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178821)) (node (node (lf 12416589993) (lf 7896044232040197341236) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 1044959918186889238) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177933) (lf 8117396137233185439766) (lf 16175177933) (lf 16175177933)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 8855401024664405458996) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 124809065988128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 8560226083593100328986) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11611021453) (lf 100063611633669) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593337364) (lf 8412634134196832010298) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1044959921408114758) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 8191327247407931654200) (lf 8121032761) (lf 8121032761))) (node (node (lf 3825410069) (lf 119855693889626) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1144031961552699476) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054545) (lf 1044917586452348950) (lf 14967054545) (lf 14967054545)) (lf 3227941)) (node (node (lf 95119098552483) (lf 9371783753541599313964) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007083520195) (lf 124804905680922) (lf 127007083520195) (lf 127007083520195)) (node (lf 108807751488355205353373736) (lf 999906878946000964) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178833))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1144013269855305780) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 91266109374502) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 120952453562400) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 102263507845178) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 963872582892437562) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 882783601685987340) (lf 14564384921) (lf 14564384921)) (node (lf 140204310257855) (lf 8191345268403510935620) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738707987) (lf 1144039658134208519) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 8486484176279750525014) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 9529950240) (lf 1876069) (lf 1876069)) (lf 3506479)) (node (node (lf 6912663591) (lf 963864886311043116) (lf 6912663591) (lf 6912663591)) (node (lf 5973352521) (lf 124808529559632) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 936830091722489876) (lf 811051) (lf 811051)) (lf 3178841))) (node (node (node (lf 1646727) (lf 963864887317676076) (lf 1646727) (lf 1646727)) (node (lf 11216124826914660876304) (lf 9371864823832450269238) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 981902380672499858) (lf 1022424879901212728) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131109) (lf 6789194542823244169252) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 1144026463994478599) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1144016568390189114) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 7231952416195958210572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3482023)) (node (node (lf 14765211788) (lf 1144046255673950320) (lf 14765211788) (lf 14765211788)) (node (lf 12752191664) (lf 8855473103149164445786) (lf 12752191664) (lf 12752191664)) (node (lf 9003074083391570215076) (lf 891803995214495782) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326265)) (node (node (lf 3825541157) (lf 6863008549512073887796) (lf 3825541157) (lf 3825541157)) (node (lf 5167996995) (lf 1022438071625023508) (lf 5167996995) (lf 5167996995)) (node (lf 1941613) (lf 855766396733489174) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 10403029131) (lf 98965107179572) (lf 10403029131) (lf 10403029131)) (node (lf 3959840787) (lf 8855419040162426601526) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 127550328954940) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 855775192826740774) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838659603) (lf 139646433132551) (lf 5838659603) (lf 5838659603)) (node (lf 12416639157) (lf 981896877006602316) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 936830095883632660) (lf 69825364451415) (lf 69825364451415)) (lf 3277077)) (node (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 124804100358156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 108861181182012) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 368683) (lf 8855274923874838855732) (lf 368683) (lf 368683)) (node (lf 100344827939109294114947140) (lf 1130494776270176282) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906480301) (lf 8191210135125922136086) (lf 15906480301) (lf 15906480301)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p32738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a403a471f902e1c7a7e8c93d128201d27e7c44300e93f3609980749f9709b413580749f93080419783169f8f0c5c7de84d09f8b0bc417480dd0256042a7e1c1dd03313f06148828f1ed93efe13b813d1dda132c7dec76b0ee61f523fec6a70d16181c36245df8d121ff2256c5df140212b451f85cd0b9217141a68fab9f561b123dbc81f0f6d3ec621985c31f62109a7dcc7db0f3520de063807490031dcc3b545df8bbe25e42fc85ff1476282440084fb0d9e28fc41b8513145204f41f08f6b88663d762668f438fa220243cc8428906f13b42898a289003177c4bc85f914763d0c2ef89790bfa28c429785f9147617242e286c90d863e0419a86750d161a3c5108a3713de09dc08081bf05963dac3f7c7530fa720243f745df865e20dc41c88291f7a28fc7dc8a3b0402177c7ae84fb0a2614545148a21027a113c1f284d10fa21f4c40487db10021da42e1863906313d7610085c90b8a1b243618335069e1a2c4f78a371f6e06fc3b3873d1eb93ee62ef8fb89f7b20dc41c8829065e177c3678a3b1f7317dc2fa8a091462199435b84ef142d3d3e2e18f4f0ecd20de100832f0ec220dc7dc8a3f06820c4c31a8fbb8a1e1aea7a4c33b1e913ee610085c90b8a3edc4f7868f069e1b127dbc2771f3b0ce41894f919df220a23c9c8390f253d5e2988f569f0f02fc0544f7b8bae194c27147fd82020b2a36fc39b0acd1b76355828906960ca2256c7fd095a3bd43fe813706923e1c3558f7b0f9a1f4436e86df1076200435d8f051f2218c44f78289064207f410683e512f217c42e14f7b9f0e3dc61f284cc8ffb3dc451487fd1deb13ac50b47fd9ee228a47c387fd1f3a3dea3fecf7114523e1c3678a3b1dea25e40ff85f11ef620ec36e83e50ff93e6e1e880749ef73e1c3558f051f2227bc14483228ffb1f343fe8f7a9deb3e1c355887f10fa083477a85f904ce0c9c7c88243051e0a4441d86dd0f9a3e6c21d8f6d082a18ac0fa855503653dc643f887d09ea3b563558ed3064e3b5414782911ee13ed637680569da71aac2ed821104263b4a7d9c7150eb3205c3ac4fb18ffa20b43ca475d8fb21d727d7c44f09093eb62b885b08dcb1b943964f8f8d5618147c74fab8c9e0c827cec83b0dba1f347ce4fa984ce0d727d3c8010b853e9630286c29f470e6c6d24f91869a3e4451f4f6f8d56195c14782911ede13927d0c6ab09ea052c27084df0bb6195c1944f9f8cce285a415c6dd10553e7627c8f9b942e28247ccc3e11db93e167c287b69f2f17fc7c94f95841a3e4e05182448f9720e43e54f919f0e0d2c78289ee829b1aac109814d064d3e3e1a686c89f1b18143644f8b820237fa79ac0571e6a0bf27c4c0dd02213e1e7c3850b14413e1e2878a3f09f61aac346834d0d8d12b60a58a28894f12b432684a69f0b207c41e4f83861a0d822b5c5310ad53e0634686c29eff14e429e81ca9efb0c1c1ad4f7b899218dc2e147fb8dca1fec2e14f798b8609343fe882d0e713dde2e1882910721fea370c6e10fa53dd605182469ee720b43e64f7187de3dbe1f6802a9edb0fac1f3802a9def3bdc3e64f6b8b0215a27b4c53b0a7a00aa3c7c8090f1d3d9e29b85fd1e411d8e3b186dd0e831ce412946e38dc61d027a6c2891e993d962b48f638e763d8640f87ec9ebf08141264f5d83fe096c1264f5b8baa17141214f598baa17441904edf9dbe170a7abc39b0ad53d563f788090f713d4e2668f518b861f447a7c80910013d362ea85d106960c827a5c26704853d2613b83129e8f081413b831a9e8b04b40844f438d9e28fa7a0c44909053cfe26484030f9620e43c54f3d8f9620e4414473d90121cf279dc73d101220fa79cc0d501e9072602481c89e6f0bec02b8f358eb61bb640386ec9e670da41d3456f809215bc0e542bb807207a40c381b285630ac432382ba9e6301240f581c881b7115426f40d981b6036432c4f2f85060c82796c1090d2a042a247c28105d51226244848f0cb13cae01b812f00e915ce29c85730bb93ca60c381b1035e19c415a4f27830e06c2792c2b5056219c40fa85b09c9f012c7924e4d9e421774354814e9c8b391472783b11c9939161db83bd1c893c961b783a49e4716b41d583c5078e1052790c6ab041a1772711c1d703ba388a78fc04903da01d278ec1e305ed3c6e26d85dc8e870fa42ee449d904e1d0a24bc49d092e196278cc04b079601d272ac60d0c22395278bc5390d4e1a2c32c4f158c7218d42e185690ffa20b43f5471d904e1c72789c04903d6073a3c1c8250f053c4621c80749e1f0c6c0bd8f0d8ec620b43844f0b8ec21da437286e110521f4c26584cd0c5e16e435b4f09867a05da783c20d048e05541934f058d060d1c35d4f0387aa01d2780c6670d02112477fceff0d6e20a4372876110160c4c2df863c9dff16dc2dd863d06263bf6407881f0ec93bee3c885c30dc2200a77cc8390ec13bde36e883a9da33b442724ef58d5608341924ee58a5e19b42f68ee49de70a0c15c4ef18f96112c1be86e50f5211b22abc5370aad3bbe35483e909c53bb609e831a9dd720ec774c82d0ec53b9e13a83129dcb065c2a44ee3827a0814265863b06353b862e1883b1dbf20b43fe4edd889613ac2644edb827a0c5a76cc839106d3b5e37088409dab138c32b83269da7138c768c45b08ba00aa2d6c36f075916ae2d580730b59) (ReplayFast.packedGroup 6 0x196425780e31e89410619a834d149a0cb435b8f911dcd40fe0138108a07b1b8476e50318952405606e8108a0231ba4801c74704bd116625384a508b204227f1c51108aa13727e2ca950d9a2a4a7e1c37d0a893eae2f486b69adf3eac6b74fbf898214b27d5c50b14e935be1b08a931f4e3eac34f8a75151a22741d58d6f073602fc6ba4fab86c23dd45498e9b1f553ec6102831a9d3729d45468513075629fc1cd844f1d361a8441c4fab86c23dd47d583ab1d8d3eae53a839b15193e9e3668a949eeb07e42d94f65817e02aa7a3c5310dbd3cee0ff88089e533b7c3f54f238a361b0a07fc1231e6d03ee07d80ff0daa1b6a783c02d20053b8e1ee8fb09da31aac783484d867a3b8a425c201206102260228088907314c47f1482d86723efa413d0231f8920963548ed0903f00e4794481d86863cea40bc5311ec91b7e34286de902b1a9c7d5481380963c8a408c6a72029202e2fc9010900f00c47e147f58bfe3dd23f4c3371e8d1516297854481d700bc07545678a62159a0cdc03103350676018819c833300c40cc438180660e021bfc03306fd0e0e0198382812f00b404b4093805a024a04ac02d012902660168098820700fc08141c180820702077c02f01dd03b601780ec873b010c1ce47ab905a1eaa3efc82d0fbd1dd641c877486cf20e41b347db90721fa23d9c8390f651df6403877c8e43201c39046f7900e1bda3d2c8070fe91d1640387448f0b201c3d2477b900e1e1236cc8170db11dce40b877a8dfb205c37e47558ee61d5239ac7730e691c3e3b9870e8f771f6c3dd47b18fb61ec23c8c7db0f211c363ed870c901320247d347e1903e20723a5c81f0e951eb640f87ac8f03207c3f047718ee21e023fcc7710ff11f263b887c88f4f1dc43d347f78ee221323c4c7710f111f663ec87f68e8f1f643a347298fb21ca2391c7d90e4520163ec884a8daf209c36b47d7904e1f5a3bcc8270ef11db6413876c8dab209436a4725904a1c9231ec8150c79200e409863c8fff204431e4775901618f22e1c8050b851bc640185c28ddf1ffc2e143678eea0d9a02bc6f100ad1ba637780568dcf1ba402b46db8dce015a006c6db00191b6636c800c8daf1b5c006503b86fa17ac33584050122091c81cc1930a911dae3b58773206f210c35d50358a0e0d0409e83150c760c5c2e086350d7620ec3e6c82d0f9a13422a3c52f0a8d15262978548a04f012c81350258a7640927a2c0471e893ffe3538ffe9f0f01147c34ffd8a723ff27cac5ff1f2940762fb901c9f1b1a9c7c64fa58d4e3e927c0c6a71f013cb60238f2c8adf07ac2b7503383d2072279cc0371e713cce0258f329f13011c7c440db8d52036a797c6ab1e5d3c9e0f48f26839701240e541cd809207320e8c04903a10ea602583a8875b012c1d643a780960e9a1d2c04b07490eae02583aa8b5b012c2d646c78d4e1b1a362c6a70d891b2635386c88d871a9c36146cb8d4e1b2a0e7c049039d06c601c81b089c31aa427044df8d52137a194c6ab0651139635484e489bb1aa426e44e38d52138a0c8c53d03210dd629d8374815b0114056457d8a7215f2085c04702150436023810c8223011c088410f808e043a055c045015502a602280a8814b00d405240f5806e03d2084c0470211156629b85588abb14dc2ae457b8a7215ea2bcc5390af115de29c85768aeb14e42ba41af807206ba0dbc039036d06ce01c81b2836b00e40da438b80760e2a1c4c03b07110e3e01d838e871b00ec1c6439180760e42190c6ab06410c8e3558322864b1aac19243278d560c9a2adc5370ab5157e29b855e9ef71aa47bd4f7f80923dfa818c32f027a3c2c76d502f8bde296a36ac6d5001935be53a8a8d075602ac1cd8d74814f35bc3058d688113029c04380890bb940b61d4853b06e21962815c5d90426084432c845708b200aa814c51307e13b5e0b0815d00fe02923cdc4290d763b5c3cd502786de0e9a79dc50f1e0a3cec1294ecf8bda065c1154ebf8cfe1aea739cecf1ce6150c75f4e279c96150c713502587920f3c1ba5023808e012417845698a621a1c2b450218afe188a2b4c1bf0ad11d860df87628dcb1b943b04e5b9ec609323a4c6650bd214bc3ee874910521524150846b0d6d37967328de5057e396a80fc74d0e632024398501d806a00ec21d841ea0370f9476e4ee7840a3b9a80cc2550499405e3018622a02b0d447ff5013889e13fc265479990121e6226bc037006a0044007816102b2135c0a74f9d840a3e72808c2670491403e14e87e38fc620243a6500d8fc2207c397500b8baa189a804c73d0ecd3bf677e863c9ecb1a1c0df8f6504a11cde41c8736a00f065c618500583aa31327f5cfeb00ad400e02b8feb0131400621d86209fff18143624ffd8c0615da3f6c7ed103e1e5a7fdc8090fc51bae40b86eb00ad3f5e02b8fd703313fe63f0881f105d3fde09580748e0b20943824ff58fa61f427f9c5190a552036416880d0c793fc605b817c9fdf1f0437dc8270df51f0e1ee84008de71f0c40b8fe8893b1bcc24e825e9fdb25ec196899e9fd73f843744fe98e2a05f23a8c81f0ea1203e40f880f0c793f9e40b87c29fcb1f4c3b34fe38d0a120c7aa85668f431e847f0c8270de53f7e439832f11853f767e583609fb7099c1b04fd9813e09127ebc71d0dd13f56774874e8ddb015c37687c49fa7)) (q (ReplayFast.packedGroup 6 0xb1c179835aa20717bc35b5101869a1ff40df8b5ea1f7139c86a83e509921f443e7873d0f6e435427386df21f644048709102a21f0404886c4b30909436e13b90daa2172af4883c13d0fd143ee3db86df069a0d743fe825521ea441c87d8f2f03fa4412884c4b308d9441e1398669101e16fc882c343049d440e86b8adb15622af408084b31f5d4406344867d16a543fe2f79068a1fb175479750fba1ea287c51a90f9820243de1cd8486a1eb1a1c3448b4ca1e704a408450f1835a1562877c6e110823c12876c6910aed43ae34381bf0ad21fbe3f782c2a1d30cc435b50e78a621a1c40750e585060c8a865c34321953ede100832f1f6d435e09e827721ad1bf63b786fd01d5438e0888f8901be0c8a870c65d0cce2ce286fc2770bbd424e8498484a1bb1fa47de84cca1b709cc4ff50d982023eba86bc82d099616fc76250d5889e112c58d50d382021a247d750d187ca10a2867cf0b06294336096810ea1970f9426681770e1e1f52864c2051059431e0f681cea18b18fc32390c39eb21b12860c2830569412e224904aa17f06b42fe855ea17b0d347e250bb8bf60e3285cc44908d942de1068320a16b0fa427b84e2a1670a0c32c50b1861201d2827c08701593f161068f2e9f4f0fa482746df8dbe3e9c7e290af8d16181c36150ad8bfe028c20d50ab8cde203a7c2cf85090942a67fd8544a14f0e4c24150a586fa17ac335844908da1ebc3d48ffb0f661514241857f072615d2851c1ff049d3e9e7d38fc4a143062c0d7509f89ea42760a58ed4a1370fa4279814b09c53e9e2898fa6a1330e4c2be509786d20e9284ac46d07fe1e3c3d750598cca17a43e88ffb0a8e064c1584fa78dbe3e9c28c87fd14fe29d422784fb20b1424e3dd8802a11b197c22784b314b5420e303868b079241de1eb8574a0bf07bc2da5059866a0f941a68a4d040a04f47e384d10d661f443ea8809100218e47764fa78a2a3f12763c15501912a360f781c88dbf416476386df00e22a34285850f14ea2a5422a84bd1f021a342e99076951b2a3476386df1f4e29d41cd8a9300da02ac6d283c920bd3e9e549908d1f4d416653f8a8d0a0a41648418a74a11b1b7c25e8ec700e201b434680ab08b2417e1e58daf0d3a36d282cc6df097a2a4c2828a8d1d8e01c403686cd152a1a3405584590d8e41641e5905ea0ef12a480a84e4a09b0dfc3b88056a09712cc2414ec79d8e3f12823c34104ea1aec406883a9d8f2a3428a908d14e93b16370880294b70df482346df94b61b7c546904b14ea142c5468a5b0dbe421c8258a7515260eac1cd8ec70d3a41dc762504ba09641342878a94a09b41347c0504b95263e9c54982f31f021a342e986c7209641661a68a4d040a197419a86790a620f9409e90590e121ce43ca881b02f6094c21680f70726158c25384b10d49424606e908f82560422846c4fb0a26420c53f508b83f616ba844c20d064d421e0fd85b2a10b1f843e75083a0fe29a2840c3e50fe23ee4216507f87360f9476e9073a0de1f4236fca931f4e2a3452d907314ea0e6c2898a7f089e2a4c83b8a8d0a2629fc1f284fb0dbe10b421787950a5a3dcc27384c8a0fb113c2598edd20f7120c83cc7b70f9d41de09984c08e8f1d1c374507389f614542888a9520e629fa83ac3490d7541ce54683e506923afc41d8f731dba29a2838d069099941b61a0876b2069418604280ac9f87160c766c5eb1f853a8e350869d1d453a7e7668e9ea08f13a48238f989d3706b41594a5b9d36296c83080690a0a142c2878a7f14ea2a5422a84bf1f02174c26e852b09e61112830ca5b00de3a6c2d98a9300d2418274dca5b00de2a4c2d9906d1f4e2a3453a839b0cf213ec2898e9b14fe1a7422783e509061ee4837c799085941b628a8fa6a0d70cd41ad50699e7a1ada833c5f10d6d419627c852ca0c7040c38286daa0c302ac6bc905f8d3e36d282ec0851f0d40c604280a89f4709d418d4d6f8a8a11b43d887e494b735bc52d84fb0a0a142c2878a7f14ea2a547c0868d0ba640c252dcd6f20b62a342178a5b152a2a4c36f905d14ea0eac7d1505d951a35bc2178a9314b62a5436f8f810d1a174c53490311e8629fa82dc0c1015541667748335069a2934102813d1dbe1acc18b503188aa1374272852120613d0e1f28f431db9415e3cc87d08dbf19e429885150a2629d453f839b089e10ac3cb87b71ec2120c34e86dea0ab3dcc2654ecd8d3e3b32829c44f09da41461f084c894b70d2475f883f0f3219fc3cd842b07b60f941ee839b14fe296c53a851108aa413e27984dc9cb3174c3614d6f9ade3f143468e5909f61b0c826c5d30a0a412e53f845509ea1372824c1f1036d410e0fc85aea083112c817c3e50991396672c8a929e67099413080749cb335bc7e28a8d0a2a3ccc2d58a870b0636d4056801f010a39640848e2102c63832799ca691f8a35bc34685150d8e0d3452683350d86173c2e985c50cba2a3433c86a70a62412c79986450ce227b419682751dce1d94407844b14fe137427384f3205e4102799c55706ee3ccc22c9043096229fc22584eb07ca4122825cfc51ade1a3428a86c30d8e0d3452685cf0ba6171432e86a70b6601ac0fa80ab1b5635e4350904b0ce227b41968d86a09736bc2af83771e663694210904314fe112c27590499dba411e23690458f5a1f3a821c45509ca) (ReplayFast.packedGroup 6 0x20e28dac2810cb146ce1008312a363193c15951af8a2212928d6c1ad0bfa090a8d5c0f306160ac28d4c28701e20ad281cc377207143c62fe90f0a34f0a640cc441f821a105e07080df0cb1104e20f85cb082d102620984090bb946961478211064d468e07582f70e031d7438051a1805a02d436d440b8a9a102c1c5456d8ada0e9a8bdd17b0dcd467e2e685db0835184e30c86130bb9467602a8053009e1bcc25b519b855203d28ccc5f50b61465e2908626a32b19c42af46cb8c0e1b2a8c9c3cb075546462e285d30835463e2c08b4ea31b1a3c363440f8b96176c12142ef880e103c2ee42e785de193c173518b803a01d28b3c7d30ffd02f605e9166a31315541c6518781c619628c2c0c10151460e0fa802501b20abc8c0c5530365001e075800701250b6616c82cf0cb145fe38f86f5012545f606780eca2f71bec0765179833a45de0e087250e3545d63918700a2e70afc0c081c0a2e301f405e80a8a2df195432582eca2db07c40d9516b83e606c27cdc03b1f3545a62aa8390a2cf01f4052516589f242b2411c7bb1045458e77e8ee6a2c309dc77f515f817234ea6e3c02f006600c46e34cfb805e00cc67d515d993231242b18caca2b70b4c087459f8dd21f642cf5159889e11245945157a2ae28fc3378b3ca2af19843318a18a2ab06040cc5153847606c288acbe1053630e2006c4f500190b1e0df881c801b00341639114904f1d2c14f42c7801a144c28a84e7069a0b1c144907f104e42dc51387eb138e20ac1cc50e784e6439a8a8c7930f15209e5a082890d1e0d4489f87fd104e2d7c0dc8f578d0a3d5a881c6672205453e144834b0645452e1a6914aa29b112488750678cce419a89fc28906a244f489f514b86460c9432785d50d8945262f59122a28f1bdc37f514587c210123d0c137064d025e05a84370f42025a8a1c0dd0215450613982c4a27f1a3c1a886c4a27b1754194513b840a3b6a89cc28906960c82895c3d70b693dc60cb866d0a8d1d1e139880e801b1d1c00684e722550036261800d06960a242738323026e3dc289bc6350d7544461968ee6a0ff0d2c4b0c2ff06b51d1e83f91370dc220cc3ea880109ce13e487091390e8e1adc81a91108e8f44e4197913912c21b343ea870f0fa21e6439e895912aa1d1a4b0c7d50e1e1f443cc873d12ba25843a38adca2732b743668adaa26f130c0068289069642dc37088330fa21cf4273832106ba0d6c0fe825505fe44dc1cc9134a26f276c1a4824ea26b28f43668a3aa19715fc2a3507fa0fe0af426190caa2670a2c0e55131867a081477651278b761ada3a3c33d0e8d41fe893907e8e8f081409e83e521a23c24216824f02f6094c05c83b303ae097c08b8746a25f09d4896c13d063141fe27386df069e44ac37088330faa20043fe851506b60bfc87084f920fe1adc2dd85ef15460cf476d512b9ee204f48208ab0a0ff44ac1968ab115aa41fc55e512b942a28d483f8a1ea253065c14e51278dbe430e1a882890d1e430a892c44b0995448e1be8548a24306b415c50fb87ca10b2006c00d222a432c00690fb0dbe2b1c19c90af16be14c40df820509f22bf42f7910aa22f1d5431e510b87ba094c880c6e30b8543ee00690cb222a1b7c1a6834321f61b2c3468b4121c63e2a87dc5d5064a41846ca4e9b8ce23a6a874c35306b5435e8158326801b1b7c00691010d9a13e488b4f3f90763dcc817400d89ce1b7c00690fb001a2dec36f87f109ce2cec22584f916263e641f087cf0f6e443c79f8b54a00719c42ab4f598b7a13221ccc6690be243a2006d0cb0dbe3d64857911f07321a3400683350d8d003685784e700193d6686588b9869a22d636386c90c9e3d621ccc4e721c2435486b8abd15b62ac4259910b1f3213e4551400da23e4384006844b15620f9409e90dc801b435c45c88b515aa2ac40df83e520821f443e78f430e7a1e643e990e704a60944216856904f209ec10381ff01760e640f290030019447e343867d16e943f61a690fd0d91442e3e787d50f6e200486c910aa23b0814127511b8fa615a288cd0e7107a3c12865c2c72196146288bcb1121df43bc7cc50cb858e432c88acb670d9a2d92865c2c70dbe432c27383e521f63c1441d8f732082133409e8ab0a1f72b7459d866708961fc486b50cb858e139c36f84f907ca3cfe87087f108f2445c4ae896116f62cec58990cb089641042f78a3d0fa21f3c3ea86e104e60bd439e87990ea21c3c41990e7101e1adc29785bf0a6614d41988b7113b617f410690fb06ba091419a911501220b0c162813902763cfc0dd80f90daa10d421886daa22b445438890d10f0610b41d9839ca22f3c1441d8f73208244063668b38a1970a0c1498b3b162641042f787d10faa1b8439e87990e1e20cc35b9101066a432c09b8327085a07f42ea839304a606e40df8b770d2215f2865c96112ba0c3c19a91150e261c5486590d10eda10b40bd811701720ecc19986eb03fe06ec1295115866a432c868817b022e444e05c817ca22317bc58951019e5e0d740fe90fb84aa44123f8c6830cfa2dea163c51509ce1b7c87d8b4102021a241638ac7067209dc592866708923bfc197832d138e289c5b284b3090a1ed43de87ab101a1d54238852f058a03a45ac82f3035a0ac2163c68902020d343fe8b5f073644042b587f10fe61eec3aa84870c76))) (q (q (ReplayFast.packedGroup 6 0xf0c3b950b98cce42e2836c68922993a8e283906c94b719ac52d4e9f9d463a7a40fc1e9103d4b1613b92c4a52f181c94b528785fe4a1a119c11f046545560ea9154a3fb17e48fe51a783be469a006c4fb00190d9e2998366a5970f3c26052af825a4aba933c1f524cd4a7e0fa929e88170f54205456d879615b28c0c1f5230149160f99244a49704a492552c983f6499291fc3d1247d498e0f79262a48f0f3c923519b825e466a8e5c5f52395454e0f89152a2bf02ec8af515b8256456a8f6c50f1e0920463478810878b0f148f652c7879e480a365c68b0d9542fe33890bea04f0f1c8135033830e40ca793c0391e4d4b16100833b06254a5e34591e69af305ac6bc4287850e4a5a7e0cf6d1f82050c19340ed824203b2868c50521a14b0e33881ad0fea478c107820b00560a1c07882b8a58349542ba52bf869a205295ecef70d754aee14082ff1d354ae6349857ca56f0d2428786bb107e1cf43cc82530b8210b27e6c1f71f994ad60f881aea5670f5430f92b183f216d2957c49502194ab6406874f05854aae1df80bb0db54aa61e984c0a54f0f1c1d552a59f9616ca933c3d124cd400e0d790030361066e0c0819aa547012401581c702114a860609030a2d30f448b4529f8aaa06ca8c5c43b0886462c1c4477383ce049c375437f8bf21892002c0330ee61bac002837e8e8b01440be425f84be1d1438b5271818a49c2781c1f91e054a76046808b0bb94a6e06381f90c3e09ba94cc40d24a94a5e142802aa52b03d40b05293818e09ba948c5ef07c213b41ff4fd584ee0b2c7ea83128efb1df41bf528f8d1a3ffa859c6ab21654a362e087990fa6109c30585669e434224790928b828e050c7b44089817e022285cc4ef21714a261ee83fea50f0a0415944a58a7614e4329864b094a4a161e383a6a507142c2828b44a50318c42e1527f8a621fea93ec289069642da85dd0bb083549ee22a851709b9123e17f848ea4f3180c2ba48398736160c41c52779e5a48d432c52759f6a49ce3e284b8a4e31034052518781ca461a937c3c900e949b63c48056a4d71a7425c526981ba0562929c07924a509261ea85fd0c3216d2120c2410b9a0922933c5550b611df63be84b6a4cb04cc18652638ae20732930c3c70749497e1e8838ca4bb04cc92dc3d7098149661e583a4a4af04ac23c810ea4ab0da41e28388a4a702d41fc8094a4a301e404a524f83f601d2926c68f0d89492e06a810a8e03004400c80748557003c00b807485470aac1518658800f3f8400340ef823e0a5c78e870101dd49261b5838aa48f10441c45245854606ca921c1fb0b610a9607a82a5055a1962041c11d22f9020604080830bb94906248923ca47f15541c5518987a246228f4c1e923d145ee017917aa47b04b48a14407818a101c04180a48467033c14c80ea845308a42dd82328577154c15d523b825a1244085523980820edc2b186e90e52070291bc029004a0e3403880f49fdf033c090846701db03b47f784b6a46b1264070810aa46703747a2523183aa06040ce455983f607cc2ac5097878a425a781c0c71e0548be01983bb1f6948b623f8bf6a4571f7c3f55229810a3da2616c37d19292f56023804922dd2f4e5e98c2d18ba0a6c5ea52278c1e3072909cbd10242307a595c585165528be29c8a2f24260df4588921d8b022c32517c58b0b062c2c1be8b32945b14dc29c8a2d146216145175005a43a32541dc8ca4985330a48028c38a2ab0a6c8aa5225824a04745ee5223807200d412352218162487e03c8092a31f14dc29e916c993b14dc29c8b53231e2d225eccc9d146d2f4e90f8bd9052a2f4a90fc297053230c2614c1e103b630a290ec3c1077a32327ebc1811fad2e4e05880b91725486e37586e70dea001e37d8006a4330aa4630521780822eaa90ad21518b2075c626521583ca076c61d51ff879247fa909c5370a722ce4908cb2f0b022cd2572caeb15ce160c5724c9d8b0228ea630c5370a7a32725c4cc6118be0fe45c4520f816e4042906c043007e2fb2905c64b0ca614e429d83a709554826904869d0d3e318a904cc670d4232b2903c5c1099d35be2f5837d1add481660c8469183d480e29b853b071948063ec86e8a3ff14e429d848d075147f613181fb0c4547ee2c091f998722f8414c8c66995732943088c58993b07cc0d94bf5993a32ac23f8bf4a3ef07ac0e551f58faa200418a41458292051401550f18ce243c27d6c3cb1f591bb637684b6a3e71ba43ae8f1ca3e30aec8f485fd0aad47be1e484c09f5b07bc7d651ed86d20e323bec77d0f89128e24d84a30cb147ae0f681cc9e7304a479c51e9830e06ba147c28f04220c828f3c57d151a15d28f2c55f03ea155a8f1c5fb070e157a8f0c5ff048d477e06180c7083147760a584f71da9476e1f484f309c13dbe32b8f6e904b176c10882131049476622784d09c17040470551d786fa46fa87fc1f3036d432e31481932195400682984ed21fd18ae7e586298c5617143144ed38bee4002269c65709a613647698328a3ab182c21351d3869a1b128e8c12b021d3dbe27283ef1edd3fa63758fe881b7144406d51cf8a223e9a8e6c28701b20ae28e5c5a10c0618828e4c6051f01471e34e846ca38b145485751c390121ffa8e0cffb0fa146fe2a283ff0f221f928dec5130d8546ee0fa81b6a3730f441c851b78736) (ReplayFast.packedGroup 6 0x188aa08c3dd0ff54fae19793eb20cd503e9da87d0a81b04f42758edb0ed22004370883528171adc2dc9306a813175412254079df20c5aa02c5f50aad4b9e97292e709b94ea613893a8a80717e41225401851e072a9ffc14b229d47ce0f191f2a5c713dc97153fd873641f2785c13d1e160f8a9fdc0f3056144b677c912ca7f305740b0807f029d4fde32185371e4e0aca9facf3b0fa14fce100833d04b6093a89dc68f069e3ffa1f1c33d22750f7e0a5908884fb0f8c1ef827ca7e3176c1f683ef244600aa9f1c5d327c54fbe345827ea7db145c8e453eb9f223f2272cc4df09c2193472c53e984ee4f3e8368449279e1ed29f3c739049d4f9677493ab1dbd4f8e22a851709c94d7693d85d327a14b062ed84e2a1af00e401b82b884ff180c13f50858d22435a7bcc531037e3de281dd0851f311e86225882f1052203c3e582710f424c7238dc78f1ff614bc2f5935d207509fe2d092c10aad09f613f827d0daa1c6c0cc53e1a3720e441e68620a7bf140c82053cf9dd24f3a9eec6931ff94f6e32284ae88af12a42538457074d4f66051815ea7af4a740a753d5829643929e9c68d0a2e1b1a9e8c5171f014f3e9d5880ca79b142c6d7532da65a093a790c283041a3c843fa81a31f814f2e074813702b94f2609e931c890712cc24143a38746479a9e3d34f08390c0e14080f306060ad29e2c6070ae94f0e1e783909df73bec94453c18482055c1584a5b8896296a9dfc45d21694d7e224935e89070e6c241510d889244329dec43b0bee13cc9ddc3e908354ee60a5815ea2cb0fa48b253b78a624ed61f28808a0571a5481553b3a4aa155a9d8c4ef09d62c029a3c41b268e10729d7c5d70cb14e7613b866727394eb61438658a6cf199c2249366a75716fc31c8312a73b11249ce53a981ee06e417853a789fa406a9d2c5430701056e01a803702b544962759124a60f13ac98353a385060c9a9d0c37d251149d61dd9274a7030df49c0539f87ba202238fc71f0dea487a9cec6891dfd4e6e024804b0af9458633e9160a73313ac9c95397a5862c429cac5311e754e4e2829040a6a3112c9a8440387c2100a9c8c18703954e3e2fe855a86d7181c345836aa71b13d40a580daa717033c0755389805e00cc23a5387827a4c9297fc6850a620f9427e839b25fe1bc29b3c53126cd4e162199288a7073d842b4538188ea4514074809102b14dfe18180f3020a04d29bec46d0f62200a9bdc7e10ddd4de61f885dca6ef14c44045375903e0ac29b9c4550cb145162749144a6e319c485f90f1035a448474d855907a2090404f8f2aa6df133c2e08316a2131124884536d80e201bc2da536b8eca133c9b4c5bd101d4d9e342880e86d742fc1b592c3041649548f351e189f2028c9a991e0a6cb15fc87852e1850a4b829b1c44b040a179498e932f0c6218e49ab53618c0e1a2c2bb535f896611c29aec1fd10114d6e06b80f4a6b3402412753578f9e1f5440788010b7e0c6a9aac3cf07114c76274931ca1030e6c8408f4686d74b0c1b5535381e64c9a9a8c3e5099d4cbe27483e1265d47862ff85d52322478491181a71e214b8610592e0a69f172c2ed824686d714dc2fe90bf06d64d129a6d17102bd4c0e981814ea69700e401a8240a693053c06b8160a6870db49a1510d8cf644329a3c43907194d1685f90f126870f441c45341804e053a99fd187029d44863389120a67b09040a882b0a67718e440447438bee1d0a3a3c67d0e8d4ce62308774a66f1a447fe533587ba1012999c0c301494cc615882b503e219c40d8532f9ea24c72996cf730e714cae2f98808a653343c0b58d869af334f46bc8d0ca64f13e40518160a64b112c282932387ca1342990c5051f313dbe4128f6f064d4ab62988687037e4ab298ec44b26394c7e7fd878f20754c761f084ce86d70dac2ee531b8ba6105298cc36b071d4c5e0b080c31dad4c561b58388a62704c407a43a380960e8c015531183da072a83bc4c123de41da987cf51099d4c36096810aa5bb4b7426e530b8b0a2db2984c08d00fe106a983c44b099d0dce1b9845ea60b2da427e8b56a3cb47942d985568bcf179c117456b873642042b553038046117a980c44b10190ca64128f6f06514bfe3dd8486a5fb1f4c2b552fb84ce4be62fc8626a5ef081413b81bf0586093497ac73d0ea546c631f91b0a5e71b343678b38a5e30ce45364087a0c202b40438326a5df456c087812905694bb633b868314d54bae2f486650a8d4ba627a92e5028a137c270845d25cf0fbc01552e588b60fb426e52e387d2028c2ff841c86e300a41b89296a5c3068c0c852df8a7223c47b452dd8ca617728cfc283211140e621d80a3233e104c81c87f49e2310f4788440f8562103c120815109c54b6e1f29101a202093a966c5f9041a090a72dc1bf1cb64b3296cc1fb0b694b5e0ff8ece8fdf06fc3f792d58b0615a28e7c455239d45b62ff91e122da0912838c3e109da41c2969c5c50c7e1b12968c73510693f3e2208fcea59f1a1c0df87ef259b16042b450998f321cf412782530c2206e484c842aa36709d419591b2a54b0bcc1ac4b2b8b162caa07dc03f01f548e60fc92a4a1af1aac86b518b8076462a3bec3bb0ef9468e0ed9238854b04bc152514d823e468a840c505210141f633d907ca21f1a24887502b8d5640aa816c04b20593b8e2f28ee28ee7)) (q (ReplayFast.packedGroup 6 0x13ac36886b527822444a4e93cf8a1625da88bc513222d4f0636684d70f7613ac35a86d1145628f48e7945d144613ec4bb51179f4a19347d347bb89ae139c27586d10d6a1eec48894af09f6144c19c89771682181421d85f70c4e09547c9c20526b23e724bbc3390cc219f49f44911a39e525428a90af067208147ce876116bd1eee33086cd0cfa09dc18782bd0f76473ca3c84fb277e2d5419c93ce8f772d9c49489270876520c296835326363f2c1ae44d789ae244422486610cfa1eec4bb86050876517497d8513292e513c4ba497789f21eec48884790da2135c22486610cfa513ca4b8977144e144c99394710262149a3ddc4f909ae244423c86cd061e0af43688a3d087614b498d84c1026643a226bc91108f20c3c27c87bb295e135c27d8513296e1b443308f93289e4f02653cca7219a2fc2401d11705891eee27c891108f20c3c15e88030f764efe21d852d2636520c26047bb88f2112436884f90cc21b3433e8277061e0af43dd8b6690073e4c48847bba77e04045f888030f7651e427d910e9f271124330867d292d244648886cd1f26288c330867d296a52727c9c6610cfa1b448e78f93292a4e1c5134f93a39e1984366867d296a28aa488c6610d9a19f418784f91f261b4448894af09f6144ca1394b78c0a10ec2fb92fb1da6189c29683d724ba130409893f902ba00940719330a84f509c5a0491184ee24444898b552896270419b9207840a17c419794509f2713e41f98661239e481c34694950a2a1b0c36385290a4e17142ea8335087212fc36894b708963e4ca27c5f1289d52de2ea85c507e619f48b0832f292e3e4a903d1cf09f21b343689207089624a44938b67087617dca25809d13960cbc0568d84a40f1b4427c86610d9a481ca2e85290a4e52e44b1895f087a10e425f82f300ea0d6c1b0833504c252dc8b052078da2473c33086cd0cfa0c3c26b8339240e45844948b67065e512c4e554b989f25174294852712c6257c21e8439097e01d418483611d260984a5bc32f13b552d62259496a967144c7d3549d8cfa09dc50d8513215e3e9ca2e8a1d088e527450f53c18892198433e82771236271c83692c30f6a4f045ac54b18a4e51c4a37806300d204c41b08161056208ec76b54af8a5251c4a37945d087a01bc9a994ad84de0d82a55c52928e2528603894a0a95310eca53c60525f552960f88360a14f1a2c85793c509f6429a18dc3390635528e2d0855a9df70f7477d54a180d21112a4fc1bf1ec64b529bcc6a7252e15f40148021031a4de27c9c91b12322bf44e38f331f254d9613b8b5f16b2271c513936522cd52762c29166a9370ffca4cc42f0a55525e19c92069f3b09dc7ce54958a2a4722a49c20506254e1e2259386a923009c9fc539f8bde4e7aa47c52f0bd652222acc5590619523630192faa917174c20e5489840a2022a43c65f04ee0bd40cb91b306565116a228764a63717dc21d83d7079e4c6c769548580ea0c3404f81ad04813cfea3f85031e7d4ece30193b28a8f197c2f58546a9070c2c874548186163f3aa24cee9289142a63ff869d215151fe28186baa8fb142435d547ba5f6188c2d28fcea8f313d4a3790e8a8ef018c0799316a8df51c40998526a8db144427a946f28d951d62e585d30c4551ce0358069061951c629392a90a5108f611a823d0bb91b96372822ea8df031c294546da39e144427a85270a5212f4222546b8afe18a2a34c35306b1519e7988360a8cb035c9895463887618a2a30c6030af1459e29891670ad1517e2d186910c060e842ba545d89f2516e21d8528a6fb14bc1be937ca8b30e4c213545781e604d2a2ac25b2145027604e83eb083512a634884a8a88304a4086514185ea45029f1d3e327a148ae0c980e90561470e1029450a043141c83a4f15837e14c47bc91c304aa408478a4fc3a5aa48ac7e151c78cc2471a86cc67d0966140486c4ed58442093a0adc14b02b63b54a20815f002e01648cf80a4a883052c0ad815d1daa0064a20536b8296056c0af8ed500b20292903c277027a50949b59206a897099c7cb85d52895514e2fc8622a8a33e44189544f865e3edc7c8cf910d6d504e3019412a70f50949c3544d8a02509aa25c5f904ce188c97d83d5087e0d82a24c1370fd14f06297880c881f4f0420753bf82223e249df544784164a7aa22c74b0539510e8d48110a6bf19849af544180b603d2a1fc343285714c4a15543d8296452aa1dc1f71e5550e6034826e887f0c2c1848fcb00ea10fc31353b38bea16849d94827904e20ba192c14b25820c928fec1f31eb647f2a1bc1bf0eca1d4416153b3a76615e29fec3e527f93d664178829101e1f2c7ac52fda5fa1ee2a1ac67d037e15a434f82c2a8673ba4415912706253f963f48fe50ad150c62fa8620858f07fc16354138bea504aa17c137216950b61029410a85706fc8855207a40e0c6aa14c20126570f749954fc38cc23f0a7b1cf6304a5509e19c8277089604f4a1284d11dfb17042de8efd1dd9509619c8277027a4d5aa11c33d1dcd4a962f0825b1ee240368068ece8fc7095495242a1832e3dc43f182a0a84315fc17986a4a83f1f3c264541d88e2411426451238bd6448c76681930afe3d6c31151c786fa471c766541ba8221f72a0ccf2705cd505e77c87dca82b0a0417f82e8a6d304f489893570eca4da426854138b42) (ReplayFast.packedGroup 6 0x2b0c24287b90f322ae2543c5d51be21b0479786050ce225845434df18ce2181431f90fd0d8e0d3c543c6d1150d2ae655c8ca7873643ea595c4f9014617fc1f34ad995862b3c56bc60523792b36322863f0a264fa48de4abb950a29ec9fe8a70955f0dac8368ab8890711242414a87959e0dac5434aa1a0ae434227fc4ff257a404a525c34d218927f6545836b15a526665968b390b062cca40ccb2b2421121624293ee8aaf347482d8f651c0a18446f84485a4022a8456685f5090a139c5578667221e2aec2248ca715b22b5c33d84b32276292c83687b50f663dcc3d5881913324d7c236863f0c9e03a41bb85570afe169c35282f305ea3c944fe52018a162aec887d49515b2329e3668ad695432abc56b86cd15b2525489d8abb14961124550850b221d2a8624284e7155e1ee43da8ffb0f56471c27c8aa0958b20a476c90749333181424284e7155e52548de8abb158a11248174485955e2b5c36886cd15aa2b64a4a913b1576292c224867b0966040465389990a161212653cad70d9a2b643688ad5155e13bc2758aa1222e2b124ccc7b50f562b5c3688ad50d9a2b6489d8a4b292a2aec0808aaf09661124333935f08da03a41bb8999159a329c3688ad50bea1ecc40c87b5155e1b3456c9495157612cc33d84490cce20349fb827113fa19c415a94210aad2666557866715ae1b3456c86d115aa525455d84b308921ed43d5846d06ee1ee47fd86050a5e17a48e38aa1087617dc97d841513320f6c79d421d843a10122ced2010b3951e67cc91c1229151a61e483a8a86f099c7cb540384ce500a7ecc5f91fb14cfe94e933ea85702140a7524f87aa493a84ac5290a4e10bc2589094a7ef09cc337880ca7df2b5c3688ad4a78307ac0c681c8a0b3112427586cd14a212cc32e867b20360f943e887cf20fa3fec3d687b70fc20e6c9af8a4b01d2429c2bf85a10d4a292417992eb20b20a644ef4fd783aa3f5a9d2c4b108d2526a794cf290ad14e7622784fd205d4de61dd83bf25213fae7f592208f7717dc3dd5365819a45ea8fec3e11011098e13191fca48b19549fb518b877a4e923a1c6a90e854586340947ca29319ac8a44ecd8cd63b327b8c5ed1ee142a61eb9086a01f062c9224f4f8bda3dc40cb900e990f17dc3114a258b062dc24e2c37d217126de13b94371f3925de28985c50b9624468de864d09b921861028f4f1f390e1628a8f8086d724441c2836b09ea144c293935d28de51c40318069026221844bac36104ce3b5a430c51309ea4d74a55436b870a19841b5949510c227144ba833912ee13bc9ce944f136d25de1c2836b292a21844bb897590c20dac1c286610cfa09dc2db897509f60cd47c649c590c20e141b594950cc209dc7d4833512ea25dc27785ef238525de4888aef0a1625da4bac661089613ac8b04861870a0daca4a8605122219f413b86b5065a0cbc51293c112ea26944308863136e0cdc10284491ae6270c2fa867116b2095464393ef1389321e9b381bf0e7609325acc3610c4e0c24a404a25865a0e141b58605292a244418782bd0bf2099c97d862306c2110422181fb2782289429c868b215e4de49cd851d074a3caca484a2585e60dac1c2860504ce17e431181fb25f611047d48335292a198433e85b116b2286c512853110052d66220830b231642fa1b5c6d11222198433e8277080e42a42f78337040a5144196832f190e085ca15867d0cc2244436883852152101c3538277057a4f0448d89191682289c2248d7316b20dac9b2542b8cfa198448886d1070a42a42f7868d0a2a1b1c8578335270e50ac5af50a9a70e2bf2643d387138d101e27584ef15f90e1618782bd06a60ce41c286b5040a3e743b3873d049e09541ae43858d9a0af41878385067251a41a98fa909ea2444330867d28f217bc20390a9190e0cbc87489c105e6200a203c2bd061e0d4c7d484f504ee14447f180db0a4e14a42038137097a110c1ae826b290a1adc4148ef906720c52a42c30f065e43a40b088751e5542a613b9451273a42a2a3cd44f13550e16330867d270e1b3448893b128d2198413b830f057a2c0449489270bde0cdc1029451065a0cbc51589cb070a17e41338b5d0a5e506c89154698da2244433086cd0cfa0c3c15e8b1309de51a45b384f5066e0d4c643835b06ba0bcca36880316a951a636686d112222c4c277895f12c6198433e8277061e0af42258d7316e20cdc8b0832d065e28f41c289daa8570814a15542788aa145c9e893e989ea174c26e480384ee11240808802a3573ee43b44977922225dc57750a9840227026b9c6610a5e4df41be85eb21510e160d691ab268a42fc1c28f3328d20c24a42491189ae35cc48886050bee10ec3138255067208149ac91108b6f112c2758f590d6e16dc2dc880f0f9e3b72488c4f90da2135c1968d7305ea198433e938712224fa427d89770a26509a9f4c52728de14a4a38905b025a35e29ebcee91f394f3e27c80a30bfe4c9c0af80d727ad4f1634593c49ae70ce49e782bd061e0d4c7d484f9087614b498d85f7013a4f0426b82f527d2473c26080ad026635ca9f4c6cd04ee272c88894870ece1d945ae87d30ea2472ca1a8b62a79f4f0436884d7065a1b345b391cf279e2d529e0c6610cfa4e1a8c8cb5d23962d8a1f3c43b0836104c8c883e724be3b4a3ddc43b0c4d135e33084d70f76)))) (q (q (q (ReplayFast.packedGroup 6 0x25660808f0e909b2a84990435784fa0d5c575884d159a2c9a4aac0c70889213659c84ed07c210cc28282030bd214bc32390d10f2a3dcc7748edf099a21340fe8137064e2aca207c50120a50d5e1ab827d081e13bc5668afe881f09f42078357040617a44aa8aff08660f741be92890f1a1e2c3c087931d9a15fc2c08b61215e4f1427d945892ab2b3413e440f86ae09f45668b6486af080c2f4827d0526196c22584eb06ae25544ac8b1106fa4e643e887cf0dc23fec3c787ad106645247669291228a11d423686b70786078405a8121044e486a1abc203273217a429787d10dc23fec3c7840f07ca1bc40ff8205135242f4552427d840614bc5bd8b3d0bc209f456f8b4b16d20d5c58a83e112d204dc8cf89dd21ca4e8c19a81fd04b644021abc27d15be191c31f8df105fe0d2c93e9415229e44e41ab84f903d64dd42e685db04de054421e841a9be32a5c13e8adf06862dec59e8b4b16d225ac4b3836313ba07fc12d87e0969709f456f896b12ce427a13ec203167a09f458a837d09de2dec2f0852f0866081477d4b49827a25a698e87d11ff61e3c207427d84fa0cbc4ee830f12d6259c321864107463c9213ec20316f625ac4b4896712ca2cf4149865b067a0814a068b691692277413e83a3162909f62f0852f09de2b6435b94510b1e20c47fd880904fa45225a4c65b16f60cf459e8205281a2da410185e10c8a2d2458a84ef06fa1adca28944f106220bc31d8a971ff61eb423a82ff245645225a4cb7b04b6081419e90b5026e4d647e44b198e7a093a56cc4ef1d9a3fe435b4aaf88964e02207c37d1d9a182c94843df89f214a2101c2030ce20f7c5ad840f16de1b3c5668b72881f080c33883df16b624dc49c909f081d2a26774882b224e0c5a207c40f04ce17e43388203126e24e432286430c8218fc5ac893f86c20a8c7ad440f840619c45688b2f081e0f7c5ad86470c8a18fc4e8832f127e419c27384ef160e2b342fb843b239e42d41f383530a5a0544543c2ff247a29c69ba82ec927f0cbc1008335106220a477c8fc9275604dc85a932b160d103e10186710c7e3ffc5b983df16b60d7413389d10692103c9ea8ad0881f0cbc7b28d7c87bf19c41018b2f089613ac1ef8b73081e25845448347868e1dbe3418f3e881f19c410183df16e62cbc275833508964f7c79f87d50c6a1a0c4008a89069644c456843df8ce2080c597863f07be2dbc7d284fb20361f544008fff22760d34544910715a10f7e1f293990a0a1f447a1873d0f321f4c3058611085a0e4c1ef851516923d1c5b586070ffa15f48e9833503723d7c56843df8d8e43f419a911d15a1080e101867107be1b3459843df840619c41ef8a650c7e1b445968fff0c0a3e94a4a8335069a46f427d8b19155a2c84080813d04ee081478743df840619c436886cd165a44ec59843a389ee028c8b292e3079a058415780f31e660902101c6cd04050d8e2ff8362873f1914321864123c24d4c99393cf055e459420782611e21080e31f867104061dbc36883df16e2180c4a0893d0c8e0e8c797828f0646084c4b0835b0286479c1ae830b00560e7c7e543a38ce20f7c3b78941127a427c33883df0da22dc41d1826713a607fc12a83350fc22d7249dc61b0bb91f869969398874718fc338820307be1dbc1a58a8b0cfa1b445b88603128224f432d86470c8a190c3208361213e2d6417982a306120c2c5ae85cd0bee3f3c9d18b090c5204dc0a18147263a15fc08487cf0f6e1f8486c86a5169612c41d184ab1f5a06423d0c7d10f3243ea3b7c6710da20f7c5b889fd15a60bfc3b78b5d12c20d843388205066a191412a826704da274c19784f50156093c6c2873909de3ba4584942f1f911dbe338820307be2b4c4fe86d116e20bfc30193990fa21f543cc880106b604f419a8fc913a64344241c42f25f50f7e10186710cb618fc30387fd215e46f419a834d069e13ec28a83df06d6081453d8a7107ca406c225940d027a19ec3e893570d664cea1efc6d115b2292480d9079155d0d8e8f08f2084071b34101427ba1364daa101ca870ce22db42418df106962a2c33c8531128224ec49f893d0526196c3238e0513a60f7c8cf820d16ba04dc0a381431cfe00ac1b186d116e2512c58485ef09d6112c18787a1265e4c7435b8203040e1f3c199880f0ede09ec36c4e7fa5c2068c78990c7267938162418df106962a1c3388e7f16ba381478990c706c139fe54386710906250449e909e9c0b07fc2f88a870ce22db42418df106962a2c0df86790a620cd432d844b1c0a4e8c2e685d50da22dc41f28f149c0b13ac0ff85f1026e4cbc58484f920c235926f8c483150e19c4323863f1e5e3f14191828f03fa04dc6f885311c0a07443668a8b13a606fc2f883431cfe1ad474293d509f22d749978b089c0b505417f940106b307ac1ac4df1950e19c470244838ce22a1c24186cd12c227f255cc2551ebd120e543867115722a1c3388e05040a37c419a8a870ce2191436689fd05fe19e429884f506c20954127873b0e721edc80984fb0a22120c5a550139f4e137458483db0bde3b7a6f8ca870ce2196c55c8df10d9a2d72792d1e1279d37c610286cd13fa37c417f836104ce1b445b84e058d9a2db26f8c33513a62aee197940c95731b345694a878ce218fc54386c50d8646f41a6834f09f6145455d836b155e) (ReplayFast.packedGroup 6 0x41fc4ce421d8f1e0f7410e932aa24717e41339122a197170410e4ed591ae236476a8aa520fe427c52e8aff0a0e3c1276ac2030bd214bc102880907b60f9457f84f51fc6271657a834122c124fe10185e90a5e139c90084ef11b2235c57f909f154a0d04102916110122bd41ed8fe28623080c2f4827d0a5e196c322883f10763fec3c78ee910562714217843b06221adc2739201127e13bc46c88d715fe427c5528341040a20249798316927f17a42978aeb164e0f74849948915650c467b982030bd214bc35a893f15d6449c1ee8b270a06133476f813703fa0c449d18ab2927f09f4101865b0c8a190c320863f27be3b541be88d911ae2bfc84f8aa5065e24fa76ac5e90a924a240c988d911ae2bfc84f8aa5065e26a41338f5b221d271641f883b1ee620f43d6922b0d6a2714865867104fa2cac27c85f70e7a3fec10185e90a5e196c13c945d14e212c427d932d139207fc1a48ed51011432e338827d1656080c2f4852f224e26cc89b8b26938b20fc41d922b1ff6080c2f4827d0a5e196c4e28aeb224e432c59389b307c24bf60ff8ede938b20fc41d922b0d6a3dcc41e87ad1ff6080c2f4827d0cb6432c4e284f504064f7c7fd852f13922bfc8a4821b26552716294852d09f612c44e292fd265b112c89293cb08e14bf648f8aff06fa3b3423b857f01d24c5c31449c582b6144495e832f135227144df52bd954a271455f522b90563ba43988ffb040617a413e852f0cb6191435b84e7240248ac95e84ef11b2235c57f90cb213e26a4552820106820c5c76f92f3826e0f6c27152bd9ff6080c2f4827d0a5e196c47c88f715d62c9c865909f136650a4559527b86820c5a915c67104fa17dc1f380a1012240745958483040617a413c945d14e24c6c4e4892303fe08bc28c8255097e42c68588360a4372724908c5032035432e13390cb1ddd3eb62e686209dab0f6c20a83771daa152249fc9a904ce24fc8874a718906080c2f4827d0ce2196c32386450c7e17dc84d90b51f4e473c7d6827907ce4efc920815105fe29c2893c27d11ee23e432286430c8218fc84f8ab3065e26cc133893f224d480610185e904fa14bc275871b11f223dca2589b3226f07fc9da51018d062a02849c8f911ee427a73fc2052769120e241865b040609f431f8fa509f63ffc19a94950bd214bc73f909322021e7c1f28ab3133a4fd480d5101909626cc4df8f2522762632849c4830cb6080c13e863f0c0a46f47ff83350ce2424a73fc4830cb6080c13e863f0c0a46f47ff83350ce239fc849c9c90f3e424c5644e7f8cb6080c13e863f1f4a13eca4a852f09d61c6c58e8279089e44ec3cf84b114d625a4559471b89d613b457544838cb6080c13e863f0c0a46f47d284fb1cfe3ffc19a94950ce2191c38d891f09062b244088087233e3e24880510f8bf2443a38dc5f90c0a1ae430491270da621243c2901b0fa21e6427583e51e8602e438d842d076610da893c5f911f223dc887c26716b1441e80d84eb20d139fe13e863f0f3e39fa880c5f916862c9c4918a8106c6040457f93e106fa344a73fc63f04fa3ffc19a8605237a080c338865b1cfe2b2484984831391424e59385e90a5e0cbc8498aff09de0f7485ec6b71e7620c2849c32f040218142f4906d8bee10ec27c862707ce0954048822f0e5a1cdc1274483964e17e483687e50f22120c57f80a309f20f9a241c5e909de0df41ee848307fd41b62fc85e90a5e3eb457f820507ba448c81ccedf04aa4f9a73fc27d227639fa7d6c4f9207139fe13e94951f5a2c7453b8abf040a39fa7d6c65b04fa18fc1f28fa509f63ffc19a844f1f5a2acc535813d04ee1a24809d35709a13eb613e863f1f4a13ec7ff833520361f543878fad149e04040bc4fada0361f54387813d1e111e7e1a68ffe84f310ec83240d382021a24280844b0a5e296c86987b90f6a1ef43cc8f73101a1c3c86890fb264a034c13c817901720ecc1cb813b0daa1e7c21b4f258d125132790c5b10c513c56225837d09d211d2777c5f91eb6189a742c4f7082937c61ee88090ece20fc89b831286af4bf4243427d84fa1b3c1ab8b6512b6255c6f8909f15b537c613e86cf06ae2d944ad895704064bcc2978645067e08146f88b5322c220fc41d939f1dd22c442798eef026e3f241d189d89be308142f4852f0a22473c58884ef06fa3bec217880389ea14a231ec6430c820d8c792435784fa4bcc13e82030a5e17a431e850307ca0d5c80d463d840617a413e852f09d6112c28183e520361f44367880915b607f47979139066a1dbc36f4357a9121f4213ec27d0c7a0d5c5258ada86af18f4101835704fa19144018ab3296617a42978ac927320f942828f430fa2182c7fd93b51e764bac0fe899d03261fd2401ca4b04f918f66f882030bd20d5c13e852f0c8a081431e8a6b04ee52cc59393b50ece44c231ec205040617a42978e050c7e080c13e8357067a081474286451be2196ca598a811e2a09dc48f8923061e14bc33884f91e4214545a184490d12200c31e82f30dc60e7ca2a89c89e4314a4857905b0b562d842c08db49e2b248c27d86c3215e47845b089c904b6396a742c205067a37c41ab827d0c8a2ce436f82771cfe2d941f484f71f4e42d493d84fb026e25645a94e7f889613ac282882c9c0b503c9cc4df184fa2d2e1a7896092d309dc08086892125)) (q (ReplayFast.packedGroup 6 0x3b048498b629d830e7c101814d0b0615fc9088ec121262cda760c39f040617a40a685830afe484429784eb1d82180c1f2843b0c52099c4eb8f3b0fa24e4a760c39f1d0b15fc769439f829a080c2c592111676257c4b18e8513b60e7c54a836b06c62b721cfc14d2422080c2c5896312be49f417f839e9d0b48440a682030b16135c5b381ff029a080c2c59211167617a46e8c52f1c0915ee0e4830928cd13ce0368e4f23bd135e0a682030b06162c908864509ae2ddc21d84f32136459453844d78c8a42d409b9211029a080c2c5863f0afe37442ba860312be2cec2bd804903720a4c322909b15ba135c102833d152a094c17f8739073e3ba47e489da9ba30534101858b242219c43228393078a37447428b3a9d1f19ec8254e859f4e426c85a92e309f62b7409b89db067a3f2434c8765239e1edc8258b549ba319c41e28db387d217dc21d8e84900f13d47f1469b896619ec85244b5867a442a226c69f19bd034632d8203029a0344319869b1add0346101837d0ce20fcc32285eb1d9a1f943c893a11b6646e41ee8405016a3fec41087b10fba053429782930cb6190c320863f089a35bc23a84b50d423a641518ea91cde089c3ba80d101d61bfc37b8721030a024c40380771d1e3e1c6ce444d829a0a4c32d844d1ba211dc352811f01d61bec389817d1c9537460a686a108c23a641568dd09b673b041c78391004601b40548db29ea748443388645078a4c641c78391204a18fc7a98b5524f22d4295ec63d139544de069921115da053489b8aa711ba238432d863f0da22c4c102833d055e09ac13389ab065e503458084f528ee41dc7e78b2a81a718fc3039137029a4af406991bd153a0dac95b8a5681a7053495e91370406196c36890af0ffa13ec28a833525822a6c45588a9154612cc1a780d320b14b0619a84eb029a0dac425834f0dbe086c4bf52bd8c0e44dc0a6865b0c7e2a648de90af0ffa2b8c27d8515066a0d3c5708a530cf6113c13b9368a56f0d3c3fe4f5b89ce2bb47ad93b0a26f484490d9095160244dc8cf89ab15da497e10185e90a5e48ae0ff8e04a26f484490d913702962c0289bc1372436484410185e9029a14bc91587d10da22c4c10d9137135548ae908932515d9486e1a687fca4231b340a64ab983722ae2900c231016608aa8d7ca4109de290a83bc60304d651dc7e790770a59449e7cc8a5b0fa21a747fd8ecca17b17b479d50958c8a4082849c6031da509f630193370aea06e413e502189ea3d6a7d9caa3239e2af27adc14b25824e8a7a9c6450c7e46ba76ac12302fa3ecc17b42af86c20abc1ae4b2b8a22200a543c6030bf24d2ca3d4a718ce2191c322863f0bee42d48e783e704f2054454393be938b0bfc1b0448384aa1eea13ec393256d087619e8316829b120c0a6827d043a277213ec21b04f9087632d820304fa120c0a6821d138a2cf458a84ef12d6259c2f4852f213e2b7c1ee832f2179271658a8b3d16d20df42f493210a0a0c443e894791ff61e3c8919145044e277210ec483029a09f44b58967043a512c4ee421d829a120c4b58967167a080c2f4852f03fe087456f909f1c0a2da23a1cf890647040468743118a0a441a10ec1ff065e05342418b3d0cb6191419e940d16d213e485a8a71026e501c3ee414d8622053410e832322c209f421d85f70ce2191432189c507d23e9c8e784f3216a105427d930923da3afc53b8b4f20fe180c76a8742938b09f42fb8483040617a4297867109f209e4a2e901d07ce4c6c27d85190922028435d84bf0d0619fc5958efb25da26344e2901a9df7191c31f82ff05da0d840248fca9657191c31f892315022d8403a82ff038a0bb2191c3351df62cac19184eb068a25845354efb866a09f42798645239e120c84d8961277d3b562ea82150c4200a492f4b2b867e0d14564907f15010c8e19a82030bd214bc32383e50a060c8c19f8ab3133a4f7c4e2c1ff281d0c8e797832303fa04dc7a9421d829a09f43388b2a82b7028c405414d8622053413e821b15d626cc0ad8b27138a0cbc10e49c5956641fc9769020843b080c2f484ed0cb61adc41883e1291d056e10185e90a5e449c8498ab304020d242878df0829b0c4410e87670f5e1f44418814d04fa086c438886f138a427c0ad899c938b09f490d821b8ce2191432186410c7e17e4133934b06c20a8c184830b1dde3d6c7e784410c464e6c2d8415b84fa086c24182030bd2196c27a815b06fa13d418783dd127e0d0428791610d7626fc3198511212924fe1338fa906c20abe17f835282b7236446b89a902b6443a10dc4e70e3613bc46c88d715fe26a48878ed502b70d042e991611fc62bd20a6c2030bd209f4338865b029a10bc2208443072227140ad9211127d056e10185e90cb63b5435b8ed5042e080c2f4852f09ea056c55288bf06fa3b5c77d82af043639ba76ac4e709de056c55249c5842e0cbc1008f490d6e139c27788d911ae297476b82ff01e63f720a6c2030bd2196c0a686b709ce1c6c2778aff0a52056c28889c51549053610b832f029a139c38d84ef154a056c57f414d829a200c9ef893e829b080c9ef893f0a22053495e84f504f712c4296414d8c8e19140a684f504f524fe564907f23da2a0210ec3111ff6080c2f4852f127e3b541be9149043a196c101827d1ff6448c10185e90a5e47b41ee898d2912) (ReplayFast.packedGroup 6 0xd6c10d8b2904aa09ac1368335136a0f840ff8f79166e0844125861b1ffa06e488542118c06191c31f821127820e8c998857701e63c62125c20701a24844117864520422ca41f080fb06b60cd483f8a6d040617a41b08255043626d40ff8f79166e180c13583f3120223f432186410c7e4e8c2ee814704960ac407981531f963f3c29684bd20ed092e103822f0c8a408407d8361043609ac1f98671036200a41f840fb85e605340689211045e41fc536867d040e080c2f480fb0a5e196c322902104362ca44da83e104961a9479d8820849707fc59483e106860c2c48088fd06123f3c2f484b10a5613ec13d8f7904962cdc7e583550c06168c7d68f2e84f707fc27685e90a5e09ec41886b70442506c2a3427b87c20e7a125c30b120223f41848fcf0c5213b41f0834311fe23ec7bc8b370c06168c5ac84d70b9a02bc9d18137099a1f443ea878f0e7a1c3c125817b02ee4de40dd80f91fd108be90880d1029a081c48088fd01f6080c32d8ab5078a086c4da822f09ce0fd4536948321d219f417983090d4a3f3c13d43f5a42203441018207043626d41ee82010bd214bc17f896106c20cd481c422f84020cbc2f486b7096a20c412a8ffb0e6208bc2a283f5073d12d61ae8361066a0bfca28827714d90f16101921101a217a407d865b10423fec2a2881b10563ba43988207043626d419782010d6e0ff4117825506c23edc17f8a6c840f4844068814d030b1b4459d40d1830a13bc07d83c501a106160a686d1040617a4908865b040e061425a8b1312be258c56e91dd06222d9a25ac185040e4844322821b0b862a9c7ad84b48b870f1433885f70c7a0f9c27591711b09061610383c5242219c435a8185043612d4a2e85f704f240742e1863d07ce4c6c28c925f014212fc43a84d68c7b0f14908867128ba17dc13c901d07ce4c6c05085c31252146425f84d68b87086c1e286450b27408453844d79f9642c225ad211154e41fc25a4185840e053436882030bd248442978b1312be258c0c28add06c648ac4ed4207829a1b4490884d7065e081c589895f12c606144ed84c30c79081e908814d09ae0cbc18783c5043615d44d582ff12c229c41b08335040e09542c8c2050fc1135e0a6836b0da2484432d864509ae2c4c36f82ff12c20d8419a8255040a50345b390b5026e093c804831689af05341b5830f078a484410d84d728ba09e480e8a71055e146498d84bf09223f2c77d88a689af053410d836b078a03ec90888dd11c2297c17f836104d651dc7e78fcb0a5a0f5c7b28d88878b053436892110cb613e41e284d716262a9c1b58a5f09ea2584580821b066a26ac1008aba89af13d432d8203029a484407d83c50b2217a427386d10436135c5b345919d9a1f743e585e915b2164419784f52792272a2c8c4e70bd213d426b8aca8aeb0dac197898e878b13d483f83c5043613e427384b5029a080c2f480fb242214bc32d8ecd09ae1f744e581ff282112d69088a5f068612d226bc44b1d9a0f848938d6f0fca13ec3c887b1274a3c5225ac2030bd203ec908814d0cb644dc4d58b0f03fe4b540df87eb0fe61f7c41586e325d61adc110824c878b13e40a686d12422080c5898b670a0a449a1d1c60323cd0e869c985050f410e7e29790bc840f48444938929065e4af20c2d2110c8a257c4b18b1316ce426c56e832f0746276a07dc3a124220534101858b0cb60e7c5898b3b09de0df44ae85e90b26164429786990d3a0f145aa844921724df43d787a91ff61e3c8a481850f660f74285941125121014825910d040e02d41cb80fa878b0e84908814d0406162c2bf85831676196c149839f1626170c5b384ef06fa11e47a984f501b641846ce43a1873e15fc908814d040619c4149865b0c7e12d426b86031ffa4e6c2ba913707260f142e188fd0d321a7c34e83a10616443c793871f163e12fc74b85431ccd1c7e26191590a0241ec20743a191fa130c38f862b07920e847f9471f8882110c7e58f1f06c1170e1be844b09da17a42c986990d3a35cc23687af0f521eb47fd878f0f9620bc8a49291228a4c7435b8185016a089c38f819889af17a42c18b0f166e13a4225837d0d3a11b43d787ad1ff61e3c41791492246170c8a244b5840605342c19211073e12d45878b3709de0df44a9895116c617a42bf86710cb60f7434f869d09ea135c7f18b5121721ebc3d68ffb0f1e20bc8a49123080a170e35b822713ad135e2e585d3263218843118e9908820c2c7e544b5873e080c2f4857f242214bc31f8ffd226e135c2e18ebd096a2b2a75ec4d70b860e7c89b84ef04060df4338863f0c0615fc2ba83c51ffa06e42f492110a5e191c83f8a832066021c1a1910b1b3a07fc4e585f91da112d60dc82050969170e30190950b8642541cf913709de080c1be86710c7e180c2bf8575078a4e6c7fe9211029a191434f869d09ea137474c8ebd0b96176c0f681330c423aa47e792231fbd170e1cf913709de080c1be86710c7e15fc2ba83c52422053427d85110d362b041b584f514f21a7c17f8e9889af4844594921111fa18fc301857f1ffa06e41cf91372736080c2f4852f07ba135c3108623088209541338fcb136a0c2c0ff85c30dc641ac12644d7873e484447e857f0c7e17e42e5860327363ff427a8fe320ee0d8431481ed29010e7e101814d0b0615fc90884d7073e))) (q (q (ReplayFast.packedGroup 6 0x9ba189c4f5062511762f7948886272d645bd845d0a222d4c340895b12ae2ce426f84ef16220c4c84e8ada8627120c189883a89bf2d645bd845d0a22137c56d895b12ae427226fcb531672112487086810682120c41f883d10763fec3a884df065e0cb44ec8a3b0626034458884e1152609dc080880d058a2fc4179944289c3034495d92870c822dba26fc82b0682438459c895b12ae3c0435b906704ea17a42f789d914764e5c5b7445d96b22dec2878ca709c2036c26f91db0bb62d4c223845d16724384588868109de32bc6b986dd15b6411ca588a3a9ae72d4c54981111c15329e5ac8b7b02962b6c1a08ca7239e2d4c189883b22c1329e0a58b1116b22b6c6538a3b296251b41574ca796b22dec287832d1d6613bc59c4b5996b2174c28991bd26ba42bc326868f16a62dd42d684df15260e6c7c4850b0202380a5acc51325ca3f8c2708b53215e2dd41d6839b20c22d462858da495771ae43478abb0fa21e645a88b530d8e1ff427d851316ea329c5b24b518d1e2bee28a86c695ab0ce486f4acd8a264ba23d9c3e520e64e72189cb391dd243843d98acd152608143f4813706251ece3d98137040a0c4a3d9c33f1dd2081418b431390561ecc5498acd0626276483384e709d62d948e790b516a6191432b834111ca28ec17f815f05660d8405081f104dd0c4e4158ee915aa28ec13a833f06252b56051895b12ae4b0c5b785e90d6e139c0af4acd8fbe256c4ab832f065a276451d82ff0bfe028c0688281257646a41598b6f0326068c2f485491eda0ddc27c841c8f673ba44ad89570d0609dc7a487b3065a276451d92c316de14bc4069301088e42d45b242c38d962dd4363918d0cea1a345498b53037e3d5c3f986e30eaa0b0c45a8ada85870cdc13b8f5f0fc60b0a55dcb7b159a2b6c55d86c70a2604f45b24abb95762dea566cb7b229604dc55dc6c709f614542898b5316ca113c9914a75878e0ea2538c2750cd25142525c1011fa926de06886a90bae0fbc9d644e58d524ebc272495d838e4ae247dc687136d23968d98eeb22c1237622590aa907314142664825840a093c8048eda90434a04a3f48058c6e18b431886391dfd0876102821c8eb314e429b85b0880717bc276840285fb02c4091817d0e2a1d6417e81e3049d1fae4188ffb1ee11ece19792c48f431ff40e547958afa15dc1b79258849b0cdc7ce81bf201209323b5c27522220cb433494448e3f07d40d84709900a1ba2377d47f0c624ed234dc7cb1db2132c31986ba8d33181495f467180fe00aa32dc6a926e519060c99148891f18ec319833f0ed63ec2241c3411f750f161cd85310dde3b7c7b0879523aa3d1a156c0d1007200dc15b421b869e4632101c5fd26e106161b58484829b0d3c24740d39b9a11ac75340d181a6034431f814d078a19ec15684b30da206141a7848f0d8e03dc27d865b1f5d061615683c50892053425980d1040618fc89d834f256e1b1c27d851310722d7a069c14d0da219043388185078a0ab4285814d020244343dc87d306d60344101863f01a62b1c8de92d50c0e1212069c0d10c7e0f14156850b029a040488687b90fa61cf41b582030a5e181456b8fff066a4b5410d899503fe4cac127848301a519c6156814d0c820f1486c865b8f6a3dcc9d34641829a1b44068863f0dbe1e7c068863f029a1b4436f8fa509f63ffc19a8ad70c0a080c2f482ad078a112425986710c82291c102883914fa086c4c2832f20da295c277869a8c83034431f814d0da21b7c7d284fb078a0ab482c82030c7b17a42c940d381a2034c57d43c58c7a0f1415680d1029a080c297863f0bd21b44525864106d6081453a8e0515ae29ba320cabd0c0a3e9456b84fb156e3d0c702842f03fe4bec4c9463d878a0ab4068814d04061b44a4a8515215e18f436f836b15aa4b547e187eb1f663dcc9cc8ac68c7b034428a90fc8b8701047eb45938a5e12d21e2c0d1069e18fc068814d1ffe1b1c28a8513078a1b445a043c5840617a4068814d0c7e1b1c28a84fb1ffe14bc368907f078a2af22a3d39d155115162c18f4687cf17fc9e343a3889e04f426842ad81a218fc1f38fa509f63ffc19a913b292a2b5c0c2814d0406196c2a28aab11ce23945318b17040a19f413b810107463c3c09b821b135e0cbca278fd509ce06e40ae8ffd055a03cc2d18fdc8a8b0f94068863f07ce3e9427d8fff066a44eca4a8605040617a40c2852f078a2aa4521844f0202086c4c881ff1e764bfc96d87d1090a095482987bb226d135e10384d087cf03440c2814d040618fc1f38335067a1b1c3fe8ab10a2a144c242858b07eb2aa48408aaa87cf06140a683e70da22ac21f3c0d1040617a40a6852f0c7e08141f386c7215e0d3c1fa83a3096b14141e243f5959a03421f3c0d1040617a40a6852f09f6144c10883c5827a0f9473f87670fa209ee13d913087472c8ca4f8a6284f718ec268424b827a0f9478487091ee63ba4268863b1f6108be18f882484231b4459242078faa1c3c0bd41859496034207dd11b0fa1034690880d101f62bb40a68185120223f4368944b1675061690880d101f62bb448088fd029a19c432281850da22cec27c83e7087609e429480a12636135c25f85930a31061690880d101f62bb40a685f7030903ee101921101a217a447e852f0c8a18fc103822f20fe29b407d902106c2) (ReplayFast.packedGroup 6 0x31245f2847f188915d64ee899f0aea26d238fc5390a6e16ac0fd8ca701de16c4038830d07ae3bfc29e85cf0bb219542e3864325f6189c38f835505720c84295852d09f613e427a81571ef63c047cbca5f15da2c541b58aa69e0303bc29b85391e020cbc5288ad3090a2b7c7e18ab49ef714dc4ee89d3135626d489389ca9ebf3dc4a0b91b29eb70f5c6574f4b83f6329a657c1f90eb12ece29b853d1d512e0e61a8b8307f230ca174c1251fd103be65782e903f603bc2ec85370a720bfc2d88c6100da3d2c89c8f5301562eca174ccaf05d217647ad82ff190244e47a94f5b995e03bc2ec85c705fe099c63082429ea73d4c7f64f4b8bb2171c7a54f5386620cbc5014f4982ae14b278fc15719653bfe29b853903f63bfa780cb8d18da0fe46394eff87a216c277dc5e915b13b460f58f7e9d2f4a2c1934b9598ae30dc1118b949ccf14e429e826b039532be65780ef0caa190c159836105fa099c7338e9712f5399e32a836105fa176489c8643195e0acc7338e979e722f4a733c643195e195415982e901de0af4501832f190230c460b8c5d0c3e077c63980b91da932be07785370a7a32bc0f88267036120e61f28838995f03bc2e785c71d2e07d46574d73807217642e38245034e031403a4c2d8a6e14f401c81f11fa606c25eac5390a76124c1d4459d8ac61672174c57f01de173c2e386230a6e0ba45b9893d185a15fc5ea80ee85d330b42bf80ef0a72399c76882e916f22f565ea920885d330b4768858301de192c32a85370a7214f4321826b04ce06c47bf8d7305d20d2c56f82b3065e401c5bd4bd585fa04b45ea85cf0b8e3f2c1e986209da315fc0778e978b9e171c3114e6792a2160c4b34c2d8afe03bc2e785c7185a188a6b9c9dd0b06275a616c2f30afe03bc32585cf0caa14dc2e3853904aa07dc17f830704ce0d545bd86211ae6408c605893d1f9d302e6168583090a302c4eb4c2d93ba2b7c605c3311d2d197e4a9858312d50e2e59b858316790bf629c853d23ee45ba077c65f0bb214dc29c80ef05fe16ac7598b652272320419681b38da22b7a077c65f057a2f5417e8ed11cce3bec77f8c6717c203bc8fc8c3903be453406580cf1ed2302c0428bce81df176429b853d0a76463c0d981b518b201cc6408f9701de0a5c1c58a0b185a28ca77fceb30cbd3bee29b85390072220449e91fb12a13b4632a864305690bf617e865f0a6e3b42760c03103be3fa217ec2fd0cbe14e429e8f3922de3b040e5806f01ea035c7598edb97ee302c0b18c2685fb197c32a86430566064c75992eb0fba1cdc29c85370b56197c7598c2718ce190c32a82b30bb244e4149853d12c20d84368833522a62b7c5cc820505f9051629e853b02893b463688b729d833af48b7429d84ea0cb414e4ebd83de3dfa759c5391d6505160a28f7a9d673acc2c5858116f13ace29b853926162dca754c1f103613a9e22792fe9d33309c9138c109d2f09d43368201032e3b3c80f829c992330dc2a18c909bdb30645c88c07016204747f54dcd8a02400232fc53716e214e45bb85d90b8e14f489c8add1bda0d8418282ff0cbe06cc6e64ded9cce176489c8add0a6e2dc429c8b770caa190c74b83550586160c640832d0d6a28f46598ded056a054c6054e978bb244e456e853716e214e45bb864b0caa14f474b89db0cbe47dc174465f85e60bfc1618a3d0cbe160c19582751e9d3a5e73385d922722b7429b8b710a722ddc32582611efe505451e82c3065a160c6404e678a7214dc2d54e0ba4120b0a701c0dd245137b609b813d16ce13d47bd4dcf87ae16ba6e6c24313b536760ff92a49ae7176489c4caf8c4e329e1ea875896f728fc519858314712dd62e685d50c452dbe59d8b3d0b162cc25b2c6d1147d2d662d990a907aa14aa59cc6cd0d9e0b0a413c8270d6d22b645688bb0da22302456c8ad1672231436688c0967301240238fa516a647243478485115e221c0df850b020237b2588c68d08aa2762456c8ad167222c2456c8ad16212d4e303868b273522b627588ac9623146c5888019002e01146a581631a6a053c59cc51115b52c4602280471a352b6e02d805f09812aee2f892fc952707b40e449d9808e012c257495b92b62764287850b271a2d5251dc6cd058527664ad850f15b9256e4ad850b284e2af24adc34d12b613ec7d0495b8a164f4c55e4959857e07024abc0d521e520ae025926e8ddf177c97a82528d3709dc4ac44e19fea3d5a189cea91b9e11a475742c392b6255c1898b650586141c4158a9316722aec5a98adb06821bbc275884b14761a6c4ec80d105fe1f7494391a9060613840d181a716223c4427c8f6d21592d4e4158a9324fa276455d8b3906262d941618507069213ac34d8829073241fc51d46ef84ea0b0c1a0831316ca141c19690cf206a1d9c3b488010d621b8437785c11d4618cc26846ef90860b0c1a083130dde2d9255dc31316ca04f456d81371056453c549482b96720b0c8f6883b1ee60c4c9cc8b648ec317c479d42c385862b6c5bd882b15260ce41898b65027a2aec5a98515215e08143f4876116e92aee1898b650a0a0f941618adb16f620ac549813d089e13443ea88010fd120ae1a78aba85872dec1898b65069a20ac16187fd152614545ba911f16a620f60df856a90570d4455d46dd8ed216e481e46418f9618dc81744df83ee)) (q (ReplayFast.packedGroup 6 0x12141cd8abe875303547b4410381aa48ea005c5390a7629d2003c217044e08946198bb318a5000e001800718be03a40f181df18a62e6461940038e0e001c62f811f00062fac066800b01d6320c081400b800e002c62f4103819a00fc646800718be047c01785390a761be437f87051f6a0ebc80283b319160ea423c8103057a0afc32f8c428007000c5dd46718a7a14ec01a8670800730b437f8047000e317c08f8003186600e47018c07019e03ac005c29718d9000e61686ff192a314c3838c8d18822eb4023800718be047c0178299046603ac60380030016380c37380350e3a2e441118198992b001c62f80e9173230cc119905d180d30b63838c830e0e32345d6800718be047c0178fb50082310c61680731efd30b60178707191a2eb40038c5f023e3ed40218fd319152eb61d783bf07662eb46474707a0b62eea328c0790166024a003c0070ca2314c60c811d1fe21c543838f4b19292f862f591be8e0f194462981e5183202dc08e8be1005e1c1c3754651800e031c32890311775194660c8c07023a19446364be1808235cc7ea8c428ca3033c32886fb01d60a4c14d8c611865032e0b38c92800f2eec8b88e6717c2310c0038c5303ae0104616802f1722032c6f64e67a0c22eea644c3fb0131032e29b853d042e088c8b58c32800f2eec3288c830df601140038c3318320474644803500fa3da40658c6d053603aa644cbe11886194438e8c83000e30cc5c88c8918d9001e02281f70ca23f8429b853d007231840d891530526085c5c88007243e04546038e0317d53226113915499073234620c0b9183130b61d78c408ca319445f0c1ed1efd1c1e29c853b075e31047a58c95076e3f0a328cc430ca22fac08a8c2d008200bc5f0806d015e1b9c3838c418a6e14e46414be18ca231045f54651825619446218041005e14dc29c8be118a6075c5dd8109003e02a403680af0182306408e86e71907490c8024be197c20d546414be1866a2f8462ec34901dd2f8632585cf0d891946621865117c2047460c4be1805e2f840558bba985b013c62e4be18256011c29b853900da2f840ea81d703b630cc6298c95185a422a5f0c0af00da010429b85390dce2f849218c948e0f03045dd4651857a310c0208707005e2fac08a80cd020611e46448c5303ae31043288bba9883399c5dd46518c96195432885390c8601b405780c1205a31043734e679832058c8188c069ae7010401f8c4305ae2faa644cf6517753176389817d1831310664683b31915302e03e80af01512f861d78fd7076e2eb65ea8c8a9733195432182b5231d2a5605b8bac8e3f173c2e38e671d7a188a2bac5830b020b0a160cba502c62e72077c575068603bc16045758aea0b0616083608aeb15d4077c0ef0c8614e4548853715160b0432a853d152e160c38f8a9504ce09ac4c781b106620acc4f84a9581de2a5c3688a9496f70f5c29641cd8a7214f40f581cc93fb06cc56e4085806e14f429d808501ae00aa3efc2770402514232fc5390a7a07bc0e6457585820d842ba80ef0a72197c7d981bf12a23a5a32fc5390a7a03bc0e885d90caa0c9c82e8baa8aeb197c29c853d01de07442ba8c4101de0d4a32fc0ef0a72197c5f0836b1dfd1c7e62e8c810d4232bc1eb8c768cbf03bc18785390a7a07441a98c408aeb06fc24242c181de3f5438f85d90caa197c6268c810fbe0d541908c890aea463c78082c117ee3dec79c91148aeb1c7c32f87df06aa19542ec832101de3f54626864313fa2ecc15c8c39190203bc2ba822718162e624fec0ef0a72099c5f086d11f4d1f7e38f865f1902171c4fe84b105e603bc2e785d90a6e14e43118c591e920c245bd8243032635cc5b882c30cca4bac3ef881b152a447c3524d738b8e176412181330c96194c65583d30a42147c6b989d928dd2dee29b853d036230e41108b7b13b53d2638f865f18b232040778fd5189a171c2ec853918c230e41218221144b275c0df898e8cbf1c7c2e785c70cbe188c512465f8cbe3d227d6c687066e4bda7a4c1f713fa04cc077830c8cbf07dc4fe81330e3e173c32a85370b8e14e432190d7144a188413683d31f96197c7e84be196f206fc54b4b7b8da227724fecb7b13fa289438f80ef1faa31342ec86550a720c9c7d98be128e640c45e74be18caa190c86b8e9696f71c7c4fe8a250a6e14ec5bd8c9524060e3c1e6906496f71c7c4fe8a25195a2dec90c8be108d23c7e59d8c498da22cf25bdc71f13fa289465685d90b8e32047d68b7b048e302e35a8f1e96f71c7c4fe8a2519022dec1848f5296f71c7c4fe8a25187203bc6568c811f5a15d4110822718b22e649498f4893fb190c38f82f30b9e176432a85370b8e14f429d86210c460954135835504ce031c19081b11da611041c78c49057227f464a8fad195927f607785370a723eec5bd8c0b13f931260778fd51e56012c6244eb39fba306a512ceb30a6e14e41618a2516ed3f7e1118f069fbb303c2b18c269faf0ef41e18c8e9fab14e429e91ea9fa714e429d83a693fb27f45b94fc3874e322a7ddc5370a720e2c5984fb3914e06fc4a94fad9902195432182b9222a2f842348a1897a348145e84fa7952a0b0c56e8fa186d62cea77dc66b1df53a5e2ec86551d2d3dee19b8a029e0327c41968a509dff2cdc0df8a6c989303bc29c8047114e254c90581bf1226) (q (ReplayFast.packedGroup 6 0xe9e00980650ffa4d841a781c8802b004444086cb11a6004c00a887d10e6018c032806708c6072c1d385af128a0b0c47b89090d1a14548e78a951232226c1868505037e0bd473d48f7801e0184054839b1b4d235e19691c291031b2c00888d310fa01940338baf0ffa0d3c1a688f28d970184033801107e6111400780a910e600dc01c86cb1aa633fc14d8d808d971b2c00884330bde21cc334800f00c202a401d8881116e09d41968205222251443b383f717724e7a365c433002221f419a87fd0d96251427d85150a26242448c839b09da1eca365c06100ce00441f9844510fa003c0548035002a00ec36583a71b320fe466484231981220643e800f00c202a41a680350076362c1fc8cbc90fb0d1c008895f0da2259a12dc25b25ad21e634392f690e7004443c86d110f9118e009801500ce4adc7659296802300d401c880b068e018c008801300ca21cc4b3887d10de44ec19888d703920c34450827308c624dc0cb81091bc9118e01b8039007617d448f855b11ee252c2bf8687037e459c74084631b9121ce1a3806300ca21cc47e888090e70194031887311fb44ec1868037006a00440078e6706b605641a6814e90e7198c01a803910160d1c439833112a2399401a803910160d1c43983310cc6230c13a834703fe17c447e8e79068e13ac73389269cf30cf4a284e6591fa0d1c2f893ff0622249a4a8c3470662018c03080130072019403381c9114a0c3417a8e651cf2065c0df8fd1123e2542780c68f069e1b12126c205049923ce45b82c311360dac4794c8d9d9e323277fc28905e1367e33691289b3706fc7ab4d999b36367c2118d989de710cc4264ecf8b16160c4a24ecba15e35ce28a83a4988717b46214bcb89f205821a3c3470d9a23da46bc65d0cd221f21a3c34716723b2c15686cd10fa35cc5e588d69ae713bc6b9894b0a623b3c43781ff0662419c99588309d9f00d401c880a9ae700d401c891f126e32746b9491f8bea247a765c6cd11413af619f9110868f0d1c733c037006a13d40b04e27806e00e4701c0d11de5247e01c803b29450d1e366891f09d6112c1a34ded806a00e41618d73901621ba6b7c4eb0cce17bc8348f98993b0df42778c948fbf0cec19787de992b0e647fc8ee497ab00fc5ea48e991d2224c1b588b299271a8434f8eca855b0a041564c8f807e418a646c5851259322e2f79070990735340b88d0698db47d42654c639c4e395a5dec5f51779317e1cd8f4098a7229447e896706d6230a621c52f0ff61cb47674c0b8cd635ba5ecc3a7095d2ebe01c803b0bf62eba5e5c4f920392f0e7b8832b20192ef6368895e975f16cc2ad4b9d84ea19bc27785ef17392eae34a80d10502196a5cec32d1f220c52156c2ff05592e4e060844496ff469c119d17504652a561a78afa950b17ac8eb404d809a24bc8b88ba481db11a407644818c96194c54284aa809b2a5405980b5125e000c1bb85d70b8e14e40268b7f1726002c290851f17c6304460d8c2118462eb4768848107fa3acc20e8af096ff307432586530a3e3064257404d952a02d4497864b0ca601342558c191839013654a892f16fe2e745d58c1f009a2f8a5d5c00306ee192c2e785d70b8e107421d8ba78a3a0146361847c809b02cc497804d00a2000c29b85391822306c5d68ed106ca11fc759839d15e22d1c3c1837d0f7e12da5ceca95172702d44978c1c96ff14e429d83ac952b24bc5c04a85878e482a497c92f01622dfc82d8b92925f24bc6058bd8925f14f454a853923ee302c4978bc318322ef40018a95175a2f3c29e853722a62e9c2a185391756158c5b58bad0d3a2f3a497cc0b18322ef40018a95175a2f3c29e853722a62e9c2a18035015e14e41e98bcb173a310c5d58563125e3f3417e8baf057e2a125e5c3d30006302c60c8bbd06ca2a545d68bcf0a7a14dc8a98ba70a8600d402880af0c96011c0968fcd00ea2ebc0f58bab0ac631143bf918b07e6111428f8fa50f0e2f2c0778509073931160c08051009e1ca439187d9038248c417a859a988701240e68fcd05f9306629c853b25092eb61ea8bac952b2a548b88c18988302c4041914724a10e3e1d98fb48007000c963838e977714dc29e921522a630a25c8cc07172248321c7cbbb000614dc29d84f9071d30e60f281dd03c630e490c8c66986707ec7cd4c2d8a6e14e42c58585125d0ea602383a89777000c5dd852c983302dc0588b8697df049408b8bee8ddb11fc3764c07808601046224a7594ea326a5fac12318c52fb60e98f7f18512f6605c8bbe946b32b49168c9e945b14e45168bd90aea162c51a4beb83f63caa5edc60b19552f6629c8bd914592f5608a9364975b14dc29c8bac97770f349014bad8c3e410a5c8c2d71fa929d6654847f17e51c1e19786b68e0b112423a46718c4e16aa23ecb3901dd001e329864b0956326c0038ca888f7173c29b85c70a7216ac6578626820732c464d848117e5032e5fa80cb08f611f45f640cb993212045f74085808e0374338400799662fcc34e847f1939000e5dd800717d601140018bdb010a032a003c707191a000c5ed80070206324c2118c8b07922f52065cc0702c63062003c7070a5a000c5ed8153180e30640038125191e146c065400780062f6c60c81571722054c6038c6d000e48847f08713016205f237cc64b0ca6011c02584aa8cbf) (ReplayFast.packedGroup 6 0x10fc99a88ce887f1cb43e582290d6a10fc2ea8605286e253c43586ff122a4f7c476443f945e1cbc3c08549125617d439987910f8608a4427862125f6169c4358949065e0cc4366848510ee253c1a6843f06b508a651789b712921b344a7913b0c0a2254538843b0f7608a497d82550e5a21ac1a18737214529c653888ce845300b4018843b0f764bec12a822910d529c627788ec8f8700b4019842f08761f0c4674a2f929217bc467843b0be221ac36694a7129d26de01989b7105e1eb44a486cd129e5254482885d11d926de35b866711d91c8633384eb08964e243d7878f005a00cc2f791448a9300c401986650a911bfe427832f11d212121d4d15505361c8437f8004801f003c1d44975801e3a5a0a2c00f0289259e0078acc92bf003c4db482b801e20aa117c00f045d18ae007862a86c7003c1b1495d801e443a4a8c00f12e9252e0078f6e887f003c21f4945801e4b9a49ec00f210924de007902a9263003c974492d801e4c5a493c00f1e21247e00792de9233003c84f4909801e3f3a47ec00f1f8123ee00792a2850f003c14348f7801e3f32479c00f247123be007909c91d3003c8ee48d7801e3c0a469c00f1dad230e0078f32917f003c7e548b7801e3db2459c00f1ed122960078f188057003c0154075801e01d2376c11b0dd92286112822119b50d161a2833f149d226e04683f0912f19947d54893827a0d0475186b509fd223630381ca906f003c1e988368d370ce434d488984ce2a1a1c7c043071d1f7e2f887de8b5f09d42d747b389fa1eca442c32d14e1209619e882484970cf412545c38062170a188c667062122062dd90ca89ff1a0427f487d8cce441a43cc667270d21ce3468a9490df08045e14867885e2f6a383c5f10e0d1e562e9879490bb198488448558cd63c52405c50121a51fbe19b88fa800b045400245b582da16d23f6c68d15f50536347814c8607034418147e781a243023a5c0d121651d1e06892868e6b03448d442b981a20ae215ac0d1056919ce06886728a2f145c588473181a2460237bc26725991b2e06892ee8cc719b47a746518b964fc213fc5f504fd1796331874681d71aa496e4095945e000a008c0d1239900262f29384800b0334075400187f2001437a80950002002400845718ae240b215dc0d105750e3e05c838e849b0fe412644d3889e121c87d87990f710ca6007814b09a60ca2317c5c10b7e112c46e941e8bdb335c72983f91c9516d602280470b0305a468e4567808a35322adcf9923823b320c0c18116fd0ade06882b68aa7124486642d9825648d416c8109021e128420b447780062e3c1fc8c8488df10b421585c108c7184412744278b4a405a1c8c2250ca10e2e007924e85ef047c14c82f6854707cc32c82a32302154c2da92430c0625721a3c06d00d616ca159c5670fda109a156c2e722660baa150c65d0cce2c9a14ec65d0cd23e7a126c0b124a108c61dc83c11d7108ae59881970cda17b4149821711fe09d4100832b04563dc45e182a11e9e1f743f3811f03c63be439a8319240208c4067917d22f61bfc1d786f724a20fcc1bd83911cd646ec755422b96622cf45b7838b0c0615fc0cb866d049a0cac10081970bda1d343a58ffb0e6220bc772822b04620e6412a83fd190e2bb2126c69f0539062e13982f51b3d019e06882b280cb045c0918d0c80c711dc317846e80c347dc176403b801e011c7fb40398cce13ac8349306806f434482b9324806b03441aa82b1056a07c40c581b08027168c310401180660fe41dc904c801f003c068801104e2435a008c0130cca17a401d8061040a39e41a3800f055a0044452803b006e0cbc01a88548023003c1568011068e314c030803b00261994a27806300760dac01b885d006b003c06890d70c9e00d401c934b06aa1b142e285d5048d018e030803b006e0bcc00782ad002619942f4834712ce2284102833728a20cbc4378ded26964b3c1aa87fd1295018635a84e7001e0ab400986650bd20d1c03088a51142118c36888971136160c80e888915b22232030c03b006e0bcc1a3806112ce118c19b88fb1295018600782ad00220d1c030846318a5018601d836b0cfa00dc1798013066e1fbc477403b806e0bcc00782ad002600441a388c3110a22fc33e8463090a0d0c3f74037801e00e401b82b0802b0cbc80040138022004c45f8011002600ec00788b3007246542fa86d1116d004e007834700c6018401b8035002600e401d806500ce005485f8fd1055a4d2c0e488930562202c12a833705e64b649b08879125900560078039007600548ca8867055a0cbc4498f9d04ee0cdc3b387650fa61d4449b800f055a224c1a3806500c601840338fd1286a118c4964015802a003c06880390076019403382ad049a182436889370aba118c2d9424d802209344748936849b00442fa88f2802b0d1c49e8bbd12cd0046713800f90fa0934008855b002a003a2adc03900761574969855a801f003c008c87d049a1ff4008806500ce16ca00ac87d049a1ff400a8011191a252c2c08936801f003c03080a910e600dc01c8d571a060a6c6c443a7867a365a126c87d069a005412686d1117d093600a83a7066a21f4439824d0da2118c4a545af8cd2235a126c32d222209343b3860d22350e9e43e834f002a1b44450401580220054440893110fa15fc1d38ecf0585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38325b5cddb02d638822cac00304822e1c6288c59044e30aa2c6ce0702d23ad2118c3b30461161e2c685950b0e2daa66fce3119bd399e10a8df5804a053a459c117024637d2156c68f0559039e07388b29bdf00fc6f74e33806602e47194d69816e35a266fccdf1a4139967328d689c37058c0b4816b1c3536e608e8db89ccb02ec6a34e6383ca07740f18e4b1cd138d67258e349ca74a740154e4b83a647c46a94e3583be079c7314e3387723fa2110c22104a138560a3802a9bdf01046844ddd8e3a067269ac04903d601d2681c44f292d15ee7198e1502c637ba08fd033023e15ea679ce3519e5047e14282b8822b047c08e81151bb9165e69a8d028b1f0ee41c145898b2e163c2c48b6a959b01145664e3b8556029271accf502c633c2718ccdf1a5605a46824df38c1637ca661ccc31c62351a6b6cd6d1a1538c605a8cb8998702c405c8cc29b8b351c3058d4e9adb05ac6b64dbf9b7e182c6e24db98246045c6dc4d69a2be35a2713ce330c1638d26d3c3cd018a369a70fc60916721b444b54afb82322bea6e4c11d1b91385e206923e9bcb01246f24ded84460262675c3b519d5273e11189ce8ddb00fc3764de5850e00ac0c382b89b93048408a8de09b77045c0928dba9b4f0aac9384d9f81ba04326ccc49f0221365e11d93329aa7354c6cb81e503ae39f26cbcd531cea076c7444d5383b2079c0f18e769a6b076c0f38e2c9a0738c40ec8e3a99cb177426d933e926f048c76047e3851224da397c6810e5d198e13a832b10de1f8c3314cdf99be05940b78d0699bf35040b18d1099b7320c0b181671a39320e6418d2099b30dd41434001877200025eac46b17a9177e0df850b0736177a66ac1bf1ab93326227907b2739137e06184de991b1a2422784ed292d321e06885390d2646d2642c44f0a02132a629c5370bfa17725edc4eb224a3cf483349118bb6175428989108ea742fc8788e9b04060f4418588c28bbf177c37787530b8241ba11cc11b08fe12e20d7c239031206ba5e1c0c70c3e0f542224bbd830e15bc02483d10aaa3c9c11e88b724912ee625f88d6975f1b7c17a82c2971f01bca1c4b7f88921a2487c4b6f873620343da8f40878b4a341e24b519a96058c69a4b119c8e0ff466a4afb823e048c6db4ad9840a23b2566c0bf00e92a562aa91ba950f011c02482e6945f01240f7807493e719ac778931c93a7113c22589ac93a319ac3378a32844f089c4e7c54304a12736036807304dd270e4e186110c1a387a4e1ce150c16385a115ca19136a08ac55a49b9806600c40168cd8932f0cf41a48a50930f143c94147b1804600a410a406386fa1f943d8806290d3290413989f2907b27e41398a46874f0a140d8425184a2274c36689d0870b23743e74251870a20f41d3825113990e9e1d38987070a1a1c0df8869137215ac41e48698a2a0e123b1c1bf0686081413b87631dd9219605680ab004201ac0e4483d8a26270a1d3c3a7107a265a1d3c34f0ffa273489d89cf13a216ac2c2833d074e416c7b28eb50c223a321c2c3850436261a1c2c9d1070a1b444e74385907a265c13b8337040a42bc4e681bf23921bbc4dc42518c0e09441c289b884a30f94282886510d228bc3e887cf0faa1cf43cc87510f6e1c3c868842d07660e4c1cd89cd0d16181c2be81b9256e261c1a181010d12202c12881790592049c05d8a7183c63fa2517c44f07ca14142688137027a265c89f844f07ca1414268813d132e261c080868909a60e6c90d89cc936f199ca05495f840a49ea1f6c3ed12bd20f61a689b70a2620f44e149b79f1a273c36889d0907b0d343fe89cd129226e434289d10da2273c89d883d130d253e342883c92930d343f6494383620c24a52492b83ea07ec15b491d866e16ba48ad39b1299243646a8067050a0722482c40d07111df6092877c91eb184405d843691db14c41cd8ee291ab0a0403348cf805e047405b86da917b0cfc35d489f83e2019a18ac63b062922560f4939090ef020405241c5838a16949ee486b917e189a428d19f041a0a0c89085fd035a0544123484f8bea189a3e1c0a3269e42b23c6c02d0066339c66f86a319c91e0606284448e6f52842924733888614b2116c5e9045a225a397c50d02023e1439b4705818609ba2a4c39b16a111ce13990ea887f112c762901a880308a4239890d0a922594200891d0a0623d4333843f208a406a200c54912ca473c46a8401271a22f2200c5ef0cfe14c4200942d0f1515262988873292a1fb444f82c3066a0d340df85e3117a12d4102891d2216473c46a4473845223d42a4896508e61ebc3d487d30f963d5c9d3891d0a2606fc10d889e88e711243338033005e10fc3828473123a139c25886ff8a26149a2a4c8f50892199c019802f16721cbc3d486ff0e0a11cc46a84e709621522397ced906924582200c3dd0bde214401680330e5e1ccc200891d09ce10bc4778529117a144c4b29489107e120a39bc50d1e091cbe016803307c213b420246ff806600bc27787048a9310ec296443f89d6112c9c4422d9ff21522114c22912861b444a44229945e08a435a86ff0e66233c3e1843f0e5e00b40188605294e08b43dd4733805a00cc99a422d90d609540ff822c8dff08a435a878d0f5a1bfc397c94f0d9a252237fc02f292a24144a4935f11d910fe11486b5145e00b401987330f22) (ReplayFast.packedGroup 6 0x26545618c9d13f134be19e85ae917b3bac45e4d1f8bd209422f9c5f3040246cc6f888010c6240da682c33f0b5d336e19e8adc97b315dc5ec4b9f9a962e7c6d84cd39a8a34bc0b18d149907314c6418d3702d634125d0cba1179b059c5e64c97803e4c4a000c0b50001322605a8c889167431c4594c59816637b2629c13719b508e61da823893e713a44f94bd58a0a43ea17bc1df05ed15ae342856a979707548b9424b8a0a092a5d2c3c11c41241608e8dba911b0f34482419b83aa066a0f4c1e911192abe2f58aae96b307ec5ac46ef86861bba13ec69104f9209e334882691fb176c47e4b9f82d6346a5c9c1f503212dae31f93da9623392c62c4b03816e35aa061cb03018506067088e391b8638a40c08e2e8bdb4c1428185091685161e2f68587162122ce81981d1050a019a1d3c1f1074e06da0e5c1f324c9030e90e8b06814f029c0618131215e18244598601255251c40a9924b1eca072a4dcc3311c6122ce06181312552182405390af1cc651c40a9924b0af51b1e1e98b928187030c05389b8818722cc06186c702aa029c85786091eca14840e5860187ae3dd2061c6090c0222cc36380c30146397c13746018d8e029c30486010a51270e6a586b51a7d1b1e45980a7215e18248b8836121521b1a459cbcb014e22cc4dcc21b219922ce05390af0c1222cc7b286011cc61af43058d471a2e05ac6d548b3814e42bc3048e791cc602ac363c2370c1a1af66da8d4e8c030f4c4aa45c38d8e1b24327913c8b1b4ca469f426184ca0984155458987c200e22aec4f5055508de6b68d3a8397320c698860b16d5029e5cf80a702a2072c5cf80a702a604c426092a90b19072e5cf80a702a2182428f8b9f014e04c49208e5f1cf213048f7903121060f5c6618dbd039614dc0018dcf006609bc7358ba5243222cc64b8589179d072e304851f014e2e7c73c90311986035c09880f501a20a4c26083cf07ae420c1d781530a26397c92086a70b861af435f835b233615741ae8dc51372053c6fa929d0396180410b82370c16360435a8da893733f1413745c3973e4904053813123de39e48188dbd0c12147c66180d701ea034414984c1079e0f5c84183af0a26397c35385c30d82270c2ae89b923a6053422f933f039e0a9430082171b8a22cc7f48589046d270e2e186c1173e029c09880d701ea034435382a70cb2474c22f45c3814e2e7c06b813101ea1a9c36285d51e5e117c152835a8b0f0fec1fb8cd2846f347c6b38d57022e170a053cdf922e218240538df91cbe39e492e8237014652b211bc609014e398c34586070ffa397c89585131cf22e7c6fc807f0d4e3a5c2c3823718a60fc43ca8c2b00520d447984587814e15ce92e8360847f07ec1b040a7973e37e40aa8b9f0a26397c11f851f1d1a15cc73c860904de490405386bf0d4e389a2b9c23f014637e211fcb9f1bf201fc11f8e79014908fe5cf8df90a26270c36086bf0a3e01fc92086a71cbe39546cb8237047e38cc2b993c30ce60f242c38dc71b7a0d341a783551bea4cfc0e48115009a2eec64b8bd49cab1a9c6e78e279c4e03448c3834d27f138ce11b8c531cf63a0a4e1c513173e37e403f86a71cbe39e474b89c30ce60d6c1ae8237047e38cc2e786bd230e4fe489c8f2f24c938ce362864b1c65270e56d89c306ba0f3c7414e338d4e205461585dc9c4f0d3c93283608b1b0f3c20940a79c4e029c308860d0b1936fe1a6835c97ab000c6df8c2117aa2f8a6fcc51b02c1325e0018fe91c660ec464b445f89b24c0a1b8c37108bd177e1a185de9bb737e468b4b9f9caa147c28d8b9f249604c43048e5f1cf213041e78413014645c41378d249167376c30588b2973f146c0ae45b78cce16da160c2c1173d39962e2948a9ad335a47324e558a3e144c28d815d02be04c492591710982420c1e78e549d0708ec9c74e559a6234b462a83f70c16381c2758df38da22bfa698cd471a62058c68b4cab83b23a0a4e1c35d06b6030c47b457b9c4e270c0b1857b0c2237ca2bdce270af618346554e0795c62b848408ae69a5b350c69681631a2534966928e06995732ac4e14dcf8c1214e429b8dcf10cd381e6a38e071a6134963088d249c0f342c0b186111a2d34966928d0b9a76058c6854cab82c6381a62acb511a35219e65588670c1a3152713ce551c4d3a6627b933e9b6b36d468f4e9780fe0292746d2c708290fae209802307d642ea66cc14509b63362744c57d252e063c78b44158b8e175c20a4e818b8e175c20e43a7856a0e9c15840e78caa194c0734e7d81aa5102539c67b0cfa19e45394cd98292136466c86589b7b00fc6de4e7b879e4c526dac16b1b69397e0398e5e9cf301b403484c09cc70f5c2d98e5f80de13026cfc12d1b3d22360c3888c9c8b39147834c5998b2398c72f81e11d1139de0fc8acc9ceb048c79a4e6b8b8e17641234e69846e08fc2ee4db98b8a5022581c58b0b0a2c0a2b9d0830ae504566dc811487930f241d545738d4e4d849e28e4f0ae51c06297853116d90aae38082ab029d38d609e8c8a9c630cb44ce4e21877a0edc75b4e0d808601046af4df5804237d2665c02f006600b466545878b0e08c476183b11d7537e60b48d8e9bb7045c0918df89b7b010c68a4115822a36dc08c8dbc98b3398c71a4c518c1214e42d58e9898570fc45c3c02326812dae5b5816302ce)) (q (ReplayFast.packedGroup 6 0x8c223dc5cf0a6e171c29c8670800330d465080030a6e14e423d85ab0796182438f8c07021630745c08bd117de0002085c00306ee24bc3d38b83126e2e22047c5370a72206404740e789f213d40ab81550b9e195429b85c70a7a14ac27d80e722a60ae447a9333017a007c5db8bd3133218846e1857f00e2042c71385150d9a03ba5dbc0bd0c96173c1aa86c501de0d245db49998a6e14e42d5899891eb195429b853d22a60ae42e7853925f616ac47a8bd3133348245168e2691eb192c2e7835507b31b1423e42c1800600cc4978fe881cf14ac4ba85cf0a6e171c29c8627186e0d742d580e7017a0b048ad82d30a2a0d4a073c00306ee17642e3809b013e090c07381f300760f6424f915a81db033407647a78f4e2fbc0be87170f0a10dc47a47a7800600cc02b8fe90f4e10dc60e408f8a6e14e44cc400f8bae17640078f65011d30de2e785370b8e14e431385ab10ce382a618c0cb11911bb623286ec97bb2f740014c05980a079c0ed8c3c980b319c0ec8c4c971b000c6398b8d049a30124e7c51b1143054c64142218bb2171c121800306ee14dc63d8c57196630dc64882208c1f195429b80670b2a3ce44e788a10c1e3b6a085c10b0581306e2038ae8980f3b4460342279cd6000c29b8226939f000c29b8b8d1862273c6404bdd88ca11ac5ee4c0f893e043a481c00306ee171c29e81f32005238e4978c1d01763042464c0030a6e2324471837d1205303664c800297c7054c2964239983e2f8c11c8c1a97eb000c01986e71fd23f8460e8bf924a62e025f7cc0d03aa303a08dcbef0235049e0938bf5183d328600183b90776328261ad22524252f46001837717a1089e6068c171702089c6134127824e0494609411b983e046c5f14be5808200fc5f248f5988e075461a47a38f4623d2771c563120d3b662e785c71db2188a3acc05f00ba1d6276ccf4b0c4d24ee3028eb68e97472c75b44a1894212643a546158c2a24ea427c605109d39761a186de9c1f079c0ec81df1cb9378613685d50b9a22fc2d48621079a50120e8c5cd031a0742693c1231a4d34f63548f1a9a4f04640938de09a1b349c69e81631a190bae70782ea9d2b3a443508e949d231a7c34e8e909d933b24156407380e201cc1864ec9869e0bc6182868f05e13ade31491990c4d32661d883bb19311e8631486030b610bc63d082f09ca30dac50a4e498482511c1224a4394862b2a715c7a711e9241633e89049c4b2ce47d341d183a20722711c5cd2015074621381d09957079c6554dc18cee1a0c6e049058cf22a423c6c9050f1937267118e2b03aa38926e0c67f151d36de6db8da893cf279c5144db78846368a3c6cdc91b82046c6db46eb8f1a1002118cccb0dd608c475b8ba51d91391e307843692df25bc72883bb1c8d25be1df83b91c9125b64b7897112f20dac4b64eb7876a0eec75b4ed7a01e0c9a767c57f1e8e28da62fc68518bd27e6509848506d627aa4f3ca0f13f20dac4f34ecb840249fa411c4b31d1e208c3524385870a4102331c6631ebd3b1675e8abe9d8709bc1ae4ec196c606fc54145098a0614245a049f396762c4c4f98b709d1b1a0474643c587360f1275dc1ff07ca3aec31986371dc251fa75dc3e5205e3cfc3e886311e753a363418e8c9d7329bc58b836b1685198e19a866294872da41b58a828a8f1b3459344e19552290c27085469d6b1a141cd84fd273a33243e884b30fa6366c5274eab8d9a26a274dcae106d62952746c67714ed37c63668ac8900b20146f84e7b84ea19bc8b14e678d9a2aca731c6cd1549395658a8aed06d6297a4afc33f12bd394e03a88bf084d13860df84e09c971b445ab4e398d9a2bd2719cb670da22da244bc52f112d0c5618a936e856f113c33d84fd073640bc66487d10fa61a747a341e983d20ada717c3e51ea24e72714c6691915383e98882f085670e6c159437f8c061a4c2d1837f078e49e26ecc68904ee203a45ec33f117a3b9a4afd1611dd6257a0b7c16f1bb2390a6eac1711c1e05d46ea4a939526519a6e0c9051b92370222fc26728a50396072845e844b022c73340b38166078c11245a98b52169c03a418983123aa2713ca311452285c2ad8a08893b187430b8088844b089424e839082df37640b74e2187a228ba6ffc2810569265e1a189969bbf38846a442ef802e006c051821505dd34de69b81651b2937666ff8e1b1bb205b46eb417182e205cc6ef42db81be0b6c08843598c2e0d626ffc16502c637fa708c1631a1d067e0cf819095870834a0143138c06499c31440d381a60c4a41ecac3107936ae6d58d4a9bc70bfc79c4dcb85fe068c46a4ce185fe506446a40d381a611942338dca874f08ec1d3416f9c2205bc6f143598c3a099c1ac4cc78162331a662c0b11989336e1a48cda999f03448da42bf99c2333c15f8cdc9c4305a468c4a11818a3a5a332c6670cca19a45084d1f865e0cc44fa44e38be2347a1f6c0672362195c1f684e29bf3187c1b04ded813e03226e7c307060a01d243bc20b00550d66062887685cf1b347d042ad869e1ff4156835905cd37163018d971e41370e2e785c708f618826ddc60525f136d66fa8b8701ba394a6d5cd1b02d2364a6cbc3d707a618a26b6c003077a0ec464f4d57889650726a7cac71f3a29fa69dc5cb0ba6189a44bc8970bd239fc4184ac384ee09d44f34995953a) (ReplayFast.packedGroup 6 0x2a920a2c14502e205cc0b68d2082e334dc6a64145828a35040b38d2a828b34dc721412785fe37fa08dc3c11c8d042e16d86ca82074f040e840ef82ce05c2073c2770635032e33b8904818708d40c440b38d52336204bc66b155d0256333843e811f250c0da408d89fa134a042c68506ad0186340889280a30234615404d89fa3322007c4eb136d001e2858b7e800711943be40018c96173c0038051001e147c36180ef000210ec59c4001800e0144007851f00c201342e7864b0d8603bc2eb865313b2000426e8003012a0ff4042810b172d021602880070eb2173c02c805f088a005c22f80a4809b194c32589d90eb2012c0248047000214e46598c4b1936040c771400f8eb2012c02386f90166003c21d8085119228d42778019002e14dc48f88f90b0623aa007c0b300021d640258049008e000c1bb864b0b9e025c0078e81177601340478c2d08ca457448a404d9ada01340018033195a2fdc3768c9e81671be43ac804b0092011c00085391966312c64d8a751dc5014600387590b9e171c3108050812b14dc29c88d911a2160c46640858096011c3ac86f9119228d4024853911b2234404a84b322b90146003800100060ddc20a8097008a014403080c307ee2efa030c0450eb22f3a028c007008a012c00080e71b6e32c2003c0010c96173c2eb86530b8e14e429e8007010a147c26e86c301de032c0598051184e2ce421d86231832002c8fb8eb318261a7c58684ed16c101460598085000e014460c8d6d0b8e173c3118c0700160f4c45f892f000600cc32586550a7214f4089812d00c207346028fe880a3173c325851f00a102ce059808482171b342f640b38a7214dc05985aa8197173c00380850c96147c36180ef0002000c01985c70a7214f46108b39125e182460c8c9b00860ec40658cb30c46002c8fb8c6518963014091869f0b39032e00180011832326c1d880430c1230840198f5b1e96329c62b8c6503a607d4091920f172a45c45e340c38a7214dc0618b050aea2c2a042c0010a52032c2e785c7000e1884085800100060ddc20a811b010a32941fb8c1b167203bc28a80a6823700040a240cb8196001a085c001000e14a4073c0011842032c659800319460ee449780330c96173c32a85370b8e14f48ff86211672326c30580ef00860b0c28a86c50d3e31948ad8ec906aa2fcc549822118ae045c90a8c611286085c80840cb8b9e14dc2e385391eb619c204ac5370a722b92042c537011e025427784eb15f1001e00080030066173c2e385390a7a149c2968c19181a001c3998441010a1454065924b009a046c90680b30c4650ec8fb9209180a3ed43e282c10471032e000852d000e10ec39985cf11a602cc22f4085800214b40a280070a4e306432585cf0ca619542e380850a3212ac09489571e72242418080b300ce07c431140b39e9637e2042c0010a5a05142938c190c96194c28c84ab02ba02140b040078002149c2968c19000614dc29c85ab167203bc28a80b32496001c06584650d6a31da065c5390a6e16ac06540b38a7214dc2d580b317ba032e04786b5190102ce29c85370b5600040018ca919662f7c234808e812f011c02587590df2232451a8537012e003a000c0010096011c325865309f202cc4ec8adb186102ce27c80010eb2012c023805f0a6e146c28e8dc30df2003c4648a35012f30b404a8938801f1be43ac804b008e14dc29c890b126a251c2ba8a348017031c1e988f680030004290851d012e2eb406380b3001e1104133943b117e2ecc09392090252002a007c00f0001002e5d68003006614e4026848105fa002c0e68c07019630a45a7927522b902ce0008097175a147429085370a7a30d40078c19094a3034603826b04ce06c45f680b302aa0b0411340b3986a173c32586c30ca6195432184e50582307c6118c270d3a17b204bc001001e3b641b0400f8b9e192c5d340018c96173c0008f2301de025c7ad800e812f192c2e78f2301de14dc2e38539232e16ac007c5cf0b8e188459c400189f2328400185370a72039c00081530166003c1ec810b183a2e041138bf9184e0fe45d980790186085c04b410b8462003e65085cf0a6e14e42d58caf0c124bec38f83cb1766301c1228127001e042c0268bef17e9091665783cb180e14e429b85cf0b564bec5d9871f0c123284126804d02362fd41228bee849b378c4ab4245925e000c1bb8bf50f4e05f45c1871303aa3f845c28bfd049a311a118c92f024e328400782fd039a30145f28bf4816700044ba815301ce13e429b847b08ee08c45c08c1717f2314460880b3182508c609385d90b8e09144718ca102fa1c4c7f08b8d046249146a98bf500822e1461d839117f908c609385c70b9e18942ec824511c6328400183770a6e14f43218f39036a2c4476d823117ea28b4307832d10b111de23d85372432165461c85c70b9e1894471835d10ce08c416989568463328429b811b1db62fd404a89328003039c27c84f50caa0564118800107b20ad45cc8bd30b9e171c295862109f626621ecc64b0b9e171c1aa862107b1000661a8ca10c96173c29b85390b56182482e92fb0e3e330c90b8bb30f4e00041aa86c518ba11da118cc370b8e11ec2ec824511c630d4481822702fa1c542ec85c7048a11ec48185cf0c4a238c61a800306ee14e429d852b08fa14541d68bed1722))) (q (q (ReplayFast.packedGroup 6 0x1c063808ac88f3b37c4366870195021f7c4e444e18e0217e41f085ef1f3213843e8857f0c42175498f8809040a2b4a3cbcd1f13220cb44b8479394da43ac59b475394c62aaca2789ae8e1f2a6442589a08d972ad497884c889c33e642ad87d116da446c54544c9956a212c4da44ab8be217bc4d244598dda1e4c0ff833288af2b0c0aa823488672c9456382c306d629fa214c32d15bd097655a8a19163e19a44974185830a2de20bcca6d123a2862004c0090ea605e412e84f909ea2bf42f784e721862b1c19e85af1696289a12ed0c309ea13e4439821b256e13ec12e84290da22d0a214cdf30da22b645b04415955634bc507417980121d4c0bc86df09ea2c94161836b122a2b1a0bcc0090ea613e422b817886f30daca2789c884bb1b44564417989ce13e427a817108b213740bc8a9d14ae0dac57f41798a16178c1ee8433085210543cb879d00660de43a8870f0dc61b444908a8115920404344834304ee16bc56a911d02f20b140dd825d1ce9116627c84f5069a22d4871851d0da22bfc5408b43086604041a18dfc82e31b4459340098ea613e42738009058605c4861887304364adc1f290d509f613243e887d51002116457982b7161511663cc85ef0d9612aa0b8c4f90dbe115c87082c309f224540b8836b15462af4207c40f20f243620b8cb1b1562323457440098ea613e427385e30012430c10d834f09f6258422c817112ea17043688a0888b3178c22c8a991a5e281222cc29d102a11641968e3488b31b4450b40098ea613e400484578a2a1a34857852b294211641e39285207e115a004c75309f2139c00484e11072250c85784fb12ea04f489287d510021b443f48a5c92eb1b445524943926e1b4452e8763161924de54d89339d6a121241cc50502e3178c7cc87d10faa1b4440086cb02e113863a9800909f2139c2708ae11532294c2278501219113861f084e1215e13ec40a813d1ed520563688ab289c30f842828433090204f47ae448189c21212004c5e309f2139c1a6914b0ffa22d41ae835b051e04dc0a98143028e13ec0158839224a1f44368800914ba2bd458683e5090100263c781f7069a43143fe893300e651cc1d5826f041a42dc40a86570ba600241ba49338f1e0a3c1418f2f1f8a0ae42e68ea9139a00248f2483990721f4436887d314d62c746cd8b34925f0cb4800491fa1ea21e42424915869a003445a44638e7a1e6423190d0920b199c2e089e11e4a281a481c667089612148408a4521ce27da004c3770011238e0a18e148ea72ce43a984f51c65216633e91408ea72ce4471885909f2139c3a988928b8304f43338275065a1adc01c88290b8244b23a9cf1f0bde0f8422589fd027a4f2401c87d10f9e0cbc1968ffb0f5a1d4c51e82c313b6471c95d8b708ea717bc1f0813d00720cb41978b490da22d945b989dd05021d4a47ac3e106fa156c5f084fb2931238e42c84f91f2e21642738fa71de6238a475c6670da22a5c56f813d06724d8a471cab514da141409e83e121b923365768a19136a0cc4645485996722162464c5011c95216627c885911270c0458948599e3e21647798f1e90cf054c08f4859801a14ac40cc42f10991e9e0ff87e08f4b13d428c4793a1ce1bb40ff898e8f170cc46b7477d95da286458f89b50cd20cc46e641d183a20b0a3acd37b0d491c7e74d8af48e1327841b58a0882e305c442646f98b262cba378c44b04020dac41684fb0a023e0457a46ed8a621bc2365c205226218e48fe45c3869a170a0e6c1cd0d861a7484386bc8d8b14e47ed46c3839a1a846bc453b8a762f346124671967238ca335c3550641196e29882051e5100060008d3c8943000425046138002184a30ac0010c290bbe00082ee893b000424e435980020d6232cc0011cd119560008cce8ca700046da464b80023a6220fc001083d190e0008ce48c4b00045de42d980020b6211ec00104790a8e00082a28c1f00045d545ed8002196a2eec001267d022600080888103000404045d98002461a152c0010549175e00092768947000425144178002105a008c0010021102600084088b9f00048c140d98002036224bc001092d122600084888b8f000472645ab800217722cec0010cb11656552899d0a0617bc75d453d8be217bc4d5453b97422fea29cc3090616242229bc2051f4513962f88eba89bb3ae455b447388e62cfc5b084b306863642239c0071686286c1a182f508e5001e0038f551e8d134e1a687fd09f62c5c5318b2302020e6c042c0850bbd12ae2428abd07362f52252c39b0741120634483c488fb27744eb898f144a15a423dc69d1ac511de58e834909fd10fe32e8667167910561ee800908661e2c3c9842887b317342ea862087631a2c3038e8887231e949394313a5f6099c18986f686af44044e48a29158a0e6218dcb670a022d52180c6d1162902160df863b01090bf613b8f0e85b709dc2ef41b5836a34b41fc8cb7196a058c65c42c183fe0e7c9bb9190849b1c2436942459d223a54758423999e611a469642358dee099c1068ed706c108c6598839f1369089e36886cf16d1088634283c481f72bdc52f8b0f01f632120facb4515062c0476081011bd637a41fc8ccc83a329a41738ab0839b36bc6a4816b1a3106d67b28d3083130cf456f41738a1a3e2a0b7c433162903be0b780ef1baa386c6eb41718866) (ReplayFast.packedGroup 6 0xadc52c417990f224dc7cc81a90f9e117c2bf890281970a74a4a852b294e13ec06584e302f20d5c1c2890514810e162718d6f070a27bc89389e8870b1704198897c868b3e643708833068a095c38389de86af138c1ab8905153e2a6c434852f0d1202521abc4e3053a3e646b787cf0dc21edc419835712da1c1c4fd89f7211a28021abc5c1066238c486c899283530a747cc8d6f0f9e1b840d4883312da1c1c49989f6819718142fa884f2396188412a857f01960ba41a28a55210229621a2cd6f0662095a174c9e5210227aa12bc98d13120adc4c140cb843e032c43c89370d3207f41a187e0843f0f842f78f991ade1f443e781a9043e28749ca8972843f103c8408a368353112c19890e71376103c4ea4177a92a13d427c84e702ee147422184411f1e42bc05583ab09ba142c9e684b31b4a0e6c5b04177853a5254a53817702f2279c4ca837914ae29ec64e898482f318141a686990ffa0d741ad85cd04d601cc2d8862082ef18142fa884f239618847b2857f232605dc5378a8114fa12cc1cd8da082ef0a741bc8473069a20f426e85df0909032e344868715e100e61a2843f0012139c01c80cb023e0c4c295817703fa07fc9d189b502aa2b0a0bbc4e7023e13e457685ef09ea0a0c35580d114da146424b943f166e180c348893d10ce15f208fca6d156a513c49f89b481970d1401c84f915da17bc5368b3d0012047c2738a1905ea09cc0bc8ab50686032c1338ac30dee115ca09917120661e4c59b81bf08f5032e50c8aed0bde0f844da8399106220a43e5850509ca3cea01cc009023e0d1427a84f909ce06a401c817714be0f842f7821f019627c4189852b09f63e6489386e1151621448e5898f152207fc37640cb89ce0cc44c782671586115ca0981551522032c84485050a6209c41c2421f94be17bc18841778012139c27c84f5068a047c01c81a9087e05dc1a1835714160a0c189852b09f6087c46f88db0a7a095c4d54259a1b21ed47b987ab190a4d7c09b80e9274643943f383551c45095e0ff83a10fc238140438f4304ae09645d18bc107660ba21abc4f90686112c17a8273255a2c3c10c82672826115a10cc53d13560cc4188417789ce13e427a8009068a047c01c81a902ee086410fc85108ad086608f84f9001213d42738345007206a40bb83130a5613ec6b787210bde0d5c27d8f990fa21cf414180d107c21aac04385190942125c6de82190686213479d824f086a10c45d18bc104ae0ba210cc1fd0432087c79793a302a605543f3835519750d5e29584fb224e3e643e887d3050609448e58087116611f2189c4410a721f9c1b0818581e622fa0bbc67d087e139c0bb826715861bdc1b0815502ae45c404f81f305e601cc01d8c830a3a0c4c31482390afe13ec81d86a482ef10fc2f783e102ee14149c98311224e1f44198884d03fe28cc2179377239628e20bbc44b12f6141417a82730686213489392ad085e09448e589d6807306a47cb83e10bde061452885c1027a27c401c832f02ee263a0c2c36b081e061456042c1a24e2b4a0c2c5ef07c20d4c7d48997133e07fc0dd82af06b609541858f79117e517c0c241bb8bde3d4c18841a9887e182458a8a9703520c3c0dd85ef07c2112c9c98311109a0e843e887cf0dc210bc21886d30a56211442385190f061db423c8333042e3cec22c8533073906ee58a843f0bde112c9c98311109a1f3c198842f21ce2774a468b7883532c542f78a97087e2b7ca2785c113ba28fc0bbc26712ba1b142ea86030a5646b427d84e0823f13d41a280091652290c08f89cb04ce2b0c37b845706c205548b8809f206606a4428941300e63b0401d8d231a72058c684411f89ea0d1427c8b0107ba00245948a4315060d0c2f78b69087e139c0ff811f234a2a4c0bb8a2b01a20a0c8728087037624f47608ba9221506ee28c810b190505de1cc83571062416c160411f89ea0d1427c8b0107ba00245948a430d5617bc5b48925150610fc273813702a605540a1906106ae28ac0688283023e1f9c84785390f1a14ac1608cc30a32125c38584fb068605dc0bd817d0e261c5c37d800519fe33dc67e81bb071d0d5e33e82f504e60cc41cc88271762360c99c8828868b13d400484e7068a0d5c7d4826715861bdc22b833506c205540ab9171013e40cc0d4885128260bcc844829d00e63704138803b08c2196c3668a6b166a320c875851d28d5196e2258f3e88c31b345938a8116c233cc2879119037e11846b1435789f213d4273835725da151c366859593662bac2f8850720ea07fc41f883b23fa3dcc272c63720a10d5e00484e706ae0d24366839f8896140c79f868309ca26321abc4f909ea139c36682c795fe2a044e4850f07ba47b416381ff06ae20fc5b0881d01a20e7c0dc93b316b50d1600484f509f2139c1a28fa9066a11742a392ed1cce1b3457583e51e7e51fc2f782050c6e3b8222ecfa9066a13e427385950cb61b3422583e527be3cfc3e886310d06117452e465b88961b343b7459589ea13e42738df10d9a099c57f8a810bde0f7448e89e70d8a257431486030afe196c5b0434589ea13e427383450a8e399c3668a6b067626cc57585f1065e08042818804868b13d427c84e70f3a165436683448edf1dbc52745958896199c3ea85948f3b199c3ce47d59e7e1b3431a8683240e26322cac6cd0b29)) (q (ReplayFast.packedGroup 6 0x19cc8e58f1303ea1df407d89871aae087c14b89f0839f1a5c8e59049130e355414a8a2b1416286452d8a3282e7330c72f8f8f0c1212c486691ef259613046de8ccb075e0f5c4c386bd02e6499408a8d790d3e079c5b48b15167a296c2cf417381a20a0c70187e7280a030c335411f990645c40548159003e084c09893a301e903be2b9862880a34b241af4015802a139c003851b0a4213d40778e5f1cf2433427c80510c0a3e9485786c9294e193c1ab80ab06aa320c2c68153056a1e5a028cb291f2e10fc58f811f04b9005600384f501de139c258851b0a42397c73c8609219a13e400a86a70c0a3e9485786c9294e193c0e7835706aa02ac6418d791bde01441e4815302aa37d45c3822515f60ad466193550c2a4ad466586bd1c1e1a7c5d2824c802b0d4c5218fa9002903be003851b219a1ae41a4835301de1b340b940ef8692001c73c84f50a364334273866708ba1ae41a980ef0d9a40c438085071b290d5e6cb893a82e729ac0b98b1c8637142418d425d8a0209721a2cacd19050c56224872e858342bc05386df05420b04558876316650b0687a8879123e129455e42a1958e2d0416d8b5e802b0054160831506720a8218ac6cb0a022c7a160caa715821404829907910150a8633382771e4a481c4e0401594a229b452f8a79131e199c2808014809b0e6c0264239827a0c52008c51d000e002427a801101fe06f416c8518837b13ec27381bd05fe25847ed833509921b34559884b136506f628e84f9037a099c7d492fb1dde36e4314833506c2064c04f82f3060e16a411c86cd14321dac55a423995d62acc2f786f8837b0a7427d879702f21b3455a813d119905e65758e35156503fe2a38b288023147427d8007057a002427a84f909ce1e9434a82d90472034414082ff12c227149bf8fdb066a09b47b288bf1bfe235439a83af02a6055c44a8cc305da127c2eb8e0d0b92174431081790afe138c00880ff058204f460086a1181103fe20080ff13ba2b7c197831081ff0a8409e884b17f630045ff89d5037a03fa008c35700221b3458089cb068a2d721abcaff159227245ad8345865e3bea11cc009000e14743d284e709f213d416c84fb068a06141338fa925f63bbc6dc8629066a0d840aa815722e2027c2bf9169060e0b4c2d482390bde17a458386cd161108e61ab82c1027a08e469942c18d9a0b0455343579c4e17041508ade830b05dc36681850d9a0cfc1ab8ebd0dba16ba1abc84b12f10d1628e84f509f2139c1a2826725f636e431483610196027c18385ef0bd216a457c434589ce0ba625580ca85b344e41a585d50fc6388c7be867304da05e2150c48507ca3afc77b8edc84ff095c3668349030a04f442584ff137d095e29e8f531ade2a9c2e08a0a830b2804552878b133905de29e8f5310f9032e01c80110d9a023e6978a2a80732b245b48d05145100463668aca800f032c0048039000e1ff419a90af0a3a13ec34584f901a209fca4a86a70d72182427a84e7294e0d34085801106e23c5c1d88271050a0e4c92a8a93011e4d843ca85a3074a008c05682151bde18541b08d69054a1e346e38257030a05dc38786d30cba0a8453089ad289e2aa2150c65d089e414c3e7867b101e14bc2df8aad105a29920c2c3a10309095e42487f70e3205f46e4896f1f69061633384dd06ae112433d8e8f0f721ed43cc880d0b7a10b2008c025011e0042003c0cb001200e4003851d1f4a193c220853906c2061415a4007819603440048039000e0d341418f2f06b60d741bc830b1bc1001e00480390a56001c0bb94a7019613eca4a84f909ce095c19a810b0e1e12041a285ef0df2212c32e8a731302274ca4b4257a94e034430286a709ea3ffc1ad835d0c9e0c2c16c826d1eca05e41c2417789ea0a840bb41a992ae474415a40078072002429584fb01961814a4a86b90c1213e427394a7000e0ba47ff879f021622cc1a281a90afe18a47b28355006a37bc0a981571a62343466183c11a4e1a7c0f38401049906a633381a920821f443e9841504ae295220ac41511ea24dc37889a2882b15a45a341a9882a06a412bc6671ade23d412b832f149110563338f25126e23d42078ad0870b337c0a98df5011e0ae21bcd14b1e5e054c06182b8800f00e400494a7019614ac27d949509ea139c1748fff0f3e042c26e8345000e0d847b2803502a60d5c2598d331a32058c6a443578cce2a041bc8ac8800f199c17983550c5215fc0038a8114fa19ec1cd8822800f199c1bc800709090d1630285f5109e18841aa85a728ae23ca174d4a701a2181435384f50c9e1afc1ad835d06160b641368f6519be054c15c81790186023c34c8df482f317d42d486208197002401c829d0c0a525427c84e7019605e41a28f8f215e14ac7c685050902416c174813d04ce117c1b0857f22b6163419689e31fca284a1a2c605053a525427a84f909ce13ec28e94a705d20d348a586990ffa0d7409b81fd0b9a0954310857f1c0e0f842f784cd0fa21cf49db910514cd0ba63cb82e90e1e0d0c52942e9a002322c09e8aa882f313d427c84e715c617bc0bb8f8f082905de27a949509ce1474a5384d30ea5032e302949509f2139c0bb80cb0a3a110c7d28f8f215e3e3405586750a0a0a740bc834504ce117c1b0857f22b60ba4629858d065a449448187ce868b0d1452a81a994ba) (q (ReplayFast.packedGroup 6 0x1a2c85786a728ce063c0148021004a167447d808109b237d201cc1f9069a0d3c1aa81bd036a1a2c30390af1eca099401c85fd04924db445292970afa00a4010802511f6036604085131be9020668681eb175e27fa01cc34d069e0d540de81b50c0e1a9c10f822507964ac401c80d90cb20204727836f27a20fc206cd0af238a144c08f83a5170e057a01cc1f904ca22941e5868b0c0e42bc0de83550d4e028c01c823d034a393c45b849f091a173c09a403984721a2c30381bd069a1a9c9a78247083215441b4864b007203640ac42398826106c2aa934e844b0d3c0de821f0d16181c85792970afa0d3c819820b048e1a9c2d58025004200a41a68225047213541f84239844e4c4c2964227a7f2136c0ae4225841610243e1421f8c0e42bc35383d52566084c94b80290042069410585ab048e028c81442138c0e42bc35389550a2a047c72790970cb208f41f341b58d16181c068805126c215f41e592b1042606d42fe821e836b084c15889570d1601449b086070afa0f2c95881f901a242bc7b287052536087c2fd854d03d62a8c28a8513074a2e1c0da421fa15e157c28a9096842701449b0868b0c0e15f41e592b103f203448578f650d4e06b42a78555171e09bc382929b03d61454289841f09e617740da8aa283d7145408f80a70a5901460f58050841f06fc40b860b1ac107d67c4815c83d3099c30390af0d4e37d41128a9326c2168430d86730c85073e1aa8e2d1ab241746f381631c2506f61aa834f069a011c0228b53037a12144568887037e230436186bf16a6121436888bb292a2b5c457856b116106f61aa834f066a073c0de88a3065e215c7ed86d1113906f65a9805f04aa0cb41978205037a253443f88711fb60b0c7ba8e5b21e224e20dec255037a099c0f441bd840a21b47d681bf037a1cec34f938283d3016402e805f04de3dd40f486d110f507a610290f10da2251ca4f8934839f095419a8f93069e095402380450b1a144c4128890837b0d6c1b08335203106ee1f284eb1aad0616102833d1e123c347d1417b86560cfc2f941039c722bdc0bd810315361c7c0a6c14d0d1e0d3c780941505020bfc92581e882f7040c54d8e3915ee281c196827502f62bcc2f180a7067a0814a4985af0ece139c23186ff15dd05ee50381bb1346040c54d832d1c722bdc0bd868f0d16061457a417b82062a6c10085f11c722bdc1968fff1f4a2b5c19a84fb15de04f41f28fc70c6e05ea0ddce3915ee18140818a9b140e09d4196833d292644eca53845f0ece2954217857f0f321f4c2b490d115e22bbc0d4c68b15ad061652a8af105ea1fba0bdc103096a2a6a081ce3915ee05ec579834d0ffa2bc44088a550d32040c8278181868633520bdc6d115e9037e08880df035105e628283e507c6081419e813d104a092c3b387691f8e02dc39e87990e1a114c1298bd521a205ec0eb83b3022e323a0b9c15f02ba45c44ab8c54828b180c7fe8ab90c45032e484886a811f081434281bf14950146819890c8073083c43b4011823e014401c826b04da027c008851d0882416c4848dcf020a228409a4011823e00e404f84f509f2099c02884e70a560b6427d80112396517c27181cf011e032a04fc4bd097e22fa01cc0510072110c2208dcf06c100e60288039138a13d427c811f09ce14ac16c84fb0022180c97d82e9011f06140de403980a2047c29084bd00724bec6dc8361013e373a01cc11f00a212f40e785211c4644e427a84f909ce00e419a835c8073023c3cb8f530d9a00e42838184811f0a7404786cd053a00e4283818502f100e62558038811f14f435b88290f963be40478ab5159606ec553408f8472023a028c11f000e12fc25e8521117e18ac711805106c24b240fd8283274601d40438ec680a30abc1a98050823f03ec08f913b0436146c004411f81f6047c0048e791cbe05141a5927d1d85051607d811f001205cc28d84f509ce051491e8e792062163459c86710d6605dc368842916c905de59d8add0b8228f20a2c0fb023e00240b9851b09ea13e473c84e702ee085c0fa8c83028a04b4925930d05a60b7c17192cb098205641b083d704763a0c3398417130e2e840c041f5a2e202a464b815882ef2ce4338817704ae1df20b9c51b05fe271439a8127261a054c0b941778ce22ce4464831a823f13d427c80fb023e07d428e84430882373c0e7898709ce084c09b835b1bf20d841a58e9f04ce05dc174827f08ed084e82d89871906492c1b081590a760d620bbc9870a7a032c0bb877c83eb047c27a8ff2839f271418188be823f03ec2908e790a3613d427c84e7023e054c91e903101de049c2c68267039e0d2c89c8f4d06b6173492e8620839f1acc7a987970d9a00e4283827e823f148428d84f9023e492c07781739eca320a08fce790156320c096930d0982007c6cb82672666056207dc0070a36005407d88b909f213d459c811f044e1b4478f8ef31629047e36f82c316ce2cec589840f16a903ee00a80070a3613d459c84f909ce0b047cb8fa7044e23ac6244015800e148427384f5002a03ec27c80ef04ce3a343668349058e0e7c2ca40fb9cf2146c7c786ab0a4212c486684e709f2047c09b815302aa050c81880ef158616340b9807102661f9c6bc835b063a0c7c07d86bd0d3e27741988a3e81f710fc2bf861507b64c541b981cf0b3a) (ReplayFast.packedGroup 6 0x17bc1178a010682458441d8ee904ae14bc29893ab146228dc19786030b42117c4bc425787ba08bc500834122c2039ea44883e80c3039c51f8b3904ba282412b8061144208bc50084ad10fe04f4283848f04ca19fc51b945f2126180c2d280cb097e09e2132c507027a1aec751883b0d6a4152073c061144208bc500887313de141410280e684bb01845109495147e095c27685ef045e2804281813d096a123c3188f3e84af08bc19f8a0080c3095c51f822f00c2280212bcef50a0a08bc500813d190a1f440f489ef256e44ec51b82c30d0a0f942f183c483d304f42278277067207a43578c6c81cf08bc500813d01ce1da4370827e845f21fc48c8a2904ba08bc50b84eb04ad08be43f8919145208bc51f8507026e097459c8265141209e498d827b13de3c1441d8f7304ff449450b427b86963df445f835c84cb08bc51f8507026e0f842f784ed099a1b844208f0520ea27bc3198631227207f4987425d845e28fc43f8011167108be43f822f123228a2117cef5069a1fb451087fd146e0e6c28587b31452144c117821b0b860b0c4f78f890202155a117c513215e28dc35584ad10fe1814a4a8f8d144208bc2d583ef015a16b42a44257a29e05ca126c0090a49092e0918249816e29c2123cddb1a8d085610a8495219908e62f78588834b14b4294848924b9043606a810d255e069210fc1312496255c06a8f391e5a122c32a41a589160a9204cc3d5145d01c6957848b0b39000e10f8021041a469411285ff0472171c7ca905d051e1fd40c381a502fe00a447480a307e613e49938f3901ea04bc91b9313082610ec9b6807100060e9487690268007044c6f7820d042e15e43759139069a063c28c84790132091c001817d0e2a3f9c125824919de1dcc671424b857e33b467491a319b9092612483c319d5092625c84b708ca11346734003998e331465f8cc106ca000a123ccd70d6a334204cc0990162270a04cc0991fc21c4c0be85971c8908e610687f5043e069401480a30bfe174c27c9346843f028c106821f22d9089614881432111087e47e8f67014613e4732815f070e238a0facfff0d1e3e340fa82138a36001a0fac35d03ea187c5bd420f921e420449141f586ba0d6c13688f70c3e14b20e7c4ef220506f67cc87cf0f5a51e414d8854837717bc33286b6836b0fd4242410b83fe3a9a07bc467096d014628a818e8073040442c4015802a073c0de834f007218240de834f28da03ea01cd35d014e06d200ac1cf069e042c0fa834d069e00540dd81cf00a2042c109833509ce255c07b82770d4e0a7490394330e9e083c42c82c30c0a099c9f6803884270cb4197820f92da099c72882c283eb255c9ae81f48217073c0858f650b1a1ad427a8b9e8217144c0e7405186aa073c7b2834f00a21b0430386050586042ca3680de821735e4361869f0c021af2028c355037a073c7b2834f27a2042c02885131f4a320c2c6864f0d6a0ad40a98b9e80a34f440288b8f0a2603eca38405180a24b844b341cf837600540de834f069a0cd40e7820f065a3d9410286a704aa279c068824f0e723ba43f481370d6a05cc08f80070d1a145410a8c82841f06ec00a8255066a3e4a0f5c7670e7a44720f4c6891a05073e0dd801504aa0cd409e8277040a4d647d841bb83d600540de8355069e095419a820f04ce52547b281e909f6084c10281bb130a0cbc0e7824e8377081409e8825065e06ec4c1420f869e1b7c0f5801504aa0cd41074215882e3d12109ca8114ee081409e81ba841f1b44540859114d506ee22781ba83d7144c0de834f03d24fb4a3641e9831e047c05385290dbe031c21d844104ce22fc09888d2839f34fc6b887390d423ba46c18fc9219a38420ddc24f07ca1f3439c41b58a26063a09ac13d0a0a0f9413d401586aa0d3c1a68335002a04d452786d1149904d61338a4f12fa07fca4a8a450c0a09542f8850b049e1cec39f81351ec23ee419889df00a2073c242839b1e8e1514215857f149210bca1841359eca04d48668d710d42360a09ac2551eca16342898bb125b6291a06cc667037500e67c4811102b20574012801f266608542044015837a0d541a7834d066a00e413380d9090a0054a4a81ce802b014434590af1eca099c12a9495002a144c09a81e91a1a315435a81eb05ea2afc0da810117d107ae19189f6839f1a2c30286a726c215f43ca85a3074a1ec430a41b5933a2b240ff85f125b503661a6803901b21afc1a785611e261a1c0de949515ae04d40da8abf0cbe2b24080808c836b095419a81bf039e1a7c40b40d9807247240de834f0d4e00540c78529219a1274040cb9f0d6a163201cc1bd06aa0d3c1a6833500723c4c2428081031e036416181bf04aa3d9440b869f1ab1063e003852681b306fc12a8f65041e356c29086b51ac902061a68039090a0d3c78981bd01021454289811f0a5a029c06c4081a0b6020209ac9570a2a047c0fa4081890a145428992a701021b4406ccabd129e0a82040c4850cbe06fc6af4039869a0d3c1aa81bd215e3d940da8039278a4d84a3380251b32020406c83c70425020601489cd1ae500e61a6834f06aa06f40da8607215e3d9401c89cd171e4a6c09a818f28ce4f040148021004a23ec04080011be9063e3458607031e42ba09ad2b10d16181c857854b026a063e2be8c0f0102144c5c38d72826b))))) (q (q (q (ReplayFast.packedGroup 6 0x11602280190d9a243a022c04b008e01642538019002e0114366805b11f2148413f829080b7012c0238059094e00643668017008a148447c892309d62e7a02cc019002e10bc28880590d9a248c47c884d11b1016600b843b00932ce400c401b8a1e006600d8018803b13d4117401b96a6005c02d801d00ba017c024843b0c0a44ec00d826708be16c41b093450619006e02486052276525400b843b16a610bc02c801b0a262b5c27a891112ee50f47c6852701d619d41178623066a22b41ed81370afe0204483886d1132142c080820105f902067f2888f0a160aca00dcb5301022d4c07688d10206216c00d85f1021503b62f784ed01da05e429884ed0bde38bca1f888e82f301140238907113204045cd8e2e81db03b40ff886c81db13b40ff885f056e21c2040c91710c6232c255889103fe50fa02cc049002e10ec0228047002a3e3428e85131b56016447384ef1195016627684eb118d01265a9801700b2017402f85b3088a0124137801509f2016c00e805d00be028c0af816106b6020418690f105520e341f3408180b6017c107821b0a260982024c05f002e016422284f900b6012429380810a2e4aa2040c05900ba22e402d8045008e017c1558c828093017c00b8059088a13e428986a7002e016c02c805d00be0d74360834d05560bbc0af4019802e006421d8e1f12c5006600b80191202020447084ef0a3e147402484b312d5020648088e1002e006421789130a22213449440199202005c0258045008e006448984a70a42387c4b1843b04fe238200cc9010032005c02c805f088a13e40404019802e10ec47084ef01da24a427e896b224e0adc4a0801912a503b627a8081808a011c0404049808a36b200cc04b0092006201ec531078a1ffa00dc1030202222a00cc5a128c1005e00c803d002e2ce44b140199c3e005e01e801b02f2005c0768019039a14ac289814f008a011c00a8d24839b05e40768b53008a011c02f82c3039a22ec5a989470096006400b85150a26242c48d814f0736420409e869d1c3905e60768b530032005c12c894702f21454289890b029e091a0bcc0ed02f1096605385150a2e006400b8045008e053c6414247873609ea0bcc05b00b20114023805d00be14a42ae8c82803703b400d804b0032005c02280471b1a363c2118d950a26053c66f40ed80362d4c1078247069a1fb4022804701da05e40808d10848f0d3400d820f16a62264025804501da36341cd87ed02f1083e34783510561006e0248047066a083c00d8343113a1a3c77f401b866a083c00d8343048d006e00d8047150e0a2417842478da2228a107c20f0da20cf445d420f867a23020bcc88f037e241a076c049008a357201ec179041e0074022804700be337c123826504fa0ecc2118259007a341c69f86b51b5613e40a9851b071233d46ef80ed1a8500f60228047048e09f421182590766337c01e801d00be05a405c8d0f0d6a36ac27c81530a360e243c68cf119f60a5c6898fe908d2467213ec04b008a011c68a81691a890996022804702f2091c0258d4101723ea4304805b00b2007402e805f1b1a34441d9811722261c5c3c2843707e638ec65e83f90712362a107c1790a1611e4107804b008a011c7d48cdf048e04dc12c851909ea052c6d5852d115a1ad41328201067a0c5c3b38bb51b1a10843b04259808a36542da8566841f083c947805f00b6130413c420f857e2d4c02e8fff0d1e193c31f8f8d251e1814353805b058242dc1ad8699061a1734310857f041e09f42f882c709ce0a8430286990b9a18842bf81fd16a60b4c14e891704b223c2169d43f0206420446542c7834a0d6a160c05b00b20114023805d00be0aac66f42bf8a263e320bcc05d00be05e45a980151275083e107894c85430afc447427d90da217c840886282f309f4366817904ce0a820bcc2c10c06254c29885d510a60cd402e805f0c5215fc2d882c7057a0d2c4e288c511060814888832d0ece1f4c9cf8f4711c2244c0bc84f928b6144449442c792a6016c02e88a71f6615a43f986e3058e21d48d68f82858f07fc12942c180ba017c97d88750be207fc15086290e961eec2bf894111c214bca0887dd1d9a2402150c87503fe0cd402d805f04aa24043f08929100613d42888fbe84fb25ac19a88f90542139c27c84f511b2248c281844b1e7e43bc33f88a304fa2532150c8f9066a016c00c8017008a011c02f852d0a52130423c8511054213ac2258f3f18aa1a0c0a7834b11450afe448908111310ac614490228543248c288890e853b2d4c28a8906852f01140238d18852b079c76a4291a39e1b3446c427f89de2e7a13ec04b0092180c95c427b809601140238cd284cb21d44af885e84bb057ca32816084af0314052422f8a2639620a2c2bb0b3901860308a29045e28040a28513043642bc4f78a37040a0cf413b81bf0bbe094c510873928924f8a0a2ca3f167201845148257239e28241ee85ef147e143c1178a01068212b412e8205028a28dc2988ee11d7d051610283410d2209f40a286e3250109760308a2904ae473c50485ef0a2228fc256887f04ba28dca2f86030b4a032c25f80110a4d09761ee850f045e2804073c3410a62039c75f4257845e280451f83411442458441f873d0fa6095c504825d0876081412782550f7618a43018ece84bb2ce451f42579672) (ReplayFast.packedGroup 6 0x48c62d812518ea044c5be810c816b14d42978293055206746174093867a0f94282813d096a18dc31686310c72404a00bc01709f2024c21d853f098614b498d80b528c608fc04b40b589f210ec296945b013e146204bc43b0f421eea049c0b5012e024c00b81210366000c36889dd09d60cc41cc92d104b5048605a80970126005c2978add000617a427589db03fe0e649da8830816b025c5018093002e000c4bd81ff147a17846e84097861e025c04985e909d605da04bc5e10b25024e049863d1569024e50c8093136a0cc400b853f012e29b41f28b3d031608c43a64097812e2cec05a858b167902d659d89b50662367204bc2890d5626d429f80970afe060c273843b0ce60d2c163409786620f940ff8c43227209545ba40938006005a03dc40322a2434200bc07b012e005c2bf8b3d0b16160c59d8b370c06117a03dc07b0896024c274939306fa19b429f87d10f9e1b847fd87ad1066452423a829b0375024e049809700f62a9c225852f27321f3c93e8a5f0bca2c52049c01700f619b426181210a82024c41480b515da4ec419686b6816b024c414807b0a7e08b2049c0170242150c03d81950a8200c404b82170a7e1f2c10c83e1047223fc05a84ed065a08b47149051106204fc0a08451012502d611c88ff00f6005c04b812104323be42a181950a8200c413a82170cda14fc29782430eea114422984c7098a0f8413a832d045a0c64418820901271e3c36c83ff080a1bd405a8092848723fc1f087cb0c6613b411684cf106204fc0a0878f07fe101405a921f0dea1b642118366847301ec00b812104321f2c9e4421995da150411a4121840a048403d853f10520864116c4ed065a06ea10ccaed037b09d41968748824301ec090852f07c217ac3fd412189862bb42f493b10b81025e090807b0cda08644da80970a0a06f204bc4e90bd61adc11c8831105e04dc3c787ad012d086603d833100f6065c09080170a7e13b41168c9d192a23fc1bd8219167a162c0088b3a843339b471f904921fe3a2c1258e92824301ec10c8aec802f005c1808120846b13ac2e041e18a020e8a00bc07b02420784225855b09d2302c33683e1150a12c421784fb002d078662481208333057479c8210824301ec0908b3b019613b40c189b503320cb455a86f7158649f40c9809114da4bac3ee87e50fb61e44201842f0ad24bec3018b36833313b40c189b504ce17e42f5866d0d6e20c44148ffb1df24bac0c986f704862ad40fe912e82430484589807b09d6060c4d58199154e13ac29f86f7046a064c09b92eb23824d420ccc07b09d617a42e041838fd60e6203dca0b143201ec090cecd0fba1f2c99040178c12005a03dca0b143201ec3e8931d0f5e215429f89d102424e2c38187c906fa112c274846d07864e74935407b943217ac274837d07c23fec3c7914907fe45140f080b5033201ec440917f030506662f5852f23f9048622584e906fa2154090846c8307060c44081988387070c0c84211a69a31520d5d3f90bb205720a4c5830b0a2b3a02fc0d1061206ac15091e300ce052402f419f8386067a0fac4490a621a145b741a988be0f5497d41718d2a1952065c0cb0da22baa0a6c11f0a59032e5758171029a2b9c574913b292a294c57081bf01960d3416d8a9881972ba4a4a8ae1029a2b9c7c685130ad603fa009c0130c060afc03580ca8027180c2208012829b2ba40a68aeb0d9a5254576414d95d605c40d480ff15c22bac0a681718d9a2bb20a6d13b0d160f94280844f15d619ec32e8a530f3e2a6409e942523b103fe2a38b2903ea2aac07f8a6304ee05c459389af0cfa1b445929495162e3edc19c81010eca1d4416282f3045d03fe2a38b2901fe07d4555834f22764adc4398f0104362c945918b17029a171427d8205067a23b41cd8a0f15c60cb44098ea482e32c9c0b88210845f0d8400a835a82e307d40b885471652181411740ff81fe2c9c3688b252276525407d41f583ea151c1748b2883eb2c9c10889af164e07fc2f886cd16520d3430290c303ea3b4c3fe82b314c50ba61a6927d216e298c13882e8848f091c0014171955603fc507833702e226bc8d987650ea20bbca4a8b170202216459342b3964650fc5714171865a0bc40b88ae3164a17bca4a8605294e117c58b842f0afe1a241ee850b05662c8c2d08b210a5e2182178d4a905df05c459242e992920d3458b87fd0bbe2c8a171c0751d6d0936096827c802f005c1264213802e084a0c7c017031d000e00b800283eb005c0fa4051802e0142008c017002103ee00b80fa85b3005c29c409f802e027a003c017000d002600b80088197005c06542d3802e0c4a08fc017023d002e00b800a8583005c6f042bf802e394a158c01728750aae00b8dce8543005c1f6429d802e194a059c01701650a5e00b8bb88523005c6194287802e0ca213ec017106d09ee00b838a84cb005c5f54261802e259a12cc0171111091e00b8362845f005c4ae420f802e252a101c0170ca1073600b894482f3005c498410b802e249a076c017040503ae00b91e08103005c48c4075802e242202fc017050d017600b88f680b7005c4774059802e235a025c0171f35012600b88c2808f005c45f4045802e22da015c0170055006e00b8074803305ac6a040178092006400b843b008a1a0400d842f06921e6c36683dd11b1)) (q (ReplayFast.packedGroup 6 0x498a01dc03b18ea012c9198f4512ae009c446815880770f340188c4f00a6305401d804f00d604ac62d806d00f24a646374079816e010c1da8a7080db12c40258957000e0582035c04b12ae006c80a80c502b1013e017802d17ae2e2c09480c5003500ee037806b0096042400f80a9176100c660a80310076316c025804f1cfa2f5c0368c75049a367c0e981f1180602bc617406d8062012c0278e7d17ae01b463c846700f20fcc2068b8b188201f67c48c0280f300c401d8c5b0096013c73e8bd700da31e423380530d42425c63783b509761f1c3ec80e1178631fa036c4b1000d013e018803b18b60f34036804f18e901b6063812d049a016469a81d303e231fc61f8079185d00ee0fb803a809f00c41e6806d17ae11e4025804f01120f0c03e8c7e811312c402980f7016901f60188b7d076a31bc1b4856d081602245d8404f896200c41e6806d08f2014c3e387bf1fce1c8c3ec87830e2a038463f874517ae00c4299853100fa0e7402780b118de04fc5c583691c2e30ba036c479018e014c09482b100b2006c69a8c5b18fe074c0f88c3f185e01e463a86a307860e440704031806201b423c8c1518e231d41df80b90096255c03ecc75182a012c0298bd700fa02d60038c7880fb1bcc07b406d976201b45c5807d1f0d01b60258e7d022202449344031982a01b462d8c71025a0f3c01880b518fd00c609680b9006230bc0f88acd176100c60f3804b0062048c6cf8e7d18062f5c057c233027d01e601885310a5e04340918c450f0d01b6025806d12ae2f5a036c12501d20244095804b202a0562025c06d187e0474095810518d601e40e981db03ae31fc627804b017e2ec203cc10518d604740368c3f008201e463a82bd00a614d429881c10e4a02bc0f98117189e00ec63883bf2342049201dc3cd018e00ea08bc11d015e07cc15e85350a6201b461f81c10e4a045c5eb802f020a31ac020807918ea014c9558c71079a00ec060c0c1176102be15e85350a6201b461f81c10e4e1c740828c6b023a04ac03c8c750a5e30bc0cd8217015e0efc1e18c7118fe01640fd8c4f1b4e088c5c540af857a14d4298806d187e0704297811d022e1cac3fc872917ae00bc0828c6b0256010403c8c7500a61ba4057829118fe1a742cd4117823a01b461f82bd0a6a14c429780d51e72466c1498c2f03aa45e2082c11d00da30fc08b8bd701aa04140ea919b185d045e03c8c75077601b461f82bd00a614d42988469019e1dfc3b887290e0607040eb8c4f176202fc8188116823b01b461f807918ea0af429a853118b607640e087270ef204745eb814118d605161dd80ce8283316c0368c3f03b20af429a853103821c9c38e811d17ae04fc6178dff00f231d439587f901c231fc1e88555253e00a41c6413f8a6a14bc14c819c823b01e463a8c5b057a14d4298806d187e07640e0872b0ff2038463f87250e2204a40828c6b182a014c7f8817d189e02bc0fc804a820b0af429a853100da30fc0e087270ef21c94020807918ea014c299852f00660eec36d838308ca31e40ab8c1501622e2a070c5310a5e1a8c0f383c30b3501b616b8c5b00f231d415e80530a6214bc0368c7f0d46079c1e1859b0ff21d7c17d40cf8a6614bc234838280db0b5c62d82e505ba0af45be85350a5e01b40b282e505ba2df43228105028a0384627806d05ae316c03c8c75057a014c02183b5023a31c405d80cf18d60db48c488d5185e3ce40188bd7053247ca08ec07918ea0ed40218053182a02dc0678c6b26860db48c483f3081a30bc7ef8b8a820b0384627806d05ae316c03c8c75057a014c299853108f2126c6378043076a0e743c387830eba3c741498f3917ae233c60a40e181c2041c082805918e204fc24d8c6f0282047209fc0e100da0b5c62d82e505ba0af45be85350a5e05c409f859c81c301b416b8c5b05ca0b7415e8b7d0a6a14bc07081658b3a195409fc2bb1e7230bc5eb8299033a1c743ab82f681c30b9416e8b7d0c8a038409f811d028b31bc1e58570828302e460a413f982a02c4092cb8b024345c45d8411d80f231d41da804300da0b5c62d805316fa14d429780cf18d6189446a8c2f1e7200c45eb86e705323772067c07918ea0ed402182bd00a614cc298852f006648bc02b875b0f121dc41ce8383096611a417c8bd705263ce2036c1ef05ae316c16e8b7d023a077c0f180e1185e313c0c3856f0242033c40f81b1025202d403685a704dd04863228b7d0932128c0828c7d18de01642118c70819f08f41018372816b39dc5d84079825a01e405a8c3f05ae316c08e81e70916496c63f40b580f22df40ec81d503b602d462d8c2f18fe1a542458493059e0f5c15140b583b2076c62d925d18fd01e609282bd0a6a14c40908c3f03821c943938041016a2f5c0178533247a300c06786d700f22e2c91e8c1517ae00bc029930d004e05749238c6b0a4231c405c83b90db5049605a8491092631f4637842318e22ec48b892a102b104860908c148247124c637804300a604341db926c824304b416f8c69024205948a18c02824312440b68c7c823b2df40ec81e703be30fc63f8c2f05ba0b940a24117a2fa300a086c5330a6211e42498c6f076e0e7205acb7d043d014e29a853100a6305408e8123022e2f5c62d8be9021a0af416b8f39187e45dc05a410d982a045c5f4811d17ae) (ReplayFast.packedGroup 6 0x4320abc64d296505568a5813709ad037e14180df010e3442071c6570516038c0e6414587ca113c2f1839b04421ee424341418d1207a43568122826b05043b387d1026905061028462827f10ac237860b0e763d847a340998a2213d406d812b09ea14440bc938d025a200c9ae8e250882110c7f185d30bb6172c28892e508aa04fc25f8075013205043278427250a12ba04cc5d30bb60504a3a80991725050614b8d3503e22f643278190825b144409684f5100e174c30491cf27a204fc59586c7017e09fc021413f8a224b9422a84a9094e4a14291412d8c1213d428891cf01b648cc39b9014825748cc0c741258d2a17b2091c2770672113c77e81e1089e5092090d24b024e037a08ec2c31362266c1b5898a81ab1b3c4ee407181aa01c473e411b81ae0a9208bc6cd15fd0436053818e81870b4c0338e2322720b4c08c80671b2e0a0c1698e23064e18a406886ab01860ad409981a51256006c8308ec6818704c40a984c1091214a2033c10d01e6045c086907f0506019c13682d301a2030c193903100a60466003852c822f09b408682d305060ac4335835507b243941eb8be2821b0a0c06882b5057219ac18580c38582030a082c30b0612006a07bc03100e903d60fb889e81c31a7475040dd96ce005c5b840cf825e4d6a052c4ed00cb13bc07f4053813e492c4e7809f249609ac098827d04da20ac02383d707b20f3c1d78267263602949ad80d1280a014c7978ce100ca35f46d58343067a46ba066cd7d00cb1ad46d540538526099c1368e97198614a46de801506aa146435493b909b2014c1a982e1057a321c06e84850452033406780e1052a35640ed80651fd103862c3832f134d03361148cc31ae203346558e750b0e2c3206eccc31b7a038420080dd019e35c47208cab1ce903766618dbd01ba079c79b8e750232341a070ccc3019a033c34f80dd9ab2158c6ba40cf9986033c6bd8ed503b2359a067c6b51cad03366b88cab1daa1a7c72040a58262011c98d809f249609ac13e826d07ae0f641e7826702be0294010801f01ea03449d194051d521d1c066835b045e0d4a066c35519bd0316004852c81831bf419940bf9672224a05dc0bd20ba057a05cd35507120f3429140b7823e14a205ac6cd00c102ce2f180928163148400440af9c420a44176408f8afa49642bb40899b761462041c52f0cd209d42248775037901f610281bf1ec615a203ccdd90ec9018e031914880bf13dc02f40778686023a036c287064901ae105819e80af181422f4055851a009406e82ea80a70344059404f942a0dac4ff404b99b60d24368818880872ce478f4041814609043e183e7079a012201fc131259500ee00f80f480670024293403186125294033402f89d62bfa016c043076a092a002c04f182a00b463a803117d205ac63e80050a3631e2002cbb1005e30540188be920ba313c0168c7502d631f40908b8b18e2014c1fd800517ae035c9898ff101a200b463a813118e2305405c8b7d0e261c5c7f0878518b2046c6178c7f054e122492d4005982a2e2c63883fb017200cc635803117d2014c88987130e2e3f8437d878519123164002811b042e30bc1498a9518fd00be60a8031007e2fa2016cc1518e20efc0168bd7005e014c01d87c9009603dc63c803318d600c45f48789008231bc27c9254805b31c41df803117d2058c6018bb102a6417463c8c4f02a22e2c01683fb1c5600ea025c03318d600c45f4847908fe425c63740418a6614c423f839c806700cc63a852f0a6601041dd838308ca31e40a28bd700622fa40a98c0302c63052019cc150066012c6384033982a14cc297804107720e041fc8b8b00662f5c2c7846b18f200c45f48155007f058c6014033808200cc299852f00aa31fc1de8381182a01ac62d806d00622fa401f80530a6214bc0058c4f03ca02dc02b87f90c1a1662035cc150a6614bc020805518fe0ef41c08131006600c45f4853103ce01f4627806b18e20f4c063827d1a6a07c461f8c2f0d3e2f2c2cd87f90e550156098803300aa01dc6388059189e01e462d8c1500fb00c45f4803f00a6092203cc07718e214cc297804100aa0e04098827b0a42031463c83fd171501de297853300820154035838080db31c4035c3f907ee2e2c0ab8c7880ab0ee4638804f982a012e0188be902c6300c9508bb0808300cc3bf87770e5201041d7805507760ee41de8c7518e231fc0278bd70182012a027c03117d200fc29a8533019a1b5403b91851761012e0188be90a6a14c40988265145e316c4ac8c3e808330543b88033007700c45f4803f00a6058c0b48c03176231a482e8c4f016e015c0f181d703ca077462d8c3f18fe30bc0c382d1151900c660a804b006231d491985531806059c63e40318096255c5eb803118d6014c1dd8469019e1de43b887c10e0612dc041847900f900c60188c4f00a6305401d87171fe100ee01d8c71009601048668553092631f42118c6e80831dec025895717ae3054017803b18e200c462780530a6614c463a83bf008231bc03c839d24ae316a020c03b18e231d41df80410096255c0278479212d013e63a8bd718063fbc63c925508220562020c04b12ae2f5c0178031189e00ec63880bb00a642449198f89182a316c63a847903c60efc04487c70f8a1c8c3ec838f1f6a04fc0708c6f008230bc63f8c3f030e))) (q (q (ReplayFast.packedGroup 6 0x4e9c4f3410593be19f456b868b13f20d0c2b481bf0d3e0b22059c061016a03cc0278099292a1fb44f3833501660dac09a89ec81671b444ff404f80c202d4079810513ea278c04c949513ce02cc027410580c202d40798a0d0cba278c4fa867d024603fc13b8513215e177c4fc40f3940627c41b58a1881cb007c71240e38a4e09f429440df8d1e2b5a06dc15f02c2039408d40d982be033c0b040d587ca0e6441888290c821d8205cd2a10a5902c600f898b131a1b344c780a9130213bc275897f222e2612054c98d01521b344c740a98162262ca4a811f01522614289801d025641845cf40a98162262ca4a89830a1602a44be80930d663c2a058c0a912fa178c0868093130902a64a480a7a2963e241a69061023e36aa00bc01714650276765882881371a3c219408f803e0b0a028c3ef0bb6191c04c84bf00ea07148138b6b020e070c015404d81b614440718124807b2b1c1b580fe805b44ec10940238d0a013200fc01f0046140401e81010d120af42278479005a1b4404783e50686026c04684d7072604dc04e914b00a1027615e90af0d16181c2be8213004e06e443282cb1736346c3a786ad1019026e368803d04e60184011802d003e140404781010d120af423c8343011a0e4c04d8051069a037a04dc6d1007a09cc03080d104e2007c01182bd098611e40168f17252e00941b8408f803e008c280803d02021a240a2403d8046178c04986d1005a023c5a580610cd24adc1a7801f0046430c347844f0a02178c24283e50d0a05142b593a90079023e00f80230bc600b43688093149e0d343fe8a8f07361ecc2758a6a810b144c10d4023805a1b44042809b057a0434368802d010a026c15e801f0a1611e45b08343215e1a2c3038213004e474c5648277040a1bbc34d9099037204dc3b3808f2926008c35a80ad18a9026e04d851315024adc5b0409b843642bc5474085803e00b423c80a70c12026c042801f0736142c01686d11502430c5a58ac900c20cf488891ab027d021600f80718736142c080808480a32a3c0a08484803f00b403880a9013a0d3c28a91c5002a182400f9061025608dc30686bd16b208ba00fc071015200b404e834f0da204b48e28051097e145400a83350d4e182400f8c8312ae08540688061017202c40ae40b98bc61b441ef852909ce16bc5528ab31de62b2200fc60920b602b4055801f068e04242bd40a9805a02741a785e30da22afc049810d1685027601685e30da218243f680a7157e024c5a1809b8a2600ca038c02d0da225248618a7712920d343fe8b4f057a06fc1a1834d229641841478a931ab900b6367802c809719bc823404184020f948d993e5100220ec41040358c1e0262016c6d10c12036435484f500b62b7c01686b5065a0cbc03080d501a2010402180bf006a00cc29492e502f202e41e993450042009497081a3050a372c5b98de520be318c038837d1ce605ac70040358da2036401684f500b62b7c1968061065e035402086090d6a14440b78121042200d40628e79206236a201ac6d101b200b435a860909ea016c56f832d00c21444090821116ae13ec19780d5008202fc9508dab06a6081404d88ed16f100b636880d909ea18240ac8511013a031401680610242010c01a8041017e13bc6c292a10421010627a805b0d520fa40759353055e08f402040358da200b403080050c12010c06c81590a22048404e80c509ea016c56f85e301aa080402f80bf087210f4025810506b60d8401a80f3021603d4140835280bf0f747bb81ce809710e421e805f020a515c085402d8c12010c36880d902b214445ab84f500b62b7c2248005005a2a5c19c86891cf500b605486d101b213d402d8adf0c12027406281590a2213ec4b281650ece200439e8799106a073c05f804b20b610e421e93d9040a093c23781270556360c0168d7082cb1b4430480d909ea016c56f804b1dcd02a636880d50c12036427a805b15be02a43b3873d27e502a602591b2813b1b4406c815909ea016c56f851f02ca459406a8201013a184430580a900c221bc5b985fb277602442f3872d1df20cf48d940a98da2056428f80d902ca4594258851116ae182427d84f500b62b7c021843f1cbe39e4002844912d22a5c13789c4813b1b440ac851f01b2144404e8061024239e471e8dfb1b02058c8188e18813b056428f80d902ca459428884f51cbe39e40b485fb013a02a46c041698da20a4c06a851f01b2182427a805b15be2dcc0db81970cc618341378e6082cb056428f860900861b4406c816f0c1202fc27a84ef1d59056606c84f50c1200cc294817907a600940ac8099239e12fc30787812529056606c860902b213d4a55415982f2009401084f50a5200cc21e80a9261a163206cc60900861b445b485e306221b443048b6902ca02fc06c842f0a0a3d0a06cc4eb0896182406283df096213ec0ac80e901b1056636883df09f6182406284b102b20574993813701aa132c19783310f9e2b7c03087b70d56034483f828309122a5c4058b5682cb1b447798b6882b31b4430484f902de010c27c884d017d049e09b818515be2d5c93e8743152d03c628d8008813713d4354869305020bfc30789c50caa049c07880f508b6492c07982ed28e2071c26c802b02be026c382406f84761c12013c10f022201bc01380250392023a086c12d0a26) (ReplayFast.packedGroup 6 0x5400f8355001e2b7419a825503d63b9a007c01f058600141a580810dbe2ebc338867d04e638dc02185b711ba059c3e7882f001d00e60258015007212f425f8049003e2ce402d89da8073007c025801506aa0cd401c86df0696007c59c86b50d662b742d78a3c8073007c1618335057a19f41a990cd010219c459c86af16aa28f4227803880b7007c59c83311479012e13384b1002a0d5419a8255013e012c02d8353219a020405480b10d9a25ec50c87a7145502c619880b080730bd4139803902021d3c5f3880c816302c417a86cd0d6a047c4e081011bed02a600980610d6a0cc405489dd062a26ca02dc04b04ce0d2c02d80cd81ea033202dc267002a012c1a586cd1ea5012e1338015066a0954025806100b60974086809122e20d2c029815d026e361436686b112f6280c0ff86e51f91012e02d804b0219016e00a801080970d2c025809f04ce09ac136835504ba45c4029895102ba516c91e8d7100b61a7c0d791e921424ad417680250c92089c30a8d888097001404f826704d609b400f83550026043c15e834b023e09748b8805312a205741f9945b087648f46b88d8500b604540d791e921420e9c95a82ed239600a40128df50c9251a411384c30c2a32ac17d87570ebe1f5c3fb84f10da6012c32f8d7e821f0054008810d802a0d4c040809f219a09748b885190b19016e6b88cf905323542006c05b02960034107410986aa4fea07ac33100c10336718806080df07c403740c789da060a05bc13d1f5e2af2059c279000e24b2057c4fb031d023e27c93d8808f055c8de401b808e006a046c07f006a03d4382815f0ce2007c16180430cc2112c07484b109ce11c43d487cb272501c625f84bd01a21aac14184890a52054c83f80f5042a0d1202fcd3f1c2234a202bc2691fb1012e22486810a1a012a009c071000a015c5ab8b39011e2afc04682010be2004c2fb810300be2c72009c08f157e015c5ab833f00e2004c12a80af0ece20fca498635090502be0478abf00ae2d5c19f808d04022c62009c071000a015c5ab808f157e0cfc59c808d0be20d840098061236601040578767168650a49de810280270bcc02b8b57167201c40478abf05fe0c2c53b80130fde2d3a057c05716ae0d841ae8071000a023c55f833f167202342f891b300821d9c5a1942902060d4c8ad8db328c60284166830705aa02ba046c05716ae01c40478abf137e2ce404682671f5201840028361066a0bcc76282050ed61d9c9cf819302b6040a038c08f157e0cb4197807100c1015e0478abf040a015c09b86b9003e0b0c302913b14ee0cdc3f487670e7a1b4c03f87f71f121eec38c90610206093c9cf8ba3173603e47f8405780ae17c40478abf003a024c5a14057803e0b0c30289bf00ae06a497d82670036047c6fc812f02b9023e01f8b57011e029e0618b38811f00fc5ab850f00c2023c4df83311672004402d85191b0e416c05b408f807e2d5c28780030102040c5a1851909da2ce40088ac322e236c201fc073007e1e7a046c21700e101fe00a802a80e3023c4df826700e20b641b04071937e099c2fc8eef0c4e069c0d68dc5138a046202acac704ea289a015c35d00563ffc33a8f8d0a2600b4302924d003e01c43fe87ed1e2613ec7b2825500aa081419e807f049e364c39c86b527ad01fe12a833d040a093c6c98d410e761ce435a87b71dd2209410e949314de29f40b1863b21ed01562428181148a291c52782b709da42047428a408057007c7b280a70dbe023466f801f014e1b7c046918d01e2144c34780710ffa2e1c6fa805505d600ac140807f055a0c1c9ad8160811b463407885130d1e01c43fe87ed011a1fb48c680f124960572053c01f0fda0af408f80a71f12433408780c529424f645c740a7857a39747b280cc80e300fc7ff8070811b492c02a93f880e7007c038c9492186486ca1e86df00e201cc5a68531037e0d0c1f280a7137a091c0468102814f07fc55d8740811b50f490d86df00e213b405340738dbe0d0ca1e921b00e2113c080850107ca0552038cb4100e22d7a01fc34d22960d6c347868b0d1a193432790b7028e050c6df8321051e047c03981f70bb600ac061826f09be273406381610756031401f837480e707dc932947300e60464137843b020d013e27680d4804f009c7318aa6804f22a445586a70166040c552867b009e181489d8a410202042454e844f0a020f9403884850d161ff419a8015004e023426b8393072e0e5409c813b23ce4f142be8029004205fc0c688651a160fc436c86130f46345a084c04f2276290405981030a2642bc038848481672a9436894951545013e00f8aa2809b013404c401b86c2096413182e300ea006c0598dec808b17fc051841d08260114027810a80cb1c6c0328afe820f0ac413388d2820b04c413e40f387ae04cc00d40b3a2e23d946dc406b83da4992027c28b00d5008e030804f020a0dac05a80f3020e181405989e5089212cc33d850b0212279c1f284eb2732008c83e87cf13f20e4c3db868b214e42bc2be8faf151a084c4328df516a1042603080b501e6041c02780b3020a0dac4f284b315ae445c345870913f214c462f8205273e1ee2083c04f00c204141b5801f13d90416082801f13fd041605989f70a16018405a80f313be02cc4fb8101009e44343dc87b50f7a1f4c7b98755020a)) (q (ReplayFast.packedGroup 6 0x22031d13b00110176a09800880b701d400440599f4a002202ac5a10011014e2d380088097186400440498c0a0022023c603001101162fb80088087110c004403d88820022014c62900110036005835c8013003428280290012024c35986b11e1500e693e818e803305d400c403589b6226a019c00b28c500260048ab0806307ec079402d805a03c200ec00b01dd003600e800d057a002407f8b1b00520744558802b0a260cd48578b3300ee01f4196832f0afe15d450a811d21e22cb2014c009007e010a00ec00901fe003415e8098801b003400480fe801b1b7c0428009008500061ad800106c100260068b3900110036018800d00e600d40198ac712b6098400e8513005242bc1d68485073641846d24033801a00cc09b801d0072271c1978073006a11240158667000a0d3c36f80791a9d00e60198137007200740158031069e048404780fb080e084201cc033026e007400680730136081401a802b066a00c45138055065a444400287670eca4e7c39e936715fa093c1298b5f09f217fc051825503724d843ca8e49083900ce10280350056142c34d8032806b01cc006802b066a00c45a08abd003a144c09b90af169a081401a84ef0206011c01c87670e7a094c0df803280733f2429b89bd01d6287a01ac031005600345a0851300e62af427a90af169a14c41028261004202b401483ad003a04dc19a86671b4636c421280350372094c39c8a890d663b7a01ac03100e62af40158335001a2d0400e813727d626f428984f5215e098401483ad004202b46d18b4d0a624b846b28a1f0aca0cb473d8b9d088e52cc081400d805600c4039800d157a0d3c36f836b058500ce1a786de801b1404039844b09d600ac19a8031069e4e4c1f286df0f9e1a2408087b71e86135c05b842f09620532004c035006600345b384eb00620c6c5aa800920fe05cc36f8343026e04041038c84806b00345b38031063628f401b8add006a49f48a789db026e0cc45ed4035801a2d9c51e803715ba00cc275803106362d5422486670dbe1a2408082731eb218bc1cc89db048e0894589811102e617bc1f08bf1026e4c3a019c031023d003600680330013002417f80e480672b740188b550892199c51e832d04ea336c88887650066001440740338cf60b0a018c03100660bfc0044033806200d4019913509d600d401b8a3b15ba49f44ed850501a900de09e8235065a09d42dd85b906323ef49834033806a2ce45b38a3d001a473c56e8cdb162613bc2f785ae80631b7c01a8037006200e401982c30fe2191c1738b3915ba28f413980870a0a2f2404a4039806e112c27586df006a03c49c987cf0dc221048f68a3d03321b7c16185e520c22f12019c033006a00dc36f8b39147a2ebc139809901ba112c33384bf001201ac96485590b8a0d0c95690ed16ed00c636f8035006e2ce47d382830d560b0c17380d105260024018830b00722c4c2f783e1007a00cc258821509d6199c04393930a0a0c4468e87d11aae2f2407e80f91e76030201ec037006a2ce40688fa70d560a0c0188009061600e458984891032046201cc10b023212241ef4037813200d4338400986c200241ad40358a2a42bc16188730dbe026488f86df06d601cc01e848500fe13ac9c983e50a0a14c43e88761012a1f4c4cd827121b615a40768148802b065c041400b801609b4000835b087613e4296931b00b9002e1358015001600d200ac037002a1ae408c801104ce24b401c8052806f005413580011efa01d435c8011006d005600a84fb00020124022835a809309ac04f852b006b00d403a403984ce02ea00ac001002a4a3c135809f006a01d4008852c806f099c01b892c802b0054000802b06b600e428c8045823e51ba01cc00106b600ac133826d09ea01b40558107125a3d4c220805312c2046200ac01504d612c401a8075029900d6000835b04ce3df409780b2802b099c13680ab1b06361c28d80531259004e33b86810025002e000800b06b500060048001002a0d5401a8dff05020c0c00880f7006f14b47b28052806b00040048067002a0d4a004c035018a002400f82c300720d5494d8036806b007c1618039000200541aa84b1008a010c07286610e8e37fc1408b8f139a07c403780e90982041401a808d0ce2035c0a9814f01c60fac27d80bf07ca13a46ab4045807200041aa87e705062e3c4e68031020a01c42604039800200541aa801f167200e4258804300962dc402c8e250e8e37fc0c980e90262012425e83cf0e6a047c02280bf09de018a02cc4b1003e467c09b814b048e27cc338404ba57621440724039803e0b0c00083550012031401b92b300b206b40844037848a1ad464980e11d39003e2948a1104b9000600a8039001e00040088526800300040078267007200541aa8279002214b430f905b0096018450c8a0b09de00da025c04b13ba2c5459e833109de3612025c2450d6a00de6498d76800300e400786cd04f20d54136801500222544135852d00ea04a482d86170c3a10bc03084fb04ce0cd401b86a9010214441ac80cd0026057c0028d850d02458400086b1117a20fc0fe880907ba009a01bc0651b0a08441988137136600dc4e4400f807200540628009003e0d5459c8a3d001e1ad4196905b15ba0d2c5d78d76801f007c00a800e8073007c00a804b0072003e59c8a3d1672) (q (ReplayFast.packedGroup 6 0x9a000c01f004a000400d8019007a0082005c0070012004c00f80150016006c01e80530051002e009801f0012001c00a805d006e0f9401a8059005e419c2f8809c8007007c0038009000602040008011005e00fc06c85f103fe13ac8b88bc51c090026009801f0132015a003c01f0016000400f8009000e0c1c182805b0051002600f8007001600a40218033052600240c785210002499403588d3001e057c05e809e8013007c003800b0052084c02180330526000400b88d3025e002401d82568013084c000829301b1001e00f8001001201a41838133025e01bc00388d3002f007c03380030099002600f8011003e002c00081fb00b6020c149830d001214b429483d7006213ec00d806d002e01540168005005617bc366803916c2013c4ea403987ba039c4ce804f159100ae00f800103f6016c00580830a5a00c40168293061a0f5c00d8065005500b600f80a1005900ae00f857f00020bcc14981fb061a002402d852d09620f5c00d806d002e0154031802b00b2010402280390cf21a9440d8ee92845010600f857f00020bcc14981fb061a002402d852d09620f5c00d806d002e01540318093005701240288041090a19e42f883e503fe14c43ac4017803e01b4149800103f60c3402d852d07ae006c29484fb0012002c2bf8097000a01d402c80171df6017a00bc02b09da005a03ac01f000207ec02d8293061a14b400583d7012e0014036801b001201d412886cd139226e44ce84ed112d01d600f800103f6016c29484fb0a5a0f5c0058097000a05ec00f800103f6002c02d852d07ae025c002806d05260c34004857f0d9a2b240638ad080db007c00081fb00b614b401880251cf1005e01380d504a1005600a8016802300540084065802a14f2031c01522ad017e00a822a80b300547a94057802a0aba028c015133d013600a8352809700545114049802a2b7a022c01516d1010600a8aca807f00545154039802a2d8a01bc015147100d600a8a02805f00544bd402b802a2d72013c0151465007600a8a188033007c099801300f21302009c01f001500160028013002b007c00c4013804e004c00a8e55002600ac5054015804e004c3348275003e002c00e8b15019600dc580800d004a13ec081867b096607d4587805d161200544d580870037006c000401d804e004c72a4005802600fc0048a5f01022c0400f801100020264179947322ae282c00188d304e626ac29e80e903fe0cc4002829f276a1d32009c01300061b3c00980090d7200740178011000251cc06788d2805f029c009401d8d9e1ae400880130012057c0ae8173017a255c01a4013803a00ac36786cd00c2143c0138ebd1002210c3b3832d067e002c45e8ebf0c62004c586802500ba2bfc58385e91cfd007636686cf003a009c0308a5d065a1a0c01789a9000201ac45e9265015d00be01386cd14ba0cec00e8061065a17c447280410206009408b401d803a1b3452e401d803e009c366800b06c2025408c808d005200c402b8eab065e4b144008835019600748338025005d003e0078526805b011420d402b85fe0002004c34b003e0022012c5110019006e183801a804313d4296400d801a13d402692e5100e05e42948527097e19cc00f80510342016a006c02502f200844019185190600340a5801f00ca010c01e835305560002012c4f502f200949868526803300fc00c802d0056057400c806d249600ac016815f042245c401ac6b500bd00ae01580190d7e00b403686a7006a054406d8000806b00640168039006a01bc03b8049010a234a01ac019007201bc0328b87005a14b401a803d00561afc02486a7011e012c04585dd029e034406b838900b2009c065806300460cb406940598056006435f86a700ca012401680390a5a012c2ee806f007a2e1c01a808f0116053c06b83891bea1cc4068829d03fa15fc03692610172016412b821700560cd4036806500c62a4c011929700ea17bc0528885014634040da8469053639ba03ac0a51b09016600c86a700ca00b401c852d00de2e1c01a808f01164d2201cc019005a00e40b08039003200ac35f802d00ca1a9c0d580d10a3e01fc032806d009201c404480591d2d00e6032815101ae50ac03f80190a3e00a40648031000100660368019031e002c01c40658a26002c04d806d031e00e603c84c102660002006c00d007101660319473000100663478058801b003400c8d10807302a46ca40038006007c04c40038072000c93e8212800749f400f820d00ae02ac01c84fb010200fc0018225042e002c03a807d000240cc04881f3061a466c932811302ba046409b842f00f603fc05680651ad62c0c6b28ff103ae097a032c0ff27621b3403240ad9a9233d42338d4a80f70f9403d844b1542134203dc07b019500e600f807524fa00040e58038815316046a640a39c123abc7438e710752374a04fc95702a2320a006c01902da341a004c00d0011002e00580088037006c004405780ae002204dc0df00110266061800880a30144004408981120022019c0330011025e04b800880230044004401d803a002204ac2d90011023e3098008811b388c004408786fe0022042c45f0011020e69d800880fb500c00440799b2e002203bc733001101d637b800880e736cc00440718f760022037c279001101b6a4a800880d7098c00440679f52) (ReplayFast.packedGroup 2 0x38009016a001c004801d0012001c030800300460024003801f0026000427584ef007e0014012800d006601c4037804b09f615fc02384b1089246dc01b4001803e004c0048007001600fc012800d009613ec259867b000201640179067105e1eb43db885d18be0ddc01b8073008e01743498005214a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32738 : (runProg 6 (evenMask 217) (s32738,get4 s32738 0) p32738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h39 h62 h64 h78 h87 h94 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u39 (R u23 (R u15 Z301 15) 23) 39)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u55 := (R u53 (R u39 (R u23 Z2822 23) 39) 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32738 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R Z5337 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1947,Z6252,Z1947,Z1947⟩,⟨(R Z2805 u126 126),Z7268,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u65 Z207 65),Z4310,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1265 121),(R Z5485 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R Z6562 u94 94),Z2207,Z2207⟩,⟨(R u57 Z3011 57),(R Z7589 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4588 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1422,Z5686,Z1422,Z1422⟩,⟨(R u15 Z2414 15),(R Z6897 u7 7),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5092 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5970 u80 80),Z1735,Z1735⟩,⟨Z2667,(R (R Z6995 u7 7) u94 94),Z2667,Z2667⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R Z5387 u124 124),Z1087,Z1087⟩,⟨(R u39 Z1978 39),(R Z6334 u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2906 u128 128),Z7395,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4358 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1313,Z5527,Z1313,Z1313⟩,⟨Z2234,Z6654,Z2234,Z2234⟩,⟨(R u64 Z3071 64),Z7728,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4639 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1495 u94 94),(R Z5762 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2491 112),(R (R Z6917 u7 7) u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3493⟩,⟨⟨Z894,(R Z5128 u106 106),Z894,Z894⟩,⟨Z1799,(R Z6040 u7 7),Z1799,Z1799⟩,⟨Z2693,(R Z7017 u7 7),Z2693,Z2693⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1123 u94 94),Z5419,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 Z2073 112),Z6414,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2931 121),(R (R Z7451 u80 80) u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4412 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6724 u7 7),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3257,Z7813,Z3257,Z3257⟩⟩,⟨⟨Z619,Z4692,Z619,Z619⟩,⟨(R u15 Z1569 15),Z5792,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2573,(R (R Z6937 u7 7) u80 80),Z2573,Z2573⟩,Z3543⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨(R u4 Z1837 4),(R Z6081 u7 7),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7077 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4158,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1219 96),(R Z5464 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2140,Z6510,Z2140,Z2140⟩,⟨(R u57 Z2949 57),Z7506,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4512,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5663 u106 106),Z1385,Z1385⟩,⟨Z2345,Z6834,Z2345,Z2345⟩,Z3337⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4719,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5829 u124 124),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2613,(R Z6965 u7 7),Z2613,Z2613⟩,Z3589⟩,⟨⟨(R u4 Z986 4),Z5315,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6162,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R Z7197 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1043 53),(R Z5360 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,Z6276,Z1959,Z1959⟩,⟨Z2859,Z7283,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4322,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1274 121),(R Z5496 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2216,Z6594,Z2216,Z2216⟩,⟨(R u57 Z3015 57),Z7641,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4606,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 Z1431 96),Z5697,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u39 Z2418 39),(R Z6904 u7 7),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3462⟩,⟨⟨(R u65 Z843 65),Z5097,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u106 106),Z5986,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,(R (R Z6999 u7 7) u94 94),Z2673,Z2673⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R Z5394 u124 124),Z1097,Z1097⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u55 55),Z6350,(R (R u39 (R Z2001 u7 7) 39) u55 55),(R (R u39 (R Z2001 u7 7) 39) u55 55)⟩,⟨(R Z2910 u128 128),(R Z7408 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4373,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1328,(R Z5542 u106 106),Z1328,Z1328⟩,⟨Z2238,Z6674,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7744 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4648,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R Z5767 u106 106),Z1499,Z1499⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z6922 u7 7) u94 94),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3505⟩,⟨⟨Z903,(R Z5135 u124 124),Z903,Z903⟩,⟨Z1815,(R Z6049 u7 7),Z1815,Z1815⟩,⟨Z2705,(R Z7023 u7 7),Z2705,Z2705⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3890,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1128 u94 94),Z5425,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),Z6430,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2935 121),(R Z7463 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4480,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1366,(R Z5563 u124 124),Z1366,Z1366⟩,⟨(R Z2316 u61 61),(R Z6728 u7 7),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3261 u128 128),Z7835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4697 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R Z5804 u124 124),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2585,(R (R Z6941 u7 7) u80 80),Z2585,Z2585⟩,Z3563⟩,⟨⟨(R Z964 u87 87),(R Z5169 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1853 68),(R Z6089 u7 7),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z7097 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4167,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1224,(R Z5469 u106 106),Z1224,Z1224⟩,⟨Z2151,(R Z6533 u94 94),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7520,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z440,(R Z4566 u106 106),Z440,Z440⟩,⟨Z1389,(R Z5668 u106 106),Z1389,Z1389⟩,⟨Z2353,Z6864,Z2353,Z2353⟩,Z3352⟩,⟨⟨(R u15 Z711 15),(R Z4727 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),(R Z5836 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u55 55),(R Z6976 u7 7),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3595⟩,⟨⟨(R u68 Z999 68),Z5321,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1905 117),(R Z6193 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7219,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5376 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z6302 u80 80),Z1968,Z1968⟩,⟨(R u64 Z2879 64),(R Z7304 u80 80),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z228,Z4340,Z228,Z228⟩,⟨(R u121 Z1280 121),Z5502,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6614,Z2222,Z2222⟩,⟨(R u121 Z3039 121),(R Z7692 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4618,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1455,(R Z5702 u124 124),Z1455,Z1455⟩,⟨(R u112 Z2428 112),(R Z6908 u7 7),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3469⟩,⟨⟨Z859,(R Z5105 u106 106),Z859,Z859⟩,⟨(R Z1764 u106 106),Z5998,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2680,(R Z7004 u7 7),Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R Z5405 u124 124),Z1101,Z1101⟩,⟨(R u39 Z2031 39),(R Z6362 u94 94),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u57 Z2920 57),(R Z7421 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4392,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1335 u94 94),(R Z5547 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2242,Z6690,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3172 62) 64),(R Z7761 u94 94),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u62 Z1518 62),(R Z5778 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6926 u7 7),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨Z913,(R Z5153 u106 106),Z913,Z913⟩,⟨(R u4 Z1822 4),(R (R Z6061 u7 7) u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u124 124),(R Z7031 u7 7),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3962 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u23 (R Z1154 u7 7) 23) u55 55),Z5430,(R (R u23 (R Z1154 u7 7) 23) u55 55),(R (R u23 (R Z1154 u7 7) 23) u55 55)⟩,⟨(R u57 Z2100 57),(R Z6454 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),(R Z7474 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4496,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1372,(R Z5574 u124 124),Z1372,Z1372⟩,⟨(R Z2321 u61 61),(R (R Z6783 u80 80) u94 94),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u78 Z683 78),Z4706,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,Z5810,Z1592,Z1592⟩,⟨Z2600,(R (R Z6949 u7 7) u94 94),Z2600,Z2600⟩,Z3575⟩,⟨⟨(R Z969 u87 87),(R Z5180 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1860 68),(R Z6110 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),Z7148,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4180 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z5475,Z1235,Z1235⟩,⟨Z2159,(R Z6545 u94 94),Z2159,Z2159⟩,⟨(R u121 Z2981 121),Z7557,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4572 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1393,Z5675,Z1393,Z1393⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6884 u7 7),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3359⟩,⟨⟨(R u15 Z718 15),(R Z5078 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1700 65),Z5859,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6982 u7 7) u94 94),Z2649,Z2649⟩,Z3613⟩,⟨⟨(R u68 Z1008 68),Z5326,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1919 u103 103),Z6217,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7235,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1078,(R Z5381 u106 106),Z1078,Z1078⟩,⟨Z1973,(R Z6318 u80 80),Z1973,Z1973⟩,⟨Z2897,(R Z7356 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R Z254 u14 14),Z4352,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1302,(R Z5522 u106 106),Z1302,Z1302⟩,⟨Z2228,Z6634,Z2228,Z2228⟩,⟨(R u64 Z3057 64),Z7708,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4634,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1472 u61 61),(R Z5755 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6912 u7 7),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3475⟩,⟨⟨Z885,Z5110,Z885,Z885⟩,⟨(R u39 Z1777 39),Z6022,(R u39 Z1777 39),(R u39 Z1777 39)⟩,⟨Z2689,(R Z7009 u7 7),Z2689,Z2689⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,Z5411,Z1108,Z1108⟩,⟨(R u112 Z2067 112),Z6394,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2927 57),(R Z7441 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4407,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1339 u94 94),Z5553,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2267 u48 48),(R (R Z6716 u7 7) u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3211,Z7801,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z612 15),(R Z4684 u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u15 Z1565 15),(R (R Z5783 u106 106) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6933 u7 7) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩,⟨⟨Z917,Z5159,Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z6069 u7 7),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4135,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1185 23),Z5449,(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨(R u121 Z2125 121),Z6486,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R Z7486 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4504 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z5580,Z1377,Z1377⟩,⟨Z2334,Z6798,Z2334,Z2334⟩,Z3321⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4711 u124 124),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5824,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2608,(R Z6960 u7 7),Z2608,Z2608⟩,Z3583⟩,⟨⟨(R u4 Z978 4),(R Z5187 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z6130 u94 94),Z1865,Z1865⟩,⟨(R u117 Z2748 117),Z7185,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4298,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),Z5480,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,(R Z6553 u94 94),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z7578 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4580 u106 106) u124 124),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1418,Z5681,Z1418,Z1418⟩,⟨(R u112 (R u78 Z2389 78) 112),(R (R Z6891 u7 7) u94 94),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3412⟩,⟨⟨(R u15 (R Z730 u7 7) 15),(R Z5085 u124 124),(R u15 (R Z730 u7 7) 15),(R u15 (R Z730 u7 7) 15)⟩,⟨Z1723,(R Z5867 u124 124),Z1723,Z1723⟩,⟨Z2662,(R Z6989 u7 7),Z2662,Z2662⟩,Z3633⟩,⟨⟨(R u68 Z1015 68),Z5332,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z6234 u80 80),Z1937,Z1937⟩,⟨(R u117 Z2783 117),Z7246,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5339,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1948,(R Z6253 u94 94),Z1948,Z1948⟩,⟨(R u117 Z2833 117),Z7275,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4312,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),Z5487,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6570,Z2210,Z2210⟩,⟨(R u57 Z3012 57),(R Z7595 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z517,Z4600,Z517,Z517⟩,⟨Z1423,Z5693,Z1423,Z1423⟩,⟨(R u39 Z2415 39),(R Z6899 u7 7),(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3420⟩,⟨⟨(R u1 Z817 1),Z5093,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨Z2668,(R (R Z6996 u7 7) u94 94),Z2668,Z2668⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5389,Z1088,Z1088⟩,⟨(R u39 Z1982 39),(R Z6338 u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2907 u128 128),(R Z7398 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4360 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1316,Z5528,Z1316,Z1316⟩,⟨Z2235,Z6658,Z2235,Z2235⟩,⟨Z3072,Z7730,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),(R Z4640 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),(R Z5763 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6919 u7 7),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3495⟩,⟨⟨Z895,Z5129,Z895,Z895⟩,⟨Z1805,(R (R Z6041 u7 7) u80 80),Z1805,Z1805⟩,⟨Z2698,(R Z7018 u7 7),Z2698,Z2698⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5421 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u112 Z2076 112),Z6418,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2932 121),(R Z7458 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4418,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,Z5560,Z1363,Z1363⟩,⟨Z2295,(R Z6725 u7 7),Z2295,Z2295⟩,⟨(R Z3258 u128 128),Z7821,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4693,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R Z5793 u124 124),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2576,(R (R Z6938 u7 7) u80 80),Z2576,Z2576⟩,Z3546⟩,⟨⟨Z945,Z5166,Z945,Z945⟩,⟨(R u4 Z1838 4),(R Z6082 u7 7),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R (R u53 Z2736 53) u55 55) u61 61),(R Z7079 u80 80),(R (R (R u53 Z2736 53) u55 55) u61 61),(R (R (R u53 Z2736 53) u55 55) u61 61)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4160,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,(R Z5465 u106 106),Z1221,Z1221⟩,⟨Z2145,Z6514,Z2145,Z2145⟩,⟨(R u57 Z2950 57),Z7510,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4556 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z5664 u106 106),Z1386,Z1386⟩,⟨Z2346,Z6835,Z2346,Z2346⟩,Z3339⟩,⟨⟨(R u15 Z706 15),Z4720,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1659,Z5831,Z1659,Z1659⟩,⟨Z2623,(R Z6966 u7 7),Z2623,Z2623⟩,Z3591⟩,⟨⟨(R u4 Z987 4),(R Z5317 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),(R Z6174 u80 80),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7199 u80 80),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5362,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1962,Z6286,Z1962,Z1962⟩,⟨(R u64 Z2876 64),Z7287,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4324,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1276 121),Z5498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z6602,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z7648 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4608,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1432 96),Z5698,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u39 (R u15 Z2419 15) 39),(R Z6905 u7 7),(R u39 (R u15 Z2419 15) 39),(R u39 (R u15 Z2419 15) 39)⟩,Z3464⟩,⟨⟨(R u65 Z845 65),Z5098,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5989 u94 94),Z1761,Z1761⟩,⟨Z2677,(R Z7001 u7 7),Z2677,Z2677⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5396,Z1098,Z1098⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u55 55),Z6354,(R (R u39 (R Z2002 u7 7) 39) u55 55),(R (R u39 (R Z2002 u7 7) 39) u55 55)⟩,⟨(R Z2911 u128 128),(R Z7411 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4375,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1329,(R Z5543 u106 106),Z1329,Z1329⟩,⟨Z2239,Z6678,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7746 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4673,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R Z5774 u106 106),Z1505,Z1505⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z6923 u7 7),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3506⟩,⟨⟨Z905,Z5137,Z905,Z905⟩,⟨(R Z1816 u103 103),(R Z6050 u7 7),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2713 u124 124),(R Z7024 u7 7),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3891,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 (R Z1150 u7 7) 23),Z5426,(R u23 (R Z1150 u7 7) 23),(R u23 (R Z1150 u7 7) 23)⟩,⟨(R u57 Z2089 57),Z6434,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R Z7464 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4484,Z387,Z387⟩,⟨Z1367,Z5565,Z1367,Z1367⟩,⟨(R Z2318 u61 61),Z6740,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3263,Z7844,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z635 78),(R Z4698 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1580 96),Z5806,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2597,(R (R Z6942 u7 7) u80 80),Z2597,Z2597⟩,Z3566⟩,⟨⟨(R Z966 u87 87),Z5171,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1854 68),(R Z6090 u7 7),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z7129 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4169,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),(R (R Z5470 u106 106) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2154,(R Z6537 u94 94),Z2154,Z2154⟩,⟨(R u57 Z2954 57),(R Z7523 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4568 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1390,(R (R Z5669 u106 106) u124 124),Z1390,Z1390⟩,⟨(R u62 Z2354 62),Z6867,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3353⟩,⟨⟨(R u15 Z712 15),(R Z4728 u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1692 65),(R Z5854 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2639 u55 55),(R Z6978 u7 7),(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3596⟩,⟨⟨(R u68 Z1002 68),Z5322,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1907 117),Z6202,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7221,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),(R Z5377 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R Z6306 u80 80),Z1970,Z1970⟩,⟨Z2891,Z7321,Z2891,Z2891⟩⟩,⟨⟨(R Z249 u14 14),Z4346,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1288,(R Z5503 u124 124),Z1288,Z1288⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,⟨(R u121 Z3040 121),(R Z7693 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R Z1469 u61 61),Z5704,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 Z2430 112),(R Z6909 u7 7),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3470⟩,⟨⟨Z864,Z5106,Z864,Z864⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨Z2681,(R Z7005 u7 7),Z2681,Z2681⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1102,Z5407,Z1102,Z1102⟩,⟨(R u39 Z2033 39),Z6370,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u57 Z2921 57),(R Z7428 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u94 94),(R (R Z5548 u106 106) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2245,Z6694,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7763 u94 94),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4679,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5779 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6927 u7 7),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3533⟩,⟨⟨Z914,(R (R Z5154 u106 106) u124 124),Z914,Z914⟩,⟨(R u4 Z1825 4),(R (R Z6062 u7 7) u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u124 124),(R Z7032 u7 7),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3970,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R u23 (R Z1155 u7 7) 23) u55 55),(R Z5444 u106 106),(R (R u23 (R Z1155 u7 7) 23) u55 55),(R (R u23 (R Z1155 u7 7) 23) u55 55)⟩,⟨(R u57 Z2102 57),Z6462,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z7475 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4498,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,Z5576,Z1373,Z1373⟩,⟨Z2322,(R Z6785 u80 80),Z2322,Z2322⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩,⟨⟨(R u78 Z685 78),Z4708,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5811 u124 124),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2601,(R Z6953 u7 7),Z2601,Z2601⟩,Z3577⟩,⟨⟨Z970,Z5182,Z970,Z970⟩,⟨(R u68 Z1862 68),Z6114,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z7163,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4186,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2160,(R Z6546 u94 94),Z2160,Z2160⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7561,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4574 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,Z5676,Z1394,Z1394⟩,⟨(R u112 Z2376 112),(R Z6885 u7 7),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3373⟩,⟨⟨(R u15 Z721 15),Z5079,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1703 65),(R Z5861 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z6983 u7 7),Z2658,Z2658⟩,Z3620⟩,⟨⟨(R u68 Z1010 68),Z5328,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z7236,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1081,Z5382,Z1081,Z1081⟩,⟨Z1974,(R Z6322 u80 80),Z1974,Z1974⟩,⟨Z2898,Z7367,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z262 78),Z4354,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1305,Z5523,Z1305,Z1305⟩,⟨Z2230,Z6638,Z2230,Z2230⟩,⟨(R u64 Z3058 64),Z7716,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4636,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1473 u61 61),(R Z5757 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u112 Z2481 112),(R Z6913 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3488⟩,⟨⟨Z887,Z5111,Z887,Z887⟩,⟨(R u39 Z1782 39),(R Z6033 u7 7),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2690,(R Z7010 u7 7),Z2690,Z2690⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5412 u124 124),Z1114,Z1114⟩,⟨(R u112 Z2070 112),Z6402,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2928 57),(R Z7442 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4408,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1340 u94 94),Z5554,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2268 u48 48),(R Z6719 u7 7),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3237 u55 55) u61 61),Z7806,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩⟩,⟨⟨(R u15 Z614 15),Z4689,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1566,(R Z5785 u106 106),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6934 u7 7) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3539⟩,⟨⟨(R u23 Z922 23),Z5160,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1833 4),(R Z6070 u7 7),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z7048,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4144,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1186 23),Z5450,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u121 Z2126 121),(R Z6493 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z7491 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4509,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5581 u124 124),Z1379,Z1379⟩,⟨Z2336,Z6800,Z2336,Z2336⟩,Z3325⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4712 u124 124),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5825 u124 124),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2609,(R (R Z6961 u7 7) u94 94),Z2609,Z2609⟩,Z3585⟩,⟨⟨(R u4 Z980 4),Z5189,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z7186,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4300,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1251 57),Z5482,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2194,(R Z6554 u94 94),Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z7585,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4585 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1419 u32 32),Z5682,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2401,(R Z6893 u7 7),Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u15 (R Z731 u7 7) 15),Z5087,(R u15 (R Z731 u7 7) 15),(R u15 (R Z731 u7 7) 15)⟩,⟨Z1724,(R Z5870 u124 124),Z1724,Z1724⟩,⟨Z2663,(R Z6990 u7 7),Z2663,Z2663⟩,Z3635⟩,⟨⟨(R u68 Z1016 68),Z5334,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,(R Z6236 u80 80),Z1939,Z1939⟩,⟨(R u117 Z2785 117),(R Z7251 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3809,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5353 u106 106),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1949,(R Z6254 u94 94),Z1949,Z1949⟩,⟨(R u117 Z2834 117),Z7280,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4314,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5494,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z6578,Z2212,Z2212⟩,⟨(R u57 Z3013 57),Z7601,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z529,Z4601,Z529,Z529⟩,⟨(R u96 Z1425 96),Z5694,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u39 (R u15 Z2416 15) 39),(R Z6901 u7 7),(R u39 (R u15 Z2416 15) 39),(R u39 (R u15 Z2416 15) 39)⟩,Z3422⟩,⟨⟨(R u1 Z819 1),Z5094,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1741,Z5978,Z1741,Z1741⟩,⟨Z2671,(R (R Z6997 u7 7) u94 94),Z2671,Z2671⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5392,Z1090,Z1090⟩,⟨(R u39 Z1988 39),(R Z6340 u80 80),(R u39 Z1988 39),(R u39 Z1988 39)⟩,⟨Z2908,(R Z7399 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z277,Z4366,Z277,Z277⟩,⟨Z1317,(R Z5529 u124 124),Z1317,Z1317⟩,⟨Z2236,Z6666,Z2236,Z2236⟩,⟨Z3076,(R Z7734 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u4 Z564 4),Z4645,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1497 u94 94),(R Z5764 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z6920 u7 7),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3498⟩,⟨⟨Z897,Z5130,Z897,Z897⟩,⟨(R Z1813 u103 103),(R (R Z6042 u7 7) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2699,(R Z7019 u7 7),Z2699,Z2699⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3887,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1126 u94 94),Z5422,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u103 103),Z6422,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2933 121),(R Z7461 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4420,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,Z5561,Z1364,Z1364⟩,⟨Z2296,(R Z6726 u7 7),Z2296,Z2296⟩,⟨(R Z3259 u128 128),Z7824,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4694,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u23 Z1571 23),Z5795,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2581,(R (R Z6939 u7 7) u80 80),Z2581,Z2581⟩,Z3548⟩,⟨⟨Z952,Z5167,Z952,Z952⟩,⟨(R u68 Z1848 68),(R Z6085 u7 7),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z7080 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4165,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1222 96),(R Z5467 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2147,Z6518,Z2147,Z2147⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7512 u94 94),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4558 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z5666 u106 106),Z1387,Z1387⟩,⟨Z2347,Z6858,Z2347,Z2347⟩,Z3341⟩,⟨⟨(R u15 Z708 15),(R Z4725 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u1 Z1663 1),(R Z5832 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,(R Z6967 u7 7),Z2633,Z2633⟩,Z3593⟩,⟨⟨(R u4 Z989 4),Z5318,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6182,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2756 53),(R Z7205 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R Z5373 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,(R Z6294 u80 80),Z1963,Z1963⟩,⟨(R u64 Z2877 64),Z7290,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4330 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1277 121),Z5499,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨(R u121 Z3037 121),Z7658,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z543,(R Z4609 u124 124),Z543,Z543⟩,⟨(R Z1444 u124 124),(R Z5699 u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2420 15),(R Z6906 u7 7),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3465⟩,⟨⟨(R u65 Z849 65),(R Z5099 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u106 106),(R Z5990 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R Z7002 u7 7),Z2678,Z2678⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1099,Z5403,Z1099,Z1099⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u55 55),Z6358,(R (R u39 (R Z2003 u7 7) 39) u55 55),(R (R u39 (R Z2003 u7 7) 39) u55 55)⟩,⟨(R u57 Z2916 57),(R Z7412 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4384 u106 106),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1330,(R Z5545 u106 106),Z1330,Z1330⟩,⟨Z2240,Z6682,Z2240,Z2240⟩,⟨(R u64 (R u62 Z3170 62) 64),(R Z7755 u94 94),(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1507 62),(R Z5775 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z6924 u7 7),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3527⟩,⟨⟨Z908,(R Z5148 u106 106),Z908,Z908⟩,⟨(R Z1817 u103 103),(R Z6054 u7 7),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2714 u124 124),(R Z7027 u7 7),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3892,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R u23 Z1151 23) u55 55),Z5427,(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨(R u57 Z2093 57),Z6442,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2937 121),(R Z7466 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4492,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5572,Z1368,Z1368⟩,⟨(R Z2319 u61 61),Z6751,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7846,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z645,(R Z4700 u124 124),Z645,Z645⟩,⟨(R u96 Z1583 96),Z5807,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2598,(R (R Z6943 u7 7) u80 80),Z2598,Z2598⟩,Z3568⟩,⟨⟨Z967,Z5178,Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z6092 u7 7),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z7132 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4172,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),(R Z5472 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2157,(R Z6538 u94 94),Z2157,Z2157⟩,⟨(R u57 Z2955 57),(R Z7527 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4569 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1391,(R Z5671 u106 106),Z1391,Z1391⟩,⟨(R u62 Z2356 62),Z6876,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3355⟩,⟨⟨(R u15 Z715 15),Z5073,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1694 65),Z5856,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z6979 u7 7),Z2645,Z2645⟩,Z3599⟩,⟨⟨(R u68 Z1004 68),Z5323,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z7224,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1070 u87 87),(R Z5378 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1971,(R (R Z6309 u80 80) u94 94),Z1971,Z1971⟩,⟨Z2892,Z7337,Z2892,Z2892⟩⟩,⟨⟨(R Z250 u14 14),Z4349,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1299,Z5505,Z1299,Z1299⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,⟨(R u121 Z3041 121),(R Z7695 u94 94),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4629,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1470 u61 61),(R Z5706 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2433 112),(R Z6910 u7 7),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3471⟩,⟨⟨Z873,Z5107,Z873,Z873⟩,⟨(R u39 Z1770 39),Z6014,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2683,(R Z7006 u7 7),Z2683,Z2683⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1103,Z5408,Z1103,Z1103⟩,⟨(R u39 Z2034 39),Z6378,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u57 Z2922 57),(R Z7432 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4405,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1337 u94 94),(R Z5550 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2258,(R Z6714 u7 7),Z2258,Z2258⟩,⟨(R u64 (R u62 Z3174 62) 64),Z7785,(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨(R Z595 u80 80),Z4680,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1553,(R (R Z5780 u106 106) u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6928 u7 7),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3534⟩,⟨⟨Z915,(R Z5156 u106 106),Z915,Z915⟩,⟨(R u4 Z1827 4),(R Z6065 u7 7),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2718 u124 124),(R Z7034 u7 7),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4130,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,Z5445,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6470,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7477 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4501 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,Z5577,Z1374,Z1374⟩,⟨Z2323,(R Z6787 u80 80),Z2323,Z2323⟩,Z3317⟩,⟨⟨(R u78 Z687 78),(R Z4709 u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1637 96),Z5813,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2602,(R Z6956 u7 7),Z2602,Z2602⟩,Z3579⟩,⟨⟨(R u4 Z973 4),(R Z5184 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z6126,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7173 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4188,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z5477,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2161,(R Z6549 u94 94),Z2161,Z2161⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4577 u106 106) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1398,(R Z5677 u124 124),Z1398,Z1398⟩,⟨(R u112 (R u78 Z2378 78) 112),(R (R Z6886 u7 7) u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3375⟩,⟨⟨(R u15 Z724 15),Z5080,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1706,(R Z5863 u124 124),Z1706,Z1706⟩,⟨Z2660,(R Z6985 u7 7),Z2660,Z2660⟩,Z3621⟩,⟨⟨(R u68 Z1012 68),(R Z5330 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1931,Z6222,Z1931,Z1931⟩,⟨(R u117 Z2780 117),Z7242,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z5385,Z1082,Z1082⟩,⟨Z1975,(R Z6326 u80 80),Z1975,Z1975⟩,⟨Z2901,Z7378,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z263 78),Z4356,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1310,Z5524,Z1310,Z1310⟩,⟨Z2232,Z6642,Z2232,Z2232⟩,⟨(R u64 Z3069 64),Z7723,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4637 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,(R (R Z5758 u106 106) u124 124),Z1485,Z1485⟩,⟨(R u112 Z2482 112),(R Z6914 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3489⟩,⟨⟨Z888,(R Z5112 u124 124),Z888,Z888⟩,⟨Z1789,(R Z6034 u7 7),Z1789,Z1789⟩,⟨Z2691,(R Z7012 u7 7),Z2691,Z2691⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1115,Z5414,Z1115,Z1115⟩,⟨(R u112 Z2071 112),Z6406,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7447 u80 80) u94 94),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4409 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5555,Z1341,Z1341⟩,⟨(R u112 Z2273 112),(R Z6722 u7 7),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3254,Z7808,Z3254,Z3254⟩⟩,⟨⟨(R u15 Z615 15),Z4690,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R Z5787 u106 106) u124 124),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6935 u7 7) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨(R u23 Z924 23),Z5161,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u4 Z1834 4),(R Z6074 u7 7),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z7071 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4150 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1192 23),(R Z5451 u124 124),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R u121 Z2128 121),(R Z6494 u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7499,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨Z2342,Z6813,Z2342,Z2342⟩,Z3331⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4717,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z5827,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2610,(R Z6962 u7 7),Z2610,Z2610⟩,Z3586⟩,⟨⟨(R u4 Z982 4),(R Z5191 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6150,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u117 Z2752 117),(R Z7191 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4302 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1253 57),Z5483,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R Z6557 u94 94),Z2196,Z2196⟩,⟨(R u57 Z3003 57),Z7586,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4586 u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1420 u32 32),Z5683,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u39 Z2412 39),(R Z6894 u7 7),(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3415⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5088,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1729,(R Z5914 u94 94),Z1729,Z1729⟩,⟨Z2665,(R (R Z6992 u7 7) u94 94),Z2665,Z2665⟩,Z3637⟩,⟨⟨Z1023,Z5335,Z1023,Z1023⟩,⟨Z1942,Z6242,Z1942,Z1942⟩,⟨(R u117 Z2786 117),Z7259,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5354,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1954,Z6262,Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z7281,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4316,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5495,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6585,Z2215,Z2215⟩,⟨(R u57 Z3014 57),Z7623,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z535,Z4604,Z535,Z535⟩,⟨(R u96 Z1426 96),(R Z5695 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u15 Z2417 15),(R (R Z6902 u7 7) u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3424⟩,⟨⟨(R u65 Z840 65),Z5096,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z5982,Z1744,Z1744⟩,⟨Z2672,(R (R Z6998 u7 7) u94 94),Z2672,Z2672⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5393,Z1093,Z1093⟩,⟨(R (R u39 Z1998 39) u55 55),(R Z6342 u80 80),(R (R u39 Z1998 39) u55 55),(R (R u39 Z1998 39) u55 55)⟩,⟨(R Z2909 u128 128),(R Z7407 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4368,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨Z2237,Z6673,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7743 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u94 94),(R (R Z5765 u106 106) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6921 u7 7),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3500⟩,⟨⟨Z901,Z5133,Z901,Z901⟩,⟨(R Z1814 u103 103),(R Z6046 u7 7),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2704,(R Z7020 u7 7),Z2704,Z2704⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3888,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1127 u94 94),Z5423,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z7462 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4476 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1365,Z5562,Z1365,Z1365⟩,⟨Z2308,(R Z6727 u7 7),Z2308,Z2308⟩,⟨(R Z3260 u128 128),Z7830,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4696,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1572 15),Z5802,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2582,(R (R Z6940 u7 7) u80 80),Z2582,Z2582⟩,Z3550⟩,⟨⟨Z958,Z5168,Z958,Z958⟩,⟨(R u68 Z1851 68),(R Z6086 u7 7),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z7087,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4166,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1223 96),(R Z5468 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2149,Z6526,Z2149,Z2149⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7517,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨Z436,(R Z4560 u106 106),Z436,Z436⟩,⟨Z1388,(R Z5667 u106 106),Z1388,Z1388⟩,⟨Z2348,Z6861,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R u15 Z709 15),(R Z4726 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1680,Z5834,Z1680,Z1680⟩,⟨(R Z2634 u55 55),(R Z6969 u7 7),(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3594⟩,⟨⟨(R u4 Z990 4),Z5319,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1903 117),Z6189,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z7216,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),(R Z5374 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,(R Z6298 u80 80),Z1966,Z1966⟩,⟨Z2878,(R Z7298 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z225,Z4336,Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z5500 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z6610,Z2221,Z2221⟩,⟨(R u121 Z3038 121),Z7663,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4612 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1447,Z5701,Z1447,Z1447⟩,⟨(R u39 (R u15 Z2421 15) 39),(R (R Z6907 u7 7) u94 94),(R u39 (R u15 Z2421 15) 39),(R u39 (R u15 Z2421 15) 39)⟩,Z3467⟩,⟨⟨(R u65 Z851 65),Z5101,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u106 106),Z5994,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2679,(R Z7003 u7 7),Z2679,Z2679⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,Z5404,Z1100,Z1100⟩,⟨Z2030,(R Z6361 u94 94),Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7420 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,Z4388,Z334,Z334⟩,⟨Z1334,(R Z5546 u106 106),Z1334,Z1334⟩,⟨Z2241,Z6689,Z2241,Z2241⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z7759 u94 94),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u62 Z1509 62),(R (R Z5776 u106 106) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6925 u7 7),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨Z911,(R Z5149 u106 106),Z911,Z911⟩,⟨Z1818,(R Z6058 u7 7),Z1818,Z1818⟩,⟨Z2715,(R Z7028 u7 7),Z2715,Z2715⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3954,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R u23 (R Z1153 u7 7) 23) u55 55),(R Z5428 u124 124),(R (R u23 (R Z1153 u7 7) 23) u55 55),(R (R u23 (R Z1153 u7 7) 23) u55 55)⟩,⟨(R u57 Z2095 57),(R Z6453 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7472 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4493,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,Z5573,Z1370,Z1370⟩,⟨(R Z2320 u61 61),Z6759,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7849,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4705,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1586 96),(R Z5808 u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2599,(R (R Z6944 u7 7) u80 80),Z2599,Z2599⟩,Z3574⟩,⟨⟨(R Z968 u87 87),Z5179,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1859 68),(R Z6094 u7 7),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z7133 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4178 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u87 87),Z5473,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2158,(R Z6541 u94 94),Z2158,Z2158⟩,⟨(R u57 Z2956 57),Z7542,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4570 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1392,Z5672,Z1392,Z1392⟩,⟨(R u62 Z2365 62),Z6879,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3357⟩,⟨⟨(R u15 Z717 15),Z5074,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1698 65),(R Z5857 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6980 u7 7),Z2646,Z2646⟩,Z3601⟩,⟨⟨(R u68 Z1006 68),(R Z5324 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1917 117),Z6214,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7232,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z5379 u106 106) u124 124),Z1076,Z1076⟩,⟨Z1972,(R (R Z6310 u80 80) u94 94),Z1972,Z1972⟩,⟨Z2895,Z7341,Z2895,Z2895⟩⟩,⟨⟨Z251,Z4350,Z251,Z251⟩,⟨Z1300,(R Z5507 u124 124),Z1300,Z1300⟩,⟨Z2226,Z6630,Z2226,Z2226⟩,⟨(R Z3050 u124 124),Z7707,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4632,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1471 u61 61),(R Z5753 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2439,(R Z6911 u7 7),Z2439,Z2439⟩,Z3472⟩,⟨⟨Z882,Z5109,Z882,Z882⟩,⟨(R u39 Z1776 39),Z6018,(R u39 Z1776 39),(R u39 Z1776 39)⟩,⟨Z2684,(R Z7007 u7 7),Z2684,Z2684⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1105,(R Z5409 u124 124),Z1105,Z1105⟩,⟨(R Z2056 u48 48),Z6386,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),(R (R Z7434 u80 80) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,Z5551,Z1338,Z1338⟩,⟨(R Z2264 u48 48),(R Z6715 u7 7),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7797,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z599,(R Z4682 u124 124),Z599,Z599⟩,⟨(R u23 Z1564 23),(R Z5782 u106 106),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6929 u7 7),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3536⟩,⟨⟨Z916,Z5157,Z916,Z916⟩,⟨(R u4 Z1828 4),(R Z6066 u7 7),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),(R Z7038 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4132,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1183 23),Z5446,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u121 Z2123 121),Z6478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7484 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4502 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5578 u124 124),Z1375,Z1375⟩,⟨Z2325,(R Z6789 u80 80),Z2325,Z2325⟩,Z3319⟩,⟨⟨(R u78 Z696 78),(R Z4710 u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5815 u124 124),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2607,(R Z6957 u7 7),Z2607,Z2607⟩,Z3582⟩,⟨⟨(R u4 Z976 4),Z5186,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z6129 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z7179,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3743⟩⟩,⟨⟨⟨Z175,Z4293,Z175,Z175⟩,⟨(R u57 Z1248 57),(R Z5478 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,(R Z6550 u94 94),Z2162,Z2162⟩,⟨(R u57 Z3000 57),Z7576,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z493,(R (R Z4578 u106 106) u124 124),Z493,Z493⟩,⟨(R Z1415 u32 32),Z5679,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u78 Z2383 78),(R Z6888 u7 7),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3376⟩,⟨⟨(R u15 (R Z729 u7 7) 15),Z5084,(R u15 (R Z729 u7 7) 15),(R u15 (R Z729 u7 7) 15)⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨Z2661,(R Z6988 u7 7),Z2661,Z2661⟩,Z3632⟩,⟨⟨(R u68 Z1013 68),Z5331,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z6226,Z1935,Z1935⟩,⟨(R u117 Z2782 117),Z7244,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1084,Z5386,Z1084,Z1084⟩,⟨Z1976,(R Z6330 u80 80),Z1976,Z1976⟩,⟨Z2904,Z7386,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z268 78),(R Z4357 u124 124),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1311,Z5526,Z1311,Z1311⟩,⟨Z2233,Z6646,Z2233,Z2233⟩,⟨(R u64 Z3070 64),Z7724,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4638 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z5760 u106 106),Z1487,Z1487⟩,⟨(R u112 Z2485 112),(R Z6915 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3491⟩,⟨⟨Z891,Z5114,Z891,Z891⟩,⟨Z1794,(R Z6038 u7 7),Z1794,Z1794⟩,⟨Z2692,(R Z7013 u7 7),Z2692,Z2692⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5416 u124 124),Z1118,Z1118⟩,⟨Z2072,(R Z6409 u94 94),Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R (R Z7449 u80 80) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4410 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1349,(R Z5556 u124 124),Z1349,Z1349⟩,⟨(R u112 Z2275 112),(R Z6723 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3256,Z7812,Z3256,Z3256⟩⟩,⟨⟨Z618,Z4691,Z618,Z618⟩,⟨(R u23 Z1568 23),Z5791,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2560,(R (R (R Z6936 u7 7) u80 80) u94 94),Z2560,Z2560⟩,Z3542⟩,⟨⟨(R u23 Z935 23),(R Z5162 u124 124),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1836 4),(R Z6078 u7 7),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z7076 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4156,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),Z5453,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2131 u106 106),Z6502,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2948 57),Z7501,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4511,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5585 u124 124),Z1384,Z1384⟩,⟨Z2344,Z6831,Z2344,Z2344⟩,Z3335⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4718,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5828,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2611,(R Z6964 u7 7),Z2611,Z2611⟩,Z3587⟩,⟨⟨(R u4 Z984 4),Z5313,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1877 53),Z6154,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2753,(R Z7193 u80 80),Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4304 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1254 57),Z5484,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z6561 u94 94),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7588 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4587 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u96 Z1421 96),(R Z5684 u124 124),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2413,(R Z6895 u7 7),Z2413,Z2413⟩,Z3417⟩,⟨⟨Z811,Z5090,Z811,Z811⟩,⟨Z1734,(R Z5954 u7 7),Z1734,Z1734⟩,⟨Z2666,(R (R Z6994 u7 7) u94 94),Z2666,Z2666⟩,Z3639⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z5336,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1945,Z6244,Z1945,Z1945⟩,⟨(R u117 Z2789 117),Z7262,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32738 ok32738)
