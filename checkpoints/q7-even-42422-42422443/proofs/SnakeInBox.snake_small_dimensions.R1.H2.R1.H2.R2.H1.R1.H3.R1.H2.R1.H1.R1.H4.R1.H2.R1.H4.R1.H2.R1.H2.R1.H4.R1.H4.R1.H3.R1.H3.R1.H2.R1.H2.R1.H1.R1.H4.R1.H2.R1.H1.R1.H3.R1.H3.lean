import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29115 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879285692973100) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 8043744288718243676218) (lf 15503532199) (lf 15503532199)) (node (lf 16175079633) (lf 1022435876628267088) (lf 16175079633) (lf 16175079633)) (node (lf 2056437) (lf 8560181070686570725444) (lf 2056437) (lf 2056437))) (node (node (lf 7379454317793767374980) (lf 1135009369739460666) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243175) (lf 1135032458745249876) (lf 12819243175) (lf 12819243175)) (node (lf 123709622509721) (lf 140747823333390) (lf 123709622509721) (lf 123709622509721)) (lf 141304224653501)) (node (node (lf 10268876947) (lf 1080987063388209157) (lf 10268876947) (lf 10268876947)) (node (lf 466985) (lf 17181728782) (lf 466985) (lf 466985)) (node (lf 141302345441489) (lf 846773497035620374) (lf 141302345441489) (lf 141302345441489)) (lf 3195173)) (node (node (lf 846764701211852940) (lf 8486511174787770613804) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15503794375) (lf 1022413883576811558) (lf 15503794375) (lf 15503794375)) (node (lf 909387) (lf 140750106181670) (lf 909387) (lf 909387)) (lf 3440987))) (node (node (node (lf 1597575) (lf 98964972601396) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 8855464078357723643962) (lf 12416524455) (lf 12416524455)) (node (lf 14698569875) (lf 140754334580840) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 1153049061915164752) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000834017446539126980612) (lf 131950321729612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686377) (lf 8486511200076538052698) (lf 16174686377) (lf 16174686377)) (node (lf 121510733439131) (lf 120959432949774) (lf 121510733439131) (lf 121510733439131)) (lf 3162371)) (node (node (lf 3825410069) (lf 1080990361923141637) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 1022408384944848918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859747) (lf 6493974574551758274586) (lf 1859747) (lf 1859747)) (lf 3408183)) (node (node (lf 122056529363094) (lf 9297996781644673400884) (lf 122056529363094) (lf 122056529363094)) (node (lf 7047159881) (lf 1022435874480783408) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 1153035865627951152) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 1613957) (lf 1035926879268028468) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 1080981565829988428) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 6493974566855176880140) (lf 48934106488855) (lf 48934106488855)) (lf 17249001657)) (node (node (lf 5435957261) (lf 131948912214021) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9298194966416557129828) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 846761402273316884) (lf 6376087639) (lf 6376087639)) (lf 3195149)) (node (node (lf 1270046982567772170) (lf 837764094328520748) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564859) (lf 1022431474957811738) (lf 1564859) (lf 1564859)) (node (lf 135805324288167) (lf 990888685782564896) (lf 135805324288167) (lf 135805324288167)) (lf 3227973)) (node (node (lf 2617548835) (lf 8265105214304626065460) (lf 2617548835) (lf 2617548835)) (node (lf 1663171) (lf 124807724630084) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 999920075904106552) (lf 16980484269) (lf 16980484269)) (lf 3473779))) (node (node (node (lf 598057) (lf 981886979388424197) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 1135039055815114828) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571270) (lf 990899679556829196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153056760913395896)) (node (node (lf 10134659219) (lf 1135024762902249558) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 124804502028302) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401457315872) (lf 999902481302142996) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162391)) (node (node (lf 10403094669) (lf 1008900880974118956) (lf 10403094669) (lf 10403094669)) (node (lf 55531042054213) (lf 1044959918857977888) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257893) (lf 6789194542823244169252) (lf 15638257893) (lf 15638257893)) (lf 3244369)) (node (node (lf 99517413499043) (lf 9298239976024551850036) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966988999) (lf 17181425763) (lf 14966988999) (lf 14966988999)) (node (lf 141303419314353) (lf 1044953873423073368) (lf 141303419314353) (lf 141303419314353)) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 1026915281966759980) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 8855401027962940342330) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353681) (lf 140752723771472) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056439) (lf 999920076709412932) (lf 2056439) (lf 2056439))) (node (node (lf 5033271307) (lf 117656804573260) (lf 5033271307) (lf 5033271307)) (node (lf 12752126122) (lf 8412697199984778100822) (lf 12752126122) (lf 12752126122)) (node (lf 15101272217) (lf 140748226035726) (lf 15101272217) (lf 15101272217)) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 1135030259721961477) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 1022413882368851988) (lf 12416622745) (lf 12416622745)) (node (lf 9445746397716005191840) (lf 936852086653059094) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162407)) (node (node (lf 990895282853150860) (lf 8855464070661142249516) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15503909063) (lf 1022425978204897318) (lf 15503909063) (lf 15503909063)) (node (lf 614443) (lf 8191183127821809025072) (lf 614443) (lf 614443)) (lf 3318163))) (node (node (node (lf 1335443) (lf 98961684070407) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9298239979323086733370) (lf 15637749925) (lf 15637749925)) (node (lf 48933972254741) (lf 140746883710988) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 140753059414120) (lf 7852564533) (lf 7852564533))) (node (node (lf 774698310208405636) (lf 117656670355540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961228892078224) (lf 8855464095949909688410) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029675162) (lf 120960775290894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260675)) (node (node (lf 5973155865) (lf 1135033558861054054) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 1022425977131155478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280612) (lf 936852086921494554) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440955)) (node (node (lf 122058542629014) (lf 1008905279020564532) (lf 122058542629014) (lf 122058542629014)) (node (lf 15638012103) (lf 140752723509296) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1153043562209460272) (lf 7584194605) (lf 7584194605)) (lf 3359083))) (node (node (node (lf 581639) (lf 1080962874132037639) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 1035947767908483148) (lf 1532075) (lf 1532075)) (node (lf 12617969311018801217558) (lf 8191093036038052151308) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 17248985321)) (node (node (lf 10805715085) (lf 138547391594580) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 124803965108236) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101321431) (lf 990879888884105236) (lf 15101321431) (lf 15101321431)) (lf 3162383)) (node (node (lf 1532059) (lf 8855274919476792344620) (lf 1532059) (lf 1532059)) (node (lf 21475229728) (lf 1022407286104293408) (lf 21475229728) (lf 21475229728)) (node (lf 1108013067185963174) (lf 999902482107449376) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3162439)) (node (node (lf 12013838499) (lf 8412697181293080428596) (lf 12013838499) (lf 12013838499)) (node (lf 14698504331) (lf 124808529936464) (lf 14698504331) (lf 14698504331)) (node (lf 909415) (lf 14765506748) (lf 909415) (lf 909415)) (lf 3449251))) (node (node (node (lf 1384583) (lf 1008908577555300359) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 1135024762163740756) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061472918) (lf 999920072951316492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072827)) (node (node (lf 10403111059) (lf 1035947767908483077) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 124805710135310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025212113) (lf 1153030366190682132) (lf 123710025212113) (lf 123710025212113)) (lf 3326231)) (node (node (lf 14832328845) (lf 1135001672419541036) (lf 14832328845) (lf 14832328845)) (node (lf 97926681115941660810297348) (lf 1022413883442593828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257833) (lf 8560118002699601379364) (lf 15638257833) (lf 15638257833)) (lf 3424597)) (node (node (lf 125905692598437) (lf 1008908577555447866) (lf 125905692598437) (lf 125905692598437)) (node (lf 14899871942) (lf 1022435875822960708) (lf 14899871942) (lf 14899871942)) (node (lf 1153054011597586608) (lf 1044957171957956702) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958477495304236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8486484160886587736122) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 140752723837016) (lf 6107603027) (lf 6107603027)) (node (lf 2056419) (lf 1153049061109858372) (lf 2056419) (lf 2056419))) (node (node (lf 11476770955) (lf 123154228576332) (lf 11476770955) (lf 11476770955)) (node (lf 3288703017) (lf 8855446079352376918102) (lf 3288703017) (lf 3288703017)) (node (lf 1558297154224275530) (lf 120958090608654) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3129454)) (node (node (lf 14429642899) (lf 1035953265466703877) (lf 14429642899) (lf 14429642899)) (node (lf 172627285393450) (lf 1022424877485293588) (lf 172627285393450) (lf 172627285393450)) (node (lf 1859683) (lf 140750106050582) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 12819112087) (lf 9298239971626505338924) (lf 12819112087) (lf 12819112087)) (node (lf 5436416071) (lf 1044959919260631078) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 140750106263600) (lf 1941707) (lf 1941707)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1008905279020367877) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 125351037141068) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308436063486623764) (lf 7674512144379207122956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007221)) (node (node (lf 148435076464646) (lf 123154228576340) (lf 148435076464646) (lf 148435076464646)) (node (lf 3557187619) (lf 9298239996915272777818) (lf 3557187619) (lf 3557187619)) (node (lf 15101305051) (lf 17181671438) (lf 15101305051) (lf 15101305051)) (lf 3547567)) (node (node (lf 14563877015) (lf 810742496027377708) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 140752723296278) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 990906277566218266) (lf 128108474179749) (lf 128108474179749)) (lf 3350935)) (node (node (lf 1297089471455625232) (lf 1135006070465986612) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564335817) (lf 1022424879901212728) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 120959031246904) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 204807) (lf 102259682131973) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 1035951066443415628) (lf 1417261) (lf 1417261)) (node (lf 122610110881991) (lf 1153018271025725452) (lf 122610110881991) (lf 122610110881991)) (lf 16443580601)) (node (node (lf 14027071633) (lf 1026938371710943318) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 103363489062924) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827035) (lf 6789194534027151147028) (lf 1827035) (lf 1827035)) (lf 3293455)) (node (node (lf 14698373275) (lf 981879282807177260) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 103364831240224) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1153029267484344352) (lf 62129454243941) (lf 62129454243941)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 8412724202890844700724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 15235514556) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 120959568150598) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391869))) (node (node (node (lf 1384581) (lf 1035930177802911802) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 1080983764853276756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106603593) (lf 1153043559793541132) (lf 48934106603593) (lf 48934106603593)) (lf 208915598835820)) (node (node (lf 14161240211) (lf 1080983766396960858) (lf 14161240211) (lf 14161240211)) (node (lf 3825524759) (lf 15235252238) (lf 3825524759) (lf 3825524759)) (node (lf 123710025179297) (lf 140752253517844) (lf 123710025179297) (lf 123710025179297)) (lf 3277083)) (node (node (lf 14832378005) (lf 8855401020266358947884) (lf 14832378005) (lf 14832378005)) (node (lf 125357547602052) (lf 138001327095844) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145161) (lf 1153029267752779812) (lf 16175145161) (lf 16175145161)) (lf 3178841)) (node (node (lf 8412490009117514285188) (lf 1135009369000869946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192781) (lf 140752723673156) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 140750643249220) (lf 958563) (lf 958563)) (lf 810742499986800684)))) (node (node (node (node (lf 1597573) (lf 1135001672419213319) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 8486511182484352008250) (lf 7046832169) (lf 7046832169)) (node (lf 14698602707) (lf 17181728988) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 1153049061244076102) (lf 1859763) (lf 1859763))) (node (node (lf 909820593553113227) (lf 125351037075463) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 11216124826914660876304) (lf 9298185951520720978006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12765570287405265141786) (lf 14765490190) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 17249050865)) (node (node (lf 2214797335) (lf 1080989263955099748) (lf 2214797335) (lf 2214797335)) (node (lf 1414162721943142426) (lf 140752723279892) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 811043) (lf 1153035863883120662) (lf 811043) (lf 811043)) (lf 3375413)) (node (node (lf 14966546583) (lf 8043618184630142189620) (lf 14966546583) (lf 14966546583)) (node (lf 5973286981) (lf 103365904982064) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1153029268558086192) (lf 2056395) (lf 2056395)) (lf 3457381))) (node (node (node (lf 565253) (lf 1026919680013271092) (lf 565253) (lf 565253)) (node (lf 3020251147) (lf 981902372551442508) (lf 3020251147) (lf 3020251147)) (node (lf 1761367) (lf 846759202713157644) (lf 1761367) (lf 1761367)) (lf 2023655)) (node (node (lf 3288473615) (lf 125353386082388) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 8855473106447699329120) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 5903633724897170210836) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 14563942553) (lf 8412526040109193527340) (lf 14563942553) (lf 14563942553)) (node (lf 139100905971885) (lf 1022418280818081818) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074083391570215076) (lf 140752253567002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 15100813465) (lf 1026919677798547508) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 140752723574840) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 990900782021263416) (lf 16980517101) (lf 16980517101)) (lf 3482023))) (node (node (node (lf 335889) (lf 102263507550266) (lf 335889) (lf 335889)) (node (lf 11068532859376786292748) (lf 1080989262411497548) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 135804250415255) (lf 999902480765272076) (lf 135804250415255) (lf 135804250415255)) (lf 17248755897)) (node (node (lf 1543675923) (lf 1080981567239487574) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 1022435872064864268) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690018337) (lf 990893083023835156) (lf 53332690018337) (lf 53332690018337)) (lf 3227925)) (node (node (lf 14698373275) (lf 1080958476085723180) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 1022431475360464928) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 1153040262600785952) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 8855464075059188760628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124496039062568972) (lf 17181409379) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347153) (lf 999913479102775376) (lf 141303419347153) (lf 141303419347153)) (lf 3506557))) (node (node (node (lf 1646737) (lf 1080966174210916410) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1080987063388209236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12691760790363645214744) (lf 747680004065902606) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 208915598835820)) (node (node (lf 10182836929063844724740) (lf 1026943867054456839) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 170427658059798) (lf 124809065988110) (lf 170427658059798) (lf 170427658059798)) (node (lf 123709890961569) (lf 6789122477532624715798) (lf 123709890961569) (lf 123709890961569)) (lf 3277089)) (node (node (lf 12684796045) (lf 8486484153190006341676) (lf 12684796045) (lf 12684796045)) (node (lf 12027736542807803314182) (lf 124809335046180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 893027) (lf 6789194543922755797030) (lf 893027) (lf 893027)) (lf 3293529)) (node (node (lf 1368103) (lf 1026922976333430842) (lf 1368103) (lf 1368103)) (node (lf 12396716465226405969936) (lf 1022439174492110918) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 17181671614) (lf 811059) (lf 811059)) (lf 94567060308012))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791237) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 8265105217603160948794) (lf 15503515811) (lf 15503515811)) (node (lf 15101206673) (lf 124809335406672) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 1153030369411907652) (lf 2007267) (lf 2007267))) (node (node (lf 1006739467) (lf 8926167116) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 1080990361923141716) (lf 12819194023) (lf 12819194023)) (node (lf 14564384969) (lf 792721498568917006) (lf 14564384969) (lf 14564384969)) (lf 141304224522429)) (node (node (lf 12147925139) (lf 1080987064797626464) (lf 12147925139) (lf 12147925139)) (node (lf 466969) (lf 17181925390) (lf 466969) (lf 466969)) (node (lf 123709622460577) (lf 990888685111476246) (lf 123709622460577) (lf 123709622460577)) (lf 3227941)) (node (node (lf 990879889287708812) (lf 8855446056262632734764) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127008023060679) (lf 103365233893414) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 120959031099430) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 1204363) (lf 98961147199495) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 9298185936127558189114) (lf 15637749927) (lf 15637749927)) (node (lf 981902380672499858) (lf 720652908340822028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 999920078051590232) (lf 8389566549) (lf 8389566549))) (node (node (lf 9887797121270329483268) (lf 131950455947340) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 8855446081551400173658) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066955) (lf 140750642249742) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 5972893717) (lf 1080990363332509798) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 103364160151574) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 846773497304055834) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 999903581619568790) (lf 98961684267060) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 13490512069) (lf 124809335144496) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 999920075367235632) (lf 7584194661) (lf 7584194661)) (lf 3228009))) (node (node (node (lf 122887) (lf 1035926879402246196) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 1135024762163740748) (lf 12550774955) (lf 12550774955)) (node (lf 52232641372183) (lf 7674566187574735667212) (lf 52232641372183) (lf 52232641372183)) (lf 16577798361)) (node (node (lf 3288604689) (lf 131950321729620) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 9298240002412830916708) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101321435) (lf 6493974571253223391252) (lf 15101321435) (lf 15101321435)) (lf 3244301)) (node (node (lf 1270064574753816586) (lf 8043618180232095678508) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825606689) (lf 1022435873004388378) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 1153018272367902752) (lf 128108608413863) (lf 128108608413863)) (lf 3260741)) (node (node (lf 87650737709102135901454371) (lf 8855401024664405458996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1794251) (lf 108864268427334) (lf 1794251) (lf 1794251)) (node (lf 1135039063399366828) (lf 1044956072177893432) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3506547))) (node (node (node (lf 79791760605869320014184452) (lf 981886982274367546) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1008923970718318676) (lf 103915460059277) (lf 103915460059277)) (node (lf 8191327264458147414166) (lf 8560172032700990390284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1108019664322756792)) (node (node (lf 10403094675) (lf 1008926172358901850) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 124804636262414) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457250336) (lf 140750106034196) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211543)) (node (node (lf 12684845205) (lf 1026915279752036396) (lf 12684845205) (lf 12684845205)) (node (lf 55531042086981) (lf 140752723378208) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145191) (lf 8560081973902582349860) (lf 16175145191) (lf 16175145191)) (lf 3260753)) (node (node (lf 125905692565667) (lf 102260219150394) (lf 125905692565667) (lf 125905692565667)) (node (lf 122059750981830) (lf 17181925566) (lf 122059750981830) (lf 122059750981830)) (node (lf 132506789224625) (lf 140751985410136) (lf 132506789224625) (lf 132506789224625)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 1026915282100977708) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 9298122885732774887482) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898621072) (lf 140754334384208) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023651) (lf 1044956072983199812) (lf 2023651) (lf 2023651))) (node (node (lf 1812062219) (lf 119855693643852) (lf 1812062219) (lf 1812062219)) (node (lf 12752126118) (lf 8855419057754612645974) (lf 12752126118) (lf 12752126118)) (node (lf 1008925627905540248) (lf 140748494503950) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 9445872513899808129212)) (node (node (lf 10256777027746147745798) (lf 1135030260326170720) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716906541208) (lf 1022418280415428628) (lf 101716906541208) (lf 101716906541208)) (node (lf 9445746397716005126304) (lf 972880883672088598) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211559)) (node (node (lf 10805797015) (lf 9298185928430976794668) (lf 10805797015) (lf 10805797015)) (node (lf 8486466154191170060422) (lf 1022431475763118118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164704931299370) (lf 8560118009296671146032) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3375457))) (node (node (node (lf 1597587) (lf 98965106884660) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 117653516222540) (lf 12416589993) (lf 12416589993)) (node (lf 64327135043605) (lf 5903624713299868942348) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 1153049062854688862) (lf 7852433461) (lf 7852433461))) (node (node (lf 1215980696489771014) (lf 117656804573268) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1466419) (lf 9298185953719744233562) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 140751984590862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326211)) (node (node (lf 10268893333) (lf 1135033558995271782) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 1022435872735952918) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 120958896783386) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 1318945) (lf 1026919677798481972) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 140754334122032) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 999902483718062136) (lf 8389501029) (lf 8389501029)) (lf 3391851))) (node (node (node (lf 1237127) (lf 1080962875676033076) (lf 1237127) (lf 1237127)) (node (lf 1400971) (lf 1080983764853276748) (lf 1400971) (lf 1400971)) (node (lf 122610110882003) (lf 7231916387398939181068) (lf 122610110882003) (lf 122610110882003)) (lf 17248985305)) (node (node (lf 11879456909) (lf 138547525812308) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 1022405085738827788) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843423) (lf 1153009475469443092) (lf 1843423) (lf 1843423)) (lf 3211535)) (node (node (lf 1794203) (lf 9297996777246626889772) (lf 1794203) (lf 1794203)) (node (lf 175925618933792) (lf 1022408385615937568) (lf 175925618933792) (lf 175925618933792)) (node (lf 1044962122311188646) (lf 140750106132512) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3211591)) (node (node (lf 11476983971) (lf 8486484157588052852788) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 118759873077336) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 17181425852) (lf 1974385) (lf 1974385)) (lf 3187075))) (node (node (node (lf 1646727) (lf 1008908580172857402) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1008926169741606996) (lf 103915728511117) (lf 103915728511117)) (node (lf 9076798001593970114710) (lf 1044956069225103372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056411)) (node (node (lf 12013723795) (lf 1035947769988956250) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 124806381305870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345490653) (lf 990906277163565076) (lf 141302345490653) (lf 141302345490653)) (lf 3162395)) (node (node (lf 14832607387) (lf 8043744281021662281772) (lf 14832607387) (lf 14832607387)) (node (lf 125907571876035) (lf 1022418281489170468) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145189) (lf 140750106165284) (lf 16175145189) (lf 16175145189)) (lf 3473749)) (node (node (lf 125906229469349) (lf 1026922976333365306) (lf 125906229469349) (lf 125906229469349)) (node (lf 14899822790) (lf 124809335308356) (lf 14899822790) (lf 14899822790)) (node (lf 1085497268139327664) (lf 140752388063326) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 8926167047)))) (node (node (node (node (lf 1138821) (lf 1080958476085460999) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 8855419042361449857082) (lf 3825541157) (lf 3825541157)) (node (lf 6107619411) (lf 140754334449752) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 8560226107782356140102) (lf 2056403) (lf 2056403))) (node (node (lf 13624254603) (lf 123151745384455) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9298167937122211463254) (lf 3288702993) (lf 3288702993)) (node (lf 1558297154224275482) (lf 140749299908622) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3129438)) (node (node (lf 963853893275631750) (lf 1035953267547095140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 172627285393434) (lf 1022431474555158548) (lf 172627285393434) (lf 172627285393434)) (node (lf 827491) (lf 120959030968342) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 14966595735) (lf 837768491838160948) (lf 14966595735) (lf 14966595735)) (node (lf 5973286983) (lf 140752723427366) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 120959031181360) (lf 1941675) (lf 1941675)) (lf 3375461))) (node (node (node (lf 106501) (lf 1008905281503756340) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 126450682986572) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 990873291277369356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16980549861)) (node (node (lf 1187857) (lf 123154362794068) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8486529217773582450784) (lf 3557187603) (lf 3557187603)) (node (lf 16980353243) (lf 1044957166320730126) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 12416393365) (lf 7896017206044386557996) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021037) (lf 140754333909014) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 1153035864151556122) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375425)) (node (node (lf 1319065) (lf 963869282075836468) (lf 1319065) (lf 1319065)) (node (lf 15638077641) (lf 1022431476971077688) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 1044939579503476792) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 598023) (lf 102263507484730) (lf 598023) (lf 598023)) (node (lf 26941055082509) (lf 1080987063388209228) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 7231952416195958210572) (lf 122610110881943) (lf 122610110881943)) (lf 16443449529)) (node (node (lf 14027202705) (lf 1026938371845161046) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 124807187365900) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827031) (lf 990888684977258516) (lf 1827031) (lf 1827031)) (lf 3326223)) (node (node (lf 12550627475) (lf 1008900880974053420) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 124807187529760) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 1153030366995988512) (lf 62129454243913) (lf 62129454243913)) (lf 3342663)) (node (node (lf 1351717) (lf 8486511179185817124916) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 122058407960670) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510992432) (lf 140750777450566) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3416479))) (node (node (node (lf 1646725) (lf 1035930175722176519) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 1135026961187029076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 1153049057351761932) (lf 53332287348809) (lf 53332287348809)) (lf 208915598835820)) (node (node (lf 7748434236364146507923) (lf 1135026961791287386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428060811302) (lf 124807723646990) (lf 170428060811302) (lf 170428060811302)) (node (lf 141302345490641) (lf 8560289130689348747284) (lf 141302345490641) (lf 141302345490641)) (lf 3178785)) (node (node (lf 12684894349) (lf 9298122878036193493036) (lf 12684894349) (lf 12684894349)) (node (lf 125357748953220) (lf 1022424878559035428) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175145129) (lf 990906278237306916) (lf 16175145129) (lf 16175145129)) (lf 3211609)) (node (node (lf 8412526037914533249156) (lf 963872580610719802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62127843418129) (lf 140754334285892) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 120960239255632) (lf 958547) (lf 958547)) (lf 837764097616855084)))) (node (node (node (node (lf 1138823) (lf 1135001673158066220) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 8855446063959214129210) (lf 7046897705) (lf 7046897705)) (node (lf 14430134467) (lf 17181925596) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 999920077514719312) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 126450682920965) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 8855473100950141190230) (lf 11879686313) (lf 11879686313)) (node (lf 122610379350227) (lf 122058407919630) (lf 122610379350227) (lf 122610379350227)) (lf 17249050849)) (node (node (lf 3825410071) (lf 1135032459349426276) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 140754333892628) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 990910675344359446) (lf 1876195) (lf 1876195)) (lf 3424565)) (node (node (lf 14966841499) (lf 8264979113515059462196) (lf 14966841499) (lf 14966841499)) (node (lf 7047028805) (lf 124807187660848) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 8560181059691454447664) (lf 2056363) (lf 2056363)) (lf 3506533))) (node (node (node (lf 1155205) (lf 1026919677798285319) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 1008923970718318668) (lf 3959775267) (lf 3959775267)) (node (lf 48934106587159) (lf 990874390789013516) (lf 48934106587159) (lf 48934106587159)) (lf 2023639)) (node (node (lf 5435957263) (lf 126450682986501) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9298194964217533874272) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 6789077440436839301140) (lf 53332690034775) (lf 53332690034775)) (lf 3260681)) (node (node (lf 14564139161) (lf 8855247897879028072492) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 103364428587034) (lf 16980091061) (lf 16980091061)) (node (lf 57731273252903) (lf 1153049058291286042) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)) (node (node (lf 15100813457) (lf 1080962874132299828) (lf 15100813457) (lf 15100813457)) (node (lf 5167996939) (lf 140754334187576) (lf 5167996939) (lf 5167996939)) (node (lf 16175177901) (lf 990906279579484216) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 598033) (lf 102263641767994) (lf 598033) (lf 598033)) (node (lf 11068532857727317475340) (lf 1135032458745249868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118211661586583) (lf 140750105968652) (lf 118211661586583) (lf 118211661586583)) (lf 15638143161)) (node (node (lf 1812111379) (lf 1080981567373705302) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 124809334849548) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332689952801) (lf 8560117993903508357140) (lf 53332689952801) (lf 53332689952801)) (lf 3277077)) (node (node (lf 10805797013) (lf 1135001672419475500) (lf 10805797013) (lf 10805797013)) (node (lf 8338874188302428700867) (lf 1022435873407041568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960348811304) (lf 1044956070567280672) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 9298185932829023305780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 17181728956) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419347121) (lf 140751448539216) (lf 141303419347121) (lf 141303419347121)) (lf 3539325))) (node (node (node (lf 1384601) (lf 1135009369000722437) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 1135030259721961556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12691792317210438467608) (lf 891795194289242126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 208915598835820)) (node (node (lf 10182981044251920580612) (lf 1026943869403299936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 15235514382) (lf 1515577) (lf 1515577)) (node (lf 141302345474257) (lf 990879889018322966) (lf 141302345474257) (lf 141302345474257)) (lf 3326241)) (node (node (lf 14832279693) (lf 8855419034664868462636) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 8560081975002093977638) (lf 893003) (lf 893003)) (lf 3342681)) (node (node (lf 2751782947) (lf 1035930175722389562) (lf 2751782947) (lf 2751782947)) (node (lf 12396716473473078722576) (lf 1044959921408114758) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 679987) (lf 140753059168360) (lf 679987) (lf 679987)) (lf 94566926155820))))) (node (node (node (node (node (lf 90119) (lf 1008900883457245228) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 8412679170193105797178) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16174948497) (lf 1022439175163199568) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 8560226106682844512324) (lf 2007251) (lf 2007251))) (node (node (lf 1812045835) (lf 5637767175) (lf 1812045835) (lf 1812045835)) (node (lf 104465417191590) (lf 1135033558256894036) (lf 104465417191590) (lf 104465417191590)) (node (lf 14564384921) (lf 936836688792256526) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345131228)) (node (node (lf 12147957909) (lf 1080987063388209159) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 1022405086275698708) (lf 3825639449) (lf 3825639449)) (node (lf 9445746397716005191888) (lf 1153018271696814102) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260709)) (node (node (lf 990895282853200020) (lf 9298167914032467279916) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 14430036163) (lf 124807187578918) (lf 14430036163) (lf 14430036163)) (node (lf 811083) (lf 140752253665318) (lf 811083) (lf 811083)) (lf 3490139))) (node (node (node (lf 1335435) (lf 98965106819124) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 8855473085556978401338) (lf 11879653541) (lf 11879653541)) (node (lf 48933972369477) (lf 936825693675831308) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566517) (lf 140752254074968) (lf 8389566517) (lf 8389566517))) (node (node (lf 11610988683) (lf 138547391594572) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 9298167939321234718810) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245066907) (lf 140750776483854) (lf 122610245066907) (lf 122610245066907)) (lf 3195139)) (node (node (lf 3825475609) (lf 1080990363466727526) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 124807187447830) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 57731139018789) (lf 990888685379911706) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 122058542678170) (lf 963869282075770932) (lf 122058542678170) (lf 122058542678170)) (node (lf 14027399367) (lf 1044959919931719728) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1044956071641022512) (lf 8389533805) (lf 8389533805)) (lf 3260777))) (node (node (node (lf 188423) (lf 1080962874132037637) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 1008926169741606988) (lf 11611234443) (lf 11611234443)) (node (lf 12617996333166656897094) (lf 8560009903114404757516) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16577798329)) (node (node (lf 5436088337) (lf 131948912214023) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 9298240003512342544486) (lf 1482805) (lf 1482805)) (node (lf 15101321435) (lf 6789122476433113088020) (lf 15101321435) (lf 15101321435)) (lf 3260685)) (node (node (lf 1269907) (lf 8264979109117012951084) (lf 1269907) (lf 1269907)) (node (lf 21475295280) (lf 124809334964250) (lf 21475295280) (lf 21475295280)) (node (lf 135805189808295) (lf 990893083829141536) (lf 135805189808295) (lf 135805189808295)) (lf 3293509)) (node (node (lf 11208532131) (lf 9298122882434240004148) (lf 11208532131) (lf 11208532131)) (node (lf 1663115) (lf 124807858847814) (lf 1663115) (lf 1663115)) (node (lf 7584211047) (lf 140752253812792) (lf 7584211047) (lf 7584211047)) (lf 3539315))) (node (node (node (lf 1187975) (lf 981886982408585274) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1026938369496236116) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798002144061571222) (lf 1153030365653811212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153056760108089528)) (node (node (lf 12013707411) (lf 1026940570734198874) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 124805307432974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585320401054597152) (lf 990899680093700116) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227927)) (node (node (lf 14832328853) (lf 1035922479140995116) (lf 14832328853) (lf 14832328853)) (node (lf 97926090784102505085681668) (lf 140754333990944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 7231952429390097743908) (lf 132506789404873) (lf 132506789404873)) (lf 3342673)) (node (node (lf 125906229436579) (lf 963872580610654266) (lf 125906229436579) (lf 125906229436579)) (node (lf 13960298694) (lf 1022425980218163268) (lf 13960298694) (lf 13960298694)) (node (lf 141303419117745) (lf 122060556173406) (lf 141303419117745) (lf 141303419117745)) (lf 3473791)))) (node (node (node (node (lf 548875) (lf 1035922479140667397) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 8265123232001670463546) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 124809335472216) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 140752253911108) (lf 2023635) (lf 2023635))) (node (node (lf 2885902347) (lf 119855827861580) (lf 2885902347) (lf 2885902347)) (node (lf 12752076966) (lf 9298140915524447191126) (lf 12752076966) (lf 12752076966)) (node (lf 1794139) (lf 140748628738062) (lf 1794139) (lf 1794139)) (lf 9335178535360133824700)) (node (node (lf 10268893331) (lf 1135030259721961479) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 103364025933844) (lf 1531963) (lf 1531963)) (node (lf 9445746397715736690848) (lf 120958896750614) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227943)) (node (node (lf 12819112091) (lf 8855473077860397006892) (lf 12819112091) (lf 12819112091)) (node (lf 1646665) (lf 1022435873809694758) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 972880885416919088) (lf 1941731) (lf 1941731)) (lf 3408225))) (node (node (node (lf 1597603) (lf 963869285229969460) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 119852807913548) (lf 15637815465) (lf 15637815465)) (node (lf 12544308436063486623812) (lf 6789068428839538032652) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2072821)) (node (node (lf 1215980696489771014) (lf 119855693643860) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 434227) (lf 8855473103149164445786) (lf 434227) (lf 434227)) (node (lf 9224362949183415074970) (lf 122060555403278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3416479)) (node (node (lf 10805780631) (lf 1135039056419192944) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 124809334931478) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132933) (lf 140750106083354) (lf 130307766132933) (lf 130307766132933)) (lf 3506491)) (node (node (lf 6509830169) (lf 1035926877187440692) (lf 6509830169) (lf 6509830169)) (node (lf 14564270277) (lf 103366441852984) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1044938479991849016) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 1368199) (lf 1135006071070359604) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 1135026961187029068) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748167) (lf 7674638245168773726220) (lf 119311441748167) (lf 119311441748167)) (lf 17248985273)) (node (node (lf 14026940557) (lf 981902375571374166) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 1022408384273760268) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14967070935) (lf 6789140490831622602772) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 12550627475) (lf 94563637755948) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 1022413883174158368) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 120959031050272) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3227975)) (node (node (lf 12013854883) (lf 8855419039062914973748) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 124809066807384) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 120959433932868) (lf 62129856913489) (lf 62129856913489)) (lf 3219847))) (node (node (node (lf 1187973) (lf 1026922978548154426) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 1026940568519524436) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777753) (lf 140752253452300) (lf 1777753) (lf 1777753)) (lf 2056379)) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 124806918242318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025212065) (lf 1153035863748902932) (lf 123710025212065) (lf 123710025212065)) (lf 3195163)) (node (node (lf 10805747853) (lf 8265105209906579554348) (lf 10805747853) (lf 10805747853)) (node (lf 109964384813188) (lf 103365099675684) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241481) (lf 140750240383012) (lf 15638241481) (lf 15638241481)) (lf 3490133)) (node (node (lf 125906229502117) (lf 1035930175722324026) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 1022439174357893188) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 140753059151976) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 126452897726469)))) (node (node (node (node (lf 1204357) (lf 1135001672419213317) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 9298140900131284402234) (lf 7046766629) (lf 7046766629)) (node (lf 6107586627) (lf 124809469722718) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 1153035867104346182) (lf 2056371) (lf 2056371))) (node (node (lf 11476885643) (lf 123154362794060) (lf 11476885643) (lf 11476885643)) (node (lf 7583703085) (lf 8486529212276024311894) (lf 7583703085) (lf 7583703085)) (node (lf 1558297154224209946) (lf 120958627545102) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 25636487262)) (node (node (lf 1253401) (lf 1035953267681312868) (lf 1253401) (lf 1253401)) (node (lf 172627285327898) (lf 1022435872601735188) (lf 172627285327898) (lf 172627285327898)) (node (lf 843875) (lf 990899680227917846) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 14966841505) (lf 837768492375031860) (lf 14966841505) (lf 14966841505)) (node (lf 7047028807) (lf 140754334040102) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 7674728336952530599984) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 172037) (lf 1008905279020367879) (lf 172037) (lf 172037)) (node (lf 3020251171) (lf 131948912214092) (lf 3020251171) (lf 3020251171)) (node (lf 12544308434414017740820) (lf 8191020978444014092300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980549813)) (node (node (lf 1140973581) (lf 125353251864660) (lf 1140973581) (lf 1140973581)) (node (lf 483379) (lf 8855464099248444571744) (lf 483379) (lf 483379)) (node (lf 16980386013) (lf 140752387293198) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 14563877013) (lf 8043591158634331406380) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 1022405086678351898) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229092) (lf 990910675612794906) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408193)) (node (node (lf 1319057) (lf 981883680853753908) (lf 1319057) (lf 1319057)) (node (lf 15638143177) (lf 1022435875017654328) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 140750240546872) (lf 7315497005) (lf 7315497005)) (lf 3408241))) (node (node (node (lf 204805) (lf 102259682131975) (lf 204805) (lf 204805)) (node (lf 11068262641749675245580) (lf 1135030259721961548) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135804250415303) (lf 8191183108030599725068) (lf 135804250415303) (lf 135804250415303)) (lf 17248887001)) (node (node (lf 936845490254913676) (lf 1035945568885194757) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 103915996995733) (lf 1022424876948422668) (lf 103915996995733) (lf 103915996995733)) (node (lf 1843297) (lf 1153018271562596372) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 14698111123) (lf 1026915279751970860) (lf 14698111123) (lf 14698111123)) (node (lf 14161584323) (lf 1022424878290599968) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243881) (lf 990906277968871456) (lf 62129454243881) (lf 62129454243881)) (lf 3375437)) (node (node (lf 24741763391523) (lf 8855446060660679245876) (lf 24741763391523) (lf 24741763391523)) (node (lf 100344827885064449117683724) (lf 127555966140515) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 972891881338503248) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441021))) (node (node (node (lf 1253521) (lf 1035930177937129530) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1026943867054456916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 828743699054886926) (lf 53332287332425) (lf 53332287332425)) (lf 25502392436)) (node (node (lf 1220629) (lf 1135026961925505114) (lf 1220629) (lf 1220629)) (node (lf 170428060811286) (lf 124807857881102) (lf 170428060811286) (lf 170428060811286)) (node (lf 123709890961617) (lf 1153049057888632852) (lf 123709890961617) (lf 123709890961617)) (lf 3211553)) (node (node (lf 14832377997) (lf 8265123224305089069100) (lf 14832377997) (lf 14832377997)) (node (lf 1630279) (lf 1022431475628900388) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 1044956070835716132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227993)) (node (node (lf 8412526040113556504708) (lf 981886979388637242) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192721) (lf 1022435875957178438) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 140751448555600) (lf 958515) (lf 958515)) (lf 837764097751072812)))) (node (node (node (node (lf 1204359) (lf 837768495663366196) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 9298167921729048674362) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 140752723886174) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 140752254009424) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 126452763508812) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 9298239994716249522262) (lf 11879686289) (lf 11879686289)) (node (lf 122610379350171) (lf 17181409294) (lf 122610379350171) (lf 122610379350171)) (lf 17248952545)) (node (node (lf 5972893719) (lf 1135032458745249799) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 1022405086409916438) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 140752253534230) (lf 1892579) (lf 1892579)) (lf 3473717)) (node (node (lf 14966841495) (lf 8412553066105004310580) (lf 14966841495) (lf 14966841495)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 1153030368069730352) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 1220741) (lf 1026919680147488820) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 1026938369496236108) (lf 3959775243) (lf 3959775243)) (node (lf 52232775721031) (lf 1153003977374351372) (lf 52232775721031) (lf 52232775721031)) (lf 16577781975)) (node (node (lf 2214731789) (lf 126452763508820) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 9298240000213807661152) (lf 12148170899) (lf 12148170899)) (node (lf 6510338139) (lf 846759203250028564) (lf 6510338139) (lf 6510338139)) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 9297969755648862617644) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091053) (lf 124807187480602) (lf 16980091053) (lf 16980091053)) (node (lf 13208364209916567371846) (lf 990882088712699936) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3178821)) (node (node (lf 15100813465) (lf 1135006070466052148) (lf 15100813465) (lf 15100813465)) (node (lf 6107521091) (lf 12752224355) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 8191291218610912624696) (lf 16980484325) (lf 16980484325)) (lf 3391859))) (node (node (node (lf 335897) (lf 963872583764852794) (lf 335897) (lf 335897)) (node (lf 11068532859376786243596) (lf 1080990361923141708) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 122609976533143) (lf 120959030886412) (lf 122609976533143) (lf 122609976533143)) (lf 1153056760913527000)) (node (node (lf 1812127763) (lf 1135024762768031830) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 140752723214348) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287299617) (lf 972880883537870868) (lf 53332287299617) (lf 53332287299617)) (lf 3293461)) (node (node (lf 12684894363) (lf 963864884029325356) (lf 12684894363) (lf 12684894363)) (node (lf 1613893) (lf 124809335013408) (lf 1613893) (lf 1613893)) (node (lf 13282160193960214593576) (lf 140752253616160) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178833)) (node (node (lf 88255274414891845003001860) (lf 8855473082258443518004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027415751) (lf 17181925564) (lf 14027415751) (lf 14027415751)) (node (lf 132507057660081) (lf 120960776110168) (lf 132507057660081) (lf 132507057660081)) (lf 3359103))) (node (node (node (lf 1646745) (lf 1135009369605242938) (lf 1646745) (lf 1646745)) (node (lf 11879669927) (lf 1035953265466703956) (lf 11879669927) (lf 11879669927)) (node (lf 12691792317210304249880) (lf 140747554865166) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 141304224719037)) (node (node (lf 83418980840614172431630340) (lf 1035951066443415557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466997) (lf 124809468690446) (lf 466997) (lf 466997)) (node (lf 123709890896033) (lf 1153009475603660822) (lf 123709890896033) (lf 123709890896033)) (lf 3506467)) (node (node (lf 14832607381) (lf 9298140892434703007788) (lf 14832607381) (lf 14832607381)) (node (lf 12027736550504451858438) (lf 140752723410980) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 892971) (lf 8560118003799113007142) (lf 892971) (lf 892971)) (lf 3359067)) (node (node (lf 10847144904496058220550) (lf 1080966172667183162) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15101206729) (lf 140752723689542) (lf 15101206729) (lf 15101206729)) (node (lf 1666395640378834994) (lf 7674737355146901635140) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 94567060373548))))) (node (node (node (node (node (lf 155655) (lf 1008900883591462956) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8486466146488078221370) (lf 1384489) (lf 1384489)) (node (lf 132506252353737) (lf 1044959922079203408) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 1153040265016705092) (lf 2007219) (lf 2007219))) (node (node (lf 2885787659) (lf 9060384844) (lf 2885787659) (lf 2885787659)) (node (lf 11812552870) (lf 1135039055815114836) (lf 11812552870) (lf 11812552870)) (node (lf 15101272265) (lf 1044923081459761166) (lf 15101272265) (lf 15101272265)) (lf 9445872513900345131196)) (node (node (lf 810731505810817156) (lf 1080987064931844192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 1022408384810631188) (lf 12416622761) (lf 12416622761)) (node (lf 8302034753247350751392) (lf 990893083158052886) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309861)) (node (node (lf 990895282853200012) (lf 8486529189186280128556) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 15503777987) (lf 1022424878693253158) (lf 15503777987) (lf 15503777987)) (node (lf 811051) (lf 990893084902883376) (lf 811051) (lf 811051)) (lf 3539291))) (node (node (node (lf 1597579) (lf 98964972666932) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 9298194943326812946490) (lf 12416524453) (lf 12416524453)) (node (lf 46734814781461) (lf 120955674411020) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 140752388325470) (lf 7852564565) (lf 7852564565))) (node (node (lf 11611021453) (lf 138547525812300) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 8486529214475047567450) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 140751447654414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907)) (node (node (lf 5972959257) (lf 1135033558256893957) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 1022424877619511318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280644) (lf 1153018271965249562) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)) (node (node (lf 122058542678166) (lf 981883680853688372) (lf 122058542678166) (lf 122058542678166)) (node (lf 14564270279) (lf 140749300326448) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 140752253747248) (lf 7584194637) (lf 7584194637)) (lf 3309929))) (node (node (node (lf 319495) (lf 1080962875541815348) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 1026940568519524428) (lf 1400995) (lf 1400995)) (node (lf 12617996333166656897046) (lf 1153009474932572172) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 16577667257)) (node (node (lf 5436219409) (lf 131950455947348) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 16845865059) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101321431) (lf 7674566191972782178324) (lf 15101321431) (lf 15101321431)) (lf 3326221)) (node (node (lf 1269899) (lf 8412553061706957799468) (lf 1269899) (lf 1269899)) (node (lf 21475295264) (lf 140752723329050) (lf 21475295264) (lf 21475295264)) (node (lf 1108013067185963206) (lf 120958896832544) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3342661)) (node (node (lf 11476967587) (lf 8265123228703135580212) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 114361826566224) (lf 14698504387) (lf 14698504387)) (node (lf 925807) (lf 8560289150480558047288) (lf 925807) (lf 925807)) (lf 3252619))) (node (node (node (lf 1253511) (lf 1008908577555300357) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 1080981565829988436) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 1153035863212032012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153055660596461752)) (node (node (lf 14161191059) (lf 1026940570868416602) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 124805575901198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025212121) (lf 1153029266679037972) (lf 123710025212121) (lf 123710025212121)) (lf 3277079)) (node (node (lf 12684845197) (lf 1080958476085788716) (lf 12684845197) (lf 12684845197)) (node (lf 97926681079912863791333380) (lf 1022408385884373028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 990893084097576996) (lf 15638257865) (lf 15638257865)) (lf 3375445)) (node (node (lf 99517413531813) (lf 981886979388571706) (lf 99517413531813) (lf 99517413531813)) (node (lf 14899871946) (lf 1022431477776384068) (lf 14899871946) (lf 14899871946)) (node (lf 1153054011597586640) (lf 17181671612) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 1035922481221517356) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 8412697184591615311930) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 1022439175700070488) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 1153043563551637572) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 123151745384453) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 8412724221582542372950) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 936845484885409806) (lf 52232909905947) (lf 52232909905947)) (lf 25636487262)) (node (node (lf 14429659287) (lf 1135030260460388448) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 124807187431444) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746396616225063072) (lf 999902481436360726) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375405)) (node (node (lf 14966595739) (lf 9298194935630231552044) (lf 14966595739) (lf 14966595739)) (node (lf 4899528773) (lf 124809335062566) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 999902483181191216) (lf 2056429) (lf 2056429)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 981883683873701940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 123151745450060) (lf 15637881001) (lf 15637881001)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2007269)) (node (node (lf 148435143614470) (lf 119855827861588) (lf 148435143614470) (lf 148435143614470)) (node (lf 3959857203) (lf 9298194960918998990938) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 127558113624078) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 12416393367) (lf 1135039056553410672) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 1022439171270885398) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 1153029267081691162) (lf 134705812644005) (lf 134705812644005)) (lf 3522875)) (node (node (lf 6509830161) (lf 1080962874132234292) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 124807187726392) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 140750106329144) (lf 7315693613) (lf 7315693613)) (lf 3539307))) (node (node (node (lf 1630343) (lf 1135006071204577332) (lf 1630343) (lf 1630343)) (node (lf 12550758539) (lf 1026943867054456908) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 990888684440387596) (lf 119311441748119) (lf 119311441748119)) (lf 16443580633)) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 1022418279878557708) (lf 103916265447603) (lf 103916265447603)) (node (lf 14967070935) (lf 7231862348601457147924) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 12550627467) (lf 963864884029259820) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 990899680899006496) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 12013887651) (lf 9298140896832749518900) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 14765490275) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 140750643232836) (lf 62129454063665) (lf 62129454063665)) (lf 3375485))) (node (node (node (lf 1253509) (lf 1035930175722176517) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 1035947767908483156) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 8560289126291302236172) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 12013756563) (lf 1080983766262743130) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 12617277454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025179345) (lf 1044956069761974292) (lf 123710025179345) (lf 123710025179345)) (lf 3244315)) (node (node (lf 12684894357) (lf 8412679162496524402732) (lf 12684894357) (lf 12684894357)) (node (lf 1026930679425286276) (lf 124807187562532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 990899681167441956) (lf 15638241449) (lf 15638241449)) (lf 3424599)) (node (node (lf 6641602578041397330052) (lf 1080966172667117626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62127843418185) (lf 1044959921273897028) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011328954544) (lf 120959433949252) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 810742499852582956)))) (node (node (node (node (lf 1335429) (lf 1135001673023848492) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 8412724206189379584058) (lf 3825606697) (lf 3825606697)) (node (lf 6107586579) (lf 127558584336488) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 140752253927494) (lf 1859795) (lf 1859795))) (node (node (lf 13624369291) (lf 125353251864652) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 8855464093750886432854) (lf 7583703057) (lf 7583703057)) (node (lf 1558295504352788506) (lf 140749836845070) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 25636487262)) (node (node (lf 1677910037) (lf 1080989263820882020) (lf 1677910037) (lf 1677910037)) (node (lf 1414162721943142426) (lf 124809334915092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 811075) (lf 990906277297782806) (lf 811075) (lf 811075)) (lf 3309873)) (node (node (lf 12819062935) (lf 7896044232040197341236) (lf 12819062935) (lf 12819062935)) (node (lf 5436416069) (lf 1022418282294476848) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 990899681972748336) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 303109) (lf 1008905281637974068) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 138546787287116) (lf 3959791659) (lf 3959791659)) (node (lf 12544308436063486509076) (lf 1153002877862707212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16443547829)) (node (node (lf 2214731791) (lf 125351037140999) (lf 2214731791) (lf 2214731791)) (node (lf 417827) (lf 9298185957018279116896) (lf 417827) (lf 417827)) (node (lf 138553499295962) (lf 140753058463758) (lf 138553499295962) (lf 138553499295962)) (lf 3211529)) (node (node (lf 12416458905) (lf 8264952087519248678956) (lf 12416458905) (lf 12416458905)) (node (lf 12685058221) (lf 1022413882771505178) (lf 12685058221) (lf 12685058221)) (node (lf 9003056068993060733092) (lf 1044956070164627482) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473729)) (node (node (lf 1843361) (lf 1008905279020630068) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 124809335210040) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 990899682509619256) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 204817) (lf 102263641702458) (lf 204817) (lf 204817)) (node (lf 11068532859376786292772) (lf 1035953265466703948) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311441649815) (lf 936852085981970444) (lf 119311441649815) (lf 119311441649815)) (lf 17248886969)) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1022431474018287628) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018385) (lf 7674674278363839266836) (lf 53332690018385) (lf 53332690018385)) (lf 3195157)) (node (node (lf 14698111115) (lf 1035922479140929580) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 1153035864554209312) (lf 62129454227529) (lf 62129454227529)) (lf 3440973)) (node (node (lf 55528894341157) (lf 9298167918430513791028) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386380) (lf 127558584074344) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057856689) (lf 120960239239248) (lf 132507057856689) (lf 132507057856689)) (lf 3473789))) (node (node (node (lf 1384593) (lf 1080966174076698682) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1035951066443415636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103971162662587912732344344) (lf 140747420631054) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 25502392428)) (node (node (lf 46732801155093) (lf 1026943869269082208) (lf 46732801155093) (lf 46732801155093)) (node (lf 170428060712982) (lf 124808529051662) (lf 170428060712982) (lf 170428060712982)) (node (lf 141302345474265) (lf 846761402407534614) (lf 141302345474265) (lf 141302345474265)) (lf 3244321)) (node (node (lf 14832607393) (lf 8412697176895033917484) (lf 14832607393) (lf 14832607393)) (node (lf 12027664485213765386246) (lf 1022435873675477028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909421) (lf 140752253648932) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 8412526040113757855876) (lf 1008908577555513402) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12396644407632368042000) (lf 124809335324742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 120960776126552) (lf 811091) (lf 811091)) (lf 94566926090284)))) (node (node (node (node (lf 1335431) (lf 837768495797583924) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 8486529196882861523002) (lf 11879653543) (lf 11879653543)) (node (lf 14698569923) (lf 140753059471464) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 1153043564356943952) (lf 2007157) (lf 2007157))) (node (node (lf 9887797105876965343236) (lf 126452897726540) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686381) (lf 8412724223781565628506) (lf 16174686381) (lf 16174686381)) (node (lf 121510733439179) (lf 17181425678) (lf 121510733439179) (lf 121510733439179)) (lf 141304157569248)) (node (node (lf 2214797333) (lf 1135032459483644004) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1022407285433204758) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 1153049058022850582) (lf 1859779) (lf 1859779)) (lf 3522869)) (node (node (lf 104464343318678) (lf 8855274923874838855732) (lf 104464343318678) (lf 104464343318678)) (node (lf 7047094345) (lf 1022431476434206768) (lf 7047094345) (lf 7047094345)) (node (lf 1126029664382959786) (lf 990906279042613296) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3457383))) (node (node (node (lf 1351813) (lf 1035926877187244037) (lf 1351813) (lf 1351813)) (node (lf 1417387) (lf 1035945568885194828) (lf 1417387) (lf 1417387)) (node (lf 52232775720983) (lf 1153006176397639692) (lf 52232775720983) (lf 52232775720983)) (lf 17249001689)) (node (node (lf 3288473613) (lf 126452897726548) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8855473108646722584676) (lf 12550824099) (lf 12550824099)) (node (lf 6510338135) (lf 1153003977911222292) (lf 6510338135) (lf 6510338135)) (lf 3326217)) (node (node (lf 1269787) (lf 837764093791649836) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 1022424877887946778) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13208364209916567371814) (lf 7674638256163890004000) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3195205)) (node (node (lf 15100813457) (lf 8043744285419708792884) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 107764756799556) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 990910677626060856) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 598041) (lf 963872583899070522) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 1135033558256894028) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804116066455) (lf 7674728317161321299980) (lf 135804116066455) (lf 135804116066455)) (lf 1153056760913526968)) (node (node (lf 3422773267) (lf 1135024762163740679) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025317) (lf 140754333827084) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401457315920) (lf 120958896734228) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326229)) (node (node (lf 14832378011) (lf 981879282807242796) (lf 14832378011) (lf 14832378011)) (node (lf 46734412128323) (lf 1022439171941974048) (lf 46734412128323) (lf 46734412128323)) (node (lf 132506789404901) (lf 1153049058693939232) (lf 132506789404901) (lf 132506789404901)) (lf 3211601)) (node (node (lf 125905424130211) (lf 9298194940028278063156) (lf 125905424130211) (lf 125905424130211)) (node (lf 14966989003) (lf 124807724646468) (lf 14966989003) (lf 14966989003)) (node (lf 141303419314385) (lf 999917877149286488) (lf 141303419314385) (lf 141303419314385)) (lf 3383707))) (node (node (node (lf 1646761) (lf 1135009369000722439) (lf 1646761) (lf 1646761)) (node (lf 12819243179) (lf 1080989262411497556) (lf 12819243179) (lf 12819243179)) (node (lf 15101272279) (lf 120956614033422) (lf 15101272279) (lf 15101272279)) (lf 141304224653533)) (node (node (lf 10182981059645284720644) (lf 1035951068658057312) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 127558583386126) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 1153012774138593302) (lf 141302345474209) (lf 141302345474209)) (lf 3178789)) (node (node (lf 14832607373) (lf 8412724198492798189612) (lf 14832607373) (lf 14832607373)) (node (lf 14430052551) (lf 140754334023716) (lf 14430052551) (lf 14430052551)) (node (lf 909411) (lf 1044938478783889446) (lf 909411) (lf 909411)) (lf 3391835)) (node (node (lf 11342766243) (lf 1135009369000935482) (lf 11342766243) (lf 11342766243)) (node (lf 16174948553) (lf 140754334302278) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 990900782826569796) (lf 2023669) (lf 2023669)) (lf 963864887183458348))))))
set_option maxRecDepth 524288 in
private def p29115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c05a80ab03ba1b34381c7c70e053cc6308866d0c0215ac79c85e90a6a099419f4ac18cd62aac30486011e62198432f85730ae2158c5608f450bda247c48d8f491e970a8c0404f498cd6122425b8c1a9e8b172448f891b0802101455b8a5b010212f41dc84850d2e2a643f08ef709753cc648f891b1e6217b42f4822f0ae23d147a3c40501013d1679885e90ac619b42cd8309067e0a1c74b8f41983605fc13a4f31923e246c3048601051e08ac79885e301a619741d88f3c9e630bec3358aab0bce158c32d8ac10b923d0455b8f311e8738ec1a24f41836e3cfe265850c9e7b04ec04047858982104c24987850f221cb43f383151e77160c34b4f398c221824318856b0cbe0b6429a4f37846e0c5279ace3f0c463a42799c72f0e761e1a798c4bd0d291dbe3e4876e9e5f04ec1158f2d81a60202795c73b0e5d3ca63dc879e9d9f162c767872a9e4f0e242a34f258fba1a42791ce450f9d12ee20984bb09213c86069840b00fe0aa278fc5c90d1d3c762ca861709593c6e1d780808dd71f2c3754f199d7a018a718c66d0b3a09341278e308d671acc3874f178f5a162a78ac5bb1e270f0c2cf4ef38cda186c15f82c11de612ba3e8c66d0fa212a2788c66d0962054425584a90b3a1f4630d83288d5b1ab43e84edf877216c476f4e938492167a3bec7df0ef91e3e3e887d30e691dfe3ee87e10d661ab43e7877f1d251abe357878e9e1f171c3474f0d88de111a77dc5b31df61a3a785c66d06820ca2784c66d02b23ba2783c5b10ce111a60ff828c88c711a430684629e0b0f141e0802e8ce319c47688f009e070e241f54f018b921a4277fc51d071218f42a64efd8b6219ee311867a9df73b4433b47a98992143233cc6790b161f3c3ef87a89df31abc3c24ef78fa61dfa77ac3c91de70f1c0174ef18d1e38be717877e9ddf025c1ac80f1005d3bb614a85d28f3b1e743f14eeb8a3e14840174ee98832133c2574ee78fae1d663dc87589dcb174c771c7d10fa61ed2351c6a30d9202b2770ce390f653b7e3f086ad0efe1f7435987cf0ce23b762f984909db7171c3484ed9852a175276bc66d068209247624ed58a3618cc2de85349da709241a082889da33b043ee479d8f921e72767c7b90f593b3620784449d970fb42e84ec989220f5c763c77d0fbe1d52762c14906513b0e3be8ec18fbe1f3a75fc0e1020d3af63d886ba85df00fc10e81c503e50b96172860705dd3aee36b8eb98f9a1bd2073c4190951039607380e50c390c8615c83209d6f00f409980809d4b150c1d48ea49d6b14742cf4eb3838a07c2758c63105d13abe10f821d04e53ab633682430b3d3aae09d83b51d4d3aa611f82869d4b01347524ea7809a08840404ea5840a00b41c54ea38bbe102a750c04f075202026abcd5f0b9e355a74fc26b05513a761858e9b8c620bb274cc16d02e60bb2380c7cd0e01005e02680169d2f087402681c50409005e102801701013a5600680050002018c1bb86b50e931f2c3a44e93892612542f98e918af619e2747c6690b7a18cc3434e798766020273bc7bf0f921ca2734c0750915399e207846f0889393e0aa8157005d39163ef87249c6b39bc26f4e2f8d5a1f8255fce2f095d27761c2802e8e4f1f743f086b30d5a1f3c39386750bea399a4c6c5130c5216bc727492585fa0d1a080c1010f9e1acc73b410182022b1473486710b62297209ec2b905d904063168100821b1df420883630d661d9c2164101931a0cf42e086691cf21a3471a877f0d5a1f8472285c10cd20cf4343868d1c6a08fc3be86b30f261d9c3aa84b3155a29741dc8a83082224944918e8f157e146c4ee835d0a7214cc0f181e90cae19542b6859f07820f140178101014e05ec0ba8081021a04f2080c145047e0cf42e08277053a02040d9810103012a6e26981a093bb146c11f892512460f6404d827903da078c4ee859f0c560f041e2842d005e11b42378a9b0c76134c088841d08c93a3e28983630c4e0f642958e7d8136074c13c4e7b8cd2170419e862d0d0d26364c68e7b158a39f47468aac9cf312e473c4e8d8966052c33484d1078612aa745c46f09bd39f64c68e7b158a12f473e8e351cb339643bf4e898a3614ca73ec98d1d12289473d8ac5097a39f41a08dc89d13263473f8e878fc21ab43938e85846e3a0e15a83109d031b943e386cc9cff12f43494e7d866a0cec51289dd046e0abc72d83109cf716cc73b86b30f9e39a43394e778efa1f7473b86931cf312f425f8aad153619ac720c14b1c8139de25c84d1155a134c54d84131cd939d63358e409ce708dc7284e6d8d1e16042484e3589662ab425e8e351cd91ce63f483490d631ac439c4e71875a1972737ce390f1539b62598aad14ba39ae1dc84909cd3188c5414e678cee39962be83109cc719ac20c84cd0786129a730c66b083213341e184ae9cbf189472ec5b30ce5394e72986b30f9e393472dc7271cb31ab43f086929c9b0c4c2fa8e4c9caf1f8472ac7d30e4d394e3ee86929ca30abc1884e4f83ae14aa726c3151c9715f43394e498efa1dfc35986ad0f9e1f84723c6711c8b15dc3474e438d921f2c3ae4e418786106425747ab8b161f843e987aa9c7f10442484e3d86a20e8c317836e9c771ccc71cc7df0fb938de2d986769c6b10445414e33895a186c1934e31895a38be20f8421005d38b603a807b0551) (ReplayFast.packedGroup 6 0xf401f807100e602ac0eb884d0c62005c3d6828505d60ae443e87239d0a1916397873b0fd23c02142c81703ae2134318854f0a260bec32d864516360a14124887d0b920ad4742872b0e521cbc3dc87c90e761e7c39187e90a7a0bd434b8375021212e4221846311b92c6e40b81d7109a16bc01e834110fa0ad474287250e521f7c3e487930f7e232428986270a4e17f42068427084a18741678cdc8f5b19e42b189290082185448d8adf102e075c42686310b5e153c289803d007e02ac2f18b1b05d60ae443e82371d0a1cac39787b90e761e7c3d687e90b921a5c29e858b09720dd41db83e2963724a42a782fb0cb6191458d8b338c4e232258dc1d7109a16bc2898b1b0b922ccc43e82b51d0a1cac394872f0f721f2439d879f0e461efc3f4853d05ea17f434b837508860424206846711b92cce124832d06412c6e13f83410b3e21f41db82371d0a17247674adf807600fc14f823f04e9242e15682fd05e5227673b85fc912308245c8488b9f12018a051c0631f12028a441c4010bcd19e60208615123619e431888c9007e220c45283631ae1220e42681d7102e1d7614f85e88d93391439946798bce0fb4200890b0cf218e431d892911ba172425f868f0fba1f7c3c58e8b119119e605580410c2a246c2f383ed0802197433c806f00e6122a33cc679114a16b446483630d9223cc1dc8e3f0df73b1c1e846c9808213347074679921612e425e84bf11e6390446e46158a3618bc2b585328157166c0558b950c2a00fc01d86fb0cf200ec02086c911491bee30a803b00822e542b180ab0b56188437d86c90ce2227237dc0ab0c2a00ec01f8b950b3619e62f182750ac6144c335866d0eba16b433c88f310fa24a440b83b9046e17242c587ad0f721e0c20083b9121612f471f88c88cf316b42a785130cd619b431086fb0cf11d963dc87988ebb227445287f7111617243ae840111211d7625e8efa8cf321643fd8883117a22b411b85c9077219e237dc6210b56144c1b18b1b0a4d1b266058bf3079e2b7a351c0430d4502be02180ae8a7b172429e46b98f8e1ae403146c18eca06c439886fa8c2b18043048f5d172a15cc5bf85ed01562dc45d58f4d0ac6153c30a85cb16ca1b0432d86c9010204d459985ed053e1d72560c06315820762599c6210b56144c17581d30a522c6e33987758f2e1f243ea475d8cda3d92364cbbb024a302c06280cb15be2c0c0418043015a1b243e586f31eaa06c2360cc0b0c0218247a68b65018a1984609839d024e13741fd87610eba1d7c3e387cb0f9a1dd436486c108fa11ec21c8b3307160d445f9803906c610a458d8c1b02f62b7c5818083013d2cce5ff804908822ccc097808101962b7c581808301593e0e09780809ec3114422b81a69eaf3db423d4f4d9ec6308433046e18f961b82610c1371ec12eae2cc8c208f7b1f4c3de85fc96ff02ac5ca8f5d1e9a18243008f870cc2178c2b185730a462eac6098f8301023adc08a8309026e04bc58d8b65166600d406c80c3008a3d5c10282ef005a2dfc1b7821117e60e6421486bb8d76018a7acc1b11eb21b927c5cf8b01f61dcc36bc7cd0dad3d362048f4c9f170e6423e4f899ed21ada7c3c5e30cb63e240688bbb1f0e2eaa7c4c65b0bc615cc5dd8bab1f06020409c8f8786862d927c1c59b1efd3d0606c810a96e32e542b98f5d0c12166c3008b710bda3d043308f7f1f063d3275cceb90d813e161c583ea9f0712247c0c40901013dfe02682869efb0bd43f18f7b8f921c8a7a0cb9516e217b42b185731eba3d047be8f7b00ce0c2409b81331eae0814012866d067e19ac20080a9096e06227becb711eeb10142f64f41972a2dc42f685630ae602ac2918f5d0b363d047bd80cd04ee3dd413a4f7b8b363a9c1434f798c523dde3e487bf0bf93dd616c81f3003e3d1a7a0c59b00ce3d5c10281c51e8209ca7b9c7c70ee93dc63798f6f8f961b227b6c7751eb31f1c37b4f578b360a1a5b8cb950ac615cc2a780ab0c1218042f18f570cc23d64184829f0a4607dc7b6866d067e263c5b889de9edb144c2cc8f6c9ed717242338f6b08c93db62e483e707ca3dae25c83750d2e1e7429e4f598ae6178c2cc82a31eb12dc60eb8b709eaf3d345ca85e31ead3da63e686c09ecf12e41f34f65867e2f727b1c1391ec3033c0404f398b320f92610c04f07c92e560558f5d0c22182430085e90bce197c79c822b01a63d8461080811d4e013c2a48b951255308601f804118422dfc2928bf29ec30a3c30486210b56180432f82fb1ebf0d143c7c78f0ce52e566108b950a762ffa7aec6090c0215c42f38f5b876219727a8c0d101013d260538276815702ac5ee4f398c12180432e813b0cbd02ae79c86010c1202ac32f85710cc22eec7a48f511eb611fc7a64f5b9eae122a7accea107c93d5e2cc8c1b09ce0f9a7aac4d51e993d4e36087cd0dc53d462f1834317553d3e25e8a889e93180430480ab1e9219827a6cc1b0cd612da7a2c8e711ca0202798c06303b62b0638086b694fb0a7c19f40ab8156196c2b185711e6229f45604f3996ca05dc60d4a7d982629f460d817d163610a45f9837380820dca53ec66d13f229f475ec7271e011aee35d80fb0f621b6a5f1c47d00c63af43bb40ab8bd2308414f866d067e0b1416c8b7f042a2f8c1408b03172a07040558adf02fe306a055c0430066)) (q (ReplayFast.packedGroup 6 0x1a3a7dec5610a8d3eee77c84929f7307240f74fb78eda1f627dac363085a0f443ac876a9f670e9c1da85469f6312d43424faf9dee12427d6c65d0c620c2a7d5c3650e62018a7d4c5bd0c661a127d3c3a707521972299c56d0a653e963de87e09f4709241464f418b7a3d023e6c3630f993e86201850c9f3f08bc2ba424384860c9a7cec32d064d3e6e115830a9f330a24145824704093e5e15783128f9716b43e547cd8f9a1f127cac7e11dee1f1279acef70d5a3cd27c9c36308de103c313842c9f231a943654f8f8dc21aaa7a0c6331d113c5e19a8ecf896a1a2274fc5910d0938fe1dc84ba9c6710b43b6879a984312cc3424b7f8b6219ca55fcec30ce51f7e11281f68fbb18b432f47d3845a15d23e6c42d0ed21e023e5c3630a4d1f261a8838a8f8f3be424847c5877238fa3e1c6290fb9028e01980a28f830a7476746678036199a3ddc66b157d14ce28d85328f7319b4719453f8a2a14fa3dbc60d16fd1ec60228f408a7b145429e47af845630823d2c12f061511a612384688f47032c74f45278a26149a07cc03501f1076e01b81da83bb00dc0ee41d9806e07621b3c03906cd0d9601c836486d300e41b440a18066028204ec0330139027e019809e8217011408540fd806a03f2056c043015902c602180b083fb011c0fe40ff806a03fa07dc03501f50de6024837886f701241bd437780920dda1bec04906f91e563e987948d7b1f7c35e46a98f621aa23a1c7b10e851c163d887048d8b1ec436247918f621e92367c7b10d9d1d8e3d887628e9f1ec43a746a78f8e1a9a3a6c7c70f451d063e387408e1b1f1c38646e58f8e1b9236cc7c70db11cee3e3874c8e3f1cec38f476d8f221db23adc7910eb51e9e3dc8f168f2f1ee43db471b8f921c6a3b4c7c90ed11d1e3e487968e631cc43a3477b8e621dea3a9c7310ea51e263c487a68e2f1e2438b47078f121c1a352c7cd0d491cfe3e6873e8ddb1f3437646a18f961a82384c7cb0e1117f63e285fc8dfb1f0c2fe46bf8f8217f235ec7bb0bf9162e3d7858a83871bf40e140638d7e018a35bc6bd00c51ad635b80628d571ad403140118d560042354c6a900211a9e35380108d4b1a940084f8d86c616b431383d9013609e40e9852a8a53144c294452b8a2614aa73bc5bb1ced02ae33480aa9d7f00f475f4ee98cd63ba2073c66b01cd0c8633683209d6708747594ea584463a92102c04d04090e2e027838a83e300fc0f844ab8cd612aa254c66b09510ca63368328895f19ac25744a78cd6129a256c66b09591a26334868883a314840e8435b8a3e0d6a2a6c51d0a99044e0258112815300ec0544107807a041a29ac51b0a6914de28d85368a9714742a545498a3a15222a3c51d0a8d07be01f81ee83ef00fc0fb41f3807e07ca0fac03f03e90db6020836c86e301041b8436f80820dba191c66d06450c963368324864f19b419345398a3614e2346c6690d191a2e334868a8d0f19a434346858cd21a12609c03f182518562db861495bf16ec56f4f1d8cd63c7271ec0411c791a86350801089e313c42454f8b80c603e436b86b686af0e2c28f83570c393e2630e80f31eb93e1e2cb824f049a18747c2c41b083a00ba7b2cd4b1bb613746f14f5d8b2e3d72212c123007210927aec59501323baa7aacd4b1e4f36bc1a18d909e4b06240c2808f015114fe2e4853e9d9f08fc06682871d2e09d2763c6030c161972762c62f0a3614d432f82271be13b06317856b0cb93ad62d781d704ad3a2e31d851d0ac63c9a73bc2a71ee914ce3178e710a6539066a785251a79199e01383c51f09199633285ff0ccd38ee1e280989bf7183c3038df18cba197c09d830a9b6b12242864d6d890a118a609c069003e07ca392ce390f251ace359872496ff181422786608fbb144c3c987190a520b242a782fb0cbd1e7e31085ab0ce51cbe28e8b7e802f2b7c020861501561f7400b886d101208dc741872f0e761fa478089130a3a158c31c85491666179c2a3827d07ba3ad200bc01715be1f742d586211b6a16ac31086730f9e1f7c392803f008219c46b68c130ac61e7a6dacadf0ce61f3c3ef87250ce2304c28e86391be1304e4078e8510e11f765f980171826010430a88390b5618843ee86390ce221023eec0170156304c12480410c2a20e431085ab0ce61f3c3ef87dd1b6a3b1403780710c0e0c2c32f8f010ac621026dacf01108214746f84c13858a2b7c03780711b6a0cfc1858c128e3b0b2412b871d0e271ee43894db5868201bc162807106160bf46da4df18ac615241408b32982700f401f8c0b9ad6338c1638dae97ff2c3c5b782c7175d2fce196813d807a00fc318813c977710041f44bab9c760d1a5cac6eb02812dfe2b186390a912dc62d9867096cb10042f64b338ac617a258dc4130982124a3dfc6730f5b3b04792479f9bf614946f8467989821a3a212c4291f150a16226861c802f005c30c86030cf2153c0208615123600f401f8adf102e0a1442682ed05d6196c4648425065a21f2212c6270b5e144c74282b50e4a1ca43ef87c90f261efc29385fd084e109458a428583ae0a123ccc2c30c39005e01f80171ada010430a891b0cf2153c56f8817002e16bc289834110fa3a1439287df0f262ccc29442858b5e144c31482ad05fa14a416487990f721c7200bcadf102e19e42b189290082185448d806f00da) (ReplayFast.packedGroup 6 0xbbc6458525058e32dc3288c9680a7012c26c84d71912329c09680d101023a9c10e8c97058e322a003c429196a10e4003805100a60b1431a80fd0dbe1dec23b84d509b232c464484b702be39d2879c5450c623afa64fc35106dd2c0e0248ca50bfe115c655845d196a10e42a28047191a0e0c1d483a507463a5c65b8ca71946322c26b8525107610a463b8cb11d7e05c431b850d11f120ee004805100a611dc1b487430eed17fe2a28047191a01246528ea5196e20ec6558b0300fa01fc089802901c217fc1024b03907632ac0248ca5008e32347528cb7160643f40894b038a8a0124652802b005203841c585ff98ee012465285ff0c6238f431790f31946322c2148525116d20ee0248ca5008e32347528cb70a8a04c408980e10c6238f4329862f18ee328c64b82ef19160b1c292883a8a8b011c6468049194a2c0c5808c9f0262115c1d38113005642b42a2838a993f43ec6448191193d44061e183e6a1f701246528b031602440488190fb0092329402390f71919440e22d845f0c3944060238c8d2202012465281cd21ee0812880c21f0442324c1a18c96a1ff1bd436b80f8a1f7011c6468049194a3a9487d90fd825e199287dc1131d4a00a433290f98442081287bc5430a8a197275fc12b1d7d43d60e281eea1e707cc17782290a9143c629c82291d11405631c90150c3943be320864d0c3917762ee859ea1db012c0d450eb82b243a6779815921d20ca2779c61b1de543a62ce824d049e1eea0fbc22703ed439e01481f2a04318b481050e58ac6179a871c6cf0de143860eb871e894b186c24d84a51c620ca2771ce5d1dc63bb286fc2ad0d793bce25783c91de543761c4863d08c1436e1f6854f0ba13c2678481590b3a0ca286ccf2b0fd21a4286bc6910b060c4286ac29504ad3bb62d48eeca1a7161c18787bca1a306e4240850c9f431e9c35f41bb83763e8238fd04f055a1c7a867cfc906da0d4423050cd8eca1e0a865c52707a21e6e3ad879a9ce30dcc1d78e70a19308a40fb50c7875e0dca862c5c720b5430e2b086628fb33be43ec8676a1831b241a250bf8b8e169c1f885d0a17b153c14785d2a17707b42df82728f2b1e543da50b9857a040c17450b78aa2149a85acee10d1d3fbe2df8feea167040455c40178ae6005c04040eb81d603b4321c64f0c8618720ecc2c703b142c609786530c8e42be08990ad81da03ac30e50ab86ee1b4e3a986d2a15310a406c80fc9fe33fc42ba46c1818a1b041fb50a783c642962df8534a1471bdc0d850a180660304355509f8a5a0dba84ec2dd020d426e31b853893731d4c374471781ea0b1c21482eb13711bfe35b87170531154e1078047006e07042a981fd0e121bfc355855703b5426683e86fe8d8f0d9439886c69f5b0ecc1d8807f00fa3eb284bc0d30815425603f807b0915424e361809ea1231cc436f508f8e660d1a715c5cf1c55154e01b85530aa23cc2846c17b04f13b962d28ee4a1170e5435c50898b4a421e3128672a10b1704841c6350d1942061098037008a046c78c507f88a2122a83ec70903f941ee07d86d90d9903be077861ca0f3036407d47158db21c5283bc1c903e541d627a848a8a5f14bc0f950738c5e14d2838c73b20df1b34056506d8a620dba835c0db01f541a636b80faa0cf036407d86d50dc21ec236ec7070db941961a887c90ac20dba377c0830ddd418e7b486caa06303e4818810aa0c3020c05646ef815a418436546e581ba050c08586e50ddd41867b4809ea0bf1ccc82ece390d21416e82c87a70fca1a4282cc5f920af1a4482ace57062140ee1e184d1095d27767c2903b08c204444ee5053844a07ca772cee50ce5414611381f0a09f0ab4826c2fd0591412e08c904101ba1b34372810a9e37010478d50498a620dca823c4bf09822a7a822c5770d21410e05c80b71a7d410604580aca07f031405d8c82999f00d401c8037199d40f638386b68abb1adc3c4855ca0773e1423250399e021e7429e47c987461f2281bc1c103b140d613381f09e9f3d3c54750338c4219c2737c6951cde138a818c6d70dc540be1568feca0070924801502d842a3c62815c5ad200940a628986271eed409e1dc83d8a0473c64811502593aa2ad40eb8982a0471ddc23c50218b820ccc3434ac39f1a2b0a80fc5b10ced407617e82ad05e9406e2e08686a03318f41c485468a53075c3148528a02f162418c50158c92151a809c6230ce9404631a8686a01f18b4330500d847e09da805c23f0b3d40260eb82c8a00f1044249500586c614aa7e8c32d05723f42801c32d064140061968322863f0c7c30e4fff9e0a167a7fec6731ff73b443494ff99f0e0c9a7fbc63d0c393fd631b8e889fe716142484ff18c7215327f7c1ed0a693fb628a8f7686470ae41914feb8c4a19d27f4c6b90d993c362078f0c9fcf167413b4fe5882610445334fe3856a0c4a38fc71f0bf901d603a840a84870cc41214fe185560c4a7efc1ed1fbb16fc29c4fdb8c462dfc76187c49fb3170419e868c9faf103c2164fd588de1a4c73784e09fa70ae430e4fd184920c9a7e7c7e70d253f3631086729f9707841394fc388223f0a7dec6391f793f261aa836c9c933924248857b0b0219cc7e3ced10d1d3f163158f769f87188c79a8e4909221f847df4fc18e761d82723c78d0f161ab471c8e469cdb38e47364fbf8b02))) (q (q (ReplayFast.packedGroup 6 0x46b60e081daa357134c23151a98c72151a8d3c377001a02b28d2c5eb234716441f351a188fe118a0f9c53103e5467e10d81290d71390e01c87410d7200241b243f7816a020c26d80ad1c860fda8cec59d07d51a8e379800b0d4514b62968372a33718ec2354e79819a02a204bc22d1cf1025604b80950b3d4666068840aa32f0aec017519586a2412a8c9c5b107720f427a8c12d1ea13f4e3368fd2829f0aec15e8f04829b053c0a68eea8f6f118c31d87b708c146463168688907716f441d518f8fc239547f1518d8eca14aa85bc5a3216d462e1228098a29b050c37586d4a2930e5c1a7914ca0f3045c83c475f8ebe45228c4c36d22be0d4c1f151879ed21d82837c6b920dd461687e855881e315241c540ef81e203ba8c1c083016a027a130c2610b3d46061a7915aa2ff00e41cb8f18a2fb0e9c0404f339e6639aa8bdc6470ca6039264bcc97013d45e678c91778eee11ea8bac75300c545ce3a4837ca2e33c6437c81b0a2df192c31f90ac89e30e9c09c845109e145b61d6836ca2d70214060888b211545a6366904084f708fc139427184e2164c13d506988f241a43b951678a86081287fd0ff036145961d7836ca2c70ebc1b7516187520e2a07ec1ef01fa07ca8afc35107460db28aec3ad0915422e06083cf013d1d86042809e8ebf1d843af873b1ed2422c8adc39106ed3d6608c8f59021545661178080a2af088418551558b220faa8a9c0b5079e1bba8a8c083016a02b28a7c56b0b6e17a28a6c44306ed452e1148ea0a117003404f42df8092422a009c01300360202168c2df05a218728a4c39107ed451e1a9836e9d470ecc27d8ea2a28b0b440f942e1820e0b4c170861ca0d7047c83540938122024c2cf5143876204c4229848aa0db0ebc83650f5843a43d28a0c07700fe02a4013836c8d7700d435d513f806a048c1ce86baa27b0d3c29d83788143020c1e780a0a2730ec4280840aa2630bf47a18690a10b0ce484251298b6e220a892c44102153db606680930151097606d82c701f1095612a857d04b911de0d88f6d08ed39a603c8e68a21308240e081dca0cf045c83340038e9e3c6400183769d7706c475d80fa9cf3034c73c504b87560db281bcb9b06862eba56bcad709ba2b62798c441180f02dc8254b41968613745a0484b8b2e4492288cc070b82180c19e86870d321a6c2cb912f0d1a146c28f84b306e244c4288827920a63cc40b281030b2a165c04c884b1dd53cc60d58181109620ae0a2882a90971654035804f00ca102c1f2483d809603a4415c1471dd5144628d851f06e244c42cb912f0c2e1864301825102d202940bd826704860bb4798913910563bac28880f29057146c28f837100d620ac41e884b106e209489491088a232c3c08f804b1dd6035c07c86db0e0a14444488b85206e2dba288c6030c320bb4288851b0a3a1f4c32a83b3224e266c4e889d3136e271c15a8f010c4e44ee2088fa4a273165c28e8521226f3abc1024f3184ce14742908bff0456195c102826704a2180c30c82ed0c163cc4894807d00fe0ec41858662a263165c897860b0c2e186428d85210c0609dc1398169014a05ec8988bb3221607cc609866300fe01ec775848b226704440794af7816e2bda898c6190c060ba417d86572261301e60385c1067a180c346868722660b142cb86190a36147428f815f02ea05c41b8827921f60ba432b86591d2e2f5c59e8b0f17822b4c5c28bcd0736036c023820f024603e436d8f19016a2bc289ace390d2544ce2cb8175224b09e48298276a2432c140918b5a980f0cf45a94b7ba2422fbc1cb8c06912344944488b7a9e6343ec5eb8b6f161e2f045c28bc9224a448408f8525008e07040628f30962b049c08f8b14a26343ec28e852117ae2e6c5d78b3d161e2f0410c80c3044e2ecc08f80db07360b1407c86db1e32011c1028b84a25f00fc01d8278a25b02f4895c0850139414e28d852120a544a627d8f5aa24f2f2426e8bcca24b08541078b66a24700e401b8b72a2430e7c1cd8be69583070456040ff8d6a1b5c07f50fb806a00e45884c0f85ba2eca5d2c04700862ba25c8c5cf0dfd2e065c08ba504162e425c0c219041e2e02602c3a721f52d7e6028b5b16be135c5ac4c05981e300426c8c04981f137426d8c0e96272c5426e8b12a23f1b9c085511d8bc63e7a88dc0db0849446660185cf17453ae605e8085013a325e75c81b09767146c2908c96959f2ecc5d883cf159d445e2928b54a22b046408551138092011459451118c16185c23383e108c9443e5ae8c0309ba3032886c589092d442e28d8521045207ca884c3f106c62f9a883cbf108523042882cb5508522d6a87ec7890d6d43ee28e851f08a20e2a879cc11181213745b14fef8a36147403580690ae93e9e5ae8bb706862e8a7adc0cd081539d6305860307663d6a653c60b0c063e9a0abc7090d5505560ab81551dd5325e11381f297f32d8c5dc834317512cbe5fc8c0f08822cba646c22f0615322e28d851d00fa01ec2ba4b03867a20ee319868c8d933a143648348905318dc7f747eb898212f45014651940212fc5064007808a001c63e45ff839a0b0a2a2c2ef21ea03f62df8e8880a704c422b8112800f15140248ca5000e38f46514007a1e631dc5818049194a17fc22b8cab08ba32d421c8545008e323421487eb000e20a4029883b0a46) (ReplayFast.packedGroup 6 0x4a7e0a5927ca53b052c730529b847e42ea886d10d06313fce7f98692a53309248eec33523b944ee8fc87ca9e132f8489d4ef382b2133c7798f08a52f1ef47bb87e1208b1f5482246798b8e19e27f9c7e31fe61f82841c33b21054a5625c8692a52716a42d38952a5233ddc3c084909f4314542e48fa0a51f39143c9528d8c6a0cec343528b87fe0202822d0450ce53a4677b86ad1d224792944c10505c94a1e2d187a6a50b02e48205283816e06c2940c3ff07c549fe25990848e1f4174387527d8786134425540e7899e039a6dfc041007a36fa0f2c53503c9129e253816b095d2eae5d58f00a4f700fc01e82eca4f3391473952778b921eaa7cacf950d2549d677887c48abf157c8ddd1bb1d11431e86383730756179a939ccf11c4a10a47065271882217f27f9cf771dee3fca937d057238d3b662d48ed88bf339542fc526d89823f0a935c4c11cb22c6a90fcf1d243e12b286bc5c7237d416615583108e531ca482c45fd8b0e17f47bb8f2b20b31f8c86b45878b0e4162934cde31b9e10a467152678b661efa932cd5d1b8a0d0c6d3526382a24002930c1511c6117e62fc87bca43f107c210921f0b3d3e3e7c7810aa0171704288900aa4bf0eb41b9525d87da0fa2908c411242114d6020803f0a7107960f28534a4b7153c80c47cd88221f3292cc133020d495e0a88fd0a4ab030c10c9170a4a7165430e5251874245e2927c63b0c620ae47c38f9c9deb0aec77a524d81ea060a925c56120314926810861ca48f103c7f645f98b0e17e4188523b898a48ea922c52506cd490e1cf9170a483122423f81129f3b0ae47ce523f873e1ae291ec14b095548ee258923982960f0c2555237873245e291ac28f1da548ce1248324a43b0d8c90e52318c0e183c331522f868a0d241cf821b018a04948b84f239e463972916c04d009e153215bc3b907ad055e17a82f7056e011c0ab81fca45700e401983daa45302b47b8cf710361489e37981b0992f021405e8c969a9b0d0c6a6522581b603e287fc0db023e43fa911c035007210d2910c125073e1b023ccc02b005a1e6290fc24b048e00ba8fdc6270b4e47ec3e5521d886a409c07a809b03011e6e15a889d1d0917361b186270a260ee42d387650eb21e9c3e585cd07a11db63cd90268dfb10b43b686fca437052c26284a8a433106430e52179eb20d1a18ac4970b120c5290ac1b7098a052c0d250c1a18239ca908d21123f9484e084846aa39f0aec8e740e381c6041a908c7810f0e3ddc79585870631483e0919178a41b02940c351cf8482473a1a9c51b0b7e3f7c1a99208a41700fc01d8270a1371cd41a243cb8796175229ad09b22ca14d2904cfdf22ca20a2903c5a70b46296a902c3412005480e06580a8a403078413c51fd882247f2192c341064947fe31d84649f1b1d943ac8f8ca3fb0ee424b5063813a418c8a851fb8f2a174a8fcc6bd0f250d4e1a9859ea3ef0d4c1b851f58ac2477e31c854883cb079401750f1a1e2477c1b651f386a60db2190c341064147c631785611f7a47be8af8536a3db05240db91eb868247628c2c39f230947a609a8106a3cf08b41544dbf9b7e33642148db6a3cb104424b51e38096069a8f0c0d305510d661ac84228fa31f442ce84aaa3bf43c403f83af03de14d28eec149064909662d48258a3b710443de50e982b2131487451d989960692878c53921e207ba785c2491e153ebe33c841309823ebc3f04fcb84823f2a190c2490641475e71c8e450d22160c7414ef58c360af477a84aea3ab04240d051d3a3a2393c25484ab08420f2401751d1883e0f1c25351cf83c207428e6c14904870ae412151c98b4647243598e72a397171c14a9130a393075c11b90d4a38f19cc3e78e451d06160c3df51c5847e16ec2cf4ead8b760f0c75651c38b5a168c51a51c1829612ba7c0c6650a0617ba203c4071f01005e2b8801693bb134c4ee4ff98cda3fe27b5c5151ed546fe2d287bea0930ec4824475f81821d7a834c12320d10b8609982e0a02b147480a40038092000a75dc11f1d7542c628e90b09fab12fc7ea4f878cda3e1a1abc04f06ad3b261dc8ec8a33f0e848cf4fd78c463f5a7acc0dd1eb119463f58650a0b315fc82c47cd8c4e1f328d7c393235d3d460258f5084bb048412e51bd817641028dcc0bb015944f61cd913ca24b047489240a18176028275cc1191d7146de08f80fa8ddf02d437750a9823a42a20ecc21303b1434626490d08377132c0dd5065875e41920e1c519038546ce06591b6a32f04c48d941f3845207ca296c3b30a59427e1d9909e8a5f08a42975145844e45128a1c4ef2285459e1119166960716f4581484b8b1a212a84ec133213940d61129034a08702ec821503f818e40fa3d8c1170f611e8e11587a2800f010c0034c9f8746327a7efc6371fbd02ae2c780aa9d6700fc75950d9a1b23a0a3d5c5150f563c02810c2bd232d09ee13d8a790b4e28ba13dd1b904f627dc81091bc9d8b15ac76251bda37a29ea13dc27b136e0abc82b427ba372168419b91bd14f618d451786870b5a29d441481ed0bc209ea8dec5b1145d1a2e19e868a836706d40d98080a0230ce480851bba2be151a810c699204146e64b085b5145d415e2bb857d20ad3cf61158f3ca36f089413382a8a36b08940f751b388b2044a8d8c7bd0e420bca8d7c43d06ed3fd60f78ff503e1)) (q (ReplayFast.packedGroup 6 0x4bee11b87bf0d2217d482a4fcd8b5a3f3297cc5b925194bde11481f0849b0afc12683289f7f3efc24a52f5811e00ba819c5ab206548663359218a4df17ec2f9926ea5e718c401f803d05d54b960a48f9ca5bb0f240f24fd7808e2b027dbc3631dfa3edc7eb4e6d8efa39b2959c7650f954a2e78081fea5031674146521d88220d8c21a51f789960fa28e8c4012289156e1dc84110b5a0d8c2898a250f8a1f343c187810eca1d643d387690f960f641e885c9086a08541cf80c10246156a3b6c3630eda40aa44ec2b5113a3a0a8acc5a306c60ee43e283f10df5453e2a892dca1fb104490e50d1878612ba33dc5a50cf53bc68fe8ec31df93b463488ed120252c6e2608ef116353d2615a87bc9e5f3b843484b9580fa01ec2ba86648ab743f42ad4a278c5a3ec23efc1d71b4e1f7c6bb4a258f8a43348154a1f87c628661d3838a942318ec33145338b6e15ac8a78ec10a66179c797865e940f16ec7a449fb819e0aa24f6c6211cb911161d9915883ff27ec4f684451432289c0ff8a070d362e5450883b921a2474450f836309823ebc70785c70f920dcc8fb9281144947465138445143246fe34d92e4a1a311142658a189e97171c7d74e4787860faa5cac445143212a4513444583fe281c4f68445097213445088e591c7d11164f681ff140e12fc7238a11082638fc3c0877d0ede1e2c5ca844509be0dd492e4e47944e391c610c5b90d3218b46104e4783fe281c5128e470f1638e43544e4793da28941f881ff140e27ec23784bf09bd2e5623789fa8d5312fc78740df81be0ac41dec3bd077e1aa2513c1ff140e289c5ca8a19097e27ec311846f1c8e137c1f68f4b0f9e2dfc4f64f4b944e2e5450c81ff140e12fc3be8e390d1e160425d914514213d1e0a5903a9c2f110c70b4b9583fe281c4fd8b9524da28425cac4b103fe0f0c26291d107ce0fac1fe838a83ff07fc94e8a1090eb12f47e14469855a18ac3de41ff93da27ec0ff8a1908d221be26981b710dd07fe0ff8873897a49d234ac6951e6a1f82437c4010d3a11fc2864649827202041d383b107d114162a787ca88d311a426484b50c761a6c316847f1f52141432e866107663e7a234ca2708d2188c4fd4469944a07fc8df438586fe0fa20ffc1ff0b8e28920ffc64903fe052c50841ff8c9204fc269858110e221d41c2824703fe21bc5ca8a19080206dc1f481a706fe043c234486f8b020a045ca8a1908020f9c2c8869d0bd907fe1c2824703fe192409f84d30b0221c443a828705462e5450c840107d20dfc040869d21a10e16324813f0b020e142008b9514310e1632484d310e221d41f381451e0907fe324813f09a616044388875054221cc2008a1910de0a1c0ff838514222e5625e8e5909290e1626983c31c9e0e141f5486f89a621c443a824b048e46741c292b28c93134c324820710e60fb4200886f143121ce15083e7234a167411182868c93134c43a887113da19240d0887306fe2e540da8080972b134c0d08e61142206e450c84bd1f2a27ea439c4d323560fa41d881391e8d1926269887110ea043c32483e9080a4a2a324c111021e134c43a887106fe21cc04083e7054616442cc859d0b2a3c148d285ed050e0734324910288d311a47a5828890e7115c1bf845f021e21c443a83ed0802101450c8081040e0a84437819708d20a2412589dc90df27b42c0857710e621bc7308a11097a1a4c3f287e10fce1d6477b86af056e0f44735849509c6137c05e80850732105c0938b950d552b061048ac0a5e318b434252ef86620c926accd511ab210a466552ed81960aa2930c15109664982354c6a90de20502192c24902920c92975c0d90d753c8e7918e84a17708fc14f833721754ba61dc87a6a5bf3b5487a85489c9739543568e4b1d05426610490989d2719b474950058c4e4012922c39b24893c4e3358f12a43712c490d4ff78cd63fda815c62720551f2e31387caa40f1694903514589a24402294c5af0a511ee60e4914482a312cc19a8151064e181c96f87b88e2f0bec38b52e7823e1aea254c4b502961314254468b8b821a2a971c33b25c54b9625a8fa8a5c712d431a44498092011422452e18b7a14d2359c6b306214b7e2c8868ca5bb17142e852db81161b9296cc35d0a9e3d02818c11720614b5e0a581a0a063036481852b18c7a4ac296aca71097a29e2969c4b31cc54b4655e84bd15614b3e7bd87288933395477b8498a59b0654146475d8b761d72965c3f10b4e1752964c5c70ba14b1e2d3895aa17b12f47fe5017808e011417c4689905242f485d4499a02e126231ac6350d114b1626990dca58740644bc52c1856a3fce25e84111fe5402e334900aa57f1004265850aa57b012c0d052bba4060f141f350118b82404295ccf2b0fd21cb477c841309821a5c2c08498a56f167414352b5897a39aa84cc1c121320772959c145005d27667d486850b722762958c38908d509a611b82689d3f0f3c64b44a9895212ac3028e9e8acb0ad493742698b8e436212fc25f04d2167a1c1c5650c7a0e0c2a352af9d7e068237ec51306c61bf2956c4b11cc518de095811283cb18dc0f252ab882215e27fbc51d1fed4a9e559836314a14a5e31e91ba803b00749534579a52e15e42bf87bea55305ec13852a780ce041a952c22b1d6d0d6e1c2835a9fef10647fb52a3846e4362950c0771f31) (ReplayFast.packedGroup 6 0x1bfe01a934d170e011c3858bed173a082c9908b55023e2f9c9ae90610d721b3437f905117822b540b38b3f26c74104579535da6d22fc2990cbed173a0d5c3858f6926c641448958b3f20df057c5f550518a361484128825320a22dca5f6d06f17da2d52837caf326ba2b540418357269a2e1c385804720c23da401a811f26422dcc104906ea6bb2bcc9a68b870e16011c83080350a36148481a8b7304122f040b38b3f011605cc5aa811f20dd448e06d935c9fd305ac5f54bed978205dc5f5470b97ce13be05d8af286af4d3437180f5006a2e1c023870b164e045c7f493710d6a0d5c5f380c109de2b521abc70b164e03641ab86e307620e945f68be889df186428d8521018e03145ce8b55045640d40b981371d390d5e3858b270dc6036430586190c22147430184ef17d244441ab8beda24a2f92277c70b164e1b8c09d87b10872448c5f684ef09154dc6593851d0a3e0e34830935b0cb62fbc1ca8be507164d9e21c87b0a6b70e3430586190c2214743018be9072644449ad5061a6e22f9a385c70b15aa4d94579470b8d962f7c9b98b9d20c20e340399375045604bc185804b170e011c38580f5006a186428d8521206a2dcc74e81c104121e8c0fe857317de14ec5f283a7074a2fa45f3812326ce1ad29b2c6cb22a141869ba822b025e012c040819100762d545798ad526ca41829bac0cb15e6454456a53738b2e4d029b8c39d16f6196c5f453698b9e195c5f753678c32146c2908603018a03045aa8ad5206a3a627f4c20f1fd22fba891c4390a3a147c21f844317d228645f250fb808e083c35a4fe98cae2fc2560d0fb158200f410680470b2a165c28d852105e22c9c5ef804b01c23bac9b3819701322d545798b3f206a04949b2904122463fa287dcbf126e20bc45934ac1a6ce2d5417d936b05e22c9c5888b73058e0704301812121f60834023860b26d22fc49b886ab15821c2412881fd23ce2fbc29d8be526e60e9c33153738a3a147c1c5914b087211745f48bed09b245e29b8c51b0a3a0e349b7935f17dd4dbe1c6934f072a4db68a58be4a6d71864301932305d2414a7c5c0d91f154da69b28b5515e602d49b1536785e22c9c0c88bdea6cb02dc579536395aa4d860b98bc0a6bf08b42f08574a6bb047c07c5321a642094404e535b86ae2f929acc6290c4a262a39cc7391e012bae05b80c315d5479e2f091e69dcb171477240178b1a005c2f653578a3a148410f8204a6974d2c026859706820a329a5c6192695479e99591e6a6ab1474290822304094c7630c92f30c064c729a9c07d00fe0c2a9a8c19b05194d3e1cd83a117d1385e0998e16a69b147429090f8a697053478553498b2e0a1a9a3c60b0c0637c288bc22b23c144168828b0496c3445c5b05335a66a2e829a2cb1922362d1a59bd11b166d4d0e1028286a6830a3c143511d8a3614741d9911c9e9b195c117860b0a3614743018f9f1e9a4d02294c529251f4a3c73953218a36148499053418b1a17ac32b85eca67f2b4c5e083cf1791441e8838b18a67b2b2c5a6825316912ce659b8b3906862cd200bc0d1002d4cee5d18b7904a62b6a5b4c213042e2da299cc60b0c06198c2ef8660a297147428f84570715445e88b8b48a24f449c5a94ff18452452c1da8ff09e3b148428f8f1c9f6316343018fb0a66f0abc1645335961210a45ce533387e21bba998cb7d1752094c56e532f8c16185c30c86110c0606440c68f88a65b16541f2532b8a361474994c07900ee15d278ece4f1e394c9e2e78ba8a64b197c331847f0d3d40de81b8b52a647146c2908265264308940f85119a232305a359c237055e0d0c3598eb4a63f2de42928bea86e3146c28f8370a63b42e40528eeaa6370ed42ba53198a36147403b84050ae94c5e2c985e8a62b357470e84db1c4d4c4e6ae8e2509ba3872987c5bf0ac241ca778c3af2311385e16d830a8ae715c42b980808f1b385c3c6886b261e013c34d862d07d213d48aa86849c2f22043c6886b261e013c42b83e90a0213d4713878d10d64c3c02783e90a0613d4280804b1c2e21942608cb11a3a35746038ef110b5385e027804b1cc6217c70b8d1c8f1b1354033806b0916215c987804b08da4c4c43284bd262a1e343c58ef71c7239ac78f840d256207fa98ac04f24ba137a989d30f2337013c025841923354c46035806709154c3e265806700d6134c24543df8b220f7c2f3530d874e0ec41f1530b87ce4c141f553098ac646a28a5c03f22954c1e98384bf09822a8a983ca91097a2a2a94cc04b009e11aa788c8c30c462284783892292074a640ac84b9260e43b487589031cc22362481c4b902b243b487584bf1e22240a983c34125313e467c880aca53348ec50d84bf253a2822926c14b1dd148a60419228a2fb0f742cf4dcd809e45f237ec6270df9337e6e68cdf085237728d8c2ad0c560bf48d847ab8b9208dc2da87aa9e770d0494c479d8c4a499a24cc09b24990c6626084132572126418c87e11e7514fe780879d0a7d4ace95987e4a60b0e941c553038bea19ca924c6310cd616541e49248a4a719ac92984aea603103c2fe52dd883e10842c892dc8c6b0cec31a4fc588223f12856c51d0c7a0e24958861d0a9a42b42ff5287878a0faa907c513250d3a8e060920e87b7033475143d387b615ec1e947759dfa1dd481552ff8eca14a297ec621238d)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc42e085b90ff6230c97191cb104d0cce456813d0f3e12d4464413d915222b43f187e10e36395409e87fb066622f442c413d827a27b4464413d9d0a04f40eb82ad0c524132199c33315c31e7c46448bd807600fc74287fb047e2b7c46185c70b464bf44648ae10b820ce413a882711630a3c89848ad8f9e38e48a588a98d2622c425c88ad097e22a41e18f031e0222f28a5cffb09721f3c71c86910b8e172446188bd0ac61a7420091a30bcd450e408872f101d04f64138859228604f2837d06f1011207619a881ca287209c1978858a27b21dc1998810a25f0cec172512b87723eba88ecadf15c624b2884d01921653de62898f78a0df2b7c48b45358b4216ac2d28535122d418e2d28676a0c30f3c8c1505182d639827f4c2cf0d0d054612481509fbb18bc7ee4eb79c82356a57fc32f02792bf64368ae710f90cce1998ae086570cac09e4af9876e402a57bc083016a418a456c8ad097a22c2578c69925e12bb625f883295d70d8c4c64ae98b4a19c2573c63325c12b963228e7295c70cf4570c23f0b8244ba564c04d2501150e11183a90a8615d20a9c15305823c2a54ac1d914eb1b7412e4915a03207fa39fc54f25fd1c5e174835d220d119e23383ff0e2e1cfc0bf8b528e7f0ffc5ae471788ce05d40b98bd088cf119c05a871715e205dc57d471788ce02d41ff8ae488cf2b6c1ff8acb02ee2b4a1ffc0bd016e2b241ff8af688cb016c02c87890ab10ffe05b846515d6148428d903515ce00ec2ca83eb08ce450c01d852115d6146c81a80b715ce1194233804b15ea0ba43e98aff0a4a016c05986190c062be41ff873f15d2087c9a6808115da04ac38b8ae08e7f0ba41a78525227a1d2c380873f22120da416284291d7e2b821ffcaeb016e0ffc48a87a315e1245657587d316e5119e05b8af505d22bac3e98aff0a4a06ac30586170a361474571891500d60ec457c846708822a5429d8ae9050220ac0cf4915816e2b8c1748aeb0fa62bfc292851b0a3a245457c911108822a5429d935715d1245605b8ae305d2149457580b30a3614749ab8ae90a76245479e82f115d9119657580b70c16185c1ab83a507c22bec53a846509ea3d6c2f28b0094eb02dc57582e90fa62bfc290851b206a2b9c29283a507c22bec57e914b15f2136457c82e914ea10a40bd8ae094eb146c53a84fb1d8d1f4e1d987d29d430d3c1bb4c1f87223c62609c3951e312fbe28d8521170240d44484beba30e1ad25f4d34d17811aee06d86ba97cb146c28e8be497cf08bc78d4be5a67215d25efc34317692cae093811916552f06024804717112ec60928bb4973b3dc48204af7818a2bda5c8c51b0a3a4d7a5c3c22f1d6d0b8e171910a96e7182c301866296ab045c97547d38a3614742f187d286e3103c21a42e986e20ba2597cc1f264e3022594cb2f16aa10f421f8b2896ab2fd42218b2a967f012c07484ee964f0e9c8a54b1182161ba43bd847a95e702f47ac4ad58c16185c025804f08cd2b061d8848a8e17179484b42e985d22faa1abc51d0a3e4c12174c2e9162205f45e042ef9ed244aa174c2e906ae2ec407a821704262e749b58b7285d30bbc1ab8bb102420ba459380d915e62b5459f80f90e162b0259fc3571762146c29082c5058e2dcc5e0826d03e92bce1748b2701b201141778be706ae2ec409080f5006a146c29080c1158203e416282c716e64dac88581f5173a2fbc5bd8b90958301141ab8bb1024200d436d8f1916f60bc49aa8b8685d30d5c5d88b550db60ba45b9825d17ca2cfa277c5210a3e00ec97a42e985de2f9c2778ac106ae2ec40908af316aa1b6c07a86190c062f7c16282e901f2036c7f48b3e97bf0d5c07a936b173a010c5d88121006a146c290910b03ea2fbc5c8c25117212d56177870b006a0bbc5f38ac106ae2ec40908f1900862bca560c38d073a0e449b68be885df0d5c5d8812101ea18643018bdf167e036c17782c505d603e49b586d5173a3dbc9428af285df2bcc5608b5517be2cfc06d83571762048417780f917e31b547b78bed816e4102560c35717622fb45609357170d2fb65f68b7317be2cfc06d83571762048417780f90db61b145ce936115aa094c04e4bed97be2cfc06d83571762048417780f90db61b1407a851b0a424dac0fa8b9d04a2027456a826d1781027604280bf01390bbe5ef8b3f06ae2ec45f6812101ea00d430586170c32184428d85210c060b1c5b98bc1007e4dac8858c1303ea0bbc1368b9d17de09445c38ad5017e011c89586c30d724dbc7c44bdf97be41bc5aa4bdf86ae2ec41a18bdf173a0a045608b8697db146c28e82070436085c5f78b9d0bc60ecc2ba4be59fd22f0237fc275067d0d5e5e08fe917ca0d5c59f80db0dfe1b5c2ca80f90246045c5f48b2722860ec48a583ea97cb0d5c7b48b3f17ca2b545f88b9d04562fb45aa8137058a0c2a5f8c0bf20a244aa5f6cb3f17ca2b5437f83571ed244b41289051173a08ac06982a90bca2fc25f2cb3f01b6418437f83570dae4d845aa811f01f20b145d98b7317ca2fb41088215173a44745f74be58dfe016c5f2865b17de4dbc9b886e70d9e4d8a5f2c0cd00762fa49a7935b07262fbc0978be5045e3a82830c047269a2e1a5f6c6ff167e036c1ab86d716aa047c07c82c517822fb45ce822b223a1e8c2f2934697db2d5408f8b3f006a030c35c86cd26c5) (ReplayFast.packedGroup 6 0x1a64343403f897e1a3a01ec2ad1ef100ee317853680631f943cb92c8802b04f401e8031007e010401d82c5002a094456f8fdf065601b407b892d123621f476d85c70b460ad43f287e30fd21d943cb8f7b0d620cdc90582e5114a0a3c17d90050f9617541a582f305ea155c1f981191fad03de01d801506562b7c318813d0c4614d407b91c710ed03de09e806f91ca19ea036cae3002b01b401d813d002a189c311806f15fa2bfc15c88a925e601ce17d807080df00ec318806f00e64a8c8eb85c70b921ecc45488c915c2245c48986990ac618e474588830916197200ac06d01ee0aac01d82b9002a055c17b92a3084621da17bc06d01ee0aac01d82b9002a00ec01e803f00e20bec8974157855600ec15c80150b8e172417b82b910ee055c43842f78b8e0aac01d82b9002a04f498085fd082214140ab82f711b114162e485c70076248c211c69925f10bde0ab929d11dd055e30786310d3216e42b18fe90fb9005600a813d10fa4a8c98085c70b9223744968e8b125103de0368015007618c409e927b17e60cec43e82370b0e4a8c15a889d0b924c04208892911ba3fdc4794071852a3d0c76d40198226068200ac0151cba1f3c71c85b300763c8c86b86930ce212e4481801900e20ae474581fe80e3106431d863124f648642ca84a68033499c2bf8f2321ae005472e87cf1c721a4c48185b30ce21f5c3cb80f70faa3dec01d80710d2600ec00c81f90e5e495c0ff4071827a0aac15c8f77081e217200cc03b027a4bcc17d82f724ae21b442e8853087e3eda00ac0710b6600ec318801500323c8c86b867110c623bc475866d0572147431c861d1d16108a038ce5d0fae1e5c07b85b3027a49b403888d121ae19c448b8e8b122503de01d8631007e010430a88c280e304f493684111cba1f6c35887cf0efa1f547bd87690b6600ec16280310f7e4aac43a86710b020aac24b92f305f60d141a38293052243fc21a843106c2049c0ab804522f101b601d8631027a01b440b862321ae2164408807120662004407926d26120e243ff4071807601b440b813d0c46159492b87f280db00ec09e866f15ce2bfc40487f30a26189c15a806d1066204476d87e30fc23ddc8ed840f1002398c3ff406d80762bfc3f98071027a2b9c4048627258212d4402403b827a20e4289862700da14143ba803b0fde205c15684b3100210448ed91b10fc207e476d8f01228501c6259880080771dd4036883900de01c4185911d1db61f943f187e10eca1c6c7bd884d0b46171c09e86270a2600ec01f8041055a0bf448584690596109c07b8d650a4e314c2a980bf22611dd6036813d1072189c2d5879f0faa1f3c7bd8e390eea3b6c09e8847055a475c9558ffd120623ba3bac5cb15be1fbc485903303f2450a282c06d027a20e4037803d008201c4282882115be1fdc3f783630eea225c67248218a0a20842828839027a01bc01e804100e20d8c3ba8ce51082211c44bc2c7061636da420c13d0a0a239477e4821904223dc45047f795be1fda2bac5c70ba5141603688970aea01b44198839108224b431c813d1db61f943f187651ef6242c0fc85490a0a2292420c841027a01bc038830b05fa36fc32a8dc4908318b42ba863900de01c4039830b1be2198c34d9019091515d603688331072148c03880730aea21044078ae3125121060368841112f1fbc426cae31099210644b806d106604f441c8627007a2104496887d0b46154415785fd0e521d1c293842719dd21062e4806d107201bc01d803f00e20c2c4208551102208fc2e088b104e9225e0368833107201bc038830d061622b444b913c915b24b444bc55110830bf46e1483395be205c416c5b915e101b6036883903ae04f4313851300de00f401f804100e20c2c17e871f199a109c6b2481d8d0613dc34f406d84a220e40368071105a213440e82a9108e0a544108847027a01b4020807306c6366434d883308160fc46ca481d905a213431686990b721a1c038889710821724951881c912f18e42b18df0905b20e409e862700de01c472e87cf1c72225c423830b0d2640cc4208563203220844168fb715da11b434e8664912f04f431388e51cb920e609e803f0082225c41c8ae70c2a18bc29b88b5109a211c2a787ef0c46171c7714897912e22b4404906f11ee2b8c48d48f7a11223963e78e391db522b609e862b007e0104573862f0a6e158445a8859101e2ba440b4897915a225c57391cb1151225e4f687b51caa39cc456891b0c5a21b444b88f70d363c5a44bc8ad123627b43da8e551ce621b444b815111c9225e4f687b51dee04f420892b5112d27b645688c9112e22b4464891b15c204f4037806d00e201cc2da89ed15e212cc7a2841116aa12d447b4b55897a396495a4ae18b4216e444b89ed84a201b401d804100e20aa448b85c7052a17541f888f70d3636641e78c50919300fc0208ae70c5e14dc454854f117922b601f80411cbe1f5c3cb88ad119222b48e58916915b010430a88ac919318bc461c5370ac2153c78888bd8b8e3bb245ac03f00823f722adc6270ab522b62d98e5f0c4a1f543388f7b1226242c0fc872e9153010448d86151259216601f804120de185429c85bf10211fee0228b54827b04f401f8041116a185431788c30a6e14e42a785bf0ff6209e2e38eed06673b8476d413d915a04f41998ae10d36)) (q (ReplayFast.packedGroup 6 0x251c5f5897725d208cc8ee4f178d362f849718963056a24e47e2921512ed19ee76d87e90d621f8472a87e31ef6171c4bf867b128e3c9449c8f171dce0bf480e8e83068e08f408c86e50b0a258a792c96312fe3c944c585c706762554439897709663722792c5c71da2258a33dc97f1db61f843568f25131619ec4b14f258b8e202c4b18cef12ee21cc4aa4f1d8fc21ab480989629e2f12fc34987e11caa3c5c7cb887112ee262c09f84b324f93c5e25f86930fc23bdc71f8954984320b461084b512fd30866108977097a39644b187c512a935961e38d649e23188c4b14f0589a23172781d18f1db538ce1b18e3320550f2e2e38237052a4174387905b0f660f2a77ac2b523ae415c3e7867680fb18ac157930080eb01f403a4ef3845208bc17547d98b621f6471f4eef855e3de2775c4bf09822a92773c6911cae3e5a771c2d903dd3b3e129912c9d5704741c9844108f53a9e2d3879707961e9a588c11d16213a862598fd89d3316042bf92908d8f422c1e786c69d2303740a14e778a3618bc30e4e659c6212f47dd4e4f8b7e41ca724c035023e030c3554e47826a4572599c0b524511a5e11282e68b0b38c477c84bd082212442c085850d2e11a43f047dd8c5a158c59990e5245a1f7432e83b102761f0a721c5fb062538c625e8fce9c03010425b470f846e171c14a870f04b137ce0b881a09bdf10141f34b039d024542513c0930151249e12280a51243051c71d4549845a087c2a449118766102a47ec5411d2d1ace31481d70d664cdc93c871891d316dc2b585ea91ab089c18547278e4e1a4245dc69b144d226e25a882c907f16ec34e8e770ae6220a415c295006600dc12a480d8c4e42da3f6d2b707c91d5e07291e886e315ac89442cd8fda0dc447482cd124e33bc0ff84b3006e1d5c41f9083210a16e44068921046e22a42e3870e8eaf1d5c3f6837111d20b344938cef03fe12cc1ec880d0edb170434647578fda0dc447482cd124e33bc0ff833b067a20fc40683d9846e0abc01980371ce61cac389905704b50dc644d8371107e00cc01c83b90eda0f643ab87691056235431588ba91ab488c45d482b882222ea3b6c2cd124e16b42da8911101a2c0c25a88bb11fa10d62088b5486e30b34493803300720cec44d8371122220ec25a88fd086a0f4c1f88041124110d6166892706760dc448888bb082220ec25a88fd11361d543be92b486e3226c01980370eda22ea166c0330072226c2d882cd105623a2166c8bb0786226c2d88033006e00e401a86230ce61f5c3ea87650eb21c4c3b4871b0a560f4c1ec843506e224441f685890bf6235412d82cd099a203441f83e322be3f7a445c6230822488c3b58759006600e42d8902690570ee433b8ee707b1027605f820b1116027200ac0151055373600a934a829b00540a64dbf802a4cba6dac0151e99365600a8f1c8ae700542b94d65802a49220d9c0150365353600a8dcc8c9300543244cef802a4982666c0151ffd317600a90ea98a700547794c1f802a487a5f9c015249d2fae00a90e897cb00548e94b9d802a3bd2203c015080d2bfe00a8f50829f00540a74afd802a4082578c0151e792bb600a8e4e812f005404b483d802a20f20aac01502a9129600a84a493bb00544ee4ae9802a3fe2573c0151f092b8e00a8f8695c300547924adf802a3e2255fc0151eb92a5600a8eee93db00547b147af802a1eba496c0151c6124a600a8f049247005477547bb802a1eea48dc0151d4d245e00a8eaa805f00540174081802a0202489cc4f1b3e0f3c6cb47bd8a2618a415687bc837306e46da48f7838a099c81a8ff50b6e46ca479c01507623cb22eec0490bb923be19b931c8a9b134c2a648eb87662f92472c5ab25f92376313921c8edb16b43b648d98c463a42006c117001923461c78ea081330f1404c48c989a2391a03cc07926310d6e20d835a918718c47e948b58c6242e2173c63105cd14be318852e9163188c95548ad8c623a622afc5b70abd22a62d490d4914b35346c948a18d3a3e0244bc4bd1c91141600a83b5045a3d8a07cd1b909b63dc2006c0d901f100161e78e430d86027c002800d0a090d561aa91628bbb031460f4091819a480c7b682a90122177243ec3cf100921de08b80d9088620cc88f48718d5a39541578e65210d21b61e183e48d1b18b434648638c7a48b242ec59107c921662de908290a73ea432a8f408ebb1f1486687ca8a67005474b86390ac61d7487a8eb30c6214ca426c1c115290bae31882ea888b0054222484788863d62420c03317d520e605b8b9c90671b3c3a791a690430d3c1c78368902f089c16e90e7213920461cb8039018a049435a480f806602d435543dd87ba1772404c3411f45153600a863d071215341f5928704063c147c2811108d51c2e1d8870a900b02f43b04801872e0e7c70047ff806a00cc61542ed806e40b215ec631057a0bb221bc11d021502661258098885f10dc2f9842e8fef1cb47958ef90fb6125c3f9c57b0ced1fbe00a80811e7a08b432f47c3802a034c04b8f3d0cbd1dd60b78163033d155e8fa90f523e1154e2db856b20e514de00a804b1f0502be05d80ae8a6b37cc62e83cf1bdd149e3118abf23c9141601c83cf072e3eaa195c16b1b4d0bde73981d71c8a1f0a0abc629201104f6316869b1d9d03de7ab81b080db0cd4020c5b90c5a) (ReplayFast.packedGroup 6 0x3b8676d8ee10ae9287e28f851d0b2a287a698ca45098228ea692cd251a610a7614e829b010142d68ce8c25039a0a1a69bc1250232341a692cd250b9e34da845c11f19b141de4d585511359393e1e2918a83d307a4727506f81a244e282dd0b50ba9414e2d185a90cf5199e33380a8a09b18b4343453983c614e2821c0bb018e324a81fce11079e31ca3ccc3ad1f92497c8b6862f0f3132fe08f8119197d380e1cd83951c0540b633d8551131d406e09d848a9fef0ec47ad4d7d816e02f46144cc58bba45c46be8cc49a3f180c30c861715bd346668f8d050b9e3462647cc8f1fed35fe1068d7e9ff318b480d4fe78cbe039417045ff896e37c2161ccb10dde31b20e7c5ff0586073c1434fb980d21fba67ac0cb0fdd319e6288c730b9e319a676ccd519ea173c6764df19be23872709c62d1c0b0cec3ab4df19b4e173c7144d738c3a197c1678df09ac735cc6b18cea9bfb032c5134d579aae350a6d9c3b108151b1e3638ff8811f023c0544d9b893a12da079c6190c2e03ca31bc0e10c6d364e0a584b698f7011463d4d7d8bba35f48b84d8b875a47ca625c0390066312a6bac391073e366a6b0c13110211b1e1a186c71ac236ea6b4cd251ff220e464848a5914a36c26adcd5b1aa9358626d85dc98bf317c6b48d61042a362a6adc8a51aea36ea6aacd5b1aa93016602932c98ab087c62a4cbb8b1a165c13c4cb98b1a165c13b4c878b223f9a622ccbb197109be6228af7190d098613782609afb0e6c1ca8dfc99a3047c0928cd09aeb35d46c94cd7823e049466b4d758b9e35d26b1c2c71b7533e60c1826b0309310e2d285a9258d0996829822504ca3ee430e4c2f806a00e40198c2e81fb03f483b8d62988331046214cc59c260e3c7024c7b809231ea65cccf91972046c6624d75868636ca62fcd691af9312e62f8c4a9883030c6204c439882031c05f8c4296c32d8499e867a9acf359c109821b1ae903ce07989228f33147c3cc4d5b9a82173c6ad4c79808a31e2400c3e707170fa41e0838a8bbb03140d886f70df21ae42ee8800991f030c6474ff79fee323a65dc11f19753fde0638ff69ad3086410882170a8a35a2631c29515ed317e63185cf18bd3b76059840b188135f62a28cda9af33b740fa8d638a4218722a2c2070a8a35e266dc2130436358a668ccd10b9e336a407cd7d101d31e6023804318f13c967928a4e9acf359c10a8dc2a043013410f8080a013036c89f40ff806a03fa802c083237133e6090811f022e33e2009c013015140069998b329a7f34fc71083951c2934fe1cf83911c313216112822b05c931366be86d49883310405e80c51899310662080c11a7d309649483ea9847309464280c10176308a642cc43016a3212612c0bd018a02dc6124fff9b121b3265dc125023232ea7fccda309b6367a647d043207e323a797c5c71e5e4b227fbc0b919093fa602783a301013f7662a8e971d353f5e097811298eb013463a4c7b808631ea5f0c25317c131d657e802f038a3a6a609c049182530b661686ef18e92046074811281470a5405147438dae204235dc5bf06cb18bc7444009823e41ac35d86db00121d0c1b24fd39b121b0a7e7c045006a1aac370936709153eee2e5869e8b1f163c334869f0caa17aa7dbc39722d53eae8de86d311a1371e06086ab1afb3dbc8a842d78c620b5c30e4d7b84ce480a6bccd7b1af208641058d7c9af335ec6bc820f1b1535ee106821b042e35ea410d091104136f60988d4c9b13086c91f49b9888244944dc837c8d8f36246de85cf1b8d003e2088e6480171094214800b001e1b1a7d1c3cf19413e5e70e8c6d079e3832002c39700093e261d5840a8f5311fc3d44f87846e16cc98183109f0b169c3cb875907a24b642e847dd8c721f72783c6251e0d3e0e09b80d108893e0611f851b0b7e167a7b8c4bf0d253d8e112826505513d768de86d306f111de09384769eaf14c43dc83550c39097e1d785311d66451c12f4f5181b244527a6c44101b241a279ec139091534ee23786a9097e38d2663c4c10f8931560e68204989316343424c31986234ec4ba4c31897a12fc4b54c2b989230c40628c2a9893030405e8cc6986b30d462a82c718913cb6538826912bd3c962a88a509e3b01341118080821b189c08691fc9e2f38d47874f118b8e49d276ec1c903e9392e15782f69a7713044b64d3388060ff40404c5d8b22308602783ea97d72fac25e84bf137d2fae4e384c113812f86292867a931710fc58849899a4e34cc2e78d3a930f171c895497f8c7225da217c35d085d25de2b092de92c718a415785ad0f960d8c3c990cb1c8a16241884955805600b416149478b6a4ba22aec5250736157249cc2ad132523662bd8edc8cf723644a383410cf5236649c897f11b2258c4aa84351d1a25da49cc8d912c61a6c25492e312ee24e44b7c411055e18ac2fe480b8c46159236ec6250ac919ee33d898917c224e45f5898b26b215944a38be11272202c36e897718ba12e478e86928dbb0ab417e88b112de1f8c38d8f7b0596413c485901d038208240edc1db0dba41e24b7c6931e0213044c38e8b12dd2fae33d8c2113112f868018947184223664c58f110ac919ee33d898b1db61f84356908912722f844a39263200225dc09f88d912c52f867888e4a8cf719ec76d87e30fca171c4aa85a712aa1a6c5f0880b1e2e))) (q (q (ReplayFast.packedGroup 6 0x35121ecc86710060f644184a9b9bfa060a4c4c5cb00ee20cc19e863b0c5a120c3ff884d0f83134c1f387c10b2205ac978484d9c5a033c7dc89fa86273bdc72a831313d228348fe89f6906721340b3816b02c61ffc419484d8ffe1f040bb81730ffe1f040b7883384de115c2e584390d3e0c72253c419094d1ffe2e580770762425a3e1c63b090a1f0a073ccaf0dde31aa03bc5cb01ce01dc341869e8f33012c0888abe80ef039c03b8799165e0ec42e58f5b02ee1ffc0b58439168e2b745b18c1b16611ffe03b859508a62c9c1f5479981ce05ac2e580e700ee322c1da932b1e3a146c7f8865b02fa05fc5dc8b9316fa2d1c58c9331109901de073817700ed1d7e1c88f5c8cfb022c07c40778cfa044422b8453089e012c03b864f0c76312c85a861c8d830d3c1c7837a8cfb039c2c7c16b15350b7e26d81b0839b24a41f1407781ce05dc03b40a38f6220cc3734077989e18ec07385cb0b1e113c22984570146355c6d98077189611ac3168d728147172c24180e701463d6c2c78457189e05f421c8db30166073416f446ba0a212da16fc46b05be31446ce8d990cfa324a235cc731c32384433e8cb685bf30bc701821905be11ac08f8c3719ce31dc33ec8d1010641c2235c0070d723a5435586cd0e9202b44688ca285bf001c6748c65194a047c40741cd88ae114c625844f0c76497c6c5862f1cee197c167846b039a1e62051cc4f0b1e114c668845701ce05f4241843902fe34fc676811f006a319c62080a30cfa0b7c6d08d9d09b601240d891710de615548b9467d9c42386481f84db06da06c41a686f30e92456a16fc2190b9e385416f86c3052a44b46fa81971311028e69f8ced023e319c620867d0146368426d86c08cfb388470c84db0ebd028e10c85cf1c2a0124051458f81ce05ac0738c4f02fa121424184390b1e33f42e58d571eb619f46908cc30f621b9c3678edd2082320a33ecc47017e1ffc6658d5f0f62045c10c86e71f9e304c1cd8d5322be35422c7cc4f0b96120c2c78f5b0cf9163e073858f02fe319a33ec4390cfa30a260dcc7d183530a661e8c3f01ba445437386cf17da30a233ec4390cfa320460d8d26990310e463e829515ee320263ec0dd222a1b8c7b48295225919f6682829515ee31f22c7cd57087226242c78d190232037408586e31ed219f4896458f9a32046457980dd02160fc42c74c7b81ba4452631cf6107d1317e73084b6989f039c3418fba983f02143724c1b980e324a002c0c1000903e606280f8980b047c59947dd8b721f721e5c5a7079514ce0268532839f30140e74955842e336a489c20923590dc634e83708e17089c771456f8a021c2a0f4c56f03d10d6e1e0835a908316b487e47c387621f0a402c4d321591d8605e88408d8f19ac60f467d852a36820e4c3e904620f9c027814e81cf039c32c865b039237c22ffc5cb233107262e583b11eb60722235c4d30342115c1f541c981ce196436340e781ce05cc0e4926488ab0b1c81841c981ce05e422a80e702e6072432a85ff1aaa32cc2358d688bff039c0bc865508a611540738173039231146478d551a4a335c235c3431b86173c6dd44558b963fdc073c45502de313c60c81c901ce19f462789551aba31042ff84550c760ed44898d37100a11ac98a81b10dea3da46368d391f2e1d82402c63b0896306c4024c4f9f7619f631d867d08aa3124627467d8cfa115432a89550c7644643348e049893180c6244c4f8cd2384a402c64f1009255622a81c90b960ec48cc8db300ca134c0d080e1157e2552625c59907d5255622c85cb1d7e0cec34f89139d7e113c31882d518361872402c64305aa1d5a3e0c4d307d2115c0d0445588aa1b1e6588da718c631b22c7cf53100911560e486c708aa151626983e908ae06a222ac5450d8e134c32a90190b96072421c83e9089a11548af869f07d2013c2c7864b03222b7c1ba88530f823f646bc831f12aa244c66c49558b9e0a5481c895707e2260218fcd63063d1f060a783e68d8f15142e5906e83d707ac19f446b9f92457c23545458392060a18fcceb2062345a0d2c19f08a606920e4c15d03910c766368cf119620c7468e41c98392499218ecb030f610a162c98286839305740e4423187d2073c14241c982c618ec32581c8839f16541f341c982ce073c32a80d5090a120c118858f032e31140cd8c8f0b9607242268fc91aaa172c679831d0a8a317a18ecc4b18f61b1c66241c9863a066c94c8015010218740e48cf312a909be26983e88463073c32a8d5a839b19b418f41c980d205140a38015005e18740e681c90461073e31f864b19220ec42e5840b00ca09bc22681ce84df0ec42698c91032e195480c863f189e11ac7e4919d0762172c20580b31eb619540cb869f0d023d0464a82871d2e1f0414a834304de390433d4c918762172c6cf4c4f8b9636940cb83b10872102c0668d41189e340c6488cd322a23a047a841cf8d3e19a418e8145002a33cc0e7861c9b4b0ec46cfc65520324a842054cd9989e340c6488cd323063d4c3d84c959a0e325466c8dc31b7221dc6e04d8781163a4243bc39510ed35d67ec869e99e70cec34f46c19aea1b0266bcd871922334c6cf8da50086410401a8ffe99a3387c7158da898e332d43778c7098d3386c63483cf1c1132ce6688cd698df33cc6378cb3023e40027a7d0471e9d) (ReplayFast.packedGroup 6 0x69607381a50b2a072626784a6834b039c03b851d0d3e42cc1f785c909a6307476892d481cf039c96981a481cf069407384850906133c8cd863b0e721ed20d2c1c9066a07240d280e7051e0cb40f4827b14f626dc31282fd1ebd07a60e481a5065a07a448788e3054620da0f4c483090a039c0d281e9054a093c74581ea849f120c24280e703d20a940e481a5065a11b4208824f0c46404c3ea8769085a0d7430a8e8b08aa19ec819898088ab188c2d982a30ce2274a151c2ad1161093e20880e703920694196828f13ae0bf489883450afe11a439a41e9834a01dc0e48a79157a188c551841101ce0a3c34f90131f8615e43ed84b9055a1ac44ea83490c6206ac1a086fc8393134c12781c9105a05ac0738177090a18ec241862d0d320a8c0d041c9834a093c073848509060724459827b13ee29ec152896125f6172422a8a768393039c12781c90bca07a42a2c04f07d107a6073824f034a120c2428455054a07a440581a509061214073824f054a11540f489850e462aea0f4ca1d03fe07a44a24455890a18ec241854910c61f020e4c0e7049e069474581c9121e1e3475e88fe839302ac242863b09060a9419f86310f860722127c077034a29e450d80e7051e093c19d833d13aa260c11b8e730e563cac38987e91d6a3c042c18ab4849f2a8c22a8abc84630edc24841a5846218ec24280e70b1e0cb47cd833102920694067816f0ed609348da855309a643b492f857306b6093c32f85e50a89093e12686050c0e0ca41279133005d06961188149068206923b5c3410461163e11883350b1d1ce61a082f68b1f08c419880e70d3e08c41a0863b090605247858607109a0692272c3b90f5508c6073823109ca121431d84830c5a1a642c782a380960a8a2c7c23109ca20b40bb858e85470a8c3f744e58462039c242848309ca1ce43b587f385421f0615180808ed71e34457830f11951ce6241848501ce08c427282a1054602043c68ef511ea10d445344e58c76133c8cd82a509c90c7e7228e84854b0a94153808084631dac969876b067a1f0432a80e7051e01dc11881ab0e724422118c31f0ed61f0434086830caa18ec3348e130c5a039c03b901921663c043f08e5509a618ec2419097153608c409f8fe0863f1dac3e086830cb201dc18f833b133e134c17e8dc08f831dac073863b090618b419e884d212e1f023b5c69f01ce121431d848300ee1dac54389fd118e0c3c53884cf0f691dae073876b0906133c8cd84850c761ed614e84e58832139419f476b80ee1dac558880b14251dae26984bd096e389a37ed1e30f86318a272cd65094d11ae33b88d90ce9101631289b683d72a944ba8aa103d3188c5b840e79da6039a086cfa51e3d039e073810d105a1a642dc816b02ee11aa086c0e7021a4a740f489f71dea29ea0f4c1e91dea07aa187d26f097a39fc72c87e109221ab43f941eb93ea12f474581ff13c63b7c78f41e988da29cc25e84d31c6212dc35787b4821b4a740738485090611b40f5810d148a2a942d886231d1619c4550410d8822043431190130faa1f3c3b48e39085a0d7430a8f011d164a9a086ca55143a243c7458abb0a2a17240868ab70aa616dc2b581e90bd61014040410d8822189c1b185ad021a1bf4216830f25d21daa0f5c46d096e1ffc0f5862320261f543e787691c7213949378f01085a0d7430a8e8b14920d8c55344e59d164a2a0f5c4b70ffe121424188f5149a3a2c2698aaf1e021f9c35784e50b2216dc6f7925f155615cc1b18e0d0bb207aa272c8f508da200c2f485eb0cb20fb420284e5010220cc0f485529067293492f8aab06c620c66cb83431b6d200e32a8f750ae51ffe25e846d1c621abc26987b589c2389c6d18659068637020f5c4d3234907a60f481ea8e6f0c1c040446b890a134c7ba85e9257a15ca17bc4cf2336314a073ced301ce192c32a869f19e619643418d7525a611aa073c07701ce4b4c19e833b00ee0bdc53c89fd14e226ec4b38e730c93395c73f42f780ee0cec19e862d0c76134c3248a13149625ec4e685b51ce60abc17b8f2b15521fa478087368c9318b419e833b0822192450d8a5313aa260c1dc82af0c5616d411b82f71f422ad439bc97f2165192625e8e2702fe10d463845838aae42ca073c0e7096e0fbc2698e271dea0c7a235c07708d629e44fe89670b0626ea235c07708d6286c551896f13a911ae03b846b142625ec4e685839ce63cac3f48f0120320402235c46d097a134c6d18dc1068613843578e3088ab3bd450d831f1e6a0fd63f08e7e863f0c7c50d43ef950e28a455892d10822396424885890b02436218fc4bd14250c4e2d78e4a84cb08dc7d040e788d6398a03bc0770ffe073a03bc4d300ee20cc19e89890caa40643418e630cb219a431d8e130c5a0cec19a87ff051e10e41f48231009e115c226915f05564aec132885318aa414c63c831f0356033c0ae8649040e115407383ef07e60fc42c183490e6a0c4c1fa8c3b022e30ca1facfa3079e31346db8ce504ba35ba073c0e7073e41dc79283f50b060c1461681171a0d160e61786b90d9a02bc63f8c271f6e328222ac3490e6e1cd43cb8e550baa160c2e2905903fd0c7e0d0813f08aa308c6228c7920a630bc18f87b518d231bc83b8c35200232b23dac4db03620c4c37b87350f6a0d146c4857488ab33ec6648d3d08aa)) (q (ReplayFast.packedGroup 6 0x165c7bf801497c70cb40a6806900ce0c2a5bdcc710d3a182c2cb851d0a42180c13590f9050d2d0e174835d18e2195c5bd8b1509aa00e40bf8b4326462c1e615934d11222b340238b0716b6319c5f14b15962a4482615c2e907fe30ac5ad8b591717002c5654b4382fe0ba41ae8b7b007214742908c4121f22e045668047160e2d6c5828c6718ed2c1e28e852121f22b3402382e9007231ca566c2e9159a2e345c5800b160d2b6617480390d6a48dc7b48c01168621f456c4c7d98aa45c263cc2e9181a300c58b800b15b531de0918be298e72c548b84c718a1e05f428784d518df05fc635c2e918220e641748c1118122c640058adc98d3182c30887a51a3d319e174835d220903fe174835d1822441c6048ba91632048c0638b6701fd2ff6653838d05d20d74608910717fa2c647a68b3098cb1a0c25b41a588ce0ba428e851f181a2d145bc8bb7165a0e64109908101ba1b9c0d29125087245845fb4b4f8252049c5a74b9796d22e5a631cb5b023a2c7262ac047008a2c82629c26d0e1531469a68b8096cf08441058b66989f01ac032840a989b0e441bc8fc107f52fd61c7839917e907be76a8f4103de00b41b64c49879e093a623cc8707c91fbe11787ee988b18ec23f900e987f18ec316904d002e198261ec5930bd930ee10d8d7e986f30dc092908a986f35140908cc8986b0ba458b8b45223630323f7c10f061509ae13587a30fde4bb2242c21924a1120e2428483010130ce7be8690985f0e7423d4c2d824632f2614c3a523312a860ac8aa08fbb1a643ee41c39df2070a613c5c71829306e31c85612375043628a810c982b130493a4327848e0c9a5fdc63117f50e061c08567235115a60768358840308042b491de97f7163c33047f7825e42ba18ad26f0fee3934761831497f3153c1b24b8f83da4c3a597c6230c4227e218ace4306292c9e3078660906715ac2a988330cc92a866e6815306823a4c1268aa095bf472c4ba4aa187920f1c564802e9537378c688843f1bd5292620785f8931b0ad496782f2880b188c20249898c7218bc86145f98c5617e24c3c2b51eed248e3d281a090c7218c6a441558c2e182c30c815524a524468eb82fd211d24161ab83ea8bcf16442f349018b320f9a46cc60f0cbd22c6302860d0cbd0f7e1ef83e490c736ac1a18d8e895b35f405a8c88894b1294256485399720b5c138484d842e08646d6483b86a241b2419c22703dd200e2f28f888fff478488b87ef845a198a3e1c3ab23e51f061d78f1c8d031a042ed869e8d1b1a3434f47b581a6178c488476b81b6453491242679af6099c01291b48e73036c8a691228c13361c87190408c0310f41c9847a8a7316fc29c45a18c021824331403180623c3a043c089010e1e9a2aec0cd011d0c9e1018286854b2f44152855d253e1ce43b680410d1a16842c992e50ed620ec33487b5052a052419381850c1e186c16082e12462153c77047b59546294c55a8a79260e4094512473990761db4020876b0f6a08dc39c813f0f82061c04d870e8f832a8c480890514a62ad453c93070ab51ed650689e90ca2286c78889f68ed7260c4ba896118623c444a947399e6e3cac3f48739079634c4787473995224ae455147378a260abc8fc898c8abb0c94152855d0e7220ec328876b00821cdc50289f3141245644f247378e6e27f44c389e28ed7280439b89f48e7320ec3b680410e7212f47188ef90f6a1dac3e2895d0796299a3b5ca2b0ed628f23dace311df212f471f86930fc23954742867b129a1dae31392c08e731ce43b584bf0d261f8c3b487b51f26257c1e58a708f6b25441348a4a8bf30abc2fc476b951628e41e5896a8e732aa452383cb0cf51cde2378ddc8e6b0fc469d46fda65224422f4c5a50b8e4bea152d29f054916ce2d992fa8b1f0c2439b4583a4620b9a2bfc5730cb915766ee8d4709b213446f24549842a1572267c241005d129e6ae8e2509b2389a22ac2191e3111463358f14854b0c9415243ef9c7e3be471842a5854a37746a384dd09b2375c6f283e11ba232646e4819b033a34ac7988d0c854b37746a38127054a2a4c50e8aa50f0a20e464c42a59dea28343288fc313ed093e1638253126107a62ec859e83930ed41d885ea81cf0ba41cd838f17f5005e07380170c76185c2699298802f039c0e48015002e3124288833b0caa196430b863b0a3618443018d7905d210e460b8d67176e2d141cd81e8839305fc0b5817d01ce18ec30b86190c22180c3cc8ade802f072407382e90a36005c0f5c8b311f60d8c44a401781ce07ac1748439002a005c32a8659168a305c5db839b043607a60d2845303d10696174803908ce2cb402282a4802f039c0f58d95002e11440d241eb81ce165430b86190c22180c31d817d02d605fc25b84a708a62b7a0e4c0e70b2a0724073843903d6114c228824f0caa196425b83ef009a2e3c59682f1176d0fbe889846705d200e400a8b2d17ee305c5db8b45071e086c152c11b01ba3e3a127c0e7096e306200bc0e705d2180c21c8015002e1f0c57d8c03168a3eac5fb41eb81ce185c31d8439253200540d28659096e07a460a8b45176e12f4596811b25b62bea0f4cb2702224a1c49141a58c76039c30b929905d2180c2428483096e005c3e18cf515f6300c8a98ada802f039c0d2858d090a17a432d801717f106960d28dcd01cd) (ReplayFast.packedGroup 6 0x9ac58a83a5167e44441ab82090cae1fea1d2c3a5105a313c00a43a58cae059c27483ff074913a6174835d0c16185c308851b0c06089c16c80fc874b2f8c32b84ef09d2179484b838d074a2fa45bc8adb182e2bec10a880e89df0ba401c851d0a420b1487c883d1122444462a83570412127635a86d705d2303458b90a9165909ae60c807f80f2002c0b4807f0cae09ac28886830d3201ec88b83a997360ba428d8ad316de2f845eb426b802601e42ca85210a3e12dc6cd8c2115d901fe1d4807980f2061403c8c19001609ac03f8b5c84d7182c30185e504d6060a03fc0791832195c290818318a60ffc174835d0a36303458b8b45182e0e6421480db18a24c7c45b92e680f31274288858d0c0601e4343865700f6002c020818100263d6c03f80750c323a7203cc49d0016182c30186830cba08bc73a84ef00f214dc0d044ef893a1a0c28885210e1605fc005860b0c0619743e98ba909de08bc58c8e75162a184403c83e10a6e082468f804d05d200e45b38ba50d6a1b5c38b9079166113be1ff8b4d017e2b2a24ec0130ab9109656682e8829b2c14174400b80262dec005910f029a31e4174851b03d613bc06b84251819053661a800b829a004c00590f316be12746329126801705343ba816900151dd60b5814d829a449c0a690f300261a0c2aec55d096d1bfe19687a48abb185c7a3440995ae2b2a0a6cb09029a195c2ae8b7b162a0ba401c932302fe2c1a0a6cc6f161101ee174835d0b1a14841138ff480470ffc5ac80c71699004e30c8023002610245b988eb00f608a40a680e302c60b9a0a6c40916e6008c475822900d21f4c301860b0cc213ec34d80130b2e18642c68ef3029a1dd459f86ff03111dd62048b73004623ac301860b0cc213ec111820709aa119c8888c5506ae08243ba44098026008c30586030812058c607855d02c21f4c65d8ec70d3a1ffa2aec5970f31102600985970812065c9a6828c88131024011801309e615723bacb151715157688883571652069400a44e98b2e16345d986fe8813165c011860b0c0619743e9858d0aba13a40c48c4104ea39d428d851d1f3e10247d8801317c61dd419f455d8046182c301865d1cea146c28e8f9f08121f4c2c680130b2e15740b3827322161dd67bf858e89d3004c01184fb075305ac5ed41a585d2146c44488ab06c6234a009c0230c16148428f86030752004c3308b7311d613ec0348bd102f206940818099005d069647582290349004e1d48023002613cc27d84e9030e0b6c95744e98026008c27d83a9003b05e45e8401380460ea4099860b0a361474301865d1cea08bc7cf8409080e14dc00981a109d2061c16d801c8027182c301865d045e1f4c60781330b2e16340bc827300250ea601183a916e623ac11187d32691004e0668e7500250ea6011860b0a36163428e86030eea060c27d83a88eeb008c30585970c061dd434e84fb030a09ac3ccd34d050d1dd6011860b0a36163428e86030753197473a87d316ca3e7a104cbf505d1008e01186030c161dd4330869d04110b8e65d91e7206d08265b98fef0029008e301860b0eea19845b9869d1fde0b8c30c851b0a42008c17392f711de22d455f4023966a0b8c26a8b530eea2dcc8858b350b2e0b8c301860b0cc21a749958c8b16862dec26a858d0a3a14840bd8ebf020e119c01180d7015240dc5c8913707522f045c58b49163e2f140d886f30dc22c84892820916ed1dd65bd84d50a3a14845928c0f16d21dd40b28c230a0e143c32b90f916d622445d28b4a8eeb0b8c5928c0f16d2135428e8521030e2c7432b84eb16a6040c87c879916561dd23ccc7990c6d1dd6448846718aa1dd4594804f157d2c765b48b25181e135428e85210a1a43e45b58b2b18aa2d84233860b0c0619745bd82e90072147428f8f190eea1ddc21c916122e22d6c58e8eab16ad2d4e75f8b2b16a52c865c4912517192c7e58f820916412d4e174835d16a64cfc5698c9716792da65928b7b09aa1474290817b0a0e143c32b90f917de2e945b48b6b899218da5b4c46716972cac5c54b49969208245a54b6196fa08245c94b3796a6049c5e64b2585c61354592800b96f60ba45e68bc915a6002c5874b25962a2dec26a851d0a422cdc59a8b3f08ce43e45f78c5502d22e2a212c425162d1fee23382e906ba2f5c5878b6f164a337c10a87fa966b0b8c26a8b08960b2d6c582911b16692cde32b850f02d2135432b82e9268a3042584c2e9179a2c3c88d8b3c959b2e8459b8b0885c72b340b182e2834b3afc0d24b4f82062afa56ccb9716d208445b5477596f60ba401c8ad885c731c4566877516e605f428382e30d3a322c0d280e10992044a3bacb4f159a31c45bd84d50cae303c16d817d1d7e2d845d882810ee92ec65958467112231545c54b2b9656318a5c5c2e9007245c45ae4b6185b63afc2338c0f16f60ba401c835d0b2e146c2c6851d0a4209d45b08b2b1c2e43e41038c7c969f05e45664b43969e2ec45ad4acd89aa30045c58b4316e631045bd8c2b162a4d54566804718e62dec174803922e12e2e5bd82e916b62d645c58b0495eb01240218af498e708341048b6a9883146c290910b066e4bda56cd23715b22d6a600cc710d3a2d0c5b9860b0c0609ac9aa934896f70ba41cb839918012d0e17d8b430a0e12e45bd818318820a3c7a186929883))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e011807980122f42011c009000a01e42cb86190c06057c0b8817500f601fc758884b1b7e008c0aa809d008227ec10f828c813b001427c84b680ff001427c80090b1a180c32c868700fd01ee002817502e2165c30c851b0b1a148413b80171d6207d403d407980122f4403c8b730c06182c3308009000a18640b881751d62212c8f380090c3201e400281711d6205d45b9910b00f71864758884b05d20d745cd8b0f16de2b4c99f824f175d01e60048bd1000a0024301807909fe057c0b8817500f608ac0118155096e144402089fa80f7001403c81750012195c2cb858d04ee01ec1d44079800a00242c686030d0e01e40af817102ea01fe0118155096d01e600284d502e205d46354009800a002409c800b00f2140c56040798012002c002817302ba05bc50f80238c16184404e4015836e3cf2004c005001205cc00a816f0027182c2ca85970a4238ec07989dd03262412004c00502de0024009800502ee0ba41ae93230a3605cc6068c1718062b6c58b931f079e10a451840138012180c30580130cc200142f0822d019e01fc01180790d3d02760c98d1e802700140b78009000a180c32b80cf0c1604dc2bf87a3045a27ec0ae833718d10026002816f0012001430586030cc616342f584e902ee004c2cb827505d205746068ba3180644645a28b1715b64cec05f8c51102610a48044079836e0012004c00502de01e4004861918820baa03fc177000901e60048005221605dc0b780130b2e163413a82e917462edc5bc8c0315b6312458b401382e60012004cb7b000a14742908db50cae329c5f48009058a0b6c16c90f901fd00261178657000a36d42cb858d176605bc0b9817704ea4bc419f86ff17f900160028013001215bc0e78004803b13d462f40178cb22f6a004c0050026002432c903680272f6c004c01d0a3a147c002800b1432005c57a9323001205e400986590caa15bc073816305d22d746018bb71ace2b6c5a28125079e1d8200ec0090a3a147c002800b1432005c57a932305d200e400986590caa0074734909500462d745bc8c37182e0ffc7dd85488047144441682a8803b005c00980050ade195432c80090a3a147c0058a1915ea4c8c26a82e900720d745ae8c03186e359c2ee40178012001400986591f4d004e60c800982fa0022005c47f002d0026002800909ea005c0bf816b076213d400e40098012004c30586030016197c00284f7002e1a0c2ca86170d3e05ac03f802302fe05ac03c407f8c324dac1758597065229f203cd3110c1618440ce8d1e804712bc25b40138b1a002c2f580050c16180c004881d0cbd002e00480050caa004c0b5800a8027146c2c6851d26d608a42f6931a8017002400286550a3a147c005801714322bd4009401d8c16184424593110262347a009c2e916c630245be8b19168e2ee4109874304b9002e002865509ce05fc1748b63181230745808add072e0f3c1fb400982d6001400484f50762005c80d4009800a196c27486590a3a147c004801714322fa40bf934d11220ba401c8b6318122c645a38add023e3eda004c00508fe139c50f400580122f4400581650009002e0058b73003a0024009910f0fa640da009c00b00122dcc30c8eb122160014301860b0cc205a41714009803a00140058b73002605ac004910e803b001400982e90a3607ac00a40058026002c5b980050013147428d8008800b00145e8801d000a443c0058b4303110076002910f02f230d2004d3390df9001600e800b16e6180c305866123ce002c0028009003a05ec5b986030c1619842f08fef169e212a00ec009001640da004c17d000b002c5b986030c161984002800907b60602004c00b206e002c5b986030c1619848f386030c16002c3308b730bc20a3c30c8eb122162ffc2a780130a22449c28d851d13a2274c4db89d513ae189c77240058016180c30586610d06001499c800b0c06182c33080130d3d0016301860b001619843418b73002605fc620807900162d0c174802315b20024204801d16b2319c002401d85d20d7400e8b13168201fc56783cf04ba2e7c36d86c51d9d0026005814d084a008c5bd82e906ba2ce41a18b0b176a2b3c214800880f3178434f401d95b22dec174835d16262d04004842917be4cd2005c00b003a058c5e8800b02ca007604e801d030e027403c800b181e04cc16d8ebf020e444406b835717d203f432b82091656119c6068b79182e2cb45fb82ed0dce449207ec09d1831007604e801d00150276005807902fa05ec6078cbb013a195c07e409d801601e40bd8c0f02fa182c301865d0fa64d3404e40fd875208ac2f291e0813b0ba401c8bcd167a2cdc5698b6f17362e141cc8253008e027203cc00b00f2058c5e8800b02ca01e6005807901fa443c0c382db1d7e2cac0c4c2e916ba300c5a28e9f15b503f600580fd02fa449a07ec01300f203f400582e90a3607ac5a78b5281fb05f4005407980f203f45ae407996f6002c607801305d200e428d83ff00f2195c07e910f181a2de460b8127042a149447c917081fb05ec005407f96ee13745ba4079801605ec60c400b80fe2d74135807f00f2002c58a8013074a062403f8b15001601e413583ff0cae0ba401c835d0c16185c308851b0a3a14843018b3f22220d5c5f4820909de089c07e9035058a43e45c0849c89df004c005807900fe) (ReplayFast.packedGroup 6 0x18b43148a310aae0cf47508041145a28d42e3861995f23eba2abc94d0aae39cc3228a328bc3178425a862d0d3620b47ec863513de24fc8e589928bc311dc4f484bf0d261f8c3f087e70ede1abc2f0833b13c611bc7668375008227bc2e388c913ce3ebc26f8603876e17ae1f683e48bc31dbc25f89931272278c207846f0c563b343de8fed06ea27ac7de81fe8b3304fc0074477899e290c1bf869b08ee16622eec335027916662678a4306fe166444d8a408b3327942678a4306fe171c25a868b2546253a2cac2fd0c4a44c41a285770f1d133e23b89e5099e159223bd1ed06ff11dc51d837f240a2792267c623145511de51d84cf08ed15fe1f69144899f4bbc2678a43134a253c72f87d51ef6242c0fc8808899f28ec79d847793ca0dfe5158ef5148618b4267894f06fe26942c28476899f4a8c13485c914821f7451f437f9dea290c316837f08ef3a8451c437f9dea290c19c804114823b6c3f08ef70cd212f496084110c4e124451e83b71f01091678f90b282ab0aec0aa41f5848a133a06ac0d5014a139c0fa81a302a649020fac4b101aa029423f81f50b8e01bc30585ed22563bd44f941f58c0617740fa43578c46188453f40d585b6121c06a84890fe50bd662d8c0519c5035634e82db09ea12242f785730cb63d540bf80d4834705241a081a282bb1074101815c85b7029414dc69d0afd06ee0ff8b2f0ce1029625884b50b2a17840528ab1096212d452685a70b8e285453982b51db60f2c3f287e30fc225f43cb8f7b047e06ec54684b1096a29342d385c70a9a2abc14d84fb23ee0dd48af90390a9e154435d8aaa853717ac3d482fb07da0bcc30885d48377103c52489cf066e1a248148aaa814b12d42ca80a5150e29841dc85e11452132c14d8a9d0a9a2b1416d82f513c206ec27d869109ca0f9c8d187e5132216642ce87650eb20cdc1a98ac285eb0ad42088618853713047ca415583c20b9a052c4b50bc216540aa841106ae27c415a8edb0fc61f847bd8ef71caa17e42658e85221a26c44ad813f066e0684052810905ea0be417d81f9116a3aa48e7829b1252309401783e722be0e1c27d8d331fbe2e521abc1550b2a17841ab83cb096a11dc2a684cb0b4e171c15a8edb0fca1f8c3f087971ef63bdc8fe813f0342042408782f505f20bec0fc85eb09f60f9c8fb91a30b3a457c1bf8287051e0a747708bf9205917ae3d490db0cc90d5e25a84770a9a132c20881ff1db614543f084691dee26848fe8631027e06840dd84fb07ce47dc2cc814f07bd06ee3d481bb06ad11de61385a70822171c5058edb07961f943f187e112e61d643cb87691dee17e411f91fd138a04fc19b80f30d122a620aac4b50b2a17842e38a370bd627fc1dc8edb1f5e0f2c3f287590f2e12d44b48a370b8e1534542815509f647dc1ba915f2072153c2a886bb150105562d384d50f520fb41eb83d10ba22bdc0aa839b195611dc64446198c5617e417e92110e420bd409f91d48c2307e41478ea88bd728dc8958a688b2b12c42f585950bc207d22cac5eb096217842e3859521ad182e77a89f48bd7178430585eb09d613ec2f0806f0c21185e31785610b7e46ea308cef50b8e278c89583e713e6468c1e283c121ae18ec4ee8625165e00a40f289948bd717ac2f0860b8c0617762ee8ef513dd177631185b11dea49b433885dd14110d5e1fe83568c073bd44fe45eb8bc201bc2f585ed9dea278a2f5c5c701fa44ac25c850d03760ff477a90d713e618941ab89948bc305248f545dd8a9a07fa2cfc301041e0bca2cbce3712bd1656311872713e902960528e4e8b1b158494b457f88023cfa011c1d70045157631582ad08223a6493a45498b4e16b453f41df8ad6154c419866503be4d4c0f745258eca2baa290c54f1e5d001600287f685af001416b41e9800a07a2228c00508a1147e00290ee8a3b00147f3451b800a42ba130c00504c1097e002825e8a2300147ab44f9800a289a277c0050ead0f7600283dc8123001404844e9800a45f2257c005243112b60028ccc894b00147494095800a025224ec0051e25119e00291c4884b00147564409800a230a049c005012503be00280ee87ff00148b742d1800a0b42170c00505c10fde002917a87bf001488140eb800a03aa1edc0050c85039600280e4875300142cf43a5800a18721abc63b17f50d2e76d895885d30bec1a542e3869e0dea16dc5c70b922b1216cce39045109d641481ed0cae0b92135c79122ed093e013802d078e1eea114cef5251508262e38fc720c507d677a8a12839f31d48e741cda26a1d9a0d2c607164d06261ef83e882f312943e841638c521cda0aec545039903fe07f8c3e82ab026c256414d81a6200a07fc69b188903f676f8f0e81ef010c6e340f38c4e2102073c12701ed027601a8fb680ff00dc2a4407b843e23da03cc3931371008e3138e32802f28c48198a32802b034c1d88af0802702143b54009846e156a002c005002e2f42002c0130016002403580150009005e2cb80050026002427c804d00d6182c30b8f3d259a4a62009c009009e012c0028ad5034a2ca42cb804d2599002603c8005004603442cb801302720ec40b88175001240846df828c8013005c00281710012148430c8eb10a3605d442581f5002601ec32a83a880f700245ed40178012005c009c0050046057c0b881750025)) (q (ReplayFast.packedGroup 6 0x13c1f283b707863ebc47a43db8a8a0f6c25c869b0d3a0f8c4978481098a23c2240cf1f0fc23cd446343e387c612e426288f50b92229c93a88ca87c7169425c8f1f0fca1e5c2e483e30ba60a3c027804d0fd90f8e25c8f1f0fc21ab4844806700ca01a4035854f0aa2130c1f1848111723f0c7a244818c62013c42e802100d60db474443e3904a03f441743db8a8a1a6c18e892b0986131c47688d724da22fa1adc353114d0c7631c922c85cf236c23788c684ef120431e922d203209dc958864f0caa492c73883eb18960d6c1e280eb07b61dd401782bf100909de80c83b51dfe088c31e922d253a1e4404086552496196c005844f0c36184c302843907c6034c0669155233a09dc07f8eb3096e0b9c277831c8f23113c6b643e38c0a0f8a240d0191dfe088c31e922d090234cc1f445db8bb60ea23c7c3ed07cd1dd63188afd07491dae2a78ecb1de11d9e31592468ec30f0c0a584d10f751d7620883b91f691d5e25e87e51e1d1d0e05285068133085c10d85d28127024c04c47379fbe20a41d78655219d161e2e385871dd91c561d384e720fd0d56298835505ad1c2e0708113232e1c2a376c82101f50d3e16e90f480ff0d3c01c8049042a018c398924507e201fa195d0ab2081016e37486e10ef61bcc02d847a84bb324c12e8d270656364216ac2d5074911a6005848a84bb1c546a18bed011611a438a8d4319aa047c36686d9244a1b2c37680db20d618ac0a18411174e097438f44698e6e364212ec6cb0dda1b3436c87151a862e9c66a811f01b641ac912825d02861044234909a8e6f05f46d347178c76198471e87b68e2b36440bb8da68e17113c17043b387663c7237fc21b182519f608f867c847b410c82041ad847a06b437245998c62166457446fd8b6e1a7476246f1881a3daa362c2811ea91aee47388ed115e4acc78f468d923e232c47a875d114d113606292428897002c50843e3889a1064225800b08fe0f8c2c88687096e002c6f3405b80b606c2321d1a91d2d03de01980f68c3b0b6c284461985b6141a2e6c3b90b9a180e1198f8c885b1f543b487d70eb21d9420885b10c460d8c81587cb11ba464c813842d042a0e7c75145eb86ba457c1e883b707d50a66346868a84f70a644db827b13ee09241a091dd14f6162e91a8594853309ec90289f684f73bd453d829914f23b6c3f08e551d0a25842e3900b076e09ec5318faf078629aa13dc63b053229e476d87e11caa3a144b085c104f626dc84283390cd208fc31888b3029e0f141e083a515ce10748e781c5211a31d22c3c3cb0c690a6677a827b136e108c53d427b8b0e09ec4b086dd1cf629ea13dc27b14f20f2c517427b8b0e09ec14c85b90bd6258473982371e564bc43ee8a770a2a1724259858b145e0ee453545eb8532101619e8040853329ec16284050b960abc13d90870faa1f3c3ed871b1c8a1ac417e8f23124a3f8c82782cb05320d122c3c5870dba29ea2c3c69914f2171c86c862d14f2171c1578589046e25847508a6b1f5e44c417e8edb052e30cc3f48f030d62485a14cc21101860a6438a906a8aaf18ec25744df93ee1044506434b852a155c49f85eb1262161c15784df08ee172c1a586dd0fc6256c96989511f8a25322f5c2950b960d2c3f08ef70aae24fc26f84770c7625342e387f91e06436409f85890bc22544768841112b60cec09e8953097a12422f0c4191aca3ba22abcf3b052a172c4ad9205126242243e78e390695137e14a894d08720d4c621895b0b8e188c3df4493855a124a1a9cf3b06a5124e7bc91cb0cf50fe61a9833508ee010418688a319de292c2ee8a5309821a4c3f386af0fc23bdc3f1876f0826124c2488a35077e11bc7ea8f0d1cce137c0d780dd072205041fc87630de10d4e2f0855706a617ac93f84b3210616442dc86190c061a4a30cce8712b117ae2ab833b0082155c23b8a4b09821a4c3f08e550bd6421474289588bd711dc52584c10d261f9c35787e11dee1f8c3b78413096a124451a8a53076e11bc73384df06ea17aa301c4b924790d4e2f0855708ee171c76d87e50fc21fa438987971caa1ac430e8353110a18d44a6927f0c3228b21a9c55708ee180c321927f06a5190e76d87e90d621f8472a87e50f2e1c4c32186838d364b8a321c953112618d21a9cedb210a12d41a9460388ee103c76d87e90d621f8472a87e30ede1f943cb87130aae135425f846f1cce11241ba86350c860d4c23b84bf1db61f8c3b78e6706ea1f8477b86028c87153c93f84b310b219ec8d4855112ad187623b8edb0fc23bdc3f1876f0fca1e5c2f08557067622f4321894d081e04f44a984bf1cce0dd434184b310b2187433d4683917a254c23b860392a212ec3018d3a8c873b6c3f08ef7210a49fc25a8353145e190c51643538fc23bdc2078353148a1304322caf909210d4e3f08ef70cd21914321823f06a6291a322c40f0fc2187628986271e91155e23b85570c3a26bc76d87e50fc21e5c77b862d0d0622f432246838aae11dc30e89af0c5a3b6c3f486b10fc2395477b87e50f2e1c4c41186350c8b24c419e8ea1027a269c4d4864395f212ea31ac5c70b5208dc38782951e6e22a41a285d50692084c1cf81250ec118762ab87dd008226b419e85c9254624c22abc4770c5a01f4157861d0bfa104c51684b31d4220b44a68557146a4724518461d80fa) (ReplayFast.packedGroup 6 0x3b6c5384597945a2dfc7e6862514da26d485d85968d1f0fc4516468d8cde1f3c977868ba3ae27d2337ca73203e28b227dc4c704ef0e2413b44f7826212ea275c4eb09f613fc27b86188c7b039492c401b80361dd230ec01b0ec1186600d87428b33006c2cc4613803618622f0c01b0c39177e00d85e083eb006c0fa40a58036029216dc01b05b5035600d80d4849f006c1274015803600522cac01b17f5163e00d8f828907006c2414179803605e22c5c01b254915ce00d858e8a9b006c3f9429d80360a722a5c01b1e09151600d8c248a0b006c69944cd80362f9a261c01b107d12ee00d88f2895b006c2a6448180361412222c01b0889118e00d8b868817006c2b94407803635920d9c01b03650fe600d92dc87c7006c25641e5803607921b7c01b0d8d0db600d8bf286b7006c5f2431d80362e7218ac01b080d053e00d814e85cf006c57840978036025a165c01b1e350aa600d89dc8517006c574424580362b9a0f5c01b15c5070600d8a9482c7006c4f640fd80361eba040c01b125901ae00d892880d3006c3dd402f803600ba033c01b010101962e3905a809712fc35482448043168c8a7401b8036008407e81b725790086265801b8096006c03284b3189e07041868021063a101426640218382012c03284b3003601ac627802106da019c4718405008218542088807067607ac47d8163106d019e02580650966006c62781c10b7219bc033806900821a6419d830b01fe0d6c21a882f00fa23320e0c04b0036313c0e0806d10b507060258065096607044358857086a21920e0c04b003601b4627406585ce012a027ce350d1d013641681770081012e18e804f0096213c49585c900ca22040269131051e0d041454065809e012c427804d21b244c41199340809f012c18e80650dba013a032c04b00ca0aa440f40658096070403242a9809a20220e0c59503b6070434984b9097a0c7447681ff18ba2a820e0c2fd055a18943f187e10e363dec356904f059640744858e5f20261e7c0e041db8b2a0bf415686250b923c04819926718661f8c3f0871b1ef61ab482782cb1216404c0e0c2110382076a032c86b0b1620da027cebd1085012e1b780fd1efe0a3c032804f00963bd440d404b80963a143648f2b03561fa494a81a080cb006c032806b053e102a027c3151102006c032804f009a01a43fa82a907b6178c3f0854b04510dbe11f831507c6220440d92a30b920dba1f1c31d04660c5411487e11caa0f6c74187f487b71ab471b431581fa3f42173c01b00ca01ac416840a81fb03f42658149029603f425c813f05ce0c544328e5311e90c5625c831511021dfc3494315862a49ac24042e78036313c0b5c82d02d6010207ec13f0036013c025814b029203f43c6886508c6217c2098b1b1cca171c435840110f103f60a5813f003603f40b582e7096a010462742e78036013c02583e307f213d4231926b07b503f67f18f2b0fd203f417383f911c623d47808e53098623b2173c04f177603f479587db009e012c25d91a105cd12ee47a906311e10b9e95c83da81fb0b9c34d80fc85cf3cac3f4801b0976238c78088ed09863c3c71382e711e1130e02684bf1dfe233225dcf2b0fd2013495c84bb097a233c77f8f0111fd12ee79587e90e5a3be47df43f9862a243c00788ca87c73bd447a43db862a2382173c04f009a177c2a542099b020bc46d740fd98ba4bc200fc5ad0eb9006e173801b07b60f8c00f80fd0412013c2a283e509720edc78787e11dee39ec25d420987b60f8c00f82090a890b9e027886c81fb0f8c032804f009a01a431e401b87c60194027804d00d218f41ed83e3003e006c07e81b70a16082625c820881fb171c258872701fa4bbc43240fd85ce03f47e1888685cf013c309401b803e006c25a82e686df0c74495401b8036007c34582e7914e151417384b911ea3c44465401b803e019400d802100d201ac15480a904ba0a541a5881b096a3ea41b78f9685cf130c2a2401f8d1a24bc032804f009a01a400f84b50d1618f200fc68d125e013c483885d0a8a134400f84b911e2231c48c869505ce1f341fc469589a61512346c5450d1a241c26888f110ea231a346c5450986131c47888db24da231a1f1c04f07c6184e25c83e8897723d448784bb0903134c470401fa51a007c0108e8f0c660cf487843e3809e4c241ed818907ca153c2b583c307c61a34240889f111a221c2e4869489031aec76f8fdb1e3e22fa1f1c04f07ca0f0c1db81890ad6153c42e9309008201b4946833d0902133413783530aba1aea1edc04f0a8a12e41ed83e30cde1a7c984861309a2066c02783e504de0edc2ce879911da22343c88f071f3a20ba3ccc7991cb212423ccc4130d263b7c1bf47918b923c7c39388651dbe215a309c04f15920f92266c887117e216c3fe84e5115d12064218825103e1eac3f843e387c61204266854507b6241c26888f1114610d446344cd8a8a0f6c26685c709a2238c44a83b91f5e134c46744cd8c2618b42a28065009e013403484cd0c7b0aa43f644cd867a3a8426684d30c7a0ee44578d3b119918f62e3863d0fca1d5c35488cc8c7b169c02787590f2e0f5c965809b051e311a309c54507e21336269835289030f8c1ed869e87c70f6c2a286991196013c984892b121e0f8c470804f261224ac2e488a710e6133447a43e38b92))) (q (q (ReplayFast.packedGroup 6 0x13c2e083310162269c3158edb047e171c3f1871b22620a3c13981d3209d02c619e85c1009e171c2d380b107e23b6c3f287590f2e4b2c147900d01362be41eb40b1847e0cf47fc869b138e04f4198804f067a170476d80b10fca0f4c54f413d866201f4157804f0b8e0fcc17e91d71e0630cc3999216820b0ce4082833d1ff21a6c506804f13ce0fc42e3823f039a2be409e41cd8fca3b6a09ec331009e0cf42e08f8d1f0a283a082c33d0b823fe434d804f0b8e041400b827b0772169c1f887570eb21e5c1eb92cb01360a3c8064105820a073402785c7027a12b40ff41cd867a17047fc869b009e171c1a983b90f8a3ebc3c18a030b9a182c502413d8822145478f92750fc61f84428885513263f1477b82b10566401c1de8490820b0cf42e08ff90d360ce402785c7097212f43f5899b04f627a426f862b077212b40ff8515027a285c0828f291f0a14f492e413d8a2a18ac2e68105855a1afa058c5c71db643643f285891f09013e19e813d0b82013c202833d1ff2106c9778aa314a60ee453c8a1b12de27547ca84b9260e18ec39b8ab5095a16b48598f0124ee180c3f2404f880a013a046c43514c9013e19e8669053209e40e681e3002e38c473f8ef90fc24ad472a840d1fca17dc027857d0a923a3c31d92ef13fa39444dd82751fbe48240bd810510a60dac14e404f8772231446084d5256a12542068415082e04fc027846d09a64b148598f1f0b921f943d3808d246627f411d8c9b0d4a1b2c058404f809e12b4541404f89a604fc78f85c90fce013c35783ed09c206ac0d083e908ae377a0f1c1cd082209e47188ef90c89073613c84d508360cf419881cd15523a3c24e8a8b08de1a4c3f187e10ed2078c4e68a490849078e13a8fdf01ea10ba0e6c4d508360a64525833104f2078c54581cd1f25127626a81e3053110969778a1283c7134c20d81e3066109e614c84d5083612e421292d5097a078e31d841b067a17047fc84ad21663c043f287e30eca3ca47bd823f124e292c24e827903a640ac554873703c614f44e682452426407213cc92704f209cc053816902ea05ec25989cd099f475480e44b3a39e321424182a8893b07e474b8eaf121609e44e6817b1fb90f4e1b187650eb240ac73e83d2884b1354983429989aa0a6220dc4b305330cf42e08298867318b47504017883628dc20485cb084a005c2be91c30b5228c44a6849d13c617a42b0856d14663c043f08e551ca2268c8088339253607b432b9289053912762048425002e16a4977894c884b0ccc2044017883628dc204801725de25348e5832f1345005e21287e90d621f8472a87e50e26106c51b84090b8e22144f180170b0e18b42e9894d051e17a42e0823f0be609ec805849d066212f41a98fd9067a1a1c643865702ea134c43144259db6102220dc4090b8e106c4d187ad2111106e30b85908813102420d85571346133c5198625084a2dc44a64425946a155c4d185ab0dba10944f145ab8aae268c1568625081228ac2678a330662104c7f687d51cbe253497786dd13c5155e902840913c63bd420dc353146d102651a85ab084628dc2ab83310bda28d44378423146e09ec31d866d0812103420e841b146a133c51984bd112e3c7c310877f146204fc2db809303c9155e2118a370c62155c15c85ec865f0cbc19045ab9346133c5198a350b9216ac4f186170b66005c51b8a31080a14a44a645ab84920d0497791dd129a1e7451b44cf899e28d20f5c631057207ac9724591a40a278a267c7dd146e4c248af8615146218842b184cf04f61a742d5894d1cba1f3c71c888308021a4c2c88f668b571a742b185bb1105133e3ee8a370ac64c2431a89e322be185451885ab0c4242f419884cf084a2532267ce5d0f9e38e480c8693097e133a31ac7dd146e185e30b8a350b66239451846178c2e1f8476d46179caa1ab44388f870f3e268c4a68a312176418c51a45f38b8222ea2f4c5c111760d4c13d862d1d420cc425e833d002e134c6f44017910a153c2f48a33002e28d42a88edb14621f943f187e10fd218bc38987970e363bdc72a86ad0d6218d44a68829214a268c0e990891ca228dc2c48ea11fb212d4198827b097a12442f9904e802f17a42d98017146e1a2c2f48723146517a62f48a310c2e239451b46178a9e40641a945e98c72153c31785e9146e16f48dd45e98b6628d431c85e90c2e25322d9c62f0b6628cc31c855e8b67172478087e10d1a28dc43885b30cfd1a363f08e550846268c739868b880a253233fc9a32176253229ec37522be2fe429e460b87720fc47c24597866e259a198c33113ea182c539868d12be17a4538867f0b2d19be3058a7306621b744fa460b866227d4305833b067a26d44af8e731e561fa47808a6f0fba1a3a305c66f0c1629cc345876d12bd1a2e19889f50d161a3e1348a708d17182c0208a728cff1a2c3e7466f866227d4337860b14e61a6c7fc8a2d12be0f2c34a460b8662182a337ce010cfe0cc44fa868b0f9e3cb47fc866e8cff1a7c33f827b14e21aec4af85c7066227d4363828f201a1a3c04d868b0eaa43642be858907ae28b2345c3310d151b1e2e3833113ea28b496591d70f651aee198826913e91aa661e858f262d1a560208a7086630c9419a832d136a0cc44af82ad05fa29cc3128e5d0faa1f3c38d8e39209e055c0e98a6d0aa6) (ReplayFast.packedGroup 6 0x3de08983ff17b103ae075822d175a03dc31b8b0d029a2f2c27b8d61040e089459d812f16d90536075822d03562f3c23682db0f6a053433240f781d608b45d68129179603dc26a814d17b104a609884f7012e081c1128bd502522db2116c22b05c903de07583ab01ee10e411682cb074209ac5ea42cb80a211ea135cb0d00a201841c98bc310762db415e87010dea097e9418aee845b11b407583ab01ee2c3421c87790ee21c1c3c4874905762f5411680610726097a116cb0d0356145c28a822d06f6016412fcbc3057a0d4407cd06d16d903de21c80d300a204ac2c5809700ce2eb45ea8207044a2db40948bcb074209ac15d40eb81f203ac07b843916a22f1c5e584dd073a0314116cbcb01ce2d4207bcaef008618dc586803501f22d445e380eb179613741ce80c501ee2eb402890a300a22b1c8cf86b917aa084c1068b6d04be2e0a075c0f916a203dc5d68bc7158e04c41d682dd17aa08b41658aef01962b4417780eb02250bbe28b843908ae2f0c80286d322b50b7609880c500a2146428b821b073e0b745b6822500ce032c5778ad1008600cc850808302361a8406b811285bb086c01b811b1ac218dc59d8b0d025f29d415e40f981ee2eb428a851301f22f2c1d6848102c604845ea8c3b044a2e0c5b681290c6e2c341639098825300dc28a851300be046c232875081f3033c09680f7175a146428a80f92042019c5c18207045a2f5415d907d0f4103e628b83af07462f545e182bb0f421d248d7819317a503de5e385170a2a04bc11580f7099a14dc7f48bd5075a2f0c07c8b51031604a459d40f9845614dc1c685190a2e145428980f9161a18dc21c8ebf06f60b1416e874b16da1c0410a81dc81f32f2c5e384dd018a01241158537071a014428b8515006a03e45688379189a1d242e586ab042a46cc5b640f997962f1c26e8c0515dd03de5e38051019e032c5a88aef15a203e45e5839d05de03da07cc083025e014456385170a2a03e45e9819908a62cec089875f00562f0c8588a1885df01840658ad115de020c0678b51178e13741778c0516190bbe56385170a2a18dc21c8ebf0c620b4c1ef8bc306f61b4c8dc42e58756034c29b42df87320aca15ec5190a260b1c0ee42bb8a2a144c10d83a10ab10ace28b851308520da2158c0bb15dd0a765d682998cb62f5210fc3b120e904a63af8aee8243087c0b1411b88ae2f0c024805100be0e548ba4115818a030c5e38b99043e12ea02fc5170a2a10e422b8bc3072a0dea02ec1f3005a41b202bc20b041e2e642408bd480ab031416f405180a22d4408c8b23023e2c340928bad024e2f2c08a8ac70e150146028818b1646045c0ad8b0c80a3015c02f8517167601445d681290242046c5e58b0d164618dc21c845715de0cac5e14051967609d458681231796036c02a80510a32145c02e87a10d42022c577405d8cb62f5402f805d05271454289855884f3146428982c505ba07745b6427582e22f3a137c5190a2a07f212dc6851f52170433d424585721662120c63b264908ee23f8618846340f40ee4003818a000a0f6c0dd1315055e7ac8c3281cb0abc0728157063e1c62072c293052216bc1828e7301ca1cac1b0918c81cb08dc0eb85af08221ae436180e504b63bbc38840e5813e02141df80e483c3002c32e41cd898e13ec86e413d8d3220b4020804d02fa356200fc5090a1611b41f6801e81df4a3c57540e5882208dc15783170e5a3be424b4031877200c2058c5c70c161d5a046c4ed09ce0b6a027c5c1067a02c4841804f02f6023408180ee811b0904900404f867a02c402782e503c222d4077404f8cd202c42e0928d027a07840f687b9009e249c122851e809f0d4c058927f0b82420c25a808d239a04f40f68f4f0f72074c027928d0cd2171c32880e504f640ac82e879281cb144c25e83312056189c28f82b50f26103435e408d816204f40f681d3009e170484184b524fe03940468f170b82013c058927f210612d409e81d303da0734072408d8b82013c058927f210612d409e81d303da03940e6808c81cb09ec1a9823b0b4e03941dc8a25046107361f88352811b02c42e09083096a49fc09e81ed0f72074c946804f0cd2190428f840d011a09ec1a9823b0b4e03941dc86fb1cd503961378a9e811b02c40f681d324fe013c1a985a701ca11bc04681cd151209be313852b0e4a1a4a046d1590119039602785a70162078493f8631067a19a40728330847709ec1a98363153e0d8c1dc82319e962a3a0e6c33108de0d8c54440e59cd63b243be809b0f16138c0d580e501dd04f6058833d1d360af415d80ee820b131c23040ef80d6402a058d2ef0161039607280ef030100c62d385c71f5e12f41f88435006102c609e8339020a02c419e8ff90d362be40278edb0fc23bdc3f282b50b8e0cf42e081cd082212442fc84bd13523e142e689d0839b171c7d78edb0fc63dec80b87e50f2e1d6400b827b0b4e48ac1e883d7097a3c5c73790bf25960e6c05f81270b3e408a018ce311e2e39bc0e6803083c712f43e38e30839b3be43ad8127074211e40d78495056e0bbc3b9413d8b820cf40278ff90d36041419c80b1027a171c1dc8faf07e209ec20883ed1db61f943f08f290b9a17e44e089d1095a274c29e826e827b0cf47fc869b009e005c2088edb0fc23bdc2fc89a9201612f411840b1867a)) (q (ReplayFast.packedGroup 6 0x2f3c0b88b5100022c8c0b28b3b01ba145403c8bc307c22bbc5e9843f180d007601c8bc7076201ec5a881390a0646642458bcf0082057c00e407b80f62eb432c8bd880f700e45e38343015e2e6201cc01100720004591804500a2145c28a8513072e0d9c1e78bcf15a201ec5d6817516a203145ec865517aa086c8c2407b8a2e144c008839706ce0f3c5688bcf00f605d45a8407b8532031428b851300220e5c1b383cf15a200e41ae80011646011402885150a9e46141078219042a2e0c5cc807b16d902be2b78bd88143059459d405f978e0f3c02ccad102f62f3a021c65517b1004639e87311ede1b7c008838d07320e5c1cd8bcb178e2f540218b0d00ae0334577915115a1015e0008b23026a118c075404380022c8c00682fd0cb62eb2008c04316a20004591801117960164586813500ae030c062811517322f1c5c18015015d015e01c873100222f2c0008b23008a0144031805f00ae2e6202fc0011646011402887310072018c103801117960164586813509762f1c57780111796016458681350e821b0c39e87490072017c5e1811b01964184568405f8a2e14541bc405980721cc40088bcb0e7a1d240008b23008a014428c85170a2a0364350805900c6015c5778b9901062b44065805f175a0b9c1d383791785017e1068b8305022ef202cc04316a21cc436f87450e0e00045918059018602f40628b9915a22f1c00a800d175a0b1415e826716d9015e10b8219053900460218b510e621b7c0008b2300222c3406c8429236d004601c873d00222cec029c165179d00460008b23008a146428b801080871cf401c805f00862f2c21480531619010e07487410d861cc439e803900022c8c02280510a32145c07c8bc7008602cc06780c900c62e645778ad100ae085c10880a101062e0c5d68b6d04a21a841a780d91619010e07c8bc7027203a439e874900720004591811b178645240218bd282371cc40008b23008a01446a682070562018a07cc1390e8a03a43c480011646145428980d10762019c103855917aa163c075cf1d017103a60008b2307320e5c1cd8bcb178e2f5409c80d10766163c05ccb83015f0bc45d6405f8e621b7c0008b2300be41e4586405f8e7a00e4029c0011646011428c851702da056c5688b3b010a0374350404380022c8c02285190a2e063c59d801195de03740a6400180022c3413a80528003014c0c58b3b025a00045df80390a32145c06d8aef0086022c35086a50e7a1b2c16f8bcb179e004410f91bd178d00460008bbf0a2e00e4029818b1676036c57780430a32022c350873d05be2f2c00887530a2a10e422b86c11785014e0008bbf0072146428b8b51015e2c340298bd303322bbc59d8043016e022c06d86a50d964102029c05300be2d4456384d917962f6409883ff0225014e0578b0d00be2d440008bbf0a2a10e408880b917a6136c26c8bc717962f640298bc300920e3c17187490ade19545cc8bd50432392205cc0af161a00045df80510a26114c0cc845d17962cec5e1842901b61bb2057cb5100022efc28a8637087202bc5e98453033211745e58aef16762f0c1cc80b705c61cec8b440af8c6e10e4070805f16a200045df803900a22b1c28a84db09b22f1c5e58bd9179e014c8cb844f17860b8475f865502f601241c782e3175a0b5c56887490252255405e86aa80bf017c59d81971779017e0008bbf00be2f2c1cc8b51015e2c3421482b3212241aa057caef0c6e10e40008bbf00be2f2c1cc8b510072014456385190a2e144c02180b71d7e0b14318832b1786117c22d83df05ae0b4c5b68bad042608c202fc13100be204459d8b5100a220e4577405f96a200045df85150872115c5e1838f05c61d24379805104bd000610580f700022f1c02f8bcb09ae0e740288517235e10f43a4877108f5017e0758b99158e04c402f8b51015e2cec05c8b0d0e1607f2057c001178e145c0748d6100a610e45778bc322b61b4c05740b980be2d4405c8aee81ef457c5e140b980022f1c33e820a80bf00045e385190a2e14540c58b3b15de1d7c021808b178602bc02986cb01ae03843528035161900060758b99075600045e580f716a22bfc0c5820716762bbc05c808b015a1b3439d87030e1a09bc5c18221043a088c5d68b6d17aa0af402f8637161903de0008bcb02622b1c07b919501d62e6406180011796145422c8bd90cb219545ea884d0a8e0b3408d4001875608b4000803500662c34568812b019a019a000c00117aa0e840758b99043204bc5a880c304d62f0c1f08bd309b20144577804322e100060978b5101d62e64563822f00022e0c0e58bc301f209ac10b8211175a2db40e2852f11fa144207ccac70a2a00d401b82cd01f22c345b68541005a0d540f9426b8092030c02885170a2a1aac3a4837b087a082e5e9819d177903e601b80f883970d4484f81ca8003082c000422f81d62e640978b5101860144563806107262f0c1a883e1213e2f4c26c81cb170609bc38492268397459c0e584e8845b03ac5cc812f16a208b45ea822f03f908b610383a100022e0c11081fd86862eb2000c0c300a22bbc02385190a2a07f4384870d0d561b3400080ac829b022c350412f87562bfc068818b1676081c09680eb1732146428a8aef01724104366870d0e9a07f45c182210f822eb415d8bd481d703ac5a881911779) (ReplayFast.packedGroup 6 0x86c02f83950159015e6f3816918b637ac0af80571ba646546e7816918b6352c05e83b1043e406c6d780591bda0d0c3da825c80b336bc0248ce300063444022839b0436017a02bcd4b017a000c68883b10092338c06c8117006a110c88a86e7203636bc7aa86ff0f6a37b2024c05700b201240468de68093352c02c84b9011601246968de702f6316c04b8de31eca01ec0018d11010a1104056c3e11ba5021604280bd0066000c6888119008a31ec37286e30dce12347b48f19225a094414884b71b2201047904097810a02f401980031a2203746f18119008a09ec64b8eb915e606c421d8471012e1bcc8b88dcf0dd60f341af814302821a842488237056a07ec0ea81c2812f378c0018d110872110402a8dd28117016404584e71bcd022e09a80031a22352c08c808b1bce05940bd8d2d18b602f457981b108721bd4723821f1ed2373c43e8dda8117379c6a58075026a01640018d1102322f7438a8dd30116122c723821f071a0ed46e78ddb1bda01fc6b580971b5e0d0c6c88dcb05e20a046c0408b9a96000c68881651a5a016409a87151ba6046421c8c7b0dce05ec3a78c5b010a1b9424684b71d1e497c4688dce80b3352c0018d111bd6016426a84db09b2376c6f38de30762059409a848b1a5a10e46038c9c80b3352c6f580591bce000c6888119008a0594696817b18b600cc05e8af30362211c21c86f70df2374c04586b9000634440228bdd00c637b410d82ed1b5e35ac04bc3f72139022e0318ded07360e7c6e791951bb5018e0018d110cb63a94104405b85e2372c3628d8080b3000c54d8de31a96000c688811900b631ec696804982ca379a001c0490c6e022c67180b91a9601646f1812700c6000c64e92830d463aea045c0b9010701d46a5405980c6012405c80591a95018e02480b91a96020c0318dea8007012405c8d4b010637ac001806389b613646ed8de71bc604c410f40038172352c0018de3009201666b080eb0165000e05c8d4b024e11b402480831bd618dc93480551ba60e4c21e86010ee21ddc3a4876306fa0ddc1a6904b0006376a02ac7c91c7a419487b91de80932f7402480591ba6117c22d806300aa49a475f80e10c620b843304055810637ac05c8d4b0092378c26c805504f5018e05f80598172352c0248de3024e020c6f584d908720e4c23d87710e9223441bb8dcf069a039c21c80491bc60e4c05c8d4b024e020c6f584d908f61dc43a4837d06ee0d344688dcf0eee1d8c001c0c500060fec2aa91651bd9012622b8dd3089e116402a84390172352c0418deb00b203ac04584db1bb6379c03a8049072a0e3c6f68dcf0c9e14b434384b702964342024c1310172352c0248ded0cb6025c79340498762012409880b91a962f740318daf0e160054671825d0432392474a8f6f015a3272031c21b009202e46a5806306861d4c6c8837d01a6408429d8d80811702e46a5808b016734b441c8c9c811702e46a58c9d1bce05940b482f480b32f7401a80370116338a02ac0b91a960164671811f010603dc28684571ba6376c21c80b91a96020c6f580550de61d248c080b322b5016607b8ddb010602e428684571ba60e44024844f08b2352c062850b09aa2f7407082e11d7e05ec6d782d718b603ac6b5803300b103de05c808301d21782075c1310172352c5ee8125023e36bc3858ce281d313d46f340e7a096376a06bc0c5073a039a067c3ab219d032693487c322be0faa05fd15f1ba502e60c88dca8167373c1a6916c815f05d462d40a1a2be49a2045cd6b05ae3afa041c19d1b9501ee1c984d91ba60f846f54079814a142203ac0b71939017e6a58daf024a00d435a86d70262344400682fd1b5d0166109917080af05c46f340539bb6379c028815f1a59014636791bd1939010e2e58074807308940b1401d84c613e2008c3b10a063cf2000c0011646007458680d900722f2c0088bbf0a2a01e407b403995de145c28c80011646007458680d900a6011401c8ad1010601ea01cc03900222efc825802700860eac1b98e790b7e1f0c563826120e5010e01c8011177e39e412880cd003a2c340008b2320922db402187050db600341638bad02761112021c01d161a1464289891303b22e0c48b8bac803b00445df80390756007409a804315a20334825837300ce00ac8a091e900ae20a2021c011177e007409a8039008601445cc809717aa0e548ca8bc280a3010c0088bbf00a22f541ca80f680a30164368805080b301640088bbf003a014c01c83ab00022c8c02285190a2e1c1c02b80d116a22bbc04180510d9a1a9c06b91e904f207f2028d15115dd010e02c801d00a60004591804500a2017c5cc80bf0d6e1e24045804317a9022e02c829280bf007409a8011177e00e41d58001164600540699021017101660088bbf003a04d401c820709762e6410b821904222eb45ea8b6d0a62205a00ec03900222efc0008b23179601645e7919517860e4c00e81710ea62d443748c7b0141016601c8001164610fc2208bd307c22f0a01cc03900a700d40198059161900e602f8bc700022c8c5778053161a036401c808315a205a45e7405f978e00045918b3b01ba2bbc04580398176000459180450a32145c7c8401d8a2e1454220837a8023145c2898011003a2f2c1cc82df06ce2c3401c805e80f71a949b24039802200745e582df161a)))) (q (q (q (ReplayFast.packedGroup 6 0x293c00b92570c760ae42cc8a4682173b6c3f287972396007c14a85c713a24b2c4d540ff8b8e03f407f91cb2546276c19a899c81ff3b6c3f486b10fc239543f287970e2603f419d832d123a161c5114087852a16a42e3882700e23b6c18187e50fc61efc38987971ef617c42fa882b04b23b6480b80c11d4e021c6c4909281fb3b6c3f086ad20c503ee17e90c081c7038c6bc40f98d3201042dc862d0c76002c07f87ef0cb903de315810c81d3013c00f80410d3215ac30a81df001642541d681ee81cf1cfc3f240e19cb63a12064c5510f961e54010408d8a2a17244a340618696256200fc01f0d36226c0308352807b10443e2803d0f01007e25a808d01d21a6c97885c10d0603848df80c9184e17740db801f07960a544cb87df1409007e33d8627003e12e478840c98d361a0c07091bf0bba4bc42e0882d0c5a03244cf89c3127627644248845046e13042ad40c981ce104466387830f021e1c3b28f2b01ee2bac77780c881ef096c7398a20811b1a6c04680eb90de0182074c86f0d360182046c68301c23cec1dc869b01d212e404692f1105a170407580f7079608dc7f289bb1e66394207bc9fd1e9627ca075c9671e962572074c0e901c21a0c79d91bf0d36013c25a8e27098227cc4ae8a650d6626ca074c69b096a06dc6ae40e7952e2824077897081c707dc86488b081c3177434d92e301c2226c8df869b09521a6c0308353009e0cc407383cb1552038c4e640e7926a01f44b540e381de472452540e18d06226c070869b095103864cc8a13009e472c4a140dd8b92171c60d8a8281b30a542e387e50fd21e5c3588ed9245e22f204cc5d5024a026422640d3904e41741e5905f0f660d241a292211db103260278948817f077412a40bb849600ba05cc3b90822188c2938673027e1f5c3ea87590ed20f5c24c8430816b18ec2ef40b3828e4832057c3f90955019e31882d4806b019c185838d058a00d2056c631059e0e92051c4d91aa1018623f80608143045c01a409d84561a5a01ac045006a3e2a04bc16f00010256275869e812718e474b408b8266038a042c0a50a1d020e0db829a80ff21bc34e8489090e139c27a854d0bde158c400407b81aa142a03cc5511dc101d62098e6d0f9e19dc2bb857b1f5d018e1c48277235501860db84c900f1017e27a84fd01490176157876680b70cfc00040599b2e36dc1a18d4e80af181c46c401d8b26007202ac86f0475014e04a809280930694303860f0902197a006cd831a260bc46d840038c76002c33040018002020c0008de702ea316c05a8c9c800300046f180031a22012467180d9001a327402a8f651bce014c237817518b62c0c21b4053800634440248ce301b2045c07d800100aa1b6c00680531ec9015664e80011bc6000c688804919c6015402b8dd30882028a02bc001000634440248ce307c22a6c064906680ab00340008de30092338c0018d1108e611d4833400d8002378c02a8dd307260124671800d0006344406c8b1080ab0004024800d0142000c688804920ce338a006c0011bc6000c688804919c603640228a9b0882374c0068055227e0f846ed4055800634440248ce301b2045c00680fb0dbe1dec0008de300c211f2006c0011bc6000c68884411ba610e4024805524d100060018d110092338c06c81170002014426a80571a9601d402c8ebb03621bcc37a86e10dae1ec4006840f0c560ab417f90df1b5e1c6432d82c9042a37b202cc05100ae352c03a84d5000634440248ce3022e00d4022917100b203a46ed405980a2015c6a5807509aa000c688804919c6045c1c8839f1ba637b40d886f30dc21ec421c806280af06dc028c0031a2201646f5805f1a5a014402b8ddb0092338c06c811700b6352c07d90670daa1b6c2218f6f1ba60e9c02e8daf05e23604090823d1939017e0248ce30006344402b8ddb00a201646f5805b1a9606346e5405b81b2031426d8eba80b301646a580510092338c64e805f00b634b202fcbf120d5016602c8051000634440248ce301b2045c64e818f1a5a41ec820405980ae376c05d8c9c80a3015c6ed80031a2201246718117008a01441c683ad074e0ed46e78ded084e10ac6f3805900be057c696817518b6027410a820f1ad6190c6c0405f80ae352c6f68dd31b9e376c0018d110092338c08b8035008a000402f8d810c8635ac10a807f1989017e08b8035008a083c87d8cc50dae01fc38f800c80b3031406080af1a95014602b8ddb000634440248ce301b2045c0288f3d0872042c373805d00b240c202ec0031a2201246718117006a011407e865b04ba37b4063839f08a9016616280031a2201246718117006a01146d78c0b0072097406382171e3245fc1cf8dcf00ba37b2028cde700a234b46a5816918b6016402dc19b1b95016602b8ddb0092338c6f584db180a3272028c04919c6015c6ed80031a22036408b80590872042c02886e680b3406c0018d1100b636ba02bc0031a22012467183b100ae34b402c8c9d016e410460386cd08721b6489182fd203636ba02cc0571a5a379c0018d110092338c06c81171a9605d462d80110872042c37386cf193a02d4820405780ae364c6f3405780ae10e40018d110092338c06c8117232205a462d8c9d1606042a02bc057031e0ec4245901b00b237b43da8f5480b336bc6a580750092338c0018d11008a) (ReplayFast.packedGroup 6 0x42fc2a78f4109a617aa025c63b0046013c00f866900c209ec208804b03d6108c4a9894513060ee42d382b51db61f8c256898124ee3fb411986270cf616f402983a907820132025c01f04f6104431d862d009e24dc315804b130601b402086990fba03a44a2800b0cba260433d8953055e153c28a913a8097007c13d804f126e104400f827b0c56013c3168edb0fc640bc249804b130101860308065002e18ec3168023009e02c402086990fba03e4005865d12ca2d542a786f08163008c0278967004600c2032c0610046013c00b84230062259a030c0610046013c21a8585126101860118423082212f40278e31086a3be44ac8061092215ec1db806509a61e3a019c04f0162456433d4023801200cc01180bf1d1a0cc425e80c501ce3a341988649046e3a3419883110bf62d5420440e79e7627f44f989950fba18ec31680410d3203a40ff800b13f23c7c073865c818b02fc0198e8d066212f4011833b00820312071c23716aa39fc2fd9054818b3cec07089fc804700cc05f85c71d1a0cc400b83f100461d5a05fc033003e09ea019c03300123cec05f86991d1a16e4946882d01d2431c020817d02d61f7406289a71332272c4df89c90b6a0d8c11b800b24ee04f46978ce707761ce2062c62d003e031407180ef0a520dfc2a7863b03c1038e7468ae5154d0316316804f1d1a19a44f38a01141e0d8c31d81d701c635c205fcf3b0066002474680bf1516284c74684ad0e462ab205fc29500663cec05f80c50b8e0ccc96540c59d1a09a44f340bf9d1a007c5228a0d07962a8a026c01b083a0792025c5bd0b1900ce0198435009500ce02580fb017e00240868033066a031400f863b01fe0ab431585b5077210440858ab5009a05ac2ae84b901f20682085c01f009e03a44bb810b04ca2ae2019c04b064a00ca07fc01f13a203a44ea83cb1e76042a05fcf3b0a26104400f80ff017e266a086c01f1382472c548806d01d2280c0778a8e81f70cec02592050067007c02080090066280c1e58a908067007c020841101f604341e582950b8e00cc8fd854f0aa22452086cab5143603fe28986270f3503ee00f8041018a286c272924b1571031600f83cb0b8e219c43480d90d21012e00f804b018a03ec4d489e9084609a452940fb818a012c25e80fb01c2264a07dc423097a0314004801f06fe134c02784ad01c227bc0ff834b0b523b8403c80650a9e27ac1f68f41070a4622072c6ef0e1d031619a8009003e0dfc02580c50c7618b4208824501ca0aac16082bf1fe6189c03589ab0b7a1292072c28b027e3992062c009003e0dfc02589a900bb05241b6404b9e7618ac1628009003e0dfc208804f00960abc02e80c501ca18b431d80410d32002c0ef80fb0626295a072c2af0c5610440728a5d01f712f408640e5809e0d2c07d40c580ba012c31582c5003e104452880c5149e03a452980e503a63b542a7882681cb013c1a5801f2526145411b82af04ae3ddc38840c5803e223c449862d00ba012c11b82af0c5600241bf85230b5e075c29480e50e3a153c79282fb14a6112c020405d8096002400f837f058a01743ee81150066296202ed25b0a51012e00f89e90c560b1449c8ff2807b35341f240238f2e3b62004c009004600f402e8e8d066210e41a98735081e007c0748115018a2734025862b01bb40bc3f140c581d20454080405d8872007c074811506a6012c7178e3e807b008c004843906a60cec31985bd1d1a010401e833101ba44aa01ec43906a612fc39a83ef06760104746803d064a284a01ec04f0676010474680e112f5008e0118009097e10e434987e11dee00f42098e6b06a500f625f86930fc61da421c8e8d007a16e434c928d06a601744e4403d807a12fc34987e30ed210e47468aa906a601767c98330807b10e474683310e6a0d4a011c009004600f474683ef0cdd00f621c8352804710e41a9807d081e11bc25f87351f2a013c746803d00da25ec0118aa8807b013c74689430046283a004c439009e3a3400f827b018a047c08c85cb00da03fc1a98009007a25d454f80ef141900f621c801f04f6031408f81190b9601b407f835300121f742608cc7007a1e0450b805d156500260278e8d003e20d449b89c713a22fac004899a823310e408c84391d1a007c1a9812102362a8a090c04f003e331c61387831306149455a411f818a007c13d80e9023e10e408cc11906a5047e00f827b01d210e41a9807d0236007c79d8a1a8237013c746801f184e2b7a08cce8d003e275461389c6822b013c4bf410b809e007c4a2899b2396286a07fc04f003e0f62062c01f08720d4c13d80c5184e3a34027897507960cbc50640c5803e10e41a9833b008209ec7468aa30982007c7468f95154502fe31490e0810f021c33d40bd893e101a04fc1310a3502262078627130d021e76d87e10d5a418c04440718b520a5477085c71db61f943cb8ed9073e1fa435887e31ef61c4c8e590d7010e20ac03883490bea08e411a83030602031480b86b51ed21c0404f80be81133b6c3f08e551d0a472c01980ff14460c844ed4033852a16a42e3810b046e1c3c413905d0796417c8628349068a1ecc04480bd024a3b64019809f11323f4a085c0ff0b8e3b6c3f287e10f2e3bdc76c810b022a007c2e383f1142e09ec0a88a9f182a47f4547813f06d9045600f835313d6)) (q (ReplayFast.packedGroup 6 0x1745298efd0f9e38e40358aa3061a240c349406b83a20174000832d0546275202ec05d01a2053434987e11dee04ac3e280be80bb0334068814d03ae12e402e816f055a06dc01981430a2a3c043f18fc5017d017606881d7019a11fc31d814d097218c402e8151036e015401983fd080604ac0a1857309ca077c085854f207214fc1ba81f9234204141f591cf01da01aa02ec05d0199034694e80cd82be04ac06681c507de053406887e30ede12fc05f8e6706ea2322068cf7103890336095815f019a48ec0a68f95017d0336260923b0299029623f80a4818f020409b8f110249030e2a881cc80a30c9490281491e160d04126824902a619b48f683e31da6175c34082a11bf5002e0db800b01a236cc32c800b0762034409c891b002a1aa4143400b8cb2030c00580508187030c32c805102e605dc16140c38cb23cf41d6805102e605dc7cb40c18d3a371412e83431aba06f40df840b114102f603483f4815f1314057921a81430a9c50340978c72159c7d9865c8113144c0444075898201d2011c4010045025631780ab0c2a154c2b58ec1075a197c37e8fc905a101c625e84bf02f501a677b86ad08d5018e0c1818700ce041a030c12100c601844f5862121ad018e4f7812100c227ac3cf90330f9e07fc71c8e8b0d2611dc26084bf13ce47444f44061824201844c9862521ae27bc2a981d3209e1c6438d8e39208901860908061171e24fc92584770a4601c44f7837113d212fc34983db0fc1018609081ff00c220a485d854f13de169429f86111dc101860ff85c9127e048493380538c46005a009c66300261972027c5cb03a20002025c135097500de0258d1d021e044401b81071bf2347421c819d032e1c5c027403780a63574712812700963474087843911aa455c7cd8c8d1aee361412e8e29006e011c0618485094e06746fc404b80a618ec68e8e251aba049c030804b019a31b46588df9033a129c59940619aba389421c931301ae3872029cd1d0222043c0c9818b00a610e47128e271a7232c470e84d7237a1b3404b8f7319e2048c61740538c7610e4068804b020e0134302862f08c2327c027ce251a7233c406d8e0d24e60e64834404d8cc2163c32e404b8c6216547d68660806b0cdc9548e9a80271344025864d0c8219ac0a5831d095e001400981a08053009401481ce802700d4009859d0096052c0bb817109a20c7474d81c7049601a201ac0130b3a164c0a5836e8027004c91c804b0c8200d42518406806b13140e881950cd6176c14440138096190405e804d009e012c32080bd09fe00d4320804b017a013400991c0809b19ac2ed8008806b19ac0f481d08027195c3268641009605dc3358171083200142508659060e0c24162848d036606d40ba838d00a601840268063002602546f08cdd1baa08640638034802732f467b80131871025621f81ed20623302031cd8d1a4607b4680404d809a135c0318d8c809b37540268d0880c7014c06384d71bc2342c66e8219006901866878c591bd233846c78dd901820864050404b80c6012c0a5861b1e15012e326864100c619ac025851f06360bdc002814b00c205dc0cf4009801202520efc009048107760048c4283b3002477541d780124b420eac009240d0746004869e839b002455b41cb8012237a0e2c0091579070e0048aa48383002448641b1801224220d2c0091415064600489a0831f002443f418d801221ea0bec009142905ee0048a8c82f30024557416f801227820b6c00913ad05ae0048aba82d3002450e416580122a4a0b1c00914a9057e0048a9c82bb002440c415b801220520a8c009145105360048ab082870024562414180120cfa09ec009138904de00489ce8267002449e412f8012277a096c009096d04ae0048a60825300245264125801226c2090c00913e1047e0048a5e823b00244ad411b801225f208cc00912e5045e0048984822b00244a5410d8012263a085c009132103fe00485c281f7002455540f98012296a077c00913b503a60048a9881cf002451140c580122a0205fc009150d02ee0048a84816300245344081801226f2036c00912d1019600489fe80c7052c81d800900960cfc031849f001219ac0324063801201b420f804b067e10840fa861b0c9a1904335863d02960d6c031818304da0744110892280c70024036804b06b6107c19f842103ea186c09b806280db0024025833f0cd6131425184670d3d0196233809480c723548ab81d080c30204126817906520f1c1e482c1005d016e00489f113fe1cd4514404b80121934320866b0c7a012c04a869f029606dc0c2405380a6342c08b8cdc80a70474616404f832a0a22026c4d7023a10fc6948c1f18ad012e8a2814b0bb20f0c33583a92076108420f8247017501060e081a08067018c27d8eff2032043c30982230a09008e0e68eff0712131c0ae401f80b600260258023009e00240198933003e25b4746896b0b0a2572019c04f1d1a008c00f804b186200244b6896b06760d4c020897100662572025c023009e3a3400f862d0c76012c4ba804d12f601b402086990fba250c19d800b03be000c32e897912a20cc449a867b1ce20bec2a78bab06c6381c26e8962809b3a34025833100463a3400f804f12ea25441f88edb0fca1e5c02690bf0cf6153c06492c2809b169c746801f009e25d41f887590f2e) (ReplayFast.packedGroup 6 0x2b9408fc4bf023e049c23b410183c202e49778061131a03de0fc807a8173008c05c804e81e30c9403040b99db61f8472a87e31ef6008c08985c701720494001890b2262184408e40b9866e0cb408e8e8500c1008e05c8477004606dc26492ad025200cc08f86910fca1f843cb8e5501ee47b403082b51d0a18ec23f80f1003204747f18e8320ae0fb4493848f21a64b2401082a90c3e153c85380f881ef02e40e884768047171c2e48023023d02e691d81290172052408082b500c102e691d812909821a4c3f08e550172047474291ed00c102e691d812909821a4c05c85c7028a03dc092414585fa0ab46198109247606dc09484cb0342040609f81490632018207bc7e11caa03dc08e8e8500c20cb4003832281ef005c3f08e550fca1e5c3f183370486018415a80891d06415c07c82330d1103c63f18f7b01e20494156890b203a07e4084847f098e3bfc8ff811f002e103407b40f183a211fc31d87e50f2e18c4263861307da00bc1fe8ed903be433c08e854f1fbe075496440db88ee02d409440d7822218e400940d580ae0baa049c6630126160a014c02d00510336318866b018700140d040bf84f60fc400b40b9821e036c26581b902ed02be0c1818504da39e204ec36307a101ae50b8869141a01ac13d4085818605aa03dc0ff1d5101ce03080e706c60192034c14115c1017e0c18cf9240501263188138808f11a46f38045829604b2020c047008a33fa01dc3b907a900be1fe84030ae5007e26582a48007094414a825d02023e6c00f834102a60c940a48f0b0c0e040400180490199007600f8007003a37d400f800700be37e200ec01f000e06dc1f68085091247642658811034d006e08a818d031e02fa00cc4c900a9001e02d80190682001c089801b0c62000486b8623128201cc001401b8682001c02d80190b8e435c311827b128227cc25f8efa800f0d0402d8019000e002400d814b015e01ea00dc01900b6001c0048069036e18c4265801b07fa100c2808573005e068431b8183030a3db4333801d07d6080431c8989032e198c0b78286805f0d042d28145028e00bc625915507d60f040a7835903ca40540dd402f807608041c38197005d00ee1f685a50a42457c31885a12462010401d8e8900f72cbc86b403b81ae0a1401d819703160272020c2831d2e13a48f780d68037132c318850712020fa41f386550c7e121c1e283c1071603c404f801b04060102003c05b036e48ec00383ed099601ea003c01900b601a41a084d5036e132c2f08061000e11b406a85a50b8e02e44a18861017d02e689580b913e501a61a0815b00d212b41fe840303fe17142d286310ae6077c2a785d10f6638e4780415b87da01a6264806880b7006431885c7068204542d482951db63b843f287e90a9e1e5c3588ed907da016c0ad8113099201540ef81ab05d1056e1a085c7022a3b6c3f287971db203ac0b483f100c1016e00c8341022a3b6c0c7818d034a016c26a80d880b7016c0b440e582fa309c0304099898205f200cc0fd0132044c00c815b07da05748a2812d19620f2c072415d822e0fc408e415b8b8e3b6c3f2879703ba175200cc09901fa056c0a58018805f0c9c017401989a244047a383c311923ba40e78043084200620adc29501a7045c036811b086a047204cc099052a026426a85c701a5026626a80fd02b605740f482b51db61f943cb87e90d6202620f5c119184e047204cc5c720ae0d241a280991dc107a60368edb0fc63c0c09f81e902364ab408c84b1015e022433d41e98b8e43642c482331e0604fc76d87e11dee1f8c7bd82b5082206dc9a081f905f204240d084b90921071611981c483c30bf4092405d85fa04da011c02300b90146028805c8183030402e40a18142017204ac09500b9016e2e5805a8013172c00440858b960212041c08300b901fe03f805c83bf172c0ef405f8b96017a0ebc8e900b90746437805c839f172c6144189831201720e4c5e700b9071e2e587fe838b114402e41bf8a9a01720dec1c900b906d62e58f5a832f172c8f0418b8b963d8a0bbc4c300b905d6299805c82e70f7402e41718aa601720b7c5cb0a85057e1c1805c82b3102c02e4151a61201720a6d2bf00b9050e85d805c8273157c02e412b862a0172093ce8b00b9048e30a805c82431cbc02e40ab81560172089c5cb03a104462b1805c821f1a7402e410b8bc60172083c5bb00b904162b8805c8203172c71640ff853e0172076c5e500b9036e200805c81af172c07f40d18bde017205ec4bd017902fe06c8eda80f3168c03c40a590de029200ec59b003901ae445842c80bb01748f6806b017e27f2034c1b700a9017606d80d700d6017413d84bd00d21f8478f80d081b701ac53380db00ba035c3ec806b0811036e035827a81af035c06d830d12061a4c3f086ad02b201ac02e8fd11fd626ea06dc0ed01ae036c035805d0296299c4fe8101096202bc1ab8564820301ac13d81d1097e0004070859681db01ac02e89fd0dba26ea06dd29d01af01ac19840b5829602d2035c0bf00d5034625690b2819b044c0cf406b80d6240c02e86231ff619d2035c05d00d6135431186750f9e38e43499307095a3c04080406b80d648ec06681b723da0174311926d0aca404c50487cf099600cc16c40cd80ba188c02e856523da284a035c06b143602fe77a805c80d7))) (q (q (ReplayFast.packedGroup 6 0x54245825d09aa04ac1838221044e38a47068d5d000a13bc010401b800604ec005865b003e006c1d8821f002a122c12e84d502560c1c11082271c5238346ae8d61011600860208ccf073632fc92a401b803e000c00d807f0089007e323800302760eb4245809524bd006e0078f9702ce000200cc00300a100262438082800f4a8c08b400380064bbc00d802301fa007c003816d027a48ec0178136800f007c00c80030046008407e802900120594003802301fa3b6c3f287970032171c0e1800f0b4e15fc2ea4009a47600c40bd800f1db61f8c2d38ee10a9e20a40448008806306dc0078c271db6169c19b87e50fc61f843ac87970ed23bdc2ba91fd0a9e04fc41480f301d100a60b481a52476039200fc0fd0036006400184d3003e00a40db8033001e04bc2d380791dc203bc2a785bf06ca18ec23f80cf00a900a600f84d30006249c19b81b70c7611fc0238054803f008c07e801b000605b419b804e803b48ec20c924d02da18ec203401b8b8e44c400cc01d2476000c977801b004203f400c817d03223b6c15684110c561f8c7f68f7b1ef207fc48580e703f247d200cc0fd003a48ec00d829700460ad401480310872007c00c4031826e04f4017c4c1018d006600d80fd00523b6c3f486b10fca1e5c010801d247604dc20882b5036e00641f685c720ae17f41a385d10c3e0bec2a781de80532444010807d056a0a5c011801f8686171c0ab8f02803b000c977801b052e008c01080fd02d205b42e382b505fa2444781807d02ad006e00d87e31db5006e3a3801b00060cdc147802301fa4a6c00e81cd01d206dc00c847f0c76029401780b302aa0aa200ec0fd00060cdc147800f253618c4011802106c61f2c815880d0a9e173c0e982710136029c00e81b7115a044c042801f00ad007607e8003066e4a6c0ea800f0c62008c00e8113010a3d5400fc0970ae5007691d84cb1db61f943ac803b02f600cc0bc401b851e03f476d87e11dee008420784390ed21d1c001833700464a6c0078cc70012144c313836320563ddc0e982ab04e23a6c456803502c203d431b843308da007c0d04009839a48ec07d4003804203f40018113247606dc00480190036000c08984cb01fa000c08981b70012006476d87e90d621f8472a87e50f2e1c4c309864b0c7e00a40e58587003a0694336809e8053000c0048113036e184c31f864b08da03f4010923b00323b6c3f486b10fc239543f1876f0fca1e5c389840f0892161c00e8109013e111c3368098803b03f40018113036e3b6c3f486b10fca1e5c38987e11caa161c01181a30051002600483ed0b8e0ccc76c40098006044c279850107da06dc91d80210b8e002407e811b0822007408c863b0066100c1fe800f021a0324043862f038e00c4099805b0ae62292018c62b01ba1a4200ed23b000e046a00dc1eb0235000e0018edb004603f400d81b10382036408b401b861a03ac00e400381fa008c01080030035001e613800e8007001c1a08ed700620aac001862b022e48ec76d8f09023500de21a800e804700fc26a8113004203f4007812d07e210d439a8e1d02f6010c01183b100ee17fc0da8036807f00fc26a8113004203f40a584d124fa3d1c730824f0c0a183400783cb0e6a0464493861d228a003c39a84d50086412c10f853901d20d8c7078e07009a028a01fc02101fa028401f83c300dd00fe05080fd02fa014c12884d50226003c1dc803e80a703f4050811506660a542e3805281431354089802101fa001c1a092ef0062000c2c2854b0235024e20881e280df052c774800f0e6a0692030c90b02d900fe2d3817d02d212f41f88f4b0eae06943ac84d3056e2bdc65a403183224bbc00181328053063c0c680d90229008607e80210102171c01481b70996472c03692ef00ca0abc7738729027e3dec267402981fa09ec01484d109a60cc405886790fc23bdc0304029807e0944089827b01fa171c0108081005210e49778065055e003c17e90d912223c0c01881ad186500fe089802101fa000c0364029816209ec2e3803f0fc23bdc3f28797097e00a419880619c7e003a014c27b029649f47a3800f017e181430690bf1c3e153c021821f002500860308927066e0084198814b09a249f47a3861d1cc210840aa80291fae37ca010c06101fa01bc13d81b7099600843d98e390cf23c0405880330175008600783b90b4e132c0db802124ee024c05d87e5006619e40584021801e0ee42d383370b8e08cc34480c500423d2c0584021899606dc019801901760fb40104093801e169c2e3920f018a3f7c3b5882880df0cdc26a804e80c303f4003806504d201b2003d1cd000d014e965800e800f001c8014047855200bc0aa4037808e061a011c00f07e2135401b8e1d021246ac26981cf094d005e19b8092801f008c028801700de003a011c061001e014c2b2400f801e028403080b9066e008c070811c8173003c0508061056a1ca47bd80b9024a050407b890a814302e4028400f81e2003c08e91cd0172003c08e80f100c2050c07c80230d261f8c04984770112005a049c23f020e03fc13981e71f96028424193430c62057c09081110ae6024a011c02302c612f425f80da801f02e40118163001e018495180e10b92047a007c0f10046058c92b8fd1025204fc007801681e30494080811d01e202e4011816301c2) (ReplayFast.packedGroup 5 0x1a4a00ac00300a205a4008827b0fc61f840448e55039a3a140a18116800f05940b58515002a3a5c2e4800300a205a403d8006802b09ec207800300a205a40088171039a189c3cd8117020e03fc11f833704e5004613d800300a20054008816902da0594315840f14921c843f0800300c207e4090816b0a2a3c7c3cd889d03b2071408b4011802a000c028827b0c4600444cd8a03055a103c2bc401580060144006816902da0ad494e827b0c56000c028816924e2070a006c00f001a10e4001805104f63bf4008929d00d50046405827a801b09ec311863b00060144317800d0ce61f3c71c8139045100362d8800e8017280c506807502d10016002800b07861344986848b1e7a04c496b400b800a000c000812d001600340838927037a122c79e81350022048c0b881d71b16457c05788a503360faa008c0050016000c0068107037a3cf4096800f0002497c008836300b100460e6843501f500360058005025a006484a8003002a003409181d722da457c7238011005600b40a885450306066c7cc400d81a604b4007925f003600341b18c611b2e094c6b7401b83e23acc1238286802b002c002812d001e00647349095000600040548027004a092c8b6828702463acc069820502220e0479e800d06c620c475b400d839a039c07180fa8017001473490950006002c07f800d015213dc6de83c507c900367349095000603fc054808f004e0f140068281024228641f2809101da02aa006c1a9033e13c400883e48017001409680030002006c005812302e20eb46c5916d22be391c01c802707ca0fac02f80ed033605d4006400b80060014096801b00020054005827d0019002e00a8003000a04b4734909500160064000828d1d66007c008804b021603b406a8068803f001492f812d0a6a003a00dce69212a04c427b8dbd02b20f9479c83e9031215a41ff8199032618fc0314015800a4254005827f1242005427b8003000a002c84a827f24be04b400c80150022012c08580ed00be02ac09f819b02e6006c6508ce51a2a353c7058dff1c1202dc43b401b801e0d8c03980e90f0a03ea00ac0030502048413f812d002a122c79e8801026a4d4402f401584fe0a040968019000604141d3818907ca3ce41f4863f26a206540c3805f0282040c1ac80668017000c07f4005800601fc08781b70299000632c80150002002c09d80030036196c00280d1002a01fc323812d003e08ac055830b015a126c066401f800602ac32986470016196c0c0851d0936030a000c17f00010056001865b000a034411581c9003e04ec0078f97019600f2002c01f000602ac32986470276002c32d83b1043e)) (q (ReplayFast.packedGroup 4 0x4c21a83b900ca1eac05d401382fa1c8c0bc40118006002c00b80048017000c009801100160014093801500320bf400d80068033001c25e86930fc239543f18f7b056a0bcc0fc8019003700dc040401980061614739807b00d90056001813700ba05e44c68ae503f201ec08d4013800e002c008817d097a06440c7818d1c623be403280930c56401c06f8ff28017001494e80130016000c003830f000a049c4e585c91da20cc2005c003000e004c187800510e21f8478081270015004e0018011000e02f44cc8005024e076c0ff4011a53a0016009800f0022001c002817b086a02c2002c00f0022001c00283ef06610016008800700e204b4007846f002a00147118fd51bee06bc0cd819d1a6a346c3048ca8802b0fbc00340138032004400380bd0662404c3e78e3900263bd4500401182963d1c20f860d0c0a134400883c32615004633580110702425404f81b30341004e7b880068023000c06b400d85b21f3a005c9cb0dba07fa003c00300a200441628007002e002c08b8169003a08dc74281c30e56049c0b5808d001d002e006800784f6001c311801100060144009800b001e16c477e86711ffa1efc3eb81ff097216043ac91010c7201241f6809d142d004e13d880b000f0044318827b0006059400a8005000e18e4088801303b2) (q (ReplayFast.packedGroup 1 0x1e0028003010500160018051000a002c05a8007001e004405e8003000a003c0938ef51286003471b400f8006001400580b5001e0044093800701a6) (ReplayFast.packedGroup 0 0x1800503a20014001800b0012001c000807f037e0302005c0050912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29115 : (runProg 6 (evenMask 217) (s29115,get4 s29115 0) p29115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h63 h64 h78 h79 h87 h91 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u71 := (R u103 (R u87 (R u79 Z327 79) 87) 103)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s29115 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4158,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z950 87),Z5551,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u103 Z2064 103),Z6654,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2931 121),Z7801,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4416,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1160 87),(R Z5777 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2275,(R (R Z6931 u64 64) u71 71),Z2275,Z2275⟩,Z3199⟩,⟨⟨(R u78 Z467 78),Z4657,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z6098 u64 64) u71 71),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2497,(R Z7228 u30 30),Z2497,Z2497⟩,Z3489⟩,⟨⟨(R u78 Z699 78),Z5173,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u103 Z1797 103),Z6402,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2728 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5573,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2128 121),(R Z6712 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7842 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z251,(R Z4498 u102 102),Z251,Z251⟩,⟨(R u87 Z1215 87),Z5818,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2328,(R (R Z7012 u46 46) u71 71),Z2328,Z2328⟩,Z3317⟩,⟨⟨(R u4 Z560 4),Z4693,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,Z6182,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7295,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩,⟨⟨(R u79 (R Z753 u71 71) 79),Z5338,(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨(R u4 Z1838 4),Z6474,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7677 u64 64),Z2753,Z2753⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4294,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5676 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2198,Z6781,Z2198,Z2198⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z347 4),(R Z4573 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5855,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2413 63),(R Z7058 u30 30),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3373⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5105 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6270,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2648,(R Z7430 u46 46),Z2648,Z2648⟩,Z3635⟩,⟨⟨(R u1 Z814 1),Z5383,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6538 u30 30),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2788 117),(R Z7727 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4389,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R Z5703 u102 102),Z1108,Z1108⟩,⟨Z2236,(R Z6859 u46 46),Z2236,Z2236⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z415 65),Z4616,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R Z6030 u71 71),Z1330,Z1330⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7134 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3422⟩,⟨⟨(R u78 Z683 78),(R Z5150 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1726,Z6342,Z1726,Z1726⟩,⟨(R u124 Z2694 124),Z7501,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3691⟩,⟨⟨Z895,Z5413,Z895,Z895⟩,⟨(R u103 Z2008 103),(R (R Z6597 u31 31) u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2903,(R Z7761 u30 30),Z2903,Z2903⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4166,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z5555,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2076,(R Z6670 u64 64),Z2076,Z2076⟩,⟨(R u121 Z2935 121),(R Z7812 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4480 u102 102),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u119 119),Z5790,(R (R u87 (R Z1179 u71 71) 87) u119 119),(R (R u87 (R Z1179 u71 71) 87) u119 119)⟩,⟨(R u124 Z2287 124),(R (R Z6945 u64 64) u71 71),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3207⟩,⟨⟨Z493,Z4665,Z493,Z493⟩,⟨(R u124 Z1436 124),Z6122,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2503,(R Z7251 u30 30),Z2503,Z2503⟩,Z3498⟩,⟨⟨(R u78 Z704 78),Z5179,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u103 Z1808 103),Z6422,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2735 53),Z7640,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4275 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5582,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2151,(R (R Z6730 u64 64) u71 71),Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R (R Z7851 u46 46) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4554 u106 106),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1234 u96 96),Z5824,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2344,(R (R Z7027 u46 46) u71 71),Z2344,Z2344⟩,Z3323⟩,⟨⟨(R u4 Z566 4),Z4702,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z6206,Z1499,Z1499⟩,⟨Z2582,(R Z7356 u30 30),Z2582,Z2582⟩,Z3593⟩,⟨⟨(R u79 (R Z757 u71 71) 79),(R Z5356 u102 102),(R u79 (R Z757 u71 71) 79),(R u79 (R Z757 u71 71) 79)⟩,⟨(R u68 Z1854 68),(R Z6490 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),(R Z7686 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4299,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5682 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z2213 u59 59),Z6803,(R Z2213 u59 59),(R Z2213 u59 59)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u68 Z371 68),(R Z4582 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),(R Z5954 u71 71),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u79 Z2434 79),(R Z7078 u46 46),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3382⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5111,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6294,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2661 u119 119),(R Z7450 u30 30),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3642⟩,⟨⟨(R u65 Z845 65),Z5391,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1917 117),(R Z6546 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R (R Z7737 u30 30) u31 31) u46 46),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4395,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R Z5759 u106 106),Z1115,Z1115⟩,⟨Z2240,(R Z6878 u46 46),Z2240,Z2240⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z424 65),Z4629,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R Z6050 u71 71),Z1337,Z1337⟩,⟨Z2482,(R Z7157 u64 64),Z2482,Z2482⟩,Z3430⟩,⟨⟨(R u78 Z687 78),(R Z5155 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1736,Z6354,Z1736,Z1736⟩,⟨(R u124 Z2701 124),Z7520,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3710⟩,⟨⟨Z903,(R Z5525 u102 102),Z903,Z903⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u119 119),Z6610,(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R u103 (R Z2028 u71 71) 103) u119 119)⟩,⟨(R Z2907 u119 119),(R Z7766 u30 30),(R Z2907 u119 119),(R Z2907 u119 119)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5561,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R Z6686 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2939 121),(R Z7817 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4486 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1193 32),Z5798,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6978 u46 46) u71 71),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z532 79),Z4673,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6138,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2507,(R (R Z7256 u30 30) u64 64),Z2507,Z2507⟩,Z3530⟩,⟨⟨(R u79 Z737 79),Z5188,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u4 Z1825 4),Z6442,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R (R Z7651 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4285,Z35,Z35⟩,⟨Z1018,(R (R Z5666 u102 102) u106 106),Z1018,Z1018⟩,⟨(R Z2159 u46 46),Z6742,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),(R Z4562 u106 106),(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨(R u57 Z1244 57),Z5833,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u78 Z2378 78),(R (R (R Z7033 u46 46) u64 64) u71 71),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3339⟩,⟨⟨(R u68 Z581 68),(R Z5076 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1534 78),(R Z6230 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2602,(R Z7384 u46 46),Z2602,Z2602⟩,Z3613⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5361 u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1862 68),Z6502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R (R Z7701 u31 31) u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4373 u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R Z5688 u102 102),Z1076,Z1076⟩,⟨Z2220,(R Z6828 u64 64),Z2220,Z2220⟩,(R u124 Z3093 124)⟩,⟨⟨(R u68 Z378 68),Z4598,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R Z5989 u30 30),Z1316,Z1316⟩,⟨(R u103 (R u79 Z2442 79) 103),Z7107,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3388⟩,⟨⟨(R u78 Z635 78),(R Z5130 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1689 65),(R Z6309 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,(R Z7467 u64 64),Z2667,Z2667⟩,Z3649⟩,⟨⟨Z859,Z5397,Z859,Z859⟩,⟨(R Z1945 u46 46),(R (R Z6554 u30 30) u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2880 u64 64),(R (R Z7750 u30 30) u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4402,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R Z5764 u106 106),Z1123,Z1123⟩,⟨Z2244,(R Z6882 u64 64),Z2244,Z2244⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1349 27),(R (R Z6062 u30 30) u71 71),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2487,(R (R Z7169 u46 46) u64 64),Z2487,Z2487⟩,Z3446⟩,⟨⟨(R u78 Z691 78),Z5161,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6364 u30 30),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u124 Z2709 124),(R Z7545 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3725⟩,⟨⟨Z913,(R Z5530 u102 102),Z913,Z913⟩,⟨Z2044,(R Z6626 u64 64),Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R (R Z7775 u31 31) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4183,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z5567,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2121 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7832 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z225 u71 71),(R Z4491 u102 102),(R Z225 u71 71),(R Z225 u71 71)⟩,⟨(R Z1205 u23 23),Z5805,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2321 u61 61),(R (R (R Z6997 u30 30) u46 46) u71 71),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u4 Z551 4),Z4680,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6166 u64 64),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3563⟩,⟨⟨(R u79 Z744 79),Z5332,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1833 4),(R Z6453 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z7666 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4290,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5672 u102 102),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2189,(R Z6754 u30 30),Z2189,Z2189⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z340 4),(R Z4568 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5843,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,Z3353⟩,⟨⟨(R u68 Z590 68),Z5082,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1544,Z6250,Z1544,Z1544⟩,⟨Z2611,(R (R Z7394 u46 46) u64 64),Z2611,Z2611⟩,Z3619⟩,⟨⟨(R u79 Z791 79),(R Z5376 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u53 Z1879 53),(R Z6530 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R Z7714 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4382 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1100 u30 30),(R Z5694 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2225,(R Z6845 u30 30),Z2225,Z2225⟩,(R u124 Z3097 124)⟩,⟨⟨(R u1 Z389 1),Z4606,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,Z6010,Z1325,Z1325⟩,⟨Z2461,(R Z7124 u46 46),Z2461,Z2461⟩,Z3415⟩,⟨⟨(R u79 Z641 79),(R Z5134 u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1703 65),Z6326,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u60 60),(R Z7482 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3675⟩,⟨⟨Z885,Z5404,Z885,Z885⟩,⟨(R Z1949 u46 46),(R (R Z6565 u30 30) u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2899,(R Z7756 u30 30),Z2899,Z2899⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4408,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,(R Z5770 u106 106),Z1127,Z1127⟩,⟨(R Z2266 u60 60),(R Z6904 u71 71),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R (R Z3183 u30 30) u46 46) u61 61)⟩,⟨⟨(R Z461 u14 14),Z4651,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z6082 u71 71),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2493,Z7191,Z2493,Z2493⟩,Z3472⟩,⟨⟨(R u78 Z695 78),Z5167,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1788 u39 39),(R Z6386 u46 46),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2722 53),Z7567,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3730⟩,⟨⟨Z917,(R Z5545 u106 106),Z917,Z917⟩,⟨(R Z2053 u39 39),Z6642,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2927 57),(R (R (R Z7793 u31 31) u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4144 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4161,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z956 87),Z5552,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u103 Z2065 103),(R Z6658 u46 46),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2932 121),(R Z7802 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4474 u102 102) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1166 87),(R Z5779 u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u124 Z2276 124),(R Z6934 u71 71),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3200⟩,⟨⟨(R u78 Z472 78),Z4658,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z6100 u64 64) u71 71),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2498,(R Z7234 u46 46),Z2498,Z2498⟩,Z3491⟩,⟨⟨(R u78 Z700 78),Z5174,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1799,(R Z6409 u30 30),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R (R Z7601 u31 31) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4267 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z5575,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2131 u106 106),(R Z6716 u71 71),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7843 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4500 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1218 87),Z5819,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2332,(R (R Z7015 u64 64) u71 71),Z2332,Z2332⟩,Z3318⟩,⟨⟨(R u4 Z561 4),Z4694,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z6193 u30 30),Z1496,Z1496⟩,⟨Z2560,(R Z7333 u30 30),Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u79 Z754 79),(R (R Z5353 u102 102) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1848 68),(R Z6478 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R Z7682 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4296,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5678 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z351 4),(R Z4574 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),Z5858,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u103 Z2429 103),Z7070,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3375⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5107,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1623 32),Z6274,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,(R Z7433 u64 64),Z2649,Z2649⟩,Z3637⟩,⟨⟨Z833,Z5386,Z833,Z833⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6541 u30 30),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2805 u102 102),(R Z7728 u46 46),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4390,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5754 u106 106),Z1110,Z1110⟩,⟨Z2237,Z6861,Z2237,Z2237⟩,(R u124 Z3102 124)⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z6034 u71 71),Z1331,Z1331⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7136 u30 30) u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3424⟩,⟨⟨(R u78 Z684 78),(R Z5151 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1729,(R Z6346 u64 64),Z1729,Z1729⟩,⟨(R u124 Z2697 124),Z7510,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3692⟩,⟨⟨Z897,(R (R Z5522 u102 102) u106 106),Z897,Z897⟩,⟨(R (R u103 Z2024 103) u119 119),(R (R Z6600 u31 31) u64 64),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨Z2904,(R (R Z7762 u30 30) u64 64),Z2904,Z2904⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4168,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z5557,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2082 u102 102),(R Z6672 u64 64),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z2936 121),(R Z7813 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4482 u102 102),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u119 119),Z5792,(R (R u87 (R Z1180 u71 71) 87) u119 119),(R (R u87 (R Z1180 u71 71) 87) u119 119)⟩,⟨(R Z2290 u106 106),(R (R Z6958 u64 64) u71 71),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3208⟩,⟨⟨(R Z515 u15 15),Z4666,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6126,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2504,(R Z7252 u30 30),Z2504,Z2504⟩,Z3500⟩,⟨⟨(R u79 Z732 79),Z5181,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨(R (R u53 Z2736 53) u61 61),Z7641,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4276 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5663 u102 102) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2156,Z6733,Z2156,Z2156⟩,⟨(R u57 Z2956 57),(R Z7852 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4556 u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1235,Z5826,Z1235,Z1235⟩,⟨Z2345,(R (R Z7030 u64 64) u71 71),Z2345,Z2345⟩,Z3327⟩,⟨⟨(R u68 Z574 68),Z4704,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1531,Z6214,Z1531,Z1531⟩,⟨Z2585,(R (R Z7358 u30 30) u46 46),Z2585,Z2585⟩,Z3594⟩,⟨⟨Z758,(R Z5357 u102 102),Z758,Z758⟩,⟨(R u68 Z1857 68),(R Z6492 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),(R Z7694 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4300,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5683 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2216,Z6821,Z2216,Z2216⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z372 68),(R Z4584 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),Z5970,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z7081 u64 64),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,Z3384⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5113,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6298,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2662 u119 119),(R (R Z7452 u30 30) u64 64),(R Z2662 u119 119),(R Z2662 u119 119)⟩,Z3644⟩,⟨⟨(R u65 Z849 65),Z5392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z6549 u30 30),Z1928,Z1928⟩,⟨Z2859,(R (R (R Z7740 u30 30) u31 31) u64 64),Z2859,Z2859⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4396,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z5761 u106 106),Z1116,Z1116⟩,⟨Z2241,(R Z6879 u46 46),Z2241,Z2241⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z427 65),Z4630,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z6054 u71 71),Z1338,Z1338⟩,⟨Z2483,(R Z7159 u46 46),Z2483,Z2483⟩,Z3441⟩,⟨⟨(R u78 Z688 78),Z5157,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1741,Z6358,Z1741,Z1741⟩,⟨(R u124 Z2703 124),(R (R Z7530 u30 30) u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3712⟩,⟨⟨Z905,(R Z5526 u102 102),Z905,Z905⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u119 119),(R Z6614 u46 46),(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R u103 (R Z2029 u71 71) 103) u119 119)⟩,⟨(R Z2908 u119 119),(R (R Z7767 u30 30) u64 64),(R Z2908 u119 119),(R Z2908 u119 119)⟩,(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4175,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5562,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2095 57),(R Z6688 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),Z7821,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4487 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1196 32),Z5800,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6981 u64 64) u71 71),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z543 u91 91),Z4674,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6146,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7261 u31 31) u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨(R u79 Z738 79),(R Z5328 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1827 4),(R Z6446 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R (R Z7656 u31 31) u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4286,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5667 u102 102) u106 106),Z1023,Z1023⟩,⟨Z2160,(R Z6744 u46 46),Z2160,Z2160⟩,(R u121 Z2977 121)⟩,⟨⟨Z334,(R Z4564 u106 106),Z334,Z334⟩,⟨(R u57 Z1245 57),Z5838,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u78 Z2384 78),(R Z7034 u71 71),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3341⟩,⟨⟨(R u68 Z586 68),Z5079,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1535,(R Z6232 u64 64),Z1535,Z1535⟩,⟨Z2607,(R Z7387 u64 64),Z2607,Z2607⟩,Z3614⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5373 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1863 68),Z6510,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R Z7703 u31 31),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4374 u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1088,(R Z5689 u102 102),Z1088,Z1088⟩,⟨Z2222,Z6831,Z2222,Z2222⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z379 68),Z4600,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R Z5990 u30 30),Z1317,Z1317⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z7114 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3390⟩,⟨⟨(R u79 Z637 79),(R Z5131 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1692 65),(R Z6310 u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,(R Z7473 u64 64),Z2672,Z2672⟩,Z3651⟩,⟨⟨Z864,Z5398,Z864,Z864⟩,⟨(R Z1946 u46 46),(R Z6557 u30 30),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2881 u64 64),(R (R Z7753 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4403,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,(R Z5766 u106 106),Z1124,Z1124⟩,⟨Z2247,(R Z6883 u64 64),Z2247,Z2247⟩,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨Z436,Z4642,Z436,Z436⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z6070 u71 71),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨Z2488,Z7170,Z2488,Z2488⟩,Z3469⟩,⟨⟨(R u78 Z692 78),Z5163,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6370,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u124 Z2710 124),(R Z7553 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3726⟩,⟨⟨Z914,(R Z5542 u106 106),Z914,Z914⟩,⟨Z2046,(R Z6628 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2917 57),(R (R Z7783 u31 31) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4184,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z5568,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2123 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7837 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z228,(R Z4493 u102 102),Z228,Z228⟩,⟨(R u87 Z1209 87),Z5807,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2322,(R (R Z6998 u30 30) u71 71),Z2322,Z2322⟩,(R u124 Z3302 124)⟩,⟨⟨(R u4 Z554 4),Z4686,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R Z6168 u64 64),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7283 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3566⟩,⟨⟨(R u79 Z747 79),Z5333,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1834 4),(R Z6454 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z7671,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4291,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5673 u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2193,(R Z6760 u46 46),Z2193,Z2193⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z341 4),(R Z4569 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5845,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,Z7042,Z2402,Z2402⟩,Z3355⟩,⟨⟨(R u68 Z592 68),Z5084,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),(R Z6253 u30 30),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2623,(R Z7397 u64 64),Z2623,Z2623⟩,Z3620⟩,⟨⟨(R u79 Z793 79),(R Z5378 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u53 Z1881 53),(R Z6532 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2783 117),(R Z7719 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4384 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),(R Z5696 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2230,(R (R Z6847 u30 30) u64 64),Z2230,Z2230⟩,(R u124 Z3098 124)⟩,⟨⟨(R u1 Z392 1),Z4608,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z6014 u46 46),Z1326,Z1326⟩,⟨Z2463,Z7126,Z2463,Z2463⟩,Z3417⟩,⟨⟨(R u78 Z679 78),(R Z5136 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1706,Z6330,Z1706,Z1706⟩,⟨(R Z2691 u60 60),(R Z7484 u46 46),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3677⟩,⟨⟨Z887,Z5406,Z887,Z887⟩,⟨(R Z1950 u46 46),(R (R Z6566 u30 30) u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2900,(R (R Z7758 u30 30) u64 64),Z2900,Z2900⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4413,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z5772 u106 106),Z1128,Z1128⟩,⟨(R Z2267 u60 60),(R Z6910 u71 71),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z462 u14 14),Z4652,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,(R (R Z6086 u46 46) u71 71),Z1394,Z1394⟩,⟨Z2494,(R Z7198 u46 46),Z2494,Z2494⟩,Z3475⟩,⟨⟨(R u78 Z696 78),Z5168,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z7576,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3732⟩,⟨⟨(R u27 Z919 27),(R Z5546 u106 106),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R Z2055 u39 39),Z6646,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2928 57),(R (R Z7796 u31 31) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4150 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4162,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),Z5553,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2066 103),Z6662,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2933 121),Z7806,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4475 u102 102) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u87 Z1177 87) u119 119),(R Z5781 u106 106),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨(R u124 Z2278 124),(R Z6940 u71 71),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3205⟩,⟨⟨(R u78 Z478 78),Z4659,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1406 32),Z6110,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2501,(R Z7237 u64 64),Z2501,Z2501⟩,Z3493⟩,⟨⟨(R u78 Z701 78),Z5176,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u103 Z1802 103),(R Z6410 u30 30),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2731 53),(R (R Z7629 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4268 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5577,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2138,(R Z6725 u71 71),Z2138,Z2138⟩,⟨(R u57 Z2953 57),(R (R Z7845 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4506 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1221,Z5821,Z1221,Z1221⟩,⟨Z2334,(R (R Z7021 u64 64) u71 71),Z2334,Z2334⟩,Z3319⟩,⟨⟨(R u4 Z563 4),Z4696,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,(R Z6194 u30 30),Z1497,Z1497⟩,⟨Z2576,(R Z7339 u46 46),Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u79 (R Z755 u71 71) 79),(R Z5354 u102 102),(R u79 (R Z755 u71 71) 79),(R u79 (R Z755 u71 71) 79)⟩,⟨(R u68 Z1851 68),Z6486,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),(R Z7683 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4297,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5680 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2210 u59 59),Z6791,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z352 4),(R Z4575 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,Z5864,Z1288,Z1288⟩,⟨(R u79 Z2431 79),Z7071,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5108,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6278 u46 46),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2659,(R Z7440 u46 46),Z2659,Z2659⟩,Z3639⟩,⟨⟨(R u65 Z840 65),Z5388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6542 u30 30),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2807 53),(R (R Z7729 u46 46) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4392,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R Z5755 u106 106),Z1113,Z1113⟩,⟨Z2238,(R Z6868 u64 64),Z2238,Z2238⟩,(R u124 Z3103 124)⟩,⟨⟨(R u65 Z421 65),Z4626,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z6042 u71 71),Z1335,Z1335⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7148 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3425⟩,⟨⟨(R u78 Z685 78),(R Z5152 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1734,(R Z6348 u64 64),Z1734,Z1734⟩,⟨Z2698,Z7514,Z2698,Z2698⟩,Z3696⟩,⟨⟨Z899,(R Z5523 u102 102),Z899,Z899⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u119 119),Z6602,(R (R u103 (R Z2026 u71 71) 103) u119 119),(R (R u103 (R Z2026 u71 71) 103) u119 119)⟩,⟨Z2905,(R (R Z7763 u30 30) u46 46),Z2905,Z2905⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4169,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z5559,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2083,(R Z6674 u46 46),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R Z7814 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4484 u102 102),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u119 119),Z5794,(R (R u87 (R Z1181 u71 71) 87) u119 119),(R (R u87 (R Z1181 u71 71) 87) u119 119)⟩,⟨Z2295,(R (R Z6970 u64 64) u71 71),Z2295,Z2295⟩,Z3209⟩,⟨⟨(R u79 Z520 79),Z4667,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1447,(R Z6129 u30 30),Z1447,Z1447⟩,⟨Z2505,(R (R Z7253 u30 30) u46 46),Z2505,Z2505⟩,Z3501⟩,⟨⟨(R u79 Z734 79),Z5183,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z7647 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4278,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5664 u102 102) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2157 u46 46),Z6737,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4558 u106 106),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5828,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2346,(R (R Z7031 u46 46) u71 71),Z2346,Z2346⟩,Z3331⟩,⟨⟨(R u68 Z577 68),Z4714,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),(R Z6218 u46 46),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2598,(R (R Z7361 u30 30) u64 64),Z2598,Z2598⟩,Z3595⟩,⟨⟨(R u32 Z777 32),(R Z5358 u102 102),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1859 68),(R Z6493 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z7695 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4306,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5685 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2217,Z6823,Z2217,Z2217⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z373 68),Z4592,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1313 u30 30),Z5978,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u103 Z2438 103),Z7084,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3385⟩,⟨⟨(R u78 Z631 78),(R (R Z5128 u102 102) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1659,Z6302,Z1659,Z1659⟩,⟨(R Z2665 u119 119),(R (R Z7457 u31 31) u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3645⟩,⟨⟨(R u65 Z851 65),Z5393,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z6550 u30 30),Z1931,Z1931⟩,⟨Z2865,(R (R Z7744 u30 30) u46 46),Z2865,Z2865⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4398,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R Z5762 u106 106),Z1119,Z1119⟩,⟨Z2242,(R (R Z6880 u46 46) u64 64),Z2242,Z2242⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z6058 u71 71),Z1339,Z1339⟩,⟨Z2484,(R Z7162 u64 64),Z2484,Z2484⟩,Z3443⟩,⟨⟨(R u78 Z689 78),Z5158,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6361 u30 30),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2706 124),(R (R Z7538 u31 31) u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3713⟩,⟨⟨Z908,(R Z5527 u102 102),Z908,Z908⟩,⟨Z2030,Z6618,Z2030,Z2030⟩,⟨(R Z2909 u119 119),(R (R Z7768 u30 30) u64 64),(R Z2909 u119 119),(R Z2909 u119 119)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4181,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z5564,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2100 57),(R Z6690 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7822 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4488 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1197 32),Z5802,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6988 u46 46) u71 71),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z546,Z4676,Z546,Z546⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z6150,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7268 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨(R u79 Z741 79),(R Z5330 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1828 4),(R Z6448 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z7661,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4287,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z5668 u102 102) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2161 u46 46),Z6745,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z335 4),(R Z4566 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5839,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u78 Z2390 78),(R (R Z7035 u64 64) u71 71),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3351⟩,⟨⟨(R u68 Z587 68),Z5080,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),Z6234,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2608,(R Z7388 u46 46),Z2608,Z2608⟩,Z3615⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5374 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1864 68),Z6514,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R (R Z7704 u31 31) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4375 u102 102),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1097 u30 30),(R Z5691 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2223,Z6836,Z2223,Z2223⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z384 u71 71),Z4601,(R Z384 u71 71),(R Z384 u71 71)⟩,⟨Z1320,Z5998,Z1320,Z1320⟩,⟨Z2454,(R Z7117 u64 64),Z2454,Z2454⟩,Z3412⟩,⟨⟨(R u79 Z638 79),(R Z5132 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1694 65),Z6318,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2673,(R Z7475 u46 46),Z2673,Z2673⟩,Z3671⟩,⟨⟨Z865,Z5399,Z865,Z865⟩,⟨Z1947,(R Z6561 u30 30),Z1947,Z1947⟩,⟨(R Z2883 u64 64),(R Z7754 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4404,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,(R Z5768 u106 106),Z1125,Z1125⟩,⟨Z2253,(R Z6890 u71 71),Z2253,Z2253⟩,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R Z6074 u71 71),(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨Z2491,(R Z7172 u64 64),Z2491,Z2491⟩,Z3470⟩,⟨⟨(R u78 Z693 78),Z5165,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨Z2715,(R Z7562 u46 46),Z2715,Z2715⟩,Z3727⟩,⟨⟨Z915,(R Z5543 u106 106),Z915,Z915⟩,⟨Z2050,Z6634,Z2050,Z2050⟩,⟨(R u57 Z2918 57),(R (R Z7786 u31 31) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4258,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z5570,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2125 121),(R Z6706 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R (R Z7839 u46 46) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4494 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1211 87),Z5812,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2325,(R (R (R Z7000 u30 30) u64 64) u71 71),Z2325,Z2325⟩,(R u124 Z3307 124)⟩,⟨⟨(R u4 Z555 4),Z4687,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z6174,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7289 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3568⟩,⟨⟨(R u79 Z750 79),Z5334,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),(R Z7672 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4292,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5674 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2194,(R Z6763 u64 64),Z2194,Z2194⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),(R Z4570 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5848,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2404 63),(R Z7043 u30 30),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3357⟩,⟨⟨Z595,Z5086,Z595,Z595⟩,⟨(R u78 Z1546 78),(R Z6254 u30 30),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2634 u59 59),(R Z7407 u46 46),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3632⟩,⟨⟨(R u78 Z797 78),(R Z5380 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1888 53),(R (R Z6533 u30 30) u31 31),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),Z7720,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4386,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1102 u30 30),(R Z5698 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2233,(R (R Z6852 u31 31) u46 46),Z2233,Z2233⟩,(R u124 Z3099 124)⟩,⟨⟨(R u1 Z398 1),Z4614,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R Z6026 u64 64),Z1328,Z1328⟩,⟨Z2472,(R Z7132 u30 30),Z2472,Z2472⟩,Z3418⟩,⟨⟨(R u78 Z681 78),(R Z5148 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1712,(R Z6334 u46 46),Z1712,Z1712⟩,⟨(R Z2692 u60 60),(R (R Z7485 u46 46) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3689⟩,⟨⟨Z888,Z5408,Z888,Z888⟩,⟨(R u103 Z2004 103),(R (R Z6568 u30 30) u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2901,(R (R Z7759 u30 30) u46 46),Z2901,Z2901⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4414,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1156 87),(R Z5774 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2268 u60 60),(R (R Z6916 u64 64) u71 71),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3197⟩,⟨⟨Z464,Z4653,Z464,Z464⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z6090 u71 71),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2495,(R Z7201 u64 64),Z2495,Z2495⟩,Z3485⟩,⟨⟨(R u78 Z697 78),Z5170,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1790 u39 39),(R Z6398 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2725 53),Z7586,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3733⟩,⟨⟨(R Z940 u23 23),(R Z5547 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u103 Z2061 103),(R Z6650 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z7797,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,(R Z4152 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4164,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5554,Z970,Z970⟩,⟨Z2073,Z6666,Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R Z7811 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4476 u102 102) u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),(R Z5784 u106 106),(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩,⟨(R u124 Z2285 124),(R Z6944 u71 71),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3206⟩,⟨⟨(R Z490 u106 106),Z4660,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),Z6118,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2502,(R Z7244 u46 46),Z2502,Z2502⟩,Z3495⟩,⟨⟨(R u78 Z702 78),Z5178,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u103 Z1803 103),Z6418,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2732 53),(R Z7639 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4274 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5579,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2145,(R (R Z6727 u46 46) u71 71),Z2145,Z2145⟩,⟨(R u57 Z2954 57),(R (R Z7850 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4508 u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1224,Z5823,Z1224,Z1224⟩,⟨Z2342,(R (R Z7026 u64 64) u71 71),Z2342,Z2342⟩,Z3321⟩,⟨⟨(R u4 Z564 4),Z4701,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,Z6202,Z1498,Z1498⟩,⟨Z2581,(R Z7342 u64 64),Z2581,Z2581⟩,Z3591⟩,⟨⟨(R u79 (R Z756 u71 71) 79),(R Z5355 u102 102),(R u79 (R Z756 u71 71) 79),(R u79 (R Z756 u71 71) 79)⟩,⟨(R u68 Z1853 68),(R Z6489 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4298,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5681 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2212 u59 59),(R Z6792 u64 64),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z353 4),(R Z4576 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R Z5914 u30 30),Z1302,Z1302⟩,⟨(R u103 Z2432 103),Z7076,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3380⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5109,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6290 u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2660 u119 119),(R (R Z7449 u30 30) u46 46),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3641⟩,⟨⟨(R u65 Z843 65),Z5390,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),(R Z6545 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z7730,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4393,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R Z5757 u106 106),Z1114,Z1114⟩,⟨Z2239,(R Z6873 u64 64),Z2239,Z2239⟩,(R u124 Z3104 124)⟩,⟨⟨(R u65 Z422 65),Z4628,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z6046 u71 71),Z1336,Z1336⟩,⟨Z2481,(R Z7151 u64 64),Z2481,Z2481⟩,Z3427⟩,⟨⟨(R u78 Z686 78),(R Z5153 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1735,Z6350,Z1735,Z1735⟩,⟨(R u124 Z2700 124),(R Z7518 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3707⟩,⟨⟨Z901,(R Z5524 u102 102),Z901,Z901⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u119 119),Z6606,(R (R u103 (R Z2027 u71 71) 103) u119 119),(R (R u103 (R Z2027 u71 71) 103) u119 119)⟩,⟨(R Z2906 u119 119),(R (R (R Z7765 u30 30) u46 46) u64 64),(R Z2906 u119 119),(R Z2906 u119 119)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4170,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z5560,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),Z6678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2938 121),(R Z7816 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4485 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5796,Z1182,Z1182⟩,⟨Z2308,(R Z6976 u71 71),Z2308,Z2308⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u79 Z526 79),Z4668,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1464,(R Z6130 u30 30),Z1464,Z1464⟩,⟨Z2506,(R Z7254 u30 30),Z2506,Z2506⟩,Z3527⟩,⟨⟨(R u79 Z735 79),Z5185,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1822 4),(R Z6434 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7649 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4284,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5665 u102 102) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2158 u46 46),Z6740,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),(R Z4560 u106 106),(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u57 Z1242 57),Z5830,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,(R (R Z7032 u46 46) u71 71),Z2347,Z2347⟩,Z3337⟩,⟨⟨(R u68 Z580 68),Z4716,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z6222,Z1533,Z1533⟩,⟨Z2601,(R Z7376 u64 64),Z2601,Z2601⟩,Z3596⟩,⟨⟨(R u32 Z778 32),(R Z5359 u102 102),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1860 68),(R Z6494 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4308,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5687 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2219,(R Z6825 u46 46),Z2219,Z2219⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z377 68),Z4596,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,Z5986,Z1315,Z1315⟩,⟨(R u79 Z2440 79),Z7087,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3386⟩,⟨⟨(R u78 Z633 78),(R Z5129 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z7464 u46 46),Z2666,Z2666⟩,Z3647⟩,⟨⟨(R u65 Z854 65),Z5395,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z6553 u30 30) u46 46),Z1937,Z1937⟩,⟨Z2878,(R (R Z7747 u30 30) u64 64),Z2878,Z2878⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4401,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,(R Z5763 u106 106),Z1121,Z1121⟩,⟨Z2243,Z6881,Z2243,Z2243⟩,Z3158⟩,⟨⟨(R u65 Z430 65),Z4634,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,(R (R Z6061 u30 30) u71 71),Z1340,Z1340⟩,⟨Z2485,(R Z7168 u46 46),Z2485,Z2485⟩,Z3445⟩,⟨⟨(R u78 Z690 78),Z5159,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1762 u106 106),(R Z6362 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2707 124),(R Z7542 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3719⟩,⟨⟨Z911,(R Z5528 u102 102),Z911,Z911⟩,⟨Z2042,Z6622,Z2042,Z2042⟩,⟨(R Z2910 u119 119),(R (R Z7772 u31 31) u46 46),(R Z2910 u119 119),(R Z2910 u119 119)⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5566,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2102 57),(R Z6694 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R (R Z7829 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4490 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z5803,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6991 u64 64) u71 71),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨(R u4 Z548 4),Z4678,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6154 u46 46),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7279 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩,⟨⟨(R u79 Z743 79),Z5331,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1831 4),Z6450,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),(R Z7663 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4288,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5670 u102 102) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2162 u46 46),(R Z6747 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z339 4),(R Z4567 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5841,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7036 u64 64) u71 71),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3352⟩,⟨⟨(R u68 Z589 68),Z5081,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1543 78),Z6246,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2610,(R Z7393 u46 46),Z2610,Z2610⟩,Z3617⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5375 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1871,(R Z6518 u46 46),Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R Z7708 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4376 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),(R Z5693 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2224,(R Z6842 u30 30),Z2224,Z2224⟩,(R u124 Z3096 124)⟩,⟨⟨Z387,Z4604,Z387,Z387⟩,⟨Z1322,Z6006,Z1322,Z1322⟩,⟨Z2459,Z7122,Z2459,Z2459⟩,Z3413⟩,⟨⟨(R u79 Z640 79),(R Z5133 u102 102),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z7478 u64 64),Z2678,Z2678⟩,Z3674⟩,⟨⟨Z882,Z5401,Z882,Z882⟩,⟨(R Z1948 u46 46),(R Z6562 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2898,(R (R Z7755 u30 30) u46 46),Z2898,Z2898⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4406,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,(R Z5769 u106 106),Z1126,Z1126⟩,⟨Z2264,(R (R Z6900 u64 64) u71 71),Z2264,Z2264⟩,(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64)⟩,⟨⟨Z456,Z4650,Z456,Z456⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R Z6078 u71 71),(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨Z2492,(R Z7178 u30 30),Z2492,Z2492⟩,Z3471⟩,⟨⟨(R u78 Z694 78),Z5166,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1787 u39 39),Z6382,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2721 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨Z916,(R Z5544 u106 106),Z916,Z916⟩,⟨(R Z2052 u39 39),(R Z6638 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2926 57),(R (R Z7787 u31 31) u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4260,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z5572,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2126 121),(R Z6710 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z7841 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z250 u14 14),(R Z4496 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1212 87),Z5817,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2326,(R (R (R Z7008 u31 31) u64 64) u71 71),Z2326,Z2326⟩,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u4 Z557 4),Z4688,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,Z6178,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3570⟩,⟨⟨(R u79 (R Z752 u71 71) 79),Z5336,(R u79 (R Z752 u71 71) 79),(R u79 (R Z752 u71 71) 79)⟩,⟨(R u4 Z1837 4),Z6470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z7674 u46 46),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4293,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5675 u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2196,(R Z6778 u64 64),Z2196,Z2196⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z346 4),(R Z4572 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5853,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2407 63),(R Z7052 u64 64),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3359⟩,⟨⟨Z599,(R Z5103 u102 102),Z599,Z599⟩,⟨(R Z1548 u96 96),Z6262,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2635 u59 59),Z7428,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3633⟩,⟨⟨(R u78 Z799 78),Z5382,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1891 53),(R Z6537 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),(R Z7723 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4388,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,(R Z5700 u102 102),Z1103,Z1103⟩,⟨Z2235,Z6857,Z2235,Z2235⟩,(R u124 Z3100 124)⟩,⟨⟨(R u1 Z404 1),Z4615,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1329,(R Z6028 u64 64),Z1329,Z1329⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7133 u30 30) u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3420⟩,⟨⟨(R u78 Z682 78),(R Z5149 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1717,Z6338,Z1717,Z1717⟩,⟨Z2693,(R Z7488 u64 64),Z2693,Z2693⟩,Z3690⟩,⟨⟨Z894,Z5410,Z894,Z894⟩,⟨(R u103 Z2005 103),(R Z6570 u31 31),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2902,(R Z7760 u30 30),Z2902,Z2902⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4415,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1157 87),(R Z5775 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u124 Z2274 124),(R (R Z6928 u46 46) u71 71),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3198⟩,⟨⟨(R Z466 u14 14),Z4656,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u27 Z1396 27),(R Z6094 u71 71),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2496,(R Z7226 u64 64),Z2496,Z2496⟩,Z3488⟩,⟨⟨(R u78 Z698 78),Z5172,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u103 Z1796 103),(R Z6400 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2726 53),(R Z7595 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3735⟩,⟨⟨(R u87 Z944 87),(R Z5549 u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u103 Z2062 103),(R Z6652 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2930 121),(R Z7799 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4154⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29115 ok29115)
