import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s36714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 1153018272636338212) (lf 90117)) (node (lf 11745419427) (lf 139646433427463) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 1144026463994642508) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 124809335259198) (lf 1663147) (lf 1663147))) (node (node (lf 1646761) (lf 3375481) (lf 120959433932868) (lf 1646761)) (node (lf 26941189316623) (lf 119854821228572) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 138546787582036) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464107209818288) (lf 990900779068473356) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 918829990421299246) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 981880384332185646) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272537) (lf 1144040757646000230) (lf 6510272537) (lf 6510272537)) (node (lf 2072827) (lf 1153018271562596372) (lf 2072827) (lf 2072827))) (node (node (lf 981886983751221386) (lf 125353251864660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341871) (lf 927843784262795322) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1022418280818081818) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1044938477978583066) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3424599) (lf 855787294433984550) (lf 1204359)) (node (lf 11879653543) (lf 1080962874132037660) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 140752723771472) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155085) (lf 3408255) (lf 1153035867104346182) (lf 1155085)) (node (lf 105015105872015) (lf 1144040757645852700) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 8855464093750886432854) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 1153006176531857422) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 98964972666932) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308711) (lf 7896044232040197341236) (lf 12819308711) (lf 12819308711)) (node (lf 14832853203) (lf 1022425976460066828) (lf 14832853203) (lf 14832853203)) (node (lf 9445872513900345131228) (lf 990900779605344276) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10403111055) (lf 117656670634070) (lf 10403111055) (lf 10403111055)) (node (lf 175926021652528) (lf 8486466146488078221370) (lf 175926021652528) (lf 175926021652528)) (node (lf 66527500755045) (lf 124809335013408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391773) (lf 1153011675298037792) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3473761) (lf 120958896963632) (lf 1105927)) (node (lf 1400971) (lf 112158239719452) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 117654187327572) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 990873291277369356) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 9060384796) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 837765196256067630) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 8486529214475047567450) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121131093) (lf 1153022669206519822) (lf 8121131093) (lf 8121131093))) (node (node (lf 1761431) (lf 981886982274367546) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 1144013269855010868) (lf 1515577) (lf 1515577)) (node (lf 1794263) (lf 936826794463068174) (lf 1794263) (lf 1794263)) (node (lf 9445881521099734106302) (lf 6125057705276382412822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509830161) (lf 126450683084805) (lf 6509830161) (lf 6509830161)) (node (lf 55531042086981) (lf 9371972912422530613306) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 1022418281623388198) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 990893083829141536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3359083) (lf 120958897029176) (lf 598057)) (node (lf 15906349233) (lf 126450682986524) (lf 15906349233) (lf 15906349233)) (node (lf 130306155323533) (lf 131948912312404) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 846767998806310924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456911) (lf 126452897726492) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 981880382318870574) (lf 12550824099) (lf 12550824099)) (node (lf 5704933397) (lf 1144040757645852768) (lf 5704933397) (lf 5704933397)) (node (lf 8523800679) (lf 1153006176934510612) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393365) (lf 1135019265209892940) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1144013269855109172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 1044959918052671508) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 7231844337501482516506) (lf 3178761) (lf 3178761))) (node (node (lf 12148056227) (lf 1144039658604183652) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 112156629172300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 124807187726392) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 1153029267484344352) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 855787294299766820) (lf 155659)) (node (lf 1384489) (lf 963865983540641820) (lf 1384489) (lf 1384489)) (node (lf 598085) (lf 9372026965513663807564) (lf 598085) (lf 598085)) (node (lf 8389533805) (lf 140754334236734) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 3473785) (lf 120960239239248) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 131948912312348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448519) (lf 8486484176279750525014) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 1153049057351761932) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 981880385204600878) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460773) (lf 1135002771931267118) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120868937) (lf 1144052852273938552) (lf 8120868937) (lf 8120868937)) (node (lf 2072701) (lf 1153022669609173012) (lf 2072701) (lf 2072701))) (node (node (lf 18143888187405) (lf 131948912214023) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325179) (lf 963872580610719802) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563297027211302) (lf 124809334964250) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 990899680496353306) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7674728331454972461094) (lf 1335443)) (node (lf 12416524453) (lf 102260219002908) (lf 12416524453) (lf 12416524453)) (node (lf 5167996939) (lf 981897976518230094) (lf 5167996939) (lf 5167996939)) (node (lf 7584211047) (lf 17181925596) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461060) (lf 3539327) (lf 1153049061915164752) (lf 9887797112474236461060)) (node (lf 8781442908838841073806) (lf 138546787581980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434513) (lf 9371981935014948159574) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 990879888481452046) (lf 2023635) (lf 2023635))) (node (node (lf 98966248267908) (lf 98964972765236) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577405095) (lf 918833286473154612) (lf 16577405095) (lf 16577405095)) (node (lf 14698569931) (lf 140752723214348) (lf 14698569931) (lf 14698569931)) (node (lf 9335178535360133824700) (lf 140752253517844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269903) (lf 119853210615813) (lf 1269903) (lf 1269903)) (node (lf 175925618933792) (lf 9371909862027747311674) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500755017) (lf 1022408385884373028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211553) (lf 7674593220167616217120) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3391845) (lf 990896383437815856) (lf 581639)) (node (lf 12550758563) (lf 981897974504865820) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 117655797940308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 7010438364923710062604) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 119852807454725) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 8043699246124900122670) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728595) (lf 1080983765390327898) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 7674701296663068655630) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1080966174076698682) (lf 3825410071) (lf 3825410071)) (node (lf 8120639513) (lf 8855401024664405458996) (lf 8120639513) (lf 8120639513)) (node (lf 17114521807) (lf 140754333843470) (lf 17114521807) (lf 17114521807)) (node (lf 17249059068) (lf 936852086653059094) (lf 17249059068) (lf 17249059068))) (node (node (lf 11208532131) (lf 131950321729632) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1080966173204283450) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1049465172316979368) (lf 124809335062566) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244337) (lf 891816091050360864) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253511) (lf 3285391) (lf 1153025970560024632) (lf 1253511)) (node (lf 15906152589) (lf 139646433132572) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 1035953265466703956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419347177) (lf 1153018271025725452) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940557) (lf 8053293063) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 1135002771931168814) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 138546787582048) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 990879888884105236) (lf 17114783959) (lf 17114783959))) (node (node (lf 32437539397651) (lf 113258623926350) (lf 32437539397651) (lf 32437539397651)) (node (lf 9224227824150620029098) (lf 1080962874669400116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 1022407285433204758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 7674593216869081333786) (lf 3293449) (lf 3293449))) (node (node (lf 15369412773) (lf 1080990361923141639) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 112158239785036) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 124809335210040) (lf 1941731) (lf 1941731)) (node (lf 3375425) (lf 1153030366995988512) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3490127) (lf 1044956070835716132) (lf 548883)) (node (lf 7046766631) (lf 1144009971319816220) (lf 7046766631) (lf 7046766631)) (node (lf 860233) (lf 981897974504915022) (lf 860233) (lf 860233)) (node (lf 8389501005) (lf 140752723673156) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 3391869) (lf 140753059151976) (lf 11476770955)) (node (lf 97318524510351) (lf 1035953265466703900) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 9371927891819419615318) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 990873291411587086) (lf 974931) (lf 974931))) (node (node (lf 46732801122323) (lf 95665565057029) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 8855473078959908634670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691900401952093700120) (lf 1022401787203895308) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 208915598884972) (lf 1044938477575929876) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805797007) (lf 981902372551442437) (lf 10805797007) (lf 10805797007)) (node (lf 1564847) (lf 1035930175722389562) (lf 1564847) (lf 1564847)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227927) (lf 140752253567002) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3391835) (lf 7674674293757002055728) (lf 106501)) (node (lf 15637881001) (lf 102262634922012) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 1144027563506270286) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 846754804666581004) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 98964972404764) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 7896017207143898185774) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461164236816) (lf 1135024762164019286) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 6493992582353198022670) (lf 2056371) (lf 2056371))) (node (node (lf 1252047977019793414) (lf 98964972961844) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16577454247) (lf 927840485727911988) (lf 16577454247) (lf 16577454247)) (node (lf 138553297944780) (lf 1022401787338113038) (lf 138553297944780) (lf 138553297944780)) (node (lf 1720444884832141374) (lf 6051252714582900473878) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1564823) (lf 1026940570734198874) (lf 1564823) (lf 1564823)) (node (lf 13624713411) (lf 981886981401952314) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1022424878559035428) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195173) (lf 7010555469509138186272) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3359079) (lf 1153029268558086192) (lf 1630343)) (node (lf 11879669901) (lf 1080977167783411740) (lf 11879669901) (lf 11879669901)) (node (lf 121510062301387) (lf 1026940568519524436) (lf 121510062301387) (lf 121510062301387)) (node (lf 9372026984762097385646) (lf 990876589812301836) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731789) (lf 6442680325) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 927837186387722286) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 1144034160576233562) (lf 6107586627) (lf 6107586627)) (node (lf 16980549861) (lf 5903633724897170210836) (lf 16980549861) (lf 16980549861))) (node (node (lf 204821) (lf 927853682350473292) (lf 204821) (lf 204821)) (node (lf 101716906541208) (lf 981883681256456244) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652608213198) (lf 1022407285298987028) (lf 139652608213198) (lf 139652608213198)) (node (lf 3162371) (lf 1153025968278323222) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 9060679776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1144016568390189114) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 124807187660848) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 140750106132512) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253509) (lf 3482023) (lf 990906279579484216) (lf 1253509)) (node (lf 1062946280492531852) (lf 1035945568885194780) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 1144039658134208596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 936852085981970444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 138546786828295) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741415444) (lf 8486466139891008454702) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134423) (lf 9371981942711529554020) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 990882087907393556) (lf 2023639) (lf 2023639))) (node (node (lf 10404224881745549475850) (lf 1135020364721520718) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685107381) (lf 7896125300132025040954) (lf 12685107381) (lf 12685107381)) (node (lf 134705812644005) (lf 1022425977131155478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 990888685379911706) (lf 3260685) (lf 3260685))) (node (node (lf 56628003266595) (lf 1144040758115811430) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023109831) (lf 963882476886474828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 124807321976894) (lf 1958115) (lf 1958115)) (node (lf 3506497) (lf 140752253616160) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8560081975002093977638) (lf 1204357)) (node (lf 3825606697) (lf 981883680853491740) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 1135020364117213262) (lf 14027399365) (lf 14027399365)) (node (lf 1974509) (lf 140752723689542) (lf 1974509) (lf 1974509))) (node (node (lf 13624270987) (lf 3506557) (lf 1153049060707205182) (lf 13624270987)) (node (lf 105015240155279) (lf 1144039658134208540) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 117655798022230) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 7305586271203111387150) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1144009971790233646) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 1135002771931463726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558312547387064346) (lf 1022413881831981068) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304224653533) (lf 1153025968144105492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319063) (lf 117654187327495) (lf 1319063) (lf 1319063)) (node (lf 4228325425) (lf 1144016568389894202) (lf 4228325425) (lf 4228325425)) (node (lf 9076870068535266394278) (lf 1022421579755667488) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195163) (lf 846766900636844064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3539291) (lf 855787295105073200) (lf 1155205)) (node (lf 3959775243) (lf 981896874993221660) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 9372026966613175435342) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 5903624713299868942348) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 112159246352412) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 7896044228741662457902) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 1080983764853325914) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224480056518695862450) (lf 7674638246268285353998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253527) (lf 927843786745823290) (lf 1253527) (lf 1253527)) (node (lf 1107989974287270038) (lf 98962489638964) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 138553297944780) (lf 1022413881966198798) (lf 138553297944780) (lf 138553297944780)) (node (lf 141304358953151) (lf 7010483406417541988374) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 2214830105) (lf 1144034161046044762) (lf 2214830105) (lf 2214830105)) (node (lf 14161633475) (lf 102262635233338) (lf 14161633475) (lf 14161633475)) (node (lf 108807751488355205353373736) (lf 936838890701586468) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3506535) (lf 1044956071641022512) (lf 204817)) (node (lf 12685025445) (lf 117653516222492) (lf 12685025445) (lf 12685025445)) (node (lf 121509793849485) (lf 1135026961187029076) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 7674566187574735667212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 125353251864604) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 8855364992568851546158) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1144039658134208608) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 112159112298572) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 1035926877187604532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 1022424877485293588) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 1153035863883120662) (lf 3416479) (lf 3416479))) (node (node (lf 10773132748219717271556) (lf 139647037456480) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 927853681478058060) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 124809335144496) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 8560145022098342395936) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3424627) (lf 936853188714823742) (lf 1384593)) (node (lf 1433647) (lf 1144031961552699420) (lf 1433647) (lf 1433647)) (node (lf 44535523139599) (lf 1144040757645852756) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419117745) (lf 7674701295563557027852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659219) (lf 139646432673799) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9371909855430677545006) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510272597) (lf 1080990362460094566) (lf 6510272597) (lf 6510272597)) (node (lf 1024123) (lf 846773496901402644) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 6443139077) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 918836586618650682) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 1022405086678351898) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 1153022670011826202) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794660253702) (lf 138547391594616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8486466157489772093574) (lf 8486484170782192386124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 15235514556) (lf 1859787) (lf 1859787)) (node (lf 3195205) (lf 6789194542823244169252) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 990893084097576996) (lf 155653)) (node (lf 15503515811) (lf 1144052852743716988) (lf 15503515811) (lf 15503515811)) (node (lf 598087) (lf 8486529206778466173004) (lf 598087) (lf 598087)) (node (lf 9224444023323630321834) (lf 1044959920871243838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7379454317793767374980) (lf 3408249) (lf 140750643232836) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1144034160575987740) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 139646433427540) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445818464106941382832) (lf 990906276626694156) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 927837189676056622) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 1026916379263762478) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120885321) (lf 1135039055815180400) (lf 8120885321) (lf 8120885321)) (node (lf 2089211) (lf 846777894947979284) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 126452763508820) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 8486430117691059191866) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 124807187480602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 140750106083354) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3178841) (lf 936852087726800934) (lf 1204363)) (node (lf 12416524455) (lf 98964099989532) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 963883578008715342) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 140751448006736) (lf 2072813) (lf 2072813))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 1153049061244076102) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 131949449314332) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 1026938370838528086) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 98961684070407) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819308695) (lf 837768493180338228) (lf 12819308695) (lf 12819308695)) (node (lf 14832853195) (lf 1022431474018287628) (lf 14832853195) (lf 14832853195)) (node (lf 9445872513900345131196) (lf 990906277163565076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819062935) (lf 1135024762768031830) (lf 12819062935) (lf 12819062935)) (node (lf 175926021652512) (lf 8855401027962940342330) (lf 175926021652512) (lf 175926021652512)) (node (lf 57731273498665) (lf 1044959918857977888) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490077) (lf 6494001599448057430048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 122887) (lf 3490145) (lf 1044938479454978096) (lf 122887)) (node (lf 11745452195) (lf 1144026463994478620) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1026938369496236116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 8559955859918876213260) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892968591) (lf 117653515763717) (lf 13892968591) (lf 13892968591)) (node (lf 132503030849681) (lf 9297996778346138517550) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080978823360118928) (lf 1026940569861783642) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121131061) (lf 936852086116188174) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 102263507648570) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 8043744285419708792884) (lf 3825639449) (lf 3825639449)) (node (lf 17114554575) (lf 1022431474152505358) (lf 17114554575) (lf 17114554575)) (node (lf 141304359002353) (lf 846773497035620374) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10625756950164750401552) (lf 126452763508832) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926090784102505085681668) (lf 8855473085556978401338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461640) (lf 124807187578918) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 1153022670414479392) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 140750106329144) (lf 79791760605869320014184452)) (node (lf 15906250893) (lf 131948912214044) (lf 15906250893) (lf 15906250893)) (node (lf 121509793800333) (lf 8053850196) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363537) (lf 1153012773467504652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940559) (lf 131950321729564) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 95663954755630) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 131949449314400) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 6051252713483388846100) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 1144026464464650316) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 1026919679140855860) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 140752723279892) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 990879889286758426) (lf 3211529) (lf 3211529))) (node (node (lf 15369281699) (lf 1144039658738401380) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 1026932871938080844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 1022424879901212728) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 7674737335355692335136) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3490125) (lf 140750106165284) (lf 286731)) (node (lf 2751782949) (lf 95663954444316) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 1135019264605880396) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 1022431477776384068) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 3187075) (lf 140751448539216) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 8053850140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 8855419057754612645974) (lf 114912858267791) (lf 114912858267791)) (node (lf 958547) (lf 6493920524759159963662) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 1026916381478387758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 1144009971320225838) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120868889) (lf 1022395190134030348) (lf 8120868889) (lf 8120868889)) (node (lf 1711436586065756268) (lf 855787293226024980) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279039888305635348) (lf 8926462036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 981886979388637242) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 1044959918455324698) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326229) (lf 990900780007997466) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3293529) (lf 140752253665318) (lf 1597587)) (node (lf 15637749925) (lf 963872580610506780) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1080977167783559246) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 140753059471464) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731940491) (lf 9059926021) (lf 140753059414120) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 139646433427484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 1080981566367072342) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 8560009904213916385294) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 918833288083767348) (lf 16577405079) (lf 16577405079)) (node (lf 14698569883) (lf 140754333827084) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 1153049057888632852) (lf 2089087) (lf 2089087))) (node (node (lf 1564827) (lf 119855693693018) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 981886979791339578) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 1022413883442593828) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3424613) (lf 1153025970023153712) (lf 1171591)) (node (lf 12550758539) (lf 113256140750876) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 1135024762163740756) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 990874390789013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 119855693643804) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 918829987938271278) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 9298239996915272777818) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 1153025967741452302) (lf 7852564565) (lf 7852564565))) (node (node (lf 204823) (lf 102263507845178) (lf 204823) (lf 204823)) (node (lf 11511308765289616048152) (lf 963869284357554228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1761487) (lf 1022399588717477908) (lf 1761487) (lf 1761487)) (node (lf 141304291885296) (lf 120958896750614) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12013838499) (lf 8053850117) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 9298239979323086733370) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110232232) (lf 1044959919260631078) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309873) (lf 936852087324147744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384583) (lf 3375473) (lf 7674728341350577111096) (lf 1384583)) (node (lf 15906349197) (lf 981902372551442460) (lf 15906349197) (lf 15906349197)) (node (lf 8117504253868195217548) (lf 1080989262411497556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 846777894411108364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879587985) (lf 9060679708) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 1144009971320127534) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839052823) (lf 139646433427552) (lf 5839052823) (lf 5839052823)) (node (lf 2089207) (lf 1153009475469443092) (lf 2089207) (lf 2089207))) (node (node (lf 32437539397643) (lf 1035941172919189582) (lf 32437539397643) (lf 32437539397643)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076771388835266596) (lf 1022408384944848918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 1153012774407028762) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 1080990363466727526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 1135019264605585484) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056429) (lf 1044959920468590648) (lf 2056429) (lf 2056429)) (node (lf 3408193) (lf 990906277968871456) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 140752253648932) (lf 548899)) (node (lf 3288670245) (lf 927840484519739420) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 113256140800078) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 1022431477910601798) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3416479) (lf 990906279982137406) (lf 13624254603)) (node (lf 105015240155303) (lf 1080989262411497500) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198023) (lf 1026938369496318038) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 5903633721598635327502) (lf 974899) (lf 974899))) (node (node (lf 46731190542357) (lf 95666438078510) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1035923579860729902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900407449786056728) (lf 1022405085738827788) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1711436586065756268) (lf 140750106034196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1319067) (lf 981902375437156438) (lf 1319067) (lf 1319067)) (node (lf 17114325167) (lf 1080966172667183162) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 1022413883174158368) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277079) (lf 1153049058291286042) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3440987) (lf 990893084902883376) (lf 172037)) (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1026933972792016974) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 7674485122781442850828) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 98965106622492) (lf 1171471) (lf 1171471)) (node (lf 3288719401) (lf 810743596881182766) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595533) (lf 1144031961552978006) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7674584203072756809742) (lf 1859795) (lf 1859795))) (node (node (lf 1252047976952643590) (lf 1135006071070359604) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 16577257623) (lf 927840487338524724) (lf 16577257623) (lf 16577257623)) (node (lf 14832845004) (lf 1022405085873045518) (lf 14832845004) (lf 14832845004)) (node (lf 1720444884832075838) (lf 6125039690877872898070) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1564815) (lf 1080983766262743130) (lf 1564815) (lf 1564815)) (node (lf 14161584323) (lf 1026922976333529146) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 1022425978070679588) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 7231916398394055458848) (lf 3227941) (lf 3227941)))) (node (node (node (lf 139271) (lf 3408231) (lf 1153030368069730352) (lf 139271)) (node (lf 12684976293) (lf 113257751363612) (lf 12684976293) (lf 12684976293)) (node (lf 114912724082829) (lf 1035947767908483156) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1153006176397639692) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 8926265372) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 7896134300734210031662) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 1035953265466703968) (lf 6107586579) (lf 6107586579)) (node (lf 16980549813) (lf 6789077440436839301140) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825475609) (lf 112155823800325) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 981883682867068980) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 1022408384810631188) (lf 6510223393) (lf 6510223393)) (node (lf 3195139) (lf 7674737329858134196246) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 138547391594592) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 9372080998813587701818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1007725) (lf 138001327194160) (lf 1007725) (lf 1007725)) (node (lf 3506485) (lf 7305766425083811184672) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384581) (lf 3506545) (lf 1153035866164822072) (lf 1384581)) (node (lf 1062952877965000844) (lf 1080981565829988380) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 1080990361923141716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419314385) (lf 120958896668684) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 138547525812252) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447603) (lf 8855401021365870575662) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650887) (lf 9372026978707803340900) (lf 16577650887) (lf 16577650887)) (node (lf 8121147449) (lf 1153011674492731412) (lf 8121147449) (lf 8121147449))) (node (node (lf 10404368996933625331722) (lf 1144027563976278094) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139100906021045) (lf 8043699252721969889338) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 1022431474689376278) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 1153018271965249562) (lf 3326221) (lf 3326221))) (node (node (lf 10846892702916925472774) (lf 1135039056419192944) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7896134315035445444742) (lf 8855401037858544992332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 124807724630084) (lf 2056431) (lf 2056431)) (node (lf 3522881) (lf 1153049058693939232) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 1153018272770555942) (lf 1335429)) (node (lf 7046832169) (lf 98962489376796) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1144027563506171982) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 124809335406672) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476885643) (lf 3539325) (lf 8560226106682844512324) (lf 11476885643)) (node (lf 131404458762415) (lf 1080990361923141660) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714383) (lf 1135024762163822678) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 7674521152677973508110) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83418980840614172431630340) (lf 837768495663366196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819308723) (lf 1144009971320422446) (lf 12819308723) (lf 12819308723)) (node (lf 1558312547386998810) (lf 1022418279878557708) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304224522429) (lf 7674728321559367811092) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12819112079) (lf 117656804655190) (lf 12819112079) (lf 12819112079)) (node (lf 4228325409) (lf 8043744288718243676218) (lf 4228325409) (lf 4228325409)) (node (lf 9076870067985174806694) (lf 1022424878290599968) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244315) (lf 7231862355198526914592) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3318163) (lf 882808892869345328) (lf 1220741)) (node (lf 1433771) (lf 112156629106716) (lf 1433771) (lf 1433771)) (node (lf 14698504387) (lf 1135020364117508174) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105863934074886) (lf 113258757996572) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 7583703057) (lf 8043618181331607306286) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579089) (lf 119854821277786) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007157) (lf 990888684574605326) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 102263507550266) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675349635222) (lf 1080962874132299828) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16913244364) (lf 124807187382286) (lf 16913244364) (lf 16913244364)) (node (lf 17249067247) (lf 7305631311597431685142) (lf 17249067247) (lf 17249067247))) (node (node (lf 2214830097) (lf 125353251864672) (lf 2214830097) (lf 2214830097)) (node (lf 8338874188302428700867) (lf 1135009369001033786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 124809335046180) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211559) (lf 1153018272367902752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3228009) (lf 140752253747248) (lf 335889)) (node (lf 11879620749) (lf 119852807913500) (lf 11879620749) (lf 11879620749)) (node (lf 121510062301381) (lf 1144034160575987796) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 990879888347234316) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 125351036682247) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 927837188803641390) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 1080990361923141728) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 846761402273316884) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 1026932874152804428) (lf 10805780631) (lf 10805780631)) (node (lf 11585104751532957909018) (lf 1080962874132398132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876195) (lf 1022425976996937748) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 140752253534230) (lf 3514795) (lf 3514795))) (node (node (lf 10773348921001831055364) (lf 1080989263820882020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 9371873843126332932172) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 1153025968949411872) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3506547) (lf 120959031279678) (lf 1646737)) (node (lf 34637904994347) (lf 119853210615836) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523106831) (lf 131949449314388) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014928) (lf 990896381021896716) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 139647037456412) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 981880382721572910) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885333) (lf 9298240003512342544486) (lf 8120885333) (lf 8120885333)) (node (lf 1040507) (lf 7231916391796985692180) (lf 1040507) (lf 1040507))) (node (node (lf 14698373275) (lf 8926265428) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 1022407285701640218) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 855787293628678170) (lf 3260687) (lf 3260687))) (node (node (lf 10847144907794593103878) (lf 138546787581959) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 981896877006602316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 127558584074344) (lf 1859755) (lf 1859755)) (node (lf 3260741) (lf 846773497975144484) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 8560118002699601379364) (lf 548869)) (node (lf 15503581351) (lf 918829986595848220) (lf 15503581351) (lf 15503581351)) (node (lf 7047028807) (lf 1026932873280389196) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 140750239850558) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3424633) (lf 936857586761334854) (lf 1138699)) (node (lf 34637770743823) (lf 125351037239324) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920480632667160590) (lf 1144052852273938516) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818463007429755056) (lf 1153035863212032012) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 95666437783598) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 1080959575597514798) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510256201) (lf 1144046255204139120) (lf 6510256201) (lf 6510256201)) (node (lf 2056411) (lf 990893083023835156) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236557) (lf 131948912214021) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 8855364999165921312826) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798918) (lf 1022425977399590938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 990896381961420826) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3211609) (lf 140750106181670) (lf 1335435)) (node (lf 15637749927) (lf 1144013269854748700) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 9298122896727891165262) (lf 5167996995) (lf 5167996995)) (node (lf 1941709) (lf 127558584336488) (lf 1941709) (lf 1941709))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 1044956073788506192) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 1135039055815114780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412361) (lf 8855473100950141190230) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 846764700405596174) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 963869285229969460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454265) (lf 918833285667848244) (lf 16577454265) (lf 16577454265)) (node (lf 14832853147) (lf 124809334849548) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345000124) (lf 8560226080294565445652) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 1144031961552699397) (lf 1269911) (lf 1269911)) (node (lf 175926021586976) (lf 963872582892437562) (lf 175926021586976) (lf 175926021586976)) (node (lf 66528037642343) (lf 140752723378208) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522845) (lf 846768000148488224) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3514795) (lf 140750106263600) (lf 188423)) (node (lf 12550791339) (lf 113255335444508) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386436) (lf 1035945568885194836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 1153002877862707212) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842263877932630150) (lf 117653515763719) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686377) (lf 918829987132964910) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360086160) (lf 8855473103149164445786) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566565) (lf 120958896685070) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 102263641866298) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 963869282746941492) (lf 8120639541) (lf 8120639541)) (node (lf 1794255) (lf 124809334865934) (lf 1794255) (lf 1794255)) (node (lf 141304291885296) (lf 1153018271696814102) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805772432) (lf 126450683084807) (lf 10805772432) (lf 10805772432)) (node (lf 97926681079912863791333380) (lf 1035930176930496570) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461608) (lf 1022425978204897318) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506479) (lf 855787294031331360) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1106053) (lf 3457387) (lf 7674701319752812838968) (lf 1106053)) (node (lf 12684927117) (lf 8053751836) (lf 12684927117) (lf 12684927117)) (node (lf 130305886822541) (lf 138546787385428) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363505) (lf 846773496364531724) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715085) (lf 131950455947292) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1026916379263664174) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1135039055815114848) (lf 5704818709) (lf 5704818709)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 828750302635278484) (lf 113258623828046) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916399583387) (lf 8855473082258443518004) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 1022401787874983958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 8560009910810986151962) (lf 3227913) (lf 3227913))) (node (node (lf 125906229436579) (lf 1080990361923141637) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1035940071327039564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133264657432618) (lf 1022425979412856888) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 990900780410650656) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3408207) (lf 7674701308757696561188) (lf 548875)) (node (lf 3288670247) (lf 95665565057052) (lf 3288670247) (lf 3288670247)) (node (lf 663625) (lf 1144026463994839116) (lf 663625) (lf 663625)) (node (lf 8389501029) (lf 124809335308356) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 3219847) (lf 127558114312296) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 138546787385372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040730831) (lf 981902374564741206) (lf 16040730831) (lf 16040730831)) (node (lf 958515) (lf 846758103335731214) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1026916380605972526) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967241) (lf 1022398488668962828) (lf 8120967241) (lf 8120967241)) (node (lf 1711436586065756268) (lf 936852086518841364) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279039888305635340) (lf 138547391594580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 102261024522298) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805324288199) (lf 140754333941786) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162391) (lf 990906277566218266) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3342681) (lf 1153049059096592422) (lf 1597603)) (node (lf 12416589993) (lf 981886979388424220) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 113257751511118) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 5903597691702104670220) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 95666437472284) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 1144052852273938460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 9298239994716249522262) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 1153009475066789902) (lf 2056419) (lf 2056419))) (node (node (lf 1252013892092182534) (lf 1035926879268028468) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819259559) (lf 927840484922605620) (lf 12819259559) (lf 12819259559)) (node (lf 9224362949183415074970) (lf 1022398488803180558) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1720444884832141422) (lf 7010456384819777716246) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819030159) (lf 119853210615815) (lf 12819030159) (lf 12819030159)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1022418281489170468) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277089) (lf 1153012774809681952) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3457381) (lf 7674728336952530599984) (lf 1237127)) (node (lf 11879669925) (lf 1026933971449659420) (lf 11879669925) (lf 11879669925)) (node (lf 12249124496039062568972) (lf 1144031961552699476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 1153003977374351372) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 119852807454727) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 918829989548884014) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 9372026973210245202010) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 1153035863346249742) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 1135009369605242938) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 9298122882434240004148) (lf 12416622761) (lf 12416622761)) (node (lf 2089175) (lf 1022401787740766228) (lf 2089175) (lf 2089175)) (node (lf 17249059056) (lf 140750106050582) (lf 17249059056) (lf 17249059056))) (node (node (lf 11476983971) (lf 8926462048) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992018976014504) (lf 140752723427366) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375413) (lf 120958896832544) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646727) (lf 3408241) (lf 990899682509619256) (lf 1646727)) (node (lf 846773498378748044) (lf 117654187327516) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 125352379449428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347153) (lf 1153022669072302092) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14027071633) (lf 138546786828293) (lf 14027071633) (lf 14027071633)) (node (lf 11363716797751741530132) (lf 8043744282121173909550) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104419007622332438) (lf 1144052852273938528) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 6493992585651732906004) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 1080977169192976462) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 7600977394952135344186) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 1022418280549646358) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 846773497304055834) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 126452763656294) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 1144026463994544204) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941707) (lf 140749837197368) (lf 1941707) (lf 1941707)) (node (lf 3440961) (lf 1153035864554209312) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 6789194543922755797030) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 98961684070428) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1026933971449708622) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 124809335324742) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 3441021) (lf 1153035866567475262) (lf 10403045515)) (node (lf 97318524477583) (lf 125352379449372) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197967) (lf 1035945568885276758) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 6124994650483552600078) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 95665565057031) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1080959576134516782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1022407284762116108) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 7674701299961603538964) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805764239) (lf 981902372551442439) (lf 10805764239) (lf 10805764239)) (node (lf 2089151) (lf 102262635135034) (lf 2089151) (lf 2089151)) (node (lf 135805189808295) (lf 1022418281220735008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293463) (lf 6125057710773940551712) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3473755) (lf 8560118009296671146032) (lf 303109)) (node (lf 3959808043) (lf 927853678659469340) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 1035941172046774350) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 990869992742436876) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961448974183116652550) (lf 102263507337244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 7600896323561772761134) (lf 3288719377) (lf 3288719377)) (node (lf 132505178595529) (lf 1026940568519573594) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 1153012773601722382) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 1144013270325116980) (lf 10268893331) (lf 10268893331)) (node (lf 855785096216887446) (lf 963869282075836468) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16913244378) (lf 1022407284896333838) (lf 16913244378) (lf 16913244378)) (node (lf 14093884496544902529086) (lf 6789122477532624715798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 855771900466610318) (lf 119855693889626) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 1035930175722487866) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 936838889090973732) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 7674638256163890004000) (lf 3260709) (lf 3260709)))) (node (node (node (lf 139269) (lf 3424615) (lf 990906279042613296) (lf 139269)) (node (lf 11476967565) (lf 1135020364117164060) (lf 11476967565) (lf 11476967565)) (node (lf 121509793849541) (lf 1080983764853276756) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722695729) (lf 6493974566855176880140) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5435957261) (lf 6442680327) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8043708253324154880046) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 1080989262411497568) (lf 14698602707) (lf 14698602707)) (node (lf 16443547829) (lf 846759203250028564) (lf 16443547829) (lf 16443547829))) (node (node (lf 270361) (lf 112159112200268) (lf 270361) (lf 270361)) (node (lf 34638576115755) (lf 9371927873127721943092) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556703776) (lf 1022418280415428628) (lf 193520556703776) (lf 193520556703776)) (node (lf 3252619) (lf 990900779739562006) (lf 3252619) (lf 3252619))) (node (node (lf 55528894275619) (lf 138547525812320) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 927853679062138956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 936845486160740400) (lf 893003) (lf 893003)) (node (lf 3178809) (lf 7674701306558673305632) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646725) (lf 3359091) (lf 1044956072177893432) (lf 1646725)) (node (lf 1062952877562298508) (lf 117655797940252) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 126451891093588) (lf 1695823) (lf 1695823)) (node (lf 141303419314353) (lf 1044938477039058956) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 139646432673797) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 963865985822670894) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 1135032458745413732) (lf 14430036119) (lf 14430036119)) (node (lf 8121032761) (lf 846767999343181844) (lf 8121032761) (lf 8121032761))) (node (node (lf 10404369013426299748362) (lf 117656670355540) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16980091067) (lf 918836585008037946) (lf 16980091067) (lf 16980091067)) (node (lf 134705543946405) (lf 124809334931478) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 846777895350632474) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 1144046255673950320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 963882478497087564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 124807858847814) (lf 1958091) (lf 1958091)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 846777896155938854) (lf 1597573)) (node (lf 7046897705) (lf 1026919677798285340) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 8043744299713359953998) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 1044959922079203408) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 3359103) (lf 140752253911108) (lf 13624369291)) (node (lf 131403519221903) (lf 126451891093532) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1144031961552781398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023669) (lf 1153003977508569102) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840616371656237060) (lf 918833288956182580) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416606375) (lf 9372080992216517935150) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388194831515674) (lf 124807187365900) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104664395965) (lf 990899680093700116) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319055) (lf 1026938371710943318) (lf 1319055) (lf 1319055)) (node (lf 4228259873) (lf 963872581281824826) (lf 4228259873) (lf 4228259873)) (node (lf 1908841) (lf 1022425977802244128) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 990882088712699936) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3375457) (lf 891816092124102704) (lf 1351813)) (node (lf 1400995) (lf 1035940071326973980) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 1144027563506466894) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 846758103201513484) (lf 16175194343) (lf 16175194343))) (node (node (lf 96216999387275) (lf 5637373957) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 837765194645454894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080978823360118984) (lf 1135026961187078234) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8389599349) (lf 1153018271159943182) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237139) (lf 963872583764852794) (lf 1237139) (lf 1237139)) (node (lf 1107989974287171734) (lf 98964100251700) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14698602703) (lf 1022424877082640398) (lf 14698602703) (lf 14698602703)) (node (lf 141304358887615) (lf 990879889018322966) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509830173) (lf 125351037239303) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 1144016568389992506) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 1044959919126413348) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 846777895753285664) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3309929) (lf 1153049059767681072) (lf 598033)) (node (lf 15906250917) (lf 6443139100) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 125351037239380) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 1153009474932572172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 125353386082332) (lf 9731956877) (lf 9731956877)) (node (lf 1466531) (lf 9298086850338686091310) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 126451891093600) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 7231817312605183361044) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1080976069681348684) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 98964100350004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892579) (lf 1022431474555158548) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 6051252716781923729434) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 125353252028516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 963882476215369804) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 140752723509296) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 7674728328156437577760) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3539315) (lf 1044939579771912254) (lf 1384601)) (node (lf 26941189349391) (lf 1035947767908483100) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028331806735) (lf 1135039055815114836) (lf 61028331806735) (lf 61028331806735)) (node (lf 9445818464107210014896) (lf 1153025967607234572) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013707411) (lf 810743599364210734) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 8486484154289517969454) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510272585) (lf 9372026979807314968678) (lf 6510272585) (lf 6510272585)) (node (lf 1007707) (lf 7674638249566820237332) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 6443139079) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341807) (lf 927843783457488954) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 1022408385213284378) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 936852086921494554) (lf 3293455) (lf 3293455))) (node (node (lf 11745435815) (lf 139646433427461) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 112158239883340) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 17181728956) (lf 2056395) (lf 2056395)) (node (lf 3293509) (lf 990888686051000356) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 1153022670682914852) (lf 90119)) (node (lf 8486285992611741450374) (lf 95663149137948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1035940072535146572) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 140752723623998) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 3449251) (lf 140750777450566) (lf 1006739467)) (node (lf 34637770711055) (lf 126450683084828) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 981902372954128470) (lf 114912858300559) (lf 114912858300559)) (node (lf 974965) (lf 140752253452300) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 963865986695086126) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 95665565466670) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967253) (lf 9372081028500401651824) (lf 8120967253) (lf 8120967253)) (node (lf 2056379) (lf 8560117993903508357140) (lf 2056379) (lf 2056379))) (node (node (lf 15944730714125) (lf 131950321729620) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 927843785873408058) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798886) (lf 1022431474957811738) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 1153025968546758682) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3227993) (lf 1153025969352065062) (lf 1597579)) (node (lf 11879653541) (lf 927843783054671900) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 9371909873022863589454) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 17181728988) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 3506559) (lf 140752254009424) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 1144046255204073500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 1035945570093285462) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 7674566188674247294990) (lf 2023651) (lf 2023651))) (node (node (lf 98966046916740) (lf 981883683739484212) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416508055) (lf 7896125296833490157620) (lf 12416508055) (lf 12416508055)) (node (lf 121510733439179) (lf 1044959917515800588) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 1153035863748902932) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819062927) (lf 1144031962022789206) (lf 12819062927) (lf 12819062927)) (node (lf 1441185969377509408) (lf 9298122885732774887482) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243913) (lf 140754333990944) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178785) (lf 7010510433512864399392) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3375461) (lf 7674701315354766327856) (lf 319495)) (node (lf 11745452171) (lf 963883575726948380) (lf 11745452171) (lf 11745452171)) (node (lf 12248998395249496195084) (lf 1080981565829988436) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911055) (lf 846759202713157644) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 117656804573212) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 7896125293534955274286) (lf 16174686353) (lf 16174686353)) (node (lf 1080978823225868432) (lf 1035947769116541018) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566549) (lf 140750105985038) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 1026922978548154426) (lf 2214797335) (lf 2214797335)) (node (lf 66524279119913) (lf 8486466143189543338036) (lf 66524279119913) (lf 66524279119913)) (node (lf 2089179) (lf 1044959917650018318) (lf 2089179) (lf 2089179)) (node (lf 141304291885296) (lf 1153022669743390742) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 2617548835) (lf 126452897726560) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 9371981919621785370682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 1022431475763118118) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178801) (lf 882808891795603488) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1187975) (lf 3506539) (lf 990896383974686776) (lf 1187975)) (node (lf 15906349221) (lf 138546787287068) (lf 15906349221) (lf 15906349221)) (node (lf 130306960629901) (lf 139646433230932) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507191877809) (lf 990888684440387596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 8926461980) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 95665565368366) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 1144046255204073568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 846764700808249364) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 963883578881130574) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035926878395613236) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 1153009475872096282) (lf 3260681) (lf 3260681))) (node (node (lf 12148088997) (lf 1080990363332509798) (lf 12148088997) (lf 12148088997)) (node (lf 118210990497987) (lf 1080976068271833164) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958125) (lf 1022431476971077688) (lf 1958125) (lf 1958125)) (node (lf 3350935) (lf 8560181050895361425440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 7674728330355460833316) (lf 286739)) (node (lf 3825541159) (lf 1135002771930857500) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 963883575726997582) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1044959921273897028) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 3375485) (lf 17181671612) (lf 10403029131)) (node (lf 105015240155307) (lf 139646433230876) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448463) (lf 9298140915524447191126) (lf 14027448463) (lf 14027448463)) (node (lf 974947) (lf 7231790287708884205582) (lf 974947) (lf 974947))) (node (node (lf 29139004465171) (lf 1080959577006932014) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 9371972905825460846638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792315561036808216) (lf 1022399588180606988) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 208915598884980) (lf 120958896734228) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1279039888305586188) (lf 139646903238740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 17114325179) (lf 1026922976333430842) (lf 17114325179) (lf 17114325179)) (node (lf 135805324288167) (lf 1022407286104293408) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211543) (lf 1153035864151556122) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 846777896827027504) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 102261024309276) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 1135020364117311566) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 6493893502061884063756) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758505101) (lf 95666571690012) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 6862999539014284247086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901283135817486237712) (lf 9372026971011221946454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 6125057700878335901710) (lf 2056403) (lf 2056403))) (node (node (lf 10256777027746147745798) (lf 1080962875541815348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 7896134304032744914996) (lf 12819161239) (lf 12819161239)) (node (lf 139103053766861) (lf 1022399588314824718) (lf 139103053766861) (lf 139103053766861)) (node (lf 14093884496544902529086) (lf 1153006177068728342) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237135) (lf 119855827910746) (lf 1237135) (lf 1237135)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227529) (lf 124807187562532) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178789) (lf 846773497706709024) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3506533) (lf 990899681972748336) (lf 1368199)) (node (lf 12685025451) (lf 1035941170838618140) (lf 12685025451) (lf 12685025451)) (node (lf 12249124497688531337228) (lf 119853210615892) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040714415) (lf 846761401736445964) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 119855827861532) (lf 5435957263) (lf 5435957263)) (node (lf 3959840803) (lf 9371864819434403758126) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 1135026961187274842) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 1153049057485979662) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 1144016568860000314) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 9371909858729212428340) (lf 12416622745) (lf 12416622745)) (node (lf 2089167) (lf 1022405086275698708) (lf 2089167) (lf 2089167)) (node (lf 17249042672) (lf 7674701301061115166742) (lf 17249042672) (lf 17249042672))) (node (node (lf 12013854883) (lf 8053850119) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1135009369001230394) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909421) (lf 1022418282294476848) (lf 909421) (lf 909421)) (node (lf 3391797) (lf 1044938478381236256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187973) (lf 3457393) (lf 1153029269094957112) (lf 1187973)) (node (lf 1062952877965000868) (lf 1026938369496236060) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 1135032458745249876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419347121) (lf 855787292689154060) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14027202705) (lf 138547391594524) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 963865984212058158) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430134471) (lf 1035953266674679908) (lf 14430134471) (lf 14430134471)) (node (lf 2023655) (lf 7231862348601457147924) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707979) (lf 113258624122958) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 918836584202731578) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644037) (lf 124807187447830) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 7674638252865355120666) (lf 3244301) (lf 3244301))) (node (node (lf 56628003282983) (lf 1135033558861054054) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023044291) (lf 8043744298613848326220) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 140752723574840) (lf 1941675) (lf 1941675)) (node (lf 3473729) (lf 1044956070567280672) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 846773498109362214) (lf 1138821)) (node (lf 7046766629) (lf 963869282075574300) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 113257751412814) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 1044959921408114758) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476787339) (lf 3473789) (lf 140752253861950) (lf 11476787339)) (node (lf 131403519221927) (lf 1135032458745249820) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 1080981565830070358) (lf 13893165199) (lf 13893165199)) (node (lf 811059) (lf 6493929531958414721038) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1135002772535476270) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 9372026949020989390894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558312547387064394) (lf 1022408384273760268) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304224719037) (lf 990896381558767636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819112087) (lf 117654187327493) (lf 12819112087) (lf 12819112087)) (node (lf 17114325167) (lf 1135009369000935482) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 124807187529760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326231) (lf 6493992592248802672672) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3490139) (lf 1153022671488221232) (lf 565253)) (node (lf 3959775267) (lf 112155823800348) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 1080977168320561230) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 1152999579327774732) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593089371192508422) (lf 102263641554972) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703087) (lf 837765193840148526) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595473) (lf 1035947767908532314) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 846773496498749454) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 918836587491065914) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287270054) (lf 981883680853753908) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 138553297944780) (lf 1022408384407977998) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249067255) (lf 846764700942467094) (lf 17249067255) (lf 17249067255))) (node (node (lf 1318945) (lf 1135026961791287386) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1080966172667281466) (lf 14161600707) (lf 14161600707)) (node (lf 108807751488355205487591464) (lf 1022431475628900388) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 990888685782564896) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335877) (lf 3457383) (lf 1153035865627951152) (lf 335877)) (node (lf 12684976269) (lf 1144027563506122780) (lf 12684976269) (lf 12684976269)) (node (lf 112713566560397) (lf 119854821228628) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 846764700271378444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 9060483100) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 927837187193028654) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 125352379449440) (lf 14430134467) (lf 14430134467)) (node (lf 138554908639412) (lf 990874391325884436) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 466969) (lf 112155823800327) (lf 466969) (lf 466969)) (node (lf 32439015923739) (lf 1026919677798645812) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 124807187431444) (lf 827491) (lf 827491)) (node (lf 3293443) (lf 990906277297782806) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 139646903238752) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026932878649892996) (lf 7896134317226884448332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 1022431476434206768) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 990896382364074016) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253521) (lf 3391859) (lf 140752253812792) (lf 1253521)) (node (lf 1062952877964951692) (lf 1135024762163740700) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535523139655) (lf 1135033558256894036) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789224625) (lf 140750105968652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 139646903238684) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 9298122879135705120814) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108003719927611542) (lf 1144039658134372452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164280) (lf 7674593213570546450452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 119855693643860) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 8855355991966666555450) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 990893083426488346) (lf 3211535) (lf 3211535))) (node (node (lf 10847144904496058220550) (lf 138546787581957) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 124808529936464) (lf 1958059) (lf 1958059)) (node (lf 3178821) (lf 8560036937906308562980) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 8560118003799113007142) (lf 1138823)) (node (lf 11342766245) (lf 1035926877187244060) (lf 11342766245) (lf 11342766245)) (node (lf 1044949476249747652) (lf 963883576398102606) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941733) (lf 140751447810128) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 990906280519008326) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1135033558256893980) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 8486529212276024311894) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 990876589946519566) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 927840488210939956) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606359) (lf 837768492375031860) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388194831515674) (lf 1022424876948422668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104127525053) (lf 8560172037099036901396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564833) (lf 1035945570965700694) (lf 1564833) (lf 1564833)) (node (lf 3825606689) (lf 8412679170193105797178) (lf 3825606689) (lf 3825606689)) (node (lf 62129454243941) (lf 1022431475360464928) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375389) (lf 8560027928508030550048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3408225) (lf 936852088397889584) (lf 1613957)) (node (lf 1532075) (lf 1080976068271767580) (lf 1532075) (lf 1532075)) (node (lf 8043708269824413548682) (lf 981902372551442516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114734831) (lf 7231790286609372577804) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745239183) (lf 8926167068) (lf 11745239183) (lf 11745239183)) (node (lf 11879702697) (lf 8855274920576303972398) (lf 11879702697) (lf 11879702697)) (node (lf 941365585509941392) (lf 1144034160576036954) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 846777894545326094) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 963872583899070522) (lf 14429642899) (lf 14429642899)) (node (lf 1107989973884518550) (lf 1135006070466052148) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17114554583) (lf 1022425976594284558) (lf 17114554583) (lf 17114554583)) (node (lf 17249067199) (lf 1153009475603660822) (lf 17249067199) (lf 17249067199))) (node (node (lf 6509830169) (lf 125353386082400) (lf 6509830169) (lf 6509830169)) (node (lf 55531042021443) (lf 1026922977675739194) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404841) (lf 140752723410980) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 7674674284960909033504) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3342697) (lf 936852088934760504) (lf 335897)) (node (lf 12685025421) (lf 125351037141020) (lf 12685025421) (lf 12685025421)) (node (lf 121510062301325) (lf 126450683084884) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419363561) (lf 1153011673955860492) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10805715087) (lf 126450682527751) (lf 10805715087) (lf 10805715087)) (node (lf 1466515) (lf 963865983540953134) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 1135033558256894048) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 990876590349172756) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780629) (lf 112159112495180) (lf 10805780629) (lf 10805780629)) (node (lf 11585104749883086422042) (lf 1135006070466150452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 124809334915092) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 846764701210902554) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927599102173188) (lf 1135032459349426276) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 98530627489893313900199942) (lf 981896874993287244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 140754334122032) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 990899680899006496) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646745) (lf 3252619) (lf 140750240579646) (lf 1646745)) (node (lf 34637904994343) (lf 1080983764853276700) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 1144046255204073556) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8892402629997261095088) (lf 990899679556829196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 837765197128482862) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 8855419035764380090414) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120967255) (lf 1135033558257041510) (lf 8120967255) (lf 8120967255)) (node (lf 1007675) (lf 990888684977258516) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868939) (lf 9060483156) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 7896134307331279798330) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 1022413882771505178) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 120958896783386) (lf 3326223) (lf 3326223))) (node (node (lf 15503532199) (lf 139646903238776) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 1135019264605683788) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 17181925564) (lf 2056363) (lf 2056363)) (node (lf 3342661) (lf 8560081973902582349860) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e24f5c7030dce19143a0482f8aaa27ac41747338dfa1cca410c8871041471e4228810a38b1fd43f2485790e2215a399c37f0e65227644e87db0e5f1bec397869306b1470e5b2888ea383196c15882a6a37f133c28b51bd8e0e1c8c3528368a377456c30151b9912620fa89cc559227146de37086310e5946d62fc86b30a5945761ee85849087210c8ae51b3845a0d428b7c4f5067d42c6259849ca15f1c1c857836d21620b84171916ea36318543a651af8ece018a857c7070c02092412590ae8fb320ec3ec51ad8b2217228d5c6170cf546a63af872ca34f18ac39651a58c861a02432c8650bc91d663ac8890a26b128c32e483185b644fa3afc6fd113a22843af8759111e20c489a85d50e21468e1228602a34345ac301519f913e20ba8aec6fd0a3614642ed915ca33b1bec399519b907e15528ccc3f12159465e31b8732a32b0e94868c89111261faa421c6f9113a22843af8759111e20c4868475b8eb6210a866c707219945661c3915886d71c1c16d838706d5464e3788141067d10e6417875f10d6197221ac439086a00ba385c6fb0e1644f48c8c6fb0dc218c439745898ab216228c7c55d0c8e0fc4376859aa31b10b48a7518b8d8e2cf28c4c7430e81461e1c68740a30b0e4c3a05183844a087c2bc51818aba158410348618ebe21842f2517f8c32443413782c1040d45f63ad8836a2f718448bcc6fb22ea1c2c8bbc88f0ebe20bc44e90e0a2eb10ac31b86fb0d0e1a2c39684c30a2d45ce4498830a2df10f48b75171813a05f48b7c43b005d45b611f91378e0e0b6c89b516b886610bc01751698e5a130e2618830a2cf1ae48b2c09d07720424017516386ea188c137516185260b228afc85511454576348872ca2b7157c2b0802ea2b31c1c16d836ea2af1b8c396480990e220228aac65b22a72244449886ca2a342f4435514f8c4a441a8a6c62b22971bec39751498ab61b4430d8578a28f3f6c78c81891cf945160619143848a0e2c15551418ab6187c883513f8de2050419c513da252227242ac88710a944ee11a828890c7218c2f2513987ba162289bc38706d144d637e85170d161c3a899c5d70bc6197413e84828e5b1bec39651318a2e112c896d12d105d44be44e912d913e201a895c82f2253227c44747c390e21f0a3b3c8690ecd449e16f86b9020a0ce2892c3af07e9448e027858b052e081a18cc03d043e07240f5430f861e1a9418c512181d6071288fc783223b22343d4511b81fe03f435c405780b6015c04480a2a2330b541b45117848e180a88ac2d30671048601d82d305be0482856c6ef21593f8e201840d1fc5444e01d8161010544462ae85930c05443e02883b5085a0fca886c221043e09ba885c61d0c2e171a249c493076a0fca2e2c5c522120fe41fb8489075e11a2884c413082a11a22e2c4930b89441e383823f0c0544163239103885a180a7cac20d04263e52880c04f0446020a87fc0fb024143f607d8161024143ee38280b121f308ec31290f78862180a279c4f309de1ae287ac41509121312879c673098d43c60288417010543be7f986571fd943b605890eb8c4a09ba3d8c41d0ce6172a003c88d0f61000600680070002018c1ef87611003222c40047138ebe223c38950d98df21f6c3f1875f0eb6223c41b90d18a32146c34590c98baa1c4a85dc23f04ea09bc1b6808f01ce02c285cc7010c361b4439150b7883a020a85accfb0e26223c3af87db10ea0d642f0869a99f717442eb869b06b2331643c88870fbd2f0e07c812696cb227c3ed49eb913e20f2261c759114112f625e807b09852796250842308951d563aa8cc50a82279465249e9894215524f2c4f918e51e7e2ee872e8eab2a6c67e89eb0ebe223c3aa816702da2f0c38386fb05b608fc1b68375219233ea3aaccfd153627ac3af883d0fd21e7c5b2875517851f2637d838321691d5637d89e513d206f41bf8555031606341d283a3081a054406a821900c61d943aa87c9057a42d631c82350e66435c1ae4b6599fa2a6c4f5875f111e2d9486c8cfa96cb33f454d89eb0ebe1e7c0de82db216a0dcc0c590d116c942d637d90b9216a22843ac8831217527ae44e882f0df627ac63984cd0a2e14642ed816702da1cb43998bc30db21b8c1bd870705b632941b78141067e092412290b6a1d30b5418b45778ab615da873c79110fe1de2872c6f10d71438e38284310a59438637d863708561cb43488516a1bf1c0431084310e521a8c29647f391520e943aec75d0fe5437616d86b8a19742f441e50b58df642d486550db8e22175c1ac50d98df61c3c3638c72a1a71c1c16d8368a1931c3c364837116c91f7637d90d30ebe223c86487dd0eb2228439887330d0e173c38650c986b61a3486450d79142435644987dca1a71bec3ed889d06b61a4c39850d1822a31ca867c2cd06b1433616d824506d1432e1c28b10a1930d742eb870ca18f106c2e550c58df620bc418875f0eb2223c450870b0b9e1cb2861c7751116204a85cc70721720da2431c89310c5430637e84cd0a2d42fe3f490bd913e227285cc70706d6059c37e90b9217714642668c72a1730914588824910621d6445090b519fa27ac37581a5067e42de19c8223040d42d631c83810e6542ce3ad88a6a16314b435b836ca15f14b426d84dd005d42b62ae8649040a166a2e2c3b507f5170e2e180810b89) (ReplayFast.packedGroup 6 0x45762138516a26720d44078482a26308bc2e3511d8856145a87dc0df010543b61e0856686c308d41b050db875e0fda867c427218102a601880a8a1931c148e7451f8dfe147a85dc63b226542d637e913099f71c1c85d489f8df242d2449c6f921b522362ad92348f3f1bfc3cf488b8df24322443c04f22fd221601c90fa90ff00e4876487d8ba633ea43dc6e522b9171602885c49023156440848758e06461214cc707053121c637f90ce90df011488e4293809e0a4a434c22d23c9219e37d921690b71bf48df48518e0646221aec6ff06b9159e2ab8566822f00cc08b45858ab216120edc03503b5077601a81dc83b300d40ec43c5806e0f121e1c03707850f1e01b83c6814f00c405340a38062028a052c031014904be022812e826701140994131808a04c2096c0450259046e019811a816b010c05a40b9808602e205bc043016d02ee02180ba83eb011c0fa41f7808e07da0f9c04703e507ee02381fa823b00cc08e43c9806e0f220efc03503bd07e602381f8823300cc08c43e180920f821f1c04907c50f7e02483de87cb01241f247318df61cc22c3c5590b0d1e8644987a09093224c4244769913e1da2422c89f10a11fee43487fa8f7f21a43df47b590d21ed23b8c8690ee11dee434877a900721a440147f590fe216a3dec87f0f791e4643f87908f0b21fc3c247a58fea1e92405c84510151e8e42287a290cb21c4432485f90e221ba40fc88711091f4644387d08fff221c40f47e78fce1ffa42ec7e710bd20b63f3882c90371f9c40d48058fce201241dc83b10b91f2e41d87ca8f8320ec3e047b790761eda3a9c88d0ea51fe644687f88f3322343cc475191161d423dcc88b0f711a6e43e869a8ed721ec34d476990ea1a6a2f2c8670bc9018e3b580628ec71da403147618ec6018a3abc76100c500563ab80148ea71d4c00a47e58fca1fd4454914aa32f1bec8cb43598dfe0d621b0c6ff06c10d6e37f835a86bf1bfc1af47118df21c4228dc6fd0a35145e37e85168a331bf428c451d8dfa14722b4c5570ad115ae2ab856aa477014491d522d8c3248b2904c7032411480e2ae9202a45f185c91751d38476474a891c2212245460e2ad9182a24b01448925163847e458a8a2c64f2289493631b9156a2331c1c88c449380a2124a87ec03b21f943fe01d90fe8f6308c43d84207809e081a1fbc05107ed0fee02883fa87eb01441fa43f380a20fca1fcc05107f11d06381874086df1c1c1b7452d8e0a14b286fc52f21bd1c963808724816300e405841d18ac207421ddc55f0775049e01d8126824700ec09140c5809603122cdc55d0b352f0e01d8bc2824b00ec0924129807604a22bcc55b0af115f62ad857c8b3315742cc45978aba165a0f5c03d03d50f4601f83d0879f00fc1e743d5807e0f521e9c03f07a50f5e01f83d686d31c1c1b4436d8e0e0db22bdc55b0af515fe2ad857e8e531c0439447278e021c9a391c7010e451c863808720a423186490851b58e0a46d28c0c04f23011d463a88014a4970264301524996320adc681524787ee157c1db86b8a48b1ae4085923ca48717ec12582490d72490626b84d9005d48fe7e88553211548f62fd85f9013e456a8f4d1e9066d42ce7e89063073e4112408c6310b0d1cd637d863709061cd48598810a4770ed41fa52398096013c154523785b60e1c8c952358ac217ec0f58270a467108c2508482a45b0b1c91650279d960a0481352319ee606147344f899e12060c7bc4e51830606247284e7f9e3a3e240c38e7ea45f19042598680a45b190425b86808e271be4389522b8d8a46e611a8383245522468dc8890a45718e4894c6f9225148a6362860d0e1b1be438652278fb63b6a912d00b1e260ba4831522388564302910c1871af142fe85f83a28e1f1be438750cf846a433a90fc24f0c0548760f682b10511486e7758e5d030e3d9a90cc63d0cf9485e2678518a2531c3444ed1291139203e438880e9c9f0e041bf88fe8fb71f6c72b81871ebd1f6e0c181891c9d1c4e38987daa42b226c3ae83a0a4270b341755211807200f4160823b04e1483e2fb8680a41b0de413a4cc5998a1a6a8fbc20b1b950a66148829906dd02a603191f70151482e1228385055d482631f8740a40f00e401e867d240b17dc1384e43807600e401f8e430aca38fa901c63d0b3148065b287e8a25b44b422251ff85b60cda8fec1bd11dd2136438884c8ecb21fc3b28062a3af475c03151db80c6476c0ec484b9096221c44a51fb82ba020a149c293040d208e411878d91161e328fcc857106947960b191e490ef224c43b869aa3df070c8f78790904b20943c1c88d0f0547de8f68762a23b03cc097476da23a1db28fac04d009e0cfa43cc88710f21a6a3e7c8930f9d47ce3d3877591161dd28f8c1c3104f209c8f7c87f0f55205640a91ed911a1db28f5c1b3093947a60d8833aa3cf050419d51e581d6020a8f1c04d009e0cea8f0c0ed0105477e3b6888d0f1d477603181db23b7001c3b1476780c61d9c41451d985fa0de28ebc76510fe205a8eac04b055d1ece43f87b293c727844f18082906f42fc1d0479f8dc6133c28c8837108a1f8c453879f06b9474e16091d18c860aaa864d0c10d8e432228fc35d2392147a8e7d1b50a5a180c26e84db048208f401751cd837a3f328e5c2e305c245aa8c3c7030c9a461a8e4c7e50fea)) (q (ReplayFast.packedGroup 6 0x1f1c7cb4e8b8f8e3a2a747c79102593a2e7518fa300864d123e3c0d9095e205c3c8812d1e8507ee3e390231026036c0fd8043081a12bc8eb881704261e440968f40902700cc01b80351ddd07ee06d8e951d5e07ec20680450426475a3e3c047041a0a0476180db03f610348eb41fb806600dc74740bb83f602ec991820d0f721f043e38795057a04b406680db1d3502ee05d90291ed23ea474b8ef68177036c05d840d095d02ee40b88130f221dd409680bb1d2907ee80b8e8b03f63dbc8268fb51d2f060c2728a0683f73a5c0fc81fb00b60184105800b095e3ac486180b69d2f1ef43e087790f2a04b474b80cf01753a2e0238efb1dfa3a2c9a48eeca68b033c9a35323841a07e2697c6ef0b35015621684b30c8215742ad80550462172420b91ea80ab06cc02a48198c7208d489440558c8212cc30b83a70cfe1574190822d0d6a1a84216849d26461cfc0d8807b00fe104c884846d04b601543a483510e3634bc27d84ff18bd0156259855d033e110423a86531032015466e8a9d037a368a3fac40d1c3901560238411042216dc3fa883b102e01546cf8db71a86055401a80cb0ec50156257805900aa4d1240ccda91b8e372c69b8217081a033c2db84af107620629a4c0cf006e10249a3c20b23ad4d168eb80cf01b234ca9a1c1c703ed0e9e259842d0c820e9c8f5533d8f6e1d8a69ec7630b7320ec2dc43a7a67a185c259842d0b0234f427490db08d219041bd83410e7e1d24380852f0e36180c2ad86b503564c8c1b684170cfe0e441588dfb26864644454875d074e4d145458bb919762c1c0b687c8a68b168427d8c5c874f13e427f8a65037a0e9a9a1c55b267e4d0627f84f919054cfe67585a119b14cf630b84b3085a160469e84e921b611b423486410e7e4ce43a485fb0c2e094433f841726514cee03c807706a14ce638a87489a7b12cc32086171a7a19fc2c0841704624cde99785c8a66b3edc2a99054a6671bdc934870ea65f156c216873f0e921b44994c701064a0c6c27993289a7b16042598617085a34f403d80e708da0c6c39f90db075e1d249968701265e0f4a69ec3951a794cc611a828aa1b7104c86d4d3d8e921c04190822d0cea01442598617085a4c94320831b06464cc41a786d30106104c884846d0e3634bc12886029a5f071430b84b3085a4c940288083082611b41fe84410ca6096c18b812301e203ec6fb84751a7a125c6975255838e076269ec059095e205c3c8813302aa359a697d3331a5e34dc6998d3d1a8e0114097821101b200dc92a5333819e12bc40b88130f221dd409780b701163592998c31b064a1d243808581045a12cc30b842d06a201fc99483eb265a4c8c279532f8ab613ca996c7150da24cae1e98468a6531c04028924721b61c5423453278d8a1c2a992c03f007211b2991c55f0a960fda990d19d2197432c2aa531f847e4c6c976531d8e0e0b6c872531b8d4a0db298cd13d0e214c5e16d92fca62b44f438750fba1f60aaa989c7830f1d4c463238602a61f18e48a5530d822a0bb25f9c4a117e54c2e16d8338a6130d041d15307842e46ba982c6bd0e1d4b8616d838925c24b8a981c60f25814c06166835aa5ff01dc16452fd870a09141b752fb876e137a97cc42708994bde08a84e6a5e746bc97952f58db61cc2979c8290a214bc69778c470a0e32aa977c4ff09f231ea976c62306ea1c8a975c205067d205640a80a6a5d3184438852e78d22176c28b52e5914e22648ce87310b9e1a1c3864b77970a12845bb464b8c964b8e37583890e814b862fb836ea5bf188c39152dd83a615a296dc6470dda0fc42cb5285899a1b6c94252d98c72467296bc6c70e1d4b563698722a5a71bac968c64d10e94b3e36e8878a59b0b7410352cb847609ca964c23b05554b1e36a86b8a58b08ec30152c3899a1462960c3c10ad54afe0f48316a57b0b549219118a577130c28d52b9886a180a92dc6d524b54ade386913d0e614ad637686b8a567177c28b4b118c722c42958c6c90e194abe0f48578a55b16742cc52ab8d921c3a954c6bd0d8e31ea953c7650ef146ee0b3851aa2cf1804139417f81ca11b20bec17f02fa0d9c8dd473d80f60f4239cc73d0e72459c883426784ce180a952c7830ec14a8e0f492a18c3e15fa94fd2512256433a94ec3730e514a6e3278602a53308fc1b4529785aa1ae28ebd1d7095d4a5636d86bd25154a4e362870ca52308fc88c528f83c209ba946c4cd25094a2e86285170baa176c944c70d227a1cb2942c6c71116431428b88a125094a1e85e8517250b176c3965283a2fa1462940d13d0e1949fe1d783f2a4fb1c348e1835aa39f1b1430691cea4f71914373859b0b2e08942e640bd848e02f415552799fda3fa423d8eaca4ef45cc28b52758d8e4942939c3c30fce018a938c61b0da21c82422c845110149be7f484eb1e7d0f3630e83cd0aed49b61a08310a4d745f43b552538c36494a934c7591105171e11885c6a4cf1afc2d086f6a4cb08c42e5526384221d92930d1cf0a35497e88d8124a4bb1684876c60f21d9496e0f48310a4b322848b990ce911745cc3ac888aa4af04bc92ac78d0ead494e3688576a4a31844386524f8c4214bc3905235a2561c3a8dfc235237d485e35e91e58c2245fc8e7d12b0e1946fe38691c306b944ce2159133218146263108722a30b4354438517f899e) (q (ReplayFast.packedGroup 6 0x464445090d52602059c0b6852d19694e1e0749386a87f03a425f51eb8be217e48f5543d845207aaa1dcda51bde0e7c6ee5439a8564e0aa1bc2c10cf950d61ca8740a85f03ec047915aa85701e407580e5111950a603c81c4a84f20e48e2835aa84b0dd41bb86a70be2188c5ae8a8b177250946719427285233ac428942b0fc645f4a1785470a9e32eca19cc2d286310ac28d542f82da50b62a38cbaa8570dec4388397160d50a62ae8cdd0be21b841bf863122962294450885721aa4c04438816d160e32ec16085410a8a19f464c8c2d0b3a21eaa13c55d19ba17e4359871b0e8633ac370837f0c62452c45090d52602059c0b6852d197550962ad8cd70aba3374329859f0b8650942ae855b0ca6170c66e8cd70b3e1d3471554258aba33742af854f0a9a30b41fd8c9907ba385aa11c6d10e514abe31586db229546b636a92ae9d97105c8d64e9d808a3b2c74e47678ece143aa10c5e70bde0aaaa0fc403075a13941f18511100620a2a0ec61f0aed46b611291aca8370ebc1e94ecb9d9606647564ecb808e3ad419783271d960e6c76054198f521e0c08b54178dde0ce2a0ac2e104920da2a09c57f045615daa08c61d079615faa07c62504e94f0635f93c082ff03b40bf46718ce2199c301540d899e1472a05c2311f7f058c1a84a099f7e2822a04c6e3099e4a2a342c4cf28011a0e34285e70d0521ee2ac887aa80f18fc9715405847e0e2488c5403a2e64472a00c70d27ff44ac88e53fda256145a7dfca0b09fe28322d3c2170b4d3ed67da8fd507323efa9fdc89710be19629fcc65922a61c329fbc42308fd281e5038a0ca20b157488253f58a8214d286ec70721b94fce39793f1911e1c3a9f7c207066d4fb63a18722a7d71bac31f839510a14fa616986f106714f9e16c911b062d28262a68a08940f281c50553e5a29617741ac44e18fa221e427082eca7c70d1490953e18212137a9efc6ed0b2d4f761a282cd10ee220c37b53db909a20d29ecc44d27af202c42753d588360f5a9e9c3dd249a2294407847ea7a344749e7d17d11321c429e6d20107414f2e38186eb26ad4f262ce82b10cb54f1e37786b8940f141c50351518c561b6c2d69151229549b645288a3109a207c2b486f703a649b29ddd3bb11494f1616a90e90622058409153c383d2187c1374849909221b2758ceb111454efe2d68569277e1bda9e0c5ad0acd4efe4248882a5bb213496e53bd84ee09cc0f08241005d4eee42f865aa773182438852af8c3e4aba95ec707257945468a88658a76f1b1c38647558eaa336a9dad11b27394ece14381f2a7630ba40ec531187ee0fcc8879310a75f041408186b8a75b10b4327937a8eff20143bf53ab8c920a9a9d4d3950ead4e9e27293a581e6046a239c5e70bea11b2235c4730bda11aa9d1c46708b2180a9d0c2e104920db29cfc3ff075a04649bc83c2a73b057c091539b85464dea0fac58303e94e6630f8578a72f03643d581c2a72b1e340965393806203543ab539181ea060c08c538f83ae0f1a885c6d50afd440e20b85912216440c1fa538d80c2017c23d83df02624e2e40287968f9713941d683c2857b1d8c3e582bc8b4f011c01a81c70b4e07d43dc87af0eae16bc0ed535da6ba1eba9c4c0ef098d4e1e22f84c6a5ff01f497f5385825a003c0f9538382c607129c0c21101514dfe03d81c4a6fb179c2fa846ea6f7189496253798fce1e2a8eec7e90745169e01a85a70b3e47729bbc08100f213129bac0f902454dce07582c900fa07129b8c6091df54dbe2028764a6db03bc262808105914dae30492b0a6d31bbc32482050b311fbe42f87eea6cf17b4300826ea6cb188c369872888c3114c2308602867b085401a8045029246ba19ac33d0d560cd29b1c15101e64d86275812ea6bf122c0624363820e023c1b18180a6bb1ee40fa535b820e1ae29acc0f302314d5e16986b8a6ab072c0f5430d845600a488d830d26a715c40f55351822e0024051534f81f6048a18fc32b063e1ae29a6c57307a54d2e22d83cea693023c058534782321e049a2c78d10dd1e263db8788a6731e043dc81f6a66f1e34097532f810e02dc0528777a3da1dda996c2df005d02e604380b89d1f3a3c3bc532b81ee05cc09787910f354ca60958167016606d2397d0bd16ca1cba992c7eb0fd2435485e872ea6471ad4353833aa2ab1bfc82690c390ca1f84452872ea09b1a3c34b9029a2963ea686b83589edf02447b4c0e901613d0611381ea9df745543864ef7828e0e9c07b87790f2204ba008d1af00c61e4c402812f00220f7a776c57307ad3ac640f86f69d5f335c27c8c6c8d9b1b2c36686bf16793a6e2e7914a87d71bdc05dc69306b101560d984b30c8210b424e84b30c82185c05d867f00aa0fac2e2c3250642480a1f5c73f085a1d2438086030b8a4cbc1f545c58826094423643eb885a1cfc3a483eb26724ca21f5c42d0b8a11a41f583d2817710b430b84b30c8208c40d9849d082e4cdc259842d0c8206cc24e84170e7e185c1f883ed0b1a16442dd81ab033e151405d932a9d2f03dc0964e8b819a032c7da47c782c20bf41a843a7811602da0fdc0d9019e3a8a05dc42d0c82185c02a87490e02180c259849d082e4cb411883230cea0e9c992844108ea194c38d83d308da0c6c1c886b909be03fc07880af04aa43c40a180bb102607ec81f840d1d16) (ReplayFast.packedGroup 6 0x37d635986a709ee37ec6fa8d6f1be613ac272948da91a31222a1c6230d4206e4391872929060c04a5294ab08be12f429985430e9952b601980371ab15296a4183010372529412d94ab9b2e529ca54c9c51bf5529e68e81891aad5296a418301045200f41fd862303721acc2fd86b504e6529402794a1864e5284046915b0352042aa52cd97294737dc6e1855d1bf627146e88df50cae160c0de8cdaa94317c42ae8561040e0c84964549f803e019c058549d8602520aa4dd489024552560de89c4a887154c70e5329a886362c6bb93291a8d510e35a85fb06da156c4e294431be6360c6d7856502da32d21fdc6230d4206e4391855d0abe52541fd94998a9a1d3269bc047008634daa4bc08d0189525631186a103721c8c2a7874ca927154c6fb546b881a37daa2dc5531ab951268d787ad038551063c9812ea873156c2ae8a6114be1684532542b938a38aa700c07f1c01329632b8dd8993f156c2ae8c9f194e16b465251518c0e45424e2c55b0aba2712700c08106a1378e037942a9b37299462b816d1729334e0af812896c731b42cf8c7495372fa45f285a117c5288609788230a1d2716a2d8a9b138316942d68a90911b097c0c48d288edb03ec09345a99442516a0f8c76d038506e61bb8623037207c46f185a91b4907c60dc888d16c60ddc2f8855b0aba188ca1c94831b1e07546d181f119a616b42b28cdb1b3616a433d89bd883251122d4c71b1b4107c60dc862306ee50e45b181d51b4622341ba855b0b4227146d28bb30e3627020eac55b0aba08c42e4807f06a106e64468b6306ea0ddc2fd855b0aba15843118e012882511c0dc81bb2892520c13881d5045a1c6c3e3835100fe5114409946b0b4216a42d589c516ae26f462e8761058204540038207160635446a981f103b551ae2ae8b5928d6317aa41c55b0ac250f2a24cb632882521c38d8deea88f156c2ae8a870b422a12a20d44729293806a23888d16c60dd41bb862304ca097ca2494950be2156c2ae81d50e3619f466ac9c519a616b466d49c58b42169466a41d58ab61a8439081d50b4216945d98cd513831d0c99f837f288107562ad855d176a27044e28cd316b22a1c2d685b10b6606e40dd8cdb0ec61d0c3e08ce106fe36ec70081d5064207dc6e4546d96ca1f32a24c1b728761c6ca245447911a2d8c1bb85f10bf2156c2ae86230b8651b42e4807f083a106c1a894470e361a0412f846d2926520c59454939c4238442218d28a88f15742ad85c30d421c8433a9446a8db524c2ae855b0b861c6ca365493845e08c4a235491868a3ac48c85489804602c250eca1f0b422872510c345144152060a3812ea8fb1fec3c95461809201146b8488da8fa2d8c1bb888d00fe020420e8351291122365b185070abe156c1e994610c460ddca3e888d16c617c42fd949100e601f427f9493292a1bd4a46948b2902366c6ca9101045a08a41918d911b26363ca4b8d98a903525437a807d00e6157c2ad83d30be217ec3119481058a19f438d8de91c1a37648808229064637246dd8e01292f0a9c2b2827f15c95256712871b1c55524ea3e855b0aba170c339946ca92315742ad85c909fe524438d948506a20574a45948d1c55524627f855d0ab6172471286f51bd252341a8948f82ba522aa46c55b0aba31142d08c42a8c3188c1bb947d111a2d8c2ad855d0ac250e40e2807f00fa056c0af81eb0b92522c27f8507188a2cd462185a128c1522e35386b30aba157c27b848907e951f65b183770ab61574311947d2872517ca1581c500fe01f42e49489a9121c6ca4254899c4a521e37a8de8a90b38ac6f7c6f51bdd520e1a28deea90352040de8a9b8ab6157454d85a1152552062ad855d0b4a16b40de8a90a8ff1a9c35a855d0ac2081c1c98338a8fb51bc38d947b9b4251e62a98e1aa8ef0d7c2f1851ca8eb156c2b0822b03d551ce2728e10a8e3133c28c546b822a358aa32c2c70d0151162ad855f07a52236037807901d203bc446483b90761d8aa12c8b11166020a5b1cb630e3650942ad8623288a2a54a32855b0aba51aca3685c900f601fc20e81c528df38842a98da4a8db01e403e82c504620714a1d546b8be2156c2af867b0cfa38ac12c8dbf0aca3844a34c45b28cf10641e854658ab615742e1945b1c5551163118377284a2d8c38d81bd288a3692a2ec2c5046219f2a2bc225066d2d8ea12837506ee1a84311872116c61d0ca2b855d1556288c5188a9d06fe464445090d510e228341c88e00a8af5114a2e51e38d4e1ad48f1542f807650baa22d4391bc7517ca158b69838a01f40ad8b678d4e1ad42ae856106720cec1c8820696c7188ca1283770ab615742b0855f0b86515ca1c945f2856071403f807d02be07ac1e98de316ce2d8ca228b689bc715742ad85c328c2516c6f18dbaa8c71a9c35a83950671378e6af855b022a0ba46f18c6ca8c336f46b082e91bd5517e03780710389515ea2b945b28bb06f46d0545b8ab61574a2cca951546167c54e54578aba156c2e18e24a8ab0584094545380c61f9c1e44a218ab615745108a1f0b3e2872a28c41901d21174263544f914243541ad544d9a4a06246af544b9bd60e7c6ed4de39b5a15946f154499b42511e6f4839f1bb151162cf8e24a87350e40b1806f0389510e2ad855d176a2ecc2cf8bb6a88317e4359855b0aba2ecc5ab8a8519a6)))) (q (q (ReplayFast.packedGroup 6 0x287435a85fb037205941b6855f0ab61ec41e98f41010a096c2d48de11bf6360c6d78df30aca1bd45df816d198615047578ca28b531ad40dc80850d42287412d83111e8237849ba82c50b5237ea50ec165022206e450e8c9f9b06061468e4a1d8c4606e42fd827504e6089c9ba4165837217ec3118165143a09d41138272943b188c2fd81b902ca4434104807900d6157c2ad86a10e521ec41e98f41022235bc39185f10aba023c9a4942f22b6110422f94ad02022874113867f1bee370ca35949301b2011c6ab814d0eca205c256847507ea528a50ec5fb0aba157c13782c50e9a327c1fb854907e9059631186a103721ca404285fb0d6a059400f802100ce28749a4852f030206ac1b44a1d80d2008431186a1037217ec35a855b0ac209d46f181ea82cb156c31186a1037202142fd86b50ac236640b2807701ce28720b2c623037202143d88111036e17ec6b780831c16023ca17915b02020592705c1430c4606e4042855f0ab61a843d883d31e8204442fd8d6f0d6a158413a81eb05ca0c4c07d915b012a37846fd8df31a3a34ec208821d006e034437a80430f3935be01e803904e91ec67a08111010a188c35081b90e5217ec35a855b0ac201b403a807b00fe02041fe8e0b1b3235bc3d88a1d84ea07ac9a783128f63096ca1786b50d420c446fd8de10f6228726b7cd991bf6378410e815323d6096c0479349285e36bc8ad846308be52b43d881011be637dc6b7856501b2011499451eba69e529a6ccc5fb0d6a156c2b086a104e609bca178d989c17044404281b91bc2382c0dc811123d637d403f80850d421ad46c181851a3a096c1888128a3d702048f593758d6a06e47a080850d4e15742b08dfb138a0b0410391e8a6a3034404480a2a3d706e408880851c1d3d0608880850c461a840dc87230ab615742e186751c1f3784705c39f1ba137c62ad85611e81378e09183129b6301fc9bf4d379a6e0c4a6ccc31303d534de19c87d782b24dd215fc3fb02be44841394111810a188c35081b90e4604443eb86b50d420afc1898d97194303ac474c15f03890afe6cb85f10bf6378c9b981c50e9a0afc1cb815b28fe067415747d7822202140dc855d0ac20b1416382c1040e365c0e2815b26451ec66ab82e91b5d1e768d787d70695044631181b90bf609cc0888d9707f7057c07281c48223188c2fd81b904de021435086b50ab6158418981eb00f201f40e28d96810b188c35081b90e4617ec2ad855d0a8604443d882310b861724329867507fa105c20d8e0104de0c04a5683fb010a367c6c98d9d1a9e364406d81510092083415e828104fe34cc0d98d98810b0fec088855d0ab608c42e4841b0d42188c0dc87230b8638042fd867504de0c04139841700ea01b43a187b10f3a06fc35986a70d6a0c8c27b81ab021647ac8ad8551010a02b428a88e928b605342a98e131ae6361c275932a91d3156c5428a5d14760f046f9479d8d4e1ad46fa808f22b604040d5833e87f71acc088855d0ab608c42e486a10c4606e439185c31c0217ec33a826f060209cc03a806d0d6a52820dfcdd1073a37c208ec45f0161044631185fb0372150c6cb811d0072188c35081b90e4617ec394854307f61a9c2f886b30d6a15742b088e9194219fc116825b058e221c7078a05037e07046d4933d1c1636c49a882e506a201a40b0815d28b60cfca1c81110356042c8ad81b3010a02b469b8533235e14543c9879d02e604b46b24a1d8ab6157450e8a22a67b156c2af8d4a9b53085c1088da8a6534cf40ef4db1806e00d46d84e0b881e102c7054e0f9c1e05841a882e526514d466d78df71b8600d410b840f008e476e0e391daa65336bc6fb8dc3006a085c06c840f008e071c0aa91da9c1f1d0c35386b30d6a15742af86a1062e37d4700835126920574297833f00aa0fd427b8550994317ec33c845f01d209bc9a4948306020b946508df59aae060c6c14ca181d202c40469349140a06fc0e08d571ba2360c69d8033043603d402181170f021e1c3ba91af074e0ff423a943e91d306e46fd41ef82c24d3a08ec6230d4206e439185fb0a860fec13a82730452520c180867905820b940f785610c4606e42fd82750452157435087230a860fec13982c1040e520c17286790602156c2af8ca108820f4c1fe8d97294e04746fd8a0528b6053451e85530a0e348c6e388e9270132862ad855f07a9236e6508760823b529c6fd8a0528b600cc0a6811d0f0e1e0c46d8a3d81a2036469148db8ab6157451e8a9511b62a442d591ae947b28f454e88e90b4646ba51ec5a10b66237c3b04a05a88e2a2a0f7c5610aba081c2fc846d1b2e529c6fa8d611a4e383c70e8dcb029a03442218407008e02a451e81ef140937d6a538df501b2103c68e8d571be6370c221814d008e4e026fad4ad1aba382c6918dc7029a102c068804704221d943b0876f1ab31e0c9a84ca18f0604722a1c163038a03ac072827287f7188c35081b90e461ca435385fb0d6a156c2af83fb0a8609bc13a822d01ce0b2465081611a963564297874d02460e4c07d80f9067e0a546cb9329292a37ea6acc6230d4206e439485fb0a8609d41fd826f045a32840b080e72935352e23183d499431ad42ad855f0d420c5c700835102ba327c23183d0993f1a9c35984f70ab637d46ad8d611a9635646a884eb0aca327c65185a51941) (ReplayFast.packedGroup 6 0x16c10480f1005637446e9834701f603fc1868f6d0d3a163c9e382790de217241fb85630ada15cc81e903b075a04b43c787930ff21dec1e2938108823adc14f94d904e50d1e02b902f043a410c10a8ffb041200a40158ef9269a40eca8081eb26a6158c1a3947caa073a3c9c0547d80ae40bc16f821d2086040c7a18061005637446e9941f207a13cc082541f89ca0eb49b1947d078d0d1e0158057205e08547fd821d20864d3481d8ef9041e405c0818f4300be16042c8903d0aea13ac1a3941eaa03015c08182d906261a8c369810b060a41029e3c029040e0b7c9e3458b8b16081c32185caa9db15cc2e44575875a018402f8575274e13942b187870ff60f1a2bac4eb00c2017c9d384e50f021e1c3c588010ff620b42ba850ea83350640e1538f8aa640fc20a848907e50c16292853480af374c6e880571ff6082c80b832905be008c0148019004200ac10b9043060a164408292410d723b2c2b7903b0da2158c07881031e86017c27494ed025d0c16182903c8aeb018410483ad07be0f8c1e185810942172420e903e860b03c40818f4300be13ac097878f0ff21e0c8f680571ff6082c80b8329042e410c16f83052a0240ec1d6857500c2017c9d384e5271d540602d802b1ba2374c20d83d3079e15bc220911b0d723be40848f6d208253fe2318e6527cf061ca71430580ae3fec10590170652085c82181031e86017c0158dd11ba60b949f386d5060a3be49d3903b26eb106c1e9405782063d0c02f80f10056015c37783290de2405c1089043020a40f4275812f0f1e1e0c3fc937505ca0c0477c93a729f34d3481d537580c2082401481eb0ac615cc81d83ad078e13942bad4551df1041620b83f680af374c6e882df020a015c35c82f502063d0c02f80f1025a00a410481eb0aea40ec2b1937529db41043c787f9020601849bf8ef9021613941e484410a73149429c40578d4603fc0848ef900ae3db2a0ed41d03d5015e02f81031e8603c4096878f0f06008c02b82e5274e045c81d81831f5e53f4820405780be040c7a180f1025a1e343d3878f23da016c1048023005207ac30f85772082015c7d7818303864d442a98e65207e117c20c94ec80af53f402b94f8a9fb061ca7cd4f91cc953ee732904129f30394a7bc463016104160828dd11ba60c3477c802b05ca4d3481d81031e86017c0788571a74e12469ca8780820b37446e9830d1df20b7c0818f43041203c401481eb0ae215cc35c903b02123db408281631f5e13940c18a1c820b08241a84103841237446e98103205e0c9c19590170422082c82181051ff5040e0818dd11ba6083c10a821d202e3fec821833309214786010801908324782a79c0e5016152ae0c18fae892352ac9d7410381f253cc187810306261b5401594f720864d3481d902f041e405c1728ef9026a0cbc81c849129eb0e6c7d74491841e405c765903d041253d401080190106173425780df01da194c7328eb7207e11ec24854f3a9ee410ca7982091ba2374c19386ef202e04141058ffaa9e753cc82194f78422087480b8327205d53ce17280f91df2018402f820901e2008c6e88dd329ee4ebc36a94f30b9153de07c81030d3a0cac18954f580c2017c078802329e701ec20b841d083640f481f903b09ca046c3c387fb0f9653c6220844329df02c47324105820a00a49d782f526a553b60a8802b29d603c408c87870ee21e0402d911f00b6154c81f94ed097e50fc0718e651d6e021c05154ed8f1a1dd40788475091e122475b903d074e4d847a181011ed953ae27294e9879e40ea963c2d3258d539e1d78413079d539622e84bea9c7022405254e188020f7a8f7c14723de04baa3fc231010528760a2947f1439537e04380c9016d5376309867ca9b7032c0d98eb6a9b3023406e80b0a9af0c9418d86b8a9ab08c41a854d3811e21fa9b7c04926dd534600c80210105533e00b801f01050c0e88d812285eb0c0c17a86b89ab347b46ac54cd87620f42a65c463079d532602483ad24e543ce20e90f2a98f08ec97f54c585ea07aaa61c2310b9153063238598a72305349c854bf85fa43f2049c0910126180aa5ec57307a14d3620d934ca9770a1c05a54b988f602da088c033022152de0198151081a04421f0c3ad0b060f82a32c0870886029a40ac61928c912be01c80e50105124620380cf0886021c40a84ae890f121c2488602a96b0df443854b38d7a1c329b2c37726c90a46148829d0c0552c61fe807b0fee1f2c22080b0a95f03d41748116a95b105c2c8923a904f070c413850ea95715c418c54a580fe0492a51c07b00f20f4c01681eaa94300d40a5804508224c1aa4dc49707e5525610581c703b951fe9898118800b200c8d7800507bd025e04b82910189447e0e1911f023151ae209849724fd42de07790b6a88f0a541038025018950e601b8409235d4d2e20c934aa703022c05a537f860a51529bac6d30da207aa994c26f04ea039c05851f789d635da886d10d05260ce28f5c09522b53d060658ef69d5f154c6c34de38bf6378a705c5330e51150e0658d42857f150c15f83129bc709d46f882729b87195c6cf4daf8fae359a6d4c1511a9d36662d28c689aaf051450ec0f302591ec609e923c83371a9c35a819b032a0cfa2d4c59f180d06e66d491f71b79059633a85c2822346bc3c38118810b06e404281111c1e)) (q (ReplayFast.packedGroup 6 0x3adc3b781eba9d6021c22080a483bf3d0c02280132086104409a8ef90066015c07881df207a13ac0f58faf0ac640ec20f80c724ad158e009904308223be4a588ffb0aca507a20fc0132086104409a8ef900ae00ac20f903f23c210640b1902f0dea410422d94eb098e0f4428886530ac616e4415441f8026410c09a841f1df115b699b9392883f0114208805700464104a7b8e65268a4e4a0f5d0430822008c0c484910f2e3994820841f00f653da0efcf430046077c03d8415082640fc81d94f103d60f2606c856d1f5d07ae77c84e5008a004c8218411026a00cc02b8029235e1d843c387f9274e0f2417285630aca07ac7fd456d819e163a0efcf43008a004c8218411026a3be42b684e90f2e077c7d747978066015c011802b030606242488f6d1cca410481f8fbf053e154c3b341df8ada13a47a180450026410c20881351df200cc02b80f10046008400c812f0f261e5c8d7882d018e020c0b1902f0dea1444272903b208253f40ef456d9e8615b401580450026410c20881351df200cc02b8793235e37461f98489293640fc0678eb68adb3d0c09a856c8ee3015c078856f808a4ea2248c1891cca410408ec0e9023907de0c181c283bf064c7b6411382023db401980570226065475b80cf26de1de41d3413582a23be2089c47b035e3ada009cef902a2004a081c491022d004e09a81031df2015c078802b026e04643c087870f721fec08984411ede40ec20487cb07920f0c81e85630026105c76585c9202e16040fb41139df2040c0898135005604dca44805701e2031c07494b7207d04de272903b2082106ca6541359df2040c0898e65026a077c0a88dd101e204643c38057005604dc3b88111296e50e4201903f207640f42b783f30b9a12cc1e84dd180ae03c41fe841d29ea044209bc4e91cca04d408180f11df2077c0a881190f021e346e894d1026e04bc7a14dd181e2054408c87870226015c01580c7296e50e481f903b0ade173425d83d083bf3be40a88e6503be1dc606880c91f5e163e0ce8eb683bf399409a810301e23be40898057005604441fe81df08821024a7441df822603c408c87870ee237446e980a50112021c7b68eb7020204240838f430d7203c402b811107fa046401594b728fa40fc81e848b0b1a0fd209ac11302063be402b802b02a2139481d904108360f3c220845b207e035420680a88227011488f8f42820704d47fd8ef903be044c08a8f6921e239940c38f6d2082040408481071e86040c022803300ae00ac6e88dd309ca53ac81d845b07a640fc2b1856f01aa103435c91af0ec21e4c0039495202e163c3789363020a40f2878c02301ca02c4272903b1edf118c8204f6980563ebc0c181891eda399482081011e86040c14f457181d2117c7b7887e853f1394a7584632075077e77c8023053e43c47a181df1f5e060c0c48f6d1cca41047df8571081a102481f903b08b63da22b8c145008a00cc02b8570a6231e4c0964fbf818e03649a4845f207d077e77c829f21e23d0c09a8ffb03be5344076903f018e0514022803300ae03c420691af0f0e046c17282e91f7e40ba0efcef9026a0a7c8788f43028a3fec02b80f102c640bc174811b0f0e1ed40ef92550ac6405ca3e8ecb207909b613685ef04ed43c601081011eda060c0c38faf1cca056c257429f80f60ff420b841d083640f481f903b02a2040c7a18101053e52ac7b6410382a2105c81e83fd01e24e34081429f8066015c01181011eda061c732819501623adc22094f8826b3be401980570046008414f8f4302023db498881351f5e056c0a894ef21e2061c7329041095e03940ca80b108be53f420b8eb7088240fc81d903d29f3033ca6454ef80564d34272903aa1e33be414f8f4302a2447c09a8faf02b64c4402b80f10046008400c8575022240ec063808321e2107481e903f273e035422094eea23f00ac0248047207a405c09f84170b220fda09ac02b29f20a7c7a180210032540488f903f083a04d4041511f853e3d0c0808f6d1df203640c1814d01e2447aa80cef9053e3d0c0808f6d0306053498880f1018e540481f911f89ca154c88f5501818e04047b68183029a015c07880e31d6e010c2728110a62315d4204903a853f15d481d8409053d15c63ab878d0adb03c4096429f853e40f42ba903b1df215c4a80856d0ac6139420b8145008a00cc02b80f1004600ac6e88dd32a0a0f243fb87f90f1a1d84a83825501624c44274812eaa0f399413980d5019208ec81f935f1d6d5416011844101623994221903f21e64112a80c145008a00cc02b80f1018e4ea22b8c57520763be40a280f1005207ac1728570a9eb035481f54b1828a03c401483ad09ca51f49d382e503d6158c1e3938d0fed51f60788781271b1e349b0429f853e0ffc2ba903a853f0a7c77c535388be41022bac02b26990a7e014802b053e53e21a3c2e502350a7e9b1878f0f060514a0f93a70ac60b940f54103828a011402b8023083a106c81f903b272652c473240578052082403081031e86015c8178215043a3fec821829f082e106c81e903b068e3be42ba82e503d6158ca0f434782063d0c02b902f043a410c14f8417207a13ac20d903b075a107481f82151ff6083c80b8dd11ba60c341989039271a3adc0ce94f4853f015c817821d208608547fd820f202e040c7a1806100be) (q (ReplayFast.packedGroup 6 0x163e089903d0ae204d41e48f4301f23be401981011eda004c040805701e200ac2c7903b0f6a1e14114821f205e405c37a80470a22158ca758761088241048f694fe8f0b163c81d87b5022640f42b8813507923d0c07c8ef9006604047b680130102015c0158ffb1ba2158ca7584412082118c73293e70ede1e143b294af008e40bc11190169ba3163c81d87b5022640f42b8813507923d0c07c8ef90066004c02b80f10056046428887870dea40bc1119017008e077e0ef91ae8f6b0f247a180f91df204047b6801300f2008c0c38dd08b1f0f247a1813f07923d0c07c8ef909ca0ef42ce8113207a004c040802b0b1e107c34e8c490dea40bc1148ffb0afa1594621458f87923d0c07c8ef90026088c10f902f1ff60c3c37a82e9169515c62b88411208515c61e48f43081a40fc09a80f91df2004c02b80f1044a08ac11890171ff640bc174877102361e1c3da92548227100c09a83c91e8603e477c81011eda004c011858f202e087c11290431d6e060c0c38faf208239942b88113207d3ade1e48f4301f23be40198057009204d4009858f202e087c7fd8223205e04047b694af0f0e16e48d7458f8b1e3adc1e481af1e85163e1e48f430b1e0f247a181011eda022c024813501f23be401980570eca1de4a5d81b1207104d61e48f4301f204d21e4c14b07911f561a593950fa9107e1f994c107ed0426084935a8793107c27480450026020402b80f1005613ac81e83f30792122481f840d1ede3db407d8ef900664ea277bc0871ded3dbe20f84eb207a00ac009808109d20fcca4d8eb708ea0f240788e8f074d107e20f8faf00263da603e94289def032405247a984aa180a248c3ad29c1107e022805701e2051c20f8f6d01f63be40198491207e036420692568923107c7b680fb1df2051c0788023092252043c7878302321dc62728f68883f03c4a4087950f821dc475b841f207e1ea42478ef69ed33dbc81d4ef7802601e402b8023018a09e4a6d9039073640bc1118229202e3fec415c1c703e51eb623080b08f53107c81f8045028e03c4a4087930ee23adc009808100ae00ac7b7903b006e46bc1ff840b207a410c24583f50b7e4dda20fc045028e03c4a408793083e1e3c8f680130102015c01580d920821eb481d94cb1cca1ea41e747ad806e101c8d7441f802601e402b8023030a3994820841f016240ec22f8037207e03643d6477181e252043c98147008a004c03c80570046032c3b881851cca410420f80b12076117c01b903f0f5b10348d7477181963bdc23a80f129021e4c0a38045002601e4040805723de154ca1c903f2076410422d84be8027447c4158faf0f5a3adc0658771207e004c07c8f43028e03ec7b6804500ae03c40158fbf207a41049a5903b006e1024a1c87570f261dd47b4533788ea0fca8f0c475074d3efe4158faf0f5a3adc065801301f23d0c0a3804500ae03c49b0879328723efc81d511f90563ebc3d68eb701961dc481f801301f23d0c0a3804500ae03c420a8419207a40ec9b094390f251eb63b8903f0f5a39949a994d88f5b004c7df903b01f23d0c4158faf028e03ec7b6804500ae03c401580d1030a1eb40e194390f2604bc9b084e9271e40f23d6cfbf2076004c07c8f4310563ebc0a3804500ae50e43d64fbf8ee240fc7b7c02b269641023b8c82b1f5e004c07c8f4300ae03c4011840d0ade39943b8803720763dbc06e841e9edf004c4158faf01b203e47a1814701f63db40788eb71ede40f47478dd29edf1dc401b903b0056104c1e78771006e40ec0788057002603e47a1882b1f5e10342b78f6f1cc91dc6009840d10563ebc06c80f91e86051c3b84dd3811652e22b7c03101b2051c2b7482b802600840af882b207e374ca6884af1cca103407d8f6d01f23d0c06f8eb7011200c4063804500ae3efc81e94b90ef243c60a587649f7f03ec7b680f91e8600c4022805701e200ac0a587570eea1e347b4c3a7025e11d427483f29ba701ec47480129ba3107c732482b802620960af881781da07123d4c44129c507c60f880a48f2f1ea40e14013827a004a2dcc1af1d6e163e065856d83323eba2b1c4e52076410420994e7053e116ca7a8e6483d7105424583f283bf13d41e440138026410c20881351df2015c078802b1e8601140ef81eb20761394088934709d213ac81e83c99ba210541e4903e83d7077c7a180132086104409a8ef901e2158c0f58faf268e10442dc8563008a163c2b645b98ac60114019805701e2106481f80d924ad163e82084110066015c01594eb053e110422d8e65207e03442a9939326de46bc400876f102e20a405284b10a2600342d283e28adb41042088563008a015c078802b207a104ca73829f08b639942b6903e8ac70114019805701e200ac27484eb207a104c1f98dd108ea12243b28111207e205c27c94eb088212b20f5c02303d653ea20fd4f7208107ae20f903d0826077c7a180450026410c20881351df200cc02b80f10056158c817816329a2031c06f876102223adc8f681ea8ac740f4209841100ae03c401586f50a2253ac2b1903f08b641022b1c0450ad9144608c88250a21107e0ef8f43008a004c8218411026a3be402b80f1004600ac20f93630f1e1e343c18119208253dc7329393207e106422d94ea883f1044019805701e200ac03d80c701ca037c9b781111cca) (ReplayFast.packedGroup 6 0x525e11885cca77718ac30392af0b5a4eea531cb9314c605b462a547d8c924da4102859d238151b6321823b05821864153831904dd25fe44785dd12fd434e11f90d2a8cb08ec30c8602a8bb42b49b49447882e0fcaa20c6350b3e1ed2a1cc639056e1fcc8ce5261884e4982a14c62f0c7231faa11c6990a3946f6311823f2379507e940914aa8374ac48e188709b3316b46cc5103844a440a001c045000505f6383817c8a23054428853d387fe53223eac1490fa9490e3839242a48f014492350b5884e42d22e8c6d50ba1447e208911e8f6b18243da51ef81ee47ba9e3d181278d107e36d841e8adf03dc2b741f7828e07da826c63727a517662ec904ca7e7053ca574dd3819e374a9f1c0d3014d0f8620583e0a58f156c963458b844a162a9b0c14b26c14f360679464a7830384a2353b18c325172997c0c9265d1f2e20187caa74f052c9d341f5842207d29cac2152761499e36e9266802308ac0085269882e49a21e4c43307914e3611494c4a6ff106ca5e5255841649529a8c6072781378e2f48de2a68f06149a8487b8c6621ea98fc375263d02e606480b89d17033c74541fb81b607ea408c6e1102121be0a2886e8527088414948518c7e214204bc0e1012d3a760218e9ca5ab104ca0d52a381ba525a93fc6d5254549c6209927ea24b104c8925215856e46ea7dfc2b7242a4daa43ac38921a5195616c8fbe8ba307a49518463281d11561ba913681230244630860918ca11548b68b8c88ab0244630860918ca182c5f085d10a5e313c52e85d50b9e175c0b6845518ce0dfc9ac835d0d221f8c8be851c88ab0244630860718ba182c5f0860918ca29742e8852f189e05b4368855b0baa175c22a835d0fbe1f8c5b2881f22fa1fa428e84c90d161a4432a93cb167119560488c6118c60d141d086550ded1156302809118c2181c62e860b17c218246328a5d0ba21b44380855b0baa0df4571864d04764dec375887526fe4e8c22a871b106609d49518c630fa2074c59c85d38d864f8a2e8c09118c2181c62e860918ca29742e985d10bae4d942dc8b3906ea2e34166927118ce318c36193470a8e15341af8c4f18821f7c26786df10f14b2e9bd845704e149c60488c610c1231943038c5d24e21cac3a651bb86fa4f34a5a50d985824b2a4bfcb6506b117062e083cc81230244633897f171a46ec59c82cd25aa319452e85d7268e0d7c2a390d9189d4d1e0b69346a6ff14bc627935b82da146a96ac09127d6319a8ddc09118ce18148dd8c650e86472e1bb92d4a3770244633860d18ba1b548d681e90b3a16ec62f8c630d7a1c3c36e85cf112e225442b881f0b0e1bdc0f683410dd60b4c18a87d7067525fe0488c670c7e08fc8b68c650c1a184462e8be1228225fc8dd837103d24a8c22b940ea37745b40488c670c7e319459c86c912fe183462e91410c222f842188c4f0ab61754387888f233e1bac86e84c90a2d25fe3068c5d228218445f08431189e25ec4bf91cb047e175436a8b392556223c8cf838923760dba048ca5d0b9e175c9ad8b8d01224dfc34982cd26b22ce4627938d18ca4e3e2979364a71b0dfc2eb85cf26fe1a349f9537f86fe4dfa048d35b171a0dfc0488b39059a4dfe9a286db18c509dea73859681232f843088c650c1e3174368935b171a0dfc302936506ee46b40f492a3217216ec2e0867504ee0f3c62f826f012253dc01586e100ee4d1409182cb062d4d6e9ad8c62a6c74c548a5535ba2da31942e786bd0db64c54396516d86ea45b29acc37f02da1f941ae53539d621cb29a5c6eb0e814d1e2a38c4ea68b173c2eb9028a2df42b4102916e800b05840025339881a036c3ab5337882a12241fc4011883653b2002d37f0605000e00880050006510294bc08100f60b22878c04521e1076e1088565038e076a925c0e1018a025c92552698b220fd2776c41b1dd9447e10e90b782ae1d92821c6190cfd4106074845f269140f62f385f704dd40ee07180c4a07308bc85b5017813a026c3014fbf85ae00ba7b7c48f1e87038c25f4eb78c8210b430b86029d1f0b34a5a946d05d937463839296983f0d14914926924cd287621184449053454c32e47b5856e196a3c2c41507e91dce1d380f71d1d0ab63ba878d016e002409642a5855a17dc152428b8c5e0a2a3b8c54d183d16e630d94228b1f22a48ce45718c4a11a22b6c897109a15aa2b1c6a50671107e35e9288879302b414fc241013d07fe31e859683bf064c2964137a17a493209ac0f31439044e0a2935880af46bc41485128027044c274813507923d0c07c8ef9006604047b680130102015c0158571026e1dc4a7584f9207e1104820829f1cca03549f3876f0ee61d9440d8049095a4cdc81e4137826a0f247a180f91df2015c0788137207a01240ef85b90221077e1e48f4301f23be40808f6d030615b209bc113005604dc009808109d20fdc0ff8013010200ac08984e907ee1bbc20f413780560f247a180130102044c27483f70b0204d407c8ef900ae03c4112822b0462405c7fd902f038e0ba499c811a822704d41e48f4301f23be4019801300ae03c40158113207a15c42c79043044a08ac11890171ff640bc02382e9026e046c0ef8786826f004c2c79043044a405c0238113207a15c409a83c91e8603e477c803302023db404080570056158c09b94eb0ec2399422091ed27cd))))) (q (q (q (ReplayFast.packedGroup 6 0x8eca7492c5279634dc6b793a3057e4594002922696070b4c375874f0e0605b4369808506ee582458185ad277e074cb05c311000a0c5a581d5671605152616986eb0da61c0c46988d7010a0ddc9e59609150a155c2d6860709f629b426c85491416218e32694e922d64b122a4c6ff046a18bca95886d10c610ac2a48a4aac134afc002925aaab3405caac55fd872a34daa02d5fd09f6541c3a7871b2809581e9d18272ac0b0e5489f55ffabfe141c3a786c12c0a55ac266857914762ca40b693d7a7ae1f348cf8518aad713ec2a68c868af31b042bc8b5b151255ac9eb45798d8215e4aad88330fa24f5c9a8c4fb0a9a2d122bcc623099a1bfc3608a1b068a48541668a0b072608ec8678835106621343e892cf26a2174c5438a8503a6545c3688578ac0b1d3caf7d5ef2c070b6c1c4960186ea4a62affc5332bfb4d943a755fb8c8a165a962c623010a4b12a95c2b72a5557e61ca8336abef217c42055f58c3615faaf8c2b72be157ce1a29214abe318bc32e5543807e00f42bf5529aa52550aaf7c4fb2a0f15345ce4439856e18bc21c43b18762541aaf6c5072ba157ae0e982eeabd3019c017541983065062af3c1c904e15796218846eabc708fcade413f827e136408555e18722474aaefcc0d2ab62aaaaeec5bb26d14b3e2ac92ceabb71bc48f355d984260af2aebc6a705b60e1c8ac817923ea05dc8ad55d58de2490aae9d5930e1d5746284850b2891573e06b821b289157360bd9290ab970e44a3e55c98caa1ae254cd1ad1531571e2f0869706b104ae09581ed067d40ce8249032ab8b15941e255c38d4614b2ae0c1871cb556fe12295bd82f64562addc59d077a15daadcc16722b156de2118864ab6b18ec432558f874e054cac755b382da3dc2ad8cb65233e1334ab8c16d2ae156be02780510b3556b63008270ab57567448547bf83e61efc3c955a9884e112aa8ac3c109cd4126a8a9048ab4f18249db55a583920ceaad1c1c9040d568631485a50dba161aacfc3892269567630f857aab3747cc0e141f1811203440c281f0ab330e641cf8fd6822f03d408b541981ea0534a0c55978b4a1b7437b55958c3a15eaac9c88f233e4b0aac8c23f10e9559e0b695672afd563e20792a6a69b0ecc9a6448181661202aa3d5470511553e2ac954eab1b0e6c0c5558ba236049a00ac7c1002952f616e94bcab13128c50e558782da55faac2c39125d5560e1c8913eab03176c28e557f86fa08d41ae45c18daa17021f5c23506fa0e843f687eb103e43541f5557d899a05b41ae9567a5061f8a9ebc3452acd4be69eb92f8aaf70df411a957982da556c8e4835caaef135435c55758722545aab9d17321aa55c628e956f8bc60d72aa5c6c12a9555b63169552aad7556c8cf87ccaad3193c21b8602aacf0b34986535187824d42ab2c013030606247b68e652ac7023c0c0556187a611aaaafc205066d53b61c88334a8ef4da4a7690aca77f181c2b493bf108e1a4c8cf8b6528ed55762218f22aab705b4a9850c781b247ba2bcc5790afe08bca7390ad218d55660848180aaaf0c9400255558c0e16b432c555389461962424c62d0b5a181c1e084a326a2212432c5551a0c251547874f7783063ddaaa7c6e510f14ab63e1885f0512196c0f692aca38318a42d6860724ce540444481ed10be4702a2bc2d30daa07a4a2b554d83da0d0419b554b8ab21b74a7e44e18d8213827b8c4cd1ee154b62f6860104e94b2e11d952d0c4a08ec2ad927f03d24b2aa96c55b0c3e49fca969544aa9300f401c826caa8f07b42cc5543a216550c2bc5545a4fe46b4aa1c41b079d4afe36a92bea1ef185c87b554186e24332a9fc4210a3954f63769202aa770e1c89a55399e1e39cc0c48fccaa6f39947d781891df154d61d8843ea52308fc16a837106d944d61b892909ee310ac28e4eff8c5a44d2733ceff1ee2061c733446588ae1194301456b8d960f042b59531899a54c2a99c23f22b14efe30393beaa63109c28e552f812602c2994d329011e09d22b5d3db0ad554b61d88602aa5718bc32d552983ca00ba866c38521995496a928faeaa4f00ac093511987164462a92ce65030a3db2a91c063103612b2a90cfb71dfe060c7b8551f80a20fbc017551d85b644fc91b951b8446081aa8cd2ff2365545e10293aaaa2b0e6c7db52eb8dde4baaa89c5a519e141b678284e520d95446266851caa1f09cca6c92c8aa1b1f5c88a550b80ee0312a84c3b909bd541ea0985cb0aed54163778650a307460c10355018dba18a42d28587108a1bdaa7fc46b08de00fc8b554fd8dfa133443b54fb8af2431c2bf54578af215fc20d90c724ca515aa7cceff09ca413aa7ac2c1228953c636d86e3189153be16a92fd02f205dc8ad838b246e44fc378820105fe49046e85277a2ae133c93b88a0a5bb16b435f860727764abc15888a525ba09baa76c231082e1732a75c6190d01487631e867f243a480a947c23d251d53a616981e12979538610286ef26d20cdc2ce83410ded536e2ce865aa233091488c54cb856e4eeaa64c5ad0f6953160e994b8a98310c430b817ca97b090c10081d0a4fb48a44478b65217a1b14306927d06ba1a4c2ee914aa97318343628568a96f1b6c35e87eb0fd23a6e3ac90bd1d361c323dac62f0f6952c610181d0a95f10c48a754ab8b5a526e75892ae90a31854428869d0e45) (ReplayFast.packedGroup 6 0x26b457d82350c721cbc8a59325103a220445288a10f864354abf835902ce05ac0b48699059e17041a086f707420e8c2ce850b0a120acc15a9419235a1d842738cb5077e1d4a2e0c9ab135e1702422c7b705861b6c5058a7b0c72452c45288a3114222a43e1881f22e61d74961823511a223543608167108a0d0437b83a10746086c15a95d0908b235c46985c18da60b4c38086f1067607b414680b307920ddc04283110d72078492042c387d632fc5858a8f046a55f205ec2d30f6e1c0437883eb02820e449759115067e0d040f682c30b822ef45db8943176a02f45d985a124ce211440845c185a61bc419f81ed222a0d043db870107d60dfc6178ce713ae32fc54786dd099a05b405e8cd9267e499c444888310ae45ccac08586817b190c100834f0de20b4c8fa85c1017a4b1a161c2d30de21edc1c88141067e080488a834f23ea4bac36986210e020fac1618bab177a2ed42669191114245cc2a5911d17010b0e5af89d9099a0b0c1e6c16d2ae6228497a42c383da0d0454488d3150e190c8c888a51146215c40f881124ce16745028a85079a1ae405ed10124820b0c05e49d983da0d0465c89ab196e190c8c888a5114622a442b881f0eba204493383a10b3a32d415889d896bf0d041f586c119ce275c65f8a8f19c2190c266816d0dba55cc3f5888307421bdc158859d267e27661e6867f097644024eac4c325851ede37883eb0e921edc32989d513b20b6c91b838723ea44fc111933b1c02444c5af82c91f7e152c9fe4fbf8e923efc82582b716112d7e360838705b644fc1a0923703da54040a0853525d62d6454381151e5127664ea87b70ca60fac4ec8b5f1f7e3816a8c8bbd07022af25afd60f177527663db89d507d60e445af8e0506fe2762702c9d528052d7e1f587490d8238148158cbd17762d7c67682cd0db64abca7e88a0a0571b04304902b28070fac5de8cbf230b2d848698a8e9f7f1b04304902b16c23efc58549d5aa76050416987b707d61b044ea837b232644fc0f683412a0230bc5de8bb507024bac55e4c2f86f60dfc617951893ab152c4ea502ba5024aba617d2eb19c127561f587b713aa32f46768c2f099a4abc582d403114127563608609230a218e315841e8f6f0fac4ea87b707d61d24582886305b648dc1c3913f044621f48c0902b27fa19048c653fda7fa33b41c08b08a7fb1b048c286db07024a3457d5185997e5814618502b8a6a425a43ec04f0e0e185c3219317048a08040bb95d72341218e1f58863084210b44ec887d07d627643a486c1072240ac1bf8ced197e1334899d3fd0e1d40ae1bc907e90c7152c1f589d910c621f6a8c902b10f92b5e31b8ad690fb1b0465e8b5f19da30bc58484cd08560b3436d8637046a21f48aa502ba0561b6c398928d11422bec8c28b50a05732fc5858c3116c2488c8e4887090c70fac4ec86170e920e4432182c123a608ec34095170166218c24f837f197e30c4670863322651ede1f587b7160a1b04815953b17762ef455e86db26c718e41c09362a347190c8d15285a1061394789502b85a61bc41c891f513b238a6a77911893b32eac5dd928517791ede1f587b713ab339c65c928519c91ede16982e507d61d2437884e9160a050471485fd0bf210cc4ea85351eb627640028f2910de1e543db908f05f60bfc80986b924aa490481582010642546484b49d98282586a053c0870192029a4eac9d913aa4a144d74e2982820b941f587490de213a429a8e271c523d6cb0e80051e5221bc3ca87b7211e0bec809925520560c8484b951928cb190ca32561d82820b4cb0dc6f106720fac3a4853520ee0d24220819f03563fc4ae38f91211e07c412f8e86ab8f3fc483b839f20b554661bf837d16152c164eb89d3250a26aa431ce071c12180a1f5c5472b8e218ca8c83eb160a57bcb0ccb5f0a6a2a341a29615822a34de83b94551e512c16ae3886325a60facab584cd160a434c69b43ebaa32571c43183eb2c29585e7f88f2903123a1ab0ad6132b3e2eea1f5d5c710c64b4ca8c83eb099a584c54695671611584e31091ca87d7571ca8c8cb907d632f2b08d19f24453efe1a28fbeac1f2d7c67295f31611434686883a2ab8f571cb06534b872a4d2ab06c6eb072a4822b02d2352445571e3a195c727ad57f611f836eab8f151ca8c55518dd6066488a436586ca180aa8cc6c10ee315343b8870e90ef571c43b55078b7619fa3b8c88f233e13ec3b8540589f62e723b8cc872446153c3b853d78a9a13ec64d53bf896610b423653518a9a2fc2913c41907ad218e28382bfaad60afc3a7886316b62a248699603176d218e15f8863160a4d44869c16d099a1b049eb4d37aace2aca582c54d09f629b2431c74f09f6218c1c98b032a0d218e15f874f09f6218c58283752a0d2c163a780850dd61c0cac88b23157a0d1408a82b72aa21c54582958b1e052c16a2a95191df12c0e1ba90d290c7580c51742bf8a0e0afa2a4c73f0369040e079814502050afe3a795ff280a0afc65c83eb85a61bac4d789ab0da61c0c360808506ee58249e58cb50b5a13ec64384d907d6218c57d43eb856e0fac1a09604857f1d3c2a48a8902da0afc582957f0fc645f4ad9854f185515262a482d30dd60d043a786d306ee57f22a4c4cd0e9e1b042a4816d16060afe16986eb072647d432686d30c421c0c042837726ca)) (q (ReplayFast.packedGroup 6 0x211615f95e305a20b4c360853109f6326c64e8b9d0e1e0dfc42247dd86fe1f72270c08509c129ee300843b087a35bc0174a6daa8654a2505c6db07e128163bd80b493ab1f5c27b49ad8e0a13543788770935300f401d8316911318dc21191548ee31b4c9ab45318a820afa270c6d3279511562a3874885a3151c15fc2bf047e115416843f187024c3a168c2d10e560afc3a484e1099a0fc41b892952c31138605e853105a21cac3a482bf09c22d441a2961514f513861b8908e85a30afc270837505a21dc465f86c1253e33b23b8c4e1057e0dd415f823f05a21b0416d838906de059cab5953122fa226438793d684ef18f413b44e189c21dc41f880bd0a662d841a280bd14091dc64ea83f089c30fc405e86d309c214cc2bcc72523621ca2270c3f10da626a21f8c2bf017a14c4ac8894485a302f460080bd09f64d4215fc2d117560afc27086390c6218dc1f88abc89c302f45ba86db22d2433a1f8cbb5170242b41f8940485a30afc36d837f02d61dc450582d116a213342bc84e085a30b441bb87708af305b4abc95730bba2222168c2bf0ee2282c0b5837f0d820b4421385792172188c39186d316ae183c4d68ab3145e08ec96e8b5a935b08d431c91548af30afc395874d0ee20b44505816b06fe1b6c2bc89ad24b2452a4d6c6390c622acc5ac95dd151d1d462dd92da8af31cac2bc42778b7609dc2bb42d182d62d4436992df017a05ac4d68b50859f0b4416787510f5e0762517c60f07821854380864305824b1411d842126ce09cc0e980a127b24b02505c16b017a2ca41bb80bd02d62ca436992df017a05ac59489ad8da61cac3a686151c151dc615f80bd0a621b041bf872b0e92425c3b889ad084e0dfc1c88a0b046a18e4abd91550c222a32505cb0914161c3cad8888e935b0dfc65e861110320e4457d4771817a0dfc39587490a62425c36d86c117fe1c3c44790bd0722452c31c8aca857f1dc415f8cbf177a26b41bb9184935b02f46008a2f217233641e08a6d0e461b4c5b0834513592a3e1c8946c94db42e466c861519ce16b484893d5210528be65f85792309281660085b920c2336470083c107ae42022bcc74d0c2a02f43698e0a857f1dc4af78771057e5834502956b145e02f42bc4a05940a0ddc3b84a2f817a2ca48698a3a940b27543b849d9a7aa0f5c20c867a93ab0afc05e8533211d26be8be90ce935b418c8418e0107ad26a615f80bd0a661c9215fc743057d1dc605e86c10ee2300465f8bbd19da1c3c447919f2ab62a3a3b8c6c10ee24f5a4a2c749211d250e072938291ab08ec30c82c12a1d1ede0bd92fc8a1714bc39443eb8c8212cc33f43cd8df6142a05ec4fb11aa0e1c58180bd079a2d141a287b711aa0b6c1f586c10e92326c53681150e1e211469b83810a6a56fc57748d5879a02f43db85c589f6171243bc6ff21aa21da1e6d53b09f60f32469c81f29c123469d68550911322848a543cd8f6e02f45ce888914da4e3c1bf80bd190e13341e648898d8202f416987b706fe21143878c9a908b1b6c44a888f103e42f48c8914b192a18e4577881d872253823dbc0bd07d61a6e27d8c9c8bb3087c10345c5968a05ac5ce45c18c722b5a270ca2f02d6286a05ec54101790bc61c8911482d31c1432190f8817b02f48b687b6817b1edc36080bd02d21b6c31584e1175613341788b23068a17041bd8381157a050451781150e5a228c3e8881f05da565c16592eb1769170636d86210d824abca55949b11462ecc2ce87ff0da215dc1de92f7145d0bc63db82f1017913861bf816b255e22848b990d505e22d44266957114350bc61f586530e9a584a0b4c3eb177a32fc8c283eb197e13345de80bd0de21b041698a8f0282559c5858391222a464c975834103da540467040bd817a1edc31086c102d2500c36d84e117562c8c55e84cd068a0e0431c914b11461ffc3e8881f0dee1674517811505e2139c0e983bd0aca15ec5d944e18db605ac5a88ab3046a18e49ac8a1a85870b2c1ac4169817a1edc360816909c22eac4a28bb71286133432182c306f605042e08bb50bb24cec70085c5232644040b1869b02ce27548db469b836a030c5c08b05236d171637d85c48bb31bec89f85c585964b3c45191b685872c8c5d587b707220b0c5179455022a3c64785871b1e2d17061c881410c421c042ae90ad25d60b7416f951f22d6445a161c391028244fc19a82cb040a0b0c5da44e18db61b041bf816b16a213342708341143605b4ad895731102228437b91910b3a4da45ac44e18722050489f8335059608141618b5882d70dfc36d86fb068a0b340b584e1077f1f7c1df450b82d61a6c43c91c5077f228c9f242c3a322552c450416b8bc217620b4d403017b0fac05e8e0507d61edc05e81410d8205a45d58bbd176e2af426686db0c72452c45288a311421f0c42b881f22e605ac1df81ab05850efe36d83410dee16742e28bb50b4246b45d942c38c721b6c16986f1067607b4161855d0ab62ed45d985a10b0d0b0e31c86d30e021ae416185e30a2d0b0e0f68943128a1b4c14680b307920ddc92081c9062105ae55e8639229622848b982d30e021bc48c9913f04460d048c08005258618e48a588a90eba0b941d083a3056a50641bb8f0a82d302f40a082c30db621140b484cd02da55cc450914b0bba176c28f41698db60b943db86c11352) (q (ReplayFast.packedGroup 6 0x584c5724c43abd61b5450588d315ca151c63883812bd61b544698ae518de1aec36d8639283d30562a78c150e1a223c8cf95690a9a310a5c7d57f238652ca505c6d52bd631bc4698ae50d764fc485e8c6b171e567c5058c7098d72d942e785d706fa55fc3978c710a8e31440b68a5e91a757ac36a88d318e231742a684ff188531a644a881f112e215c36e86bb0d4a1a742c3954d0ded234e1c895eb0daa31a46288c6f0d42234c3048611047631ac5f196198c8643da634d5eb0daa55045c786db0722234c2eb85cf26b2297a469cc6f2bd61b54aa08b8f06fe1b6c35d86a529661c2c44a88d318d154c61bf8730a2e30e1486682ff2abd0d9e236853a82fb0d9c0be932903c245c2895d531225649d2aafc6a50d3a557ab09c6db18de1aec9b1489d8c7208d41c1889d25ad583e02480470b115826158913aa62b4c548c85607a566186416081fd0cfa1a0420e85c8ac0b06f450355fba27a4b5aaf7cc6f19eb1aec3874c6f8daa1b4c67a8c6f2bd7141c05e55d787e2435cabf4eb18c6e1cb26ccc6db1d622eca639cc6b18f616846394b639b322d8aaddcc7d190216b4637483b912e217c3da45b7907616daadad0cf27b64c0aa3fc2b71dfd50e6348915c978f0d141d04bc5883a51fa5dac3450d861bda5d0c62b24ed2e461c0943897072e0c5d08bb509f22e425d6c6db0e592e0e2a68bc7170656d45e286db0e5a22848b985412b762eb2ae8d0bd07e1571608a95eaab77488c5c855b7804a00a40c055b58a9a2f1c31b8b838a962e0aabec67f0d0618543a451db8416476a9c2c7910f7a4e128f9c087016907de06581f723e64e02abdcf0109ca41427f0cfe109ca3baa834c39d20d14a7e0a880f5253d55e630b95738e9219f2868d0d1245155c621684b308d149ae37e917f099e49aaab5c085202d46ae259864123554a6e122929aaad3133c88e556782da50c264ac64304760b0464a51b18c8608ec16091b104e5555642f87e0992b325415441dd8416077256bc55b15ad468e38391a28ee31c043b852c18d964b02aa5c40b2b8943e638290f8aa531c14ab450f78e0a43daa65c38129954cfe309933eaa1f1b8c92c4cbf8e0a32fa981c6cb260516263708588a77f185c9df52c58e024b12a58c5fb2bad43b636590eca71b0b74a5848518e8621428dec3752379072e0e5938ca753011c9d447398e0e1ce2a83c0790b9953f60a68110943b183c50e52cb8c860b0496554f38dce57ea2f0c833107221e48e285e106bd53be30d9542943b0f0450e45bb8b7615eaa62c077097d28762508a1ca93718b42538658a8db18a432c54378c2a190c380808526ca0b0411d83772c0d5016045932aa8070ef42ce9252a7fb08d41ac4eff8c163bfa9fbc62d094e55529f2c84b0e194f7e21b9112859f07a41679545061e01dc9ebc02b02454f5662784ff187d4f261d783d0a78b18643219436a787190424e53c1894e19729c7c4ab0c1619729bec62b0cb14d76382855d0c9243e29a8c4a127ed4cfe31e95069d37220c74d8880a573190495c4a2182962882224c6592b761122996d1ad27924f0a1adc16d06b54bde30895b6a59f1bfc31c823510c9444e3809112960b2c1492c52c78d7e183c2b452bba57649628e5c62323954ad611d826ea4bb128492e89e4a56708ec32182c1054d4a968e288a90fc645f42679581229502fe20e91d3017e12fa94fd2a5023549b62d2887a83bb071c9ae81dca4bb06142aa515189564542442c0931109496631b914a95bb18e456e51b1a9b20aa212ec24d04ba180a56ec63715b946161ec847ea2d3405c9204a6d8c261b5453650df8356437a8aad345283d445e15894c504dd444e32792c4997f157465f50d383d249fc231826ca05719249ef5029a49e10c429786a3035614b27dfd13d2451382e383836d0d6a3ada69bc71306b126b631e89ac99c3179c6704ced8c121c32670d37d08e210642624cd985aa0c5c07d93c4998b013402581b4997f135495a4cb78c2a1b4413b4cb5912a223c43c919f25653256a6c8270935b184c4d64c93883a12fa617c23510c12ef6360925c97671b6c8d34bab8c722e764338b618986455a5afc6d306e64af25a2c62b22ad2c8e80b818096170ddcb044ad78aba170c7154acb811e53ca559d24109ed142e310850a94f71bc4ac54a2f870618e411a9028935b16ec33e48618c76108c43045df885656d2168c4cd022a1b04166816d05a214742f185df198a0d7a4ccc5f704e515de3098576932f0b341e648118c3209c23b5d0bd16ca4f92379c1ed0d37168440845c58c3209ca2c4c6310b1114c68669415040d0b4616686c1106620e48be87d1238a0bb41af86f30bc21daa15fc221278102f605e95e3057d02f61688531017a171434d484585ba4cb2214c6230e0a08ec32182c1258a48e41378a8f010a188c38286d103c61ae416f8a7a884b1c6c82f42cfa35a55140f48675004e02c413640bd857e578c16888450da60ddc31187230e9a1b0455980bd145e3814360884515660ddc16886d30c461c8c3a680bd145e0afc04289ad05a613ec5ce860f05ca1b044cb8999193a2bbc36d82350c72452c3979155114249b44238429084a43542d992c1059e0d6205ec84506ee0afc04289ad017a2b2c27d8c9295970b4caa2925b257e00ac55ec34f02452ace15f8845010a26b405e84fb17e1) (ReplayFast.packedGroup 6 0x10e46418c1505ea30f4447919f244633442a0856989f232ca187c6a50d3a3f4418787d7033e0ce217acc15112e213417a85b703fa077430686d30d761a8434f89d91d6e1d2425986410c3219ec917859d04a215a42b349d985ea19042db86191906077436a86d3181a0f043a489d90a76427260ac5b703fa320c0ee89f78c1a4eda21cc1dd03fa3efc21c89f717712f3e573917118e927ee860917d25c927de4fd8b1913ee07f44fd86a50d3a0e1c8fa8c63139a2c1c6358e29193127de4fb8cba96330e0496c49f788722ee463181fd03ba48a444b884d1632110417a930303a627da58ccbfd03fa2c64450875919e92c6617a86170d4210c48d189fb160e0fc43718ae58a8232624fdc5b719d527de11f89f68f93059c210951089db0dfc914888f217a2d9405dd19d0e62177405d4439887207f42db81dd0c1a33ac6318cbb18d645e4637443983fa16dc0ee860d05ea1aec35084ed19d6318c1bf870b19ba4da42ce843902d22ff2276c5b703ba07f430686bb19d6546440c8b06825704ac27645b78b6e1f24a1649f78c324a441b893288f931f242db85470a9a13e464647c98b6e151c62b45b78b6e07f40ee860d0d761c34447919f2ad21f242a68c488f931aec469479f846a177a2dbc54f182e30b42a684f9184507f636981fd1a123204674854d19dd07f636981fd15c915a61de93be83fb1b4c0fe8b19190233a455484f919621f240b68541199d09be266951483fb0bd40fe86a10da63204aa08bcf04de15a40b48cce8ad330ec1bf8c1484df1b4c6408ce90a9633ba0fec6d3181615a40ee860f190255045e781fd13f627dc17a86530aae1aec1378ccf0b6e151461d45b78df618dc21190c28ad31b4caa08cc284df109c266860f07821bec2ab95b5219e20d4419884d101221943ff90ed089a111431884e7042e103c06a81510b6d07f636981fd199e1a946368b1904de0bfc1b88bcf155205b41bf879f2b0632c2137c2f50da631b458c82c10d3e1a84a3286430c3232040fe8ccf099a178c2eb823303ba1aec137827303a6028464a8c0b08a6410c2ce851727b615a264ac3c125f24c0a636c6d3046a2b96a9d8bce83fb08cc36981fd2b7a2f3a0fec69f0d420bd436982351632519421e82c102d2186432182330daa2b941848c9504e202c40fe820500f603a42e4904295cb1b4c17a8233046a2c6435086190d3e519464081dd02d2302c1e082c10bc6175c9b3827303a602849ec92c085eb31b417a8c7b0c562b9462b86d31902077430686bb0a8253c49444cff86fe2ee2661c37f179d31b63698c6d19d2330c2a08cef89f232c2636c1dd24520bd4636862b111e42f48db919d0e5a1b8c6778ca70702280457a4cef8a82330e17a8c6d0c5607743038ae50da6333c9db888f217a467457282f5236e331c57282f514020e045804c71a4520772636c1dd0da6340c3068ae519920bd49db888f217a31b461b924d0a8232aa636cae50a8a3322572c2f503ba31b43068ae518f631ac8bc8cab0a9630da572cae505ea31b40ee860d0d76502462491790a96305a637cc2d0a963262572c2f518da18ac44588a103ba31bc3998ae498df31b417a862b111622848ce837b251a1b84635873307021a9434e91f518de329c4f68b831c522c4a637ca010a962bd2636c2f50df607742ab86d31902340c67486070c5631bc6058c6d187610ac253922324ee20d48be8cb1101e217c43288a708fe526c85d91b707b2167458c902b19fd31be30383c1084e433c255912c98db0bd43698d0303ba1cac3a285150daa31b42e18cff0b3e14d48554c6d8c8e0bd43698d0303ba181c64084cd0d421a7c34e93ad1a0618ac58c92490702467445288a10f86217c8b9952b0a2e16742f1954698d71b8c9464c438706467260ad197114245ccad98aa895cb18348bc953b170d27f6315919c8b5f167c43d4439a7ca43b217ac1dd0da60bd46828d090c0e10e458d85af17a248a444b885f13fa2b946808bbf8b3e51b2572c2f508722c6c500c6d5072251dcaaf49fd8da634240ee9229111e467c4fe8c3d094e33aa4fecc830d421a7c2a28cd1275a577a2d7c6d31a12320c0ee86a50f6e4bf466881672b2648a221cc2f51a0a1b4c68481dd140227f421c953b17a110e615b862f0df2181c2ab837d046a48a444b888f11361f0c42f886516ca1d7489d93312be254acabf83a1074a084406784790b5e0e9c0a992a685eb077436986bb0d3a1d3c96882f50a9e10e461b8c7b1a06133430694008873153c0ee86d30d76181c21c8c6319d230b4469c4cd280110e60ee86070d3a4b44369854f11a6320458c8c3b094e10e491148d38a9e0774303869d25a248a444b888f10be467c469922315b6510461a8a0b872a27aa469cae7182e129caf842f585ea234c2a38cc891a750b43069229112e217c2a38b012be2153c2538c2885eb151c66741ddabde223c46986d503ba33dc636959f177e2a5417a8b0d06fa56c42a38cc285eb1b5446986d318da0774af7888f19ee467c350869f25a6335c3a7946509f2108465190c10a7e330a0eec6d511a60774a9d8bbe83bb1b544698c6f18da227436a88d306fe31bc35d8b0d07224c5446986d5161a0b9435186a10d3e1a74677955f040a0bfc17a902103ba4022469d5eb0daa31bc35d8a0b188631444698c1518e1234eaf586d511a6)))) (q (q (ReplayFast.packedGroup 6 0xc2c5f6862503ba0c243698c852452225c42694b903a6217c36a86a10d3e14f463f87470f6a42448478aeb0b8608ec32493a304e914f657e82f5061207f43698c8503ba29a49148897109a52e40e9830b17da18342ab86a10d3e14f4575864326f60b049b3453d8df209e429e8c1b0c8246345cc816d172d14f63cf85df173208cc89b430b85ea2bf40fe8c6709fe313418584a10a96306a185c1fd03ba1aec17a86d315fa32146339251112e2024306830b13ca56a460d8c5b0a7a2eea185c6d306122804220830b0a762fe460c90ab0cee429a60cc6750cf242925fcd05520b619cc82c430b814207f418481dd0d760bd43698afd190a494444b884d258e074c50084410c1a0ac430c826d04e20c2c1b8823b0e9229a429d8b97030e3ca2500c1dd05ea1b4c57e8c850c1a0c2435d8c7f18ce4944255889710be19643149429140231e221cc62d087128065008aea96e7186486c4b178dfe30ba568c25f08d91f263a4868089db13b4876430983fa07742d682f517f207740fe85a105ea0c2460c417d82fa44d2184c6d30e921f2436a869d0c7a16742cb92d503ba1b4c29d909d0aca404c184908e93ef180423447c983ba07f417a859d16e627dc3e48afd0b4231e431e8b170c2e19ec633849f15a2155258bc6d30e911f265e781dd16e6183437c81fd0b4216b42ce82f50aae333467e8c7d187248a444b87c9179a1e7c9b48b168f9307740fe85ad05ea31fc5e78ccd18ee320c35087c8990707748e78b7298ef2dcc0fe81dd0b5a0bd463f85a119fa183437c85572452225c447919f18ed31f60fe81dd0b5a0bd42d08cfd0b3a4b6c65784fb18fd27de5e781dd16e607f42d085ad0b3a0bd463e875518fe333467389f7111e467c9118c3925b613fc6574c7d8b3a2f3c0ee8b730c1a07f417a86d30d761d248d58c83017a31f40de8a829907319c0de8a6898fb02f40de88d314ad31de323864918722c5c7b8879f02ce4a445e64c71a0a2159480047c9a5221f248a74c19abd631e25fcd5eb18fd2f3e2a082f503fa57ac5ddcc6709fe31325cbcb99171e2baa5b9c1fd05ea1b4caf58c8495a322449144abb86fe507a431c1ed2c11212e31586db112e2254447885f103e42f432d86f707324aba276c84b24e910e62d6955285eb07f421c81dd0db60bd431b8fbf0e590bd60fe843903ba1834431843903ba48a40fe86db0872223c85e873106f61cb431c8afd03ba13b417a9135156d0bd60ee81fd087213b444790bd236e467c44a881f15fa0bd439586a50d421a7c5688abb25fa09140b3884316e63adc6084b7394021d5221cc1fd2bd610e2569c6bb0d4a207221cc1fd0db61b4c21c873107e246dc1bf8ae918ee45c45cb443985ea2b4c0fe872b03ba1b4c34e88a50f8610e42ce85a118ee18f4901957903da0ac49b48ae90c720e0489d953b172d10e6451881f114a07f436d86bb0d4a1a7437b834123d21b4c42b834108722ba45b98387172e0e0431c87c315a607f417a872b03ba1b54351869d03da0cbc34d913b18ee0ac431e95791d9613dc5894b738da607f4352913f1627312c27f8c64887307f40ee86d30d4a1a7421c4ad383fa077436a86d30d761a9434e95bb18fa2ecc6cc94cb114a0d04574885708730e4421c83368de7467c94344c389863ac217ad53b15fa0bd40fe86f30db607742ab86d30d761a945f58b9718b2183c213837f0e62229445192cf103e2c4a17ac2f515a52c4e57483911626538463b42f583fa1b6c1bf87311146207c45288570de607742ab86d30a8a2bf45f58c651832183c8a8842318fa4b3c574839105e92bf6af581fc95a71b4c3798b9703fa141c5dd46f383ba1bcc9144ad183fa1b6c35d86a507222c4ca708b82956b081495946f38de62aec0ee81fd09da1b6c44a888f103e42f48db872d0e622e0c1bd85450db61aec35294e115692aee0fe86db0d4a1edc2a28c71111e42f439683f10c6e2b442a084fb15a51bce57e86f3157607f40ee860d0db61aec3528387256e431494588430702133c0b3836b25fa0bfc89f8ade95fb1bcc55d81fd0db61aec1c38b1318a64d8c8b88ae08de72aec0fe86db03ba1aec5e7928d0de62fe48b8936315911bce0fe86db251a1aec0ee8bcf0c1a49d495b8897111e0dec1c0884d217a43b4396859d0c6e1bcc5b98afd15da4b6c56a4b738d4a44648b882ff227e322255dc1dd03fa13b430686db0d761a946418bcf251a2e0c5b99275256e22541bd8381103e538455d4c839716320c5b744ed8db613b2641c6db22f6485c95b837f16fa152c5c44bcf9f7e46da589d1b71626228a55ac6370c722ad2589c81f10aa07f40ee86a50d3a1a6caa692668de713ec0fe44eda452223c85e9530887307b4102869b18ed0bd60fe86db03ba1b4c35d86a529c24acc3798c7683fb07f40ee82f509da10e256dc16d108510e66418adb03fa0bd40ee9229111e42f48db919f0d4a10e458992fd0f6e059c9618cc6962746dc58c8b1295b707f417a81dd2452223c85e8adb16322b9a56dc1fd05ea0774914888f217a46dc13c8bce887345c40fe843905ea0774914888f217a467c58c84f915ea152c2a08adb24462c02641c1fd08720774914888f233e2e5427c8ba50a962e1c911854117612f3e5e78b9498eb223c636cb65217a276260ac381232d27661bf80ba8b6f1b8c53a42f58b6e) (ReplayFast.packedGroup 6 0x3ea21add14b0d0e44a21abcceb0c1205f45dc835b16ba4dac3648897111e46e442f90bd160e08ec315860902fa0d5c5dc435b99d618ac304817d17722bf444b888f10be42f41ad91ad0b3a0dfca95865b23221cbc58382b119ba08ccaba435b8c1233ac57e888f217a225c42f862b02fa2ee466b86c523722c1c11d835786fe4644ae58cdc86ab27ac103409981322c4c674409986aa0d6c67188a710e61f8c0be8bb9013233ac315837f23220d649fe8cdd0466175cae58b0681330d541ad8ce310e621643f1817d17720d5c5ae94b5160e13845fe8621151615341cb8c990a9e30b42a3862d197605b41af82330bae51f466e80990ad513863f1817d17720d5c5ae94b5160e0e4c1ad8ce30c161934439854f0a9a151c6168c9919763bfc25184cf216a0ac405086230476545c153827101320c621abc6eb06b6338c42c817d1772188c270835706f60df42a78b07185a153432692c519320ee4a2e8cdd28ae15ae43d859f19ad0d5e1aa87e302fa2ee41ab85d706b10d5e1bb835506b6338c43987e302fa2ee49fe8359160e08cc2ee8393265a51f466b8cdd0b86167c83e435582fa2ee41ab835506b615ac34b8ce30dfe1794675854f185a151c3168633197517961ab817d19fd15ae0be8bb9059a2d741658ce30c12181c6748cd7239602141bb870103d21d34375830e86af05f45dc82cd16ba0b2c346835b19c622643e98ceb0e061bac6768ce906ae15ac3038cd7010a2c2a1abc17d17720b345ae89d1139a08d41ab8b070c9a0e4c2708377258a53a48b28f7a8ad71f4c675889906b6338c3468ced19d205f45dc869710e61fc43e286ff139e272c3ce8b070c9a4b1421085e50c5a15aa3cec2cd0c5e0adca9595f1074a0e849988289081e084406781530f391f4e349835b19c6229c8a6435b914e05f45dc8619162633a41ad8b5d23960ddc3a18ceb06fe464466e87d30d260fc45839437040a46c23e9c35b16ba07745898ce90e02021445391cb0e8633ac0be8bb906fe464466e86ef05a61ae431e93650fc64ff458392c5286e149c299435b82fa2ee45898ce9114e1f8ca5a8b0704760b041ad874319d60dfc8c8957519b90d6e3f1817d177252d45838643162633a496282c104760b3454580850c321f4c9e28681083a0d6c65d843721f250fc63182710d9e57121adc17d177252d458382cd06b60dfc9698cea9627226457ed2d718c52b4e307929293b3151465d4633885617922ccd17d114e20e48e289d88763166c2cc83b5288d0266375870319ba156c4e889cd0c9a0e4c969823b0c0618cc15792b30132515c3a786d1035e0cfc19a88451c020ec2319c1ed18c6153c61686330dca32ec0be8bb9185a44e442991732b662a2a124c2e104920dba500c74d0e4d2796940897fa32e467439891b7185a18e43718cdd160e466464c47e5a17a467c267958122ad1ce6319913882fb05f48b68ce88db31b643708cb719b905f60be8b5d0d9208fc8ac95bd02ce32ec387888f233e42f439c8ceb10ce438463747398a9e50ca2b5c54f185905f64e889cd03ba0b54948913506e205f43f28bfd0c4a1fbc66b856b010a472c39c8cd88fdf0dc494882d5257e07bc92d456bab9a32ec0be8ce90fca2ff43128ce32522059c1b8823f0e0e1b149148897111e15ac426919f0a3a176c2158c2d220a33742cf911726e11f963f295cd197515ae44790bd02fa338c89a837b0d2245342b547e5a522059c0ee84270fca17a4311861f19d2335c914888f233e147426484cf1ba21bc464c47e5a522059c3f28ce92256318a3f2c1dd06e205f42209291226a0b544e889cd010a472c67d873983c21ce43a646d5811e00ba2b5d59f19d505f63f289d10c320dc44e686d502fa32ec5fe9291047e4ca40f48cd702ce074c307856b18c51f9694887e502f632ea3f2c63f19d618f466e86e10c8230b489a837b2522059c92c88a122e63dc463146d5a26a1b541c78cea8dab18644e689d106e24a440ee87070daa1b843718cdd193233642ae931d03c245a236ac7e519d2021436a47e5a26a0dec36a855d0ab6337466b879f8c1a4c9a36ad135252227444e694c119760dec0b3823f0e0e3adc8a78c2d08424aea369d2c318c51a7e38295768b1f47142c743618d321a441c187e506c1177e34c86910d160dfc9a2915512fe1c322b4d5eb0ad233aa29ec1dd007a00ec18a430f83ba582a184c7ef07490bd611f837121d507f602391da83bb07f40ee80bd03ba141c0fe41dd85ea07f40ee85570d760c2418786f90c1a1a7c9148897112a223c40f919f0a9e0e542a686d30a7a303c3cf940115be1a4456985de8a7b07f427f853c8da72df4ab48b888a7b07f418781dd06122e349148895103e225c42b82f50d3e183437c85570d761a942a783950a9a304c620879f0dbe2b8ca70853c8d3f0bd42a381fd05ea15349ea45df988a16843198c688a7b317c2d0887a871b217ca64430f85ea15343698b1303f905f60be9290861706f48684309ab3e0bd217fc38d22690bd657e82f503fa1b4c64281dd14d248a4447919f06162fb430686a50d421a7c18482ff06e22e645e78c5b02da2e5c9d68391183644fcab48c4c86130bd457e830b17da189418486bb0da632140ee8a692452183444b884d0ace0ef4a5c81d30a7a316c2188c670e9206f47e8830f02fe4e0a29ec2f515fa)) (q (ReplayFast.packedGroup 6 0x17ec2f4827105820b148c04b07960e2eec042874697fb32947124bf9844a46025e7c55b0abe4dd25ddcad70aba2eea5e4d44b1b452eee5dd85ad0b3e34025ddc55b0aba544c67b4bb98cae37725cbc1ad24792dae35386b50aba158410381a296bf383c6cb42ab832e46042f885fb07222d9c0ca82aa832f1a9c35a819696bb368c6e18d92960f2d743a6855b19e615745838cfc96bb156c2ae85c2832f0cdc0cb833a962b36ec2b28e0c962711bc1ea4b0b820247aa583c17d0b4238aa572c5f10bf643ec8c049e59a8e380c1438dca8a6314c404c4859883a1202418c5ef0bee19f236bcaa11556169455345898c86450a298c0bd18cd092e27b83d9236e457c2c44103820614c41c3883102c2272c91b82230de20b6c8fa814106de279409f824b10b114c61c388310206058c4e592370de20b6c8fa8541028205e40bb88590a9a14c436b9241040245b43a48ae501322acc36d8c6515c62bf635e936295cb14d484b8ff107025812559c0bd01311b5e3788141020601fc1c38831246e0b6c8fa89cb02f205dc42c854d02c60d3ca588541263a13dc2a5923b13b2547458185350e921b5c8a0829713a1216637882032a3e2aca298c3871062040c0b08163246e088c2a085310a9a216438485350e9227447948ff104be3a1c0c48abd94d22a2eaf58aaa90b30e1c4188103069e0d042a08b030e922a2a081c6f1070e0b6c2a092371062088c1a889cb23ea2d7c0ee92bd2baa456417e82e5028215340c985350e9227447948f5b04be21640814aa39fe2154c85349d193a2416a545cc8516d614d4b0a8aac93a3274484b49e5a5fa092410349d9805a080c1fa49d1873a3fc242cc8591d0d273e01d8039007a3bcc72f81891f4125ee05e897a93970e1c4189237044601c489a835092ff5744440489f908a4392442c4cf2529216e30886bd0b4a4fec92848599fe206240c28f29269e3e42425d1b7170520568b9875922ba1a2c92847d38c820144025842d21611f36211904c8f8b3a147c781871e4d1e7631b8bac8e73182435e884b29650ec6324820507624b12184c2b7061257c2389c6f105ba1ae2212c42520e11b660588619012518ce1ce907e89c3188c394417d89c205f42a08cc889c3138404c43978e9a493a0becaa30c6634143a6817d114245cc3ac83971a061b640b3816d263e2f2236cd2c318f51a5699d93828d1310ac42d91f90d2d18ce04c854d09c34bbc655417d82fa46dc1bd837f070233e45e48b1505b6068698b82450c92081497581a1055d1136267954e86b718e41ad44478d9e4c321dfc62306ea08fc98d872883470cdc0d1833a872f4aa438742efa46a146a167c1891cdd05f68ce87312322465c31c86e319f230dc58a9199195502663448c63055233a404c8633197614bc0be86cf059d05f63198cbb055233a404c852f02fa0b3e9b28b5c82fb18cc65d869519d605f45dc82cd0cb62b9204cc2cf16ba05f45dc82cd01320d648e288a90d2a25fc675409998c60aa4674817d177208d458383bf0c6632ec11984e119c618540429529185a0b042f185d715160b3c5ae82cd17fa1a5467586cf022a026413881d305de1f3485e950f15c9026632182a919d2021430a86331976026440580a104ca111c1cb844d093e20541de83c10e2e15fc66b43bf89c2338c1608643055233a49628a8b02fa2ee41678b5d059a185434a8ceb23624d9c63181d306321b3c08a86d905de0d5e3e883be859f13846718bfd055233a404c880b02fa2ee41bb8c6306ae0b3c2eb85e3046a113458380a116e50b3e167871318590b3e0be8bb9055233a42708ce323960ddc0ee8bfd0d2a33ac444860f19ae55140f482cf05a600ac55e83168e2718cc4ec44e18d2a194c3a68ceb151605f45dc8bfd0c160aa4674863319761c1404c880b010a188c8e58b5d18c60b3436781150cb632642708b07047654a461684bd2b12128c84583bd07823c9c853871d19ae04a4ac59253282601fc37685ca89c305f45dc86950ca61d341548ce923962d741668c6319d61b3c32d8c990c1608d451784e111121b842ce8c2d25b63372369c74325a51a5e372873885530aa434ac63328591a3e0ee87050bf210f4ae446898c6632ec0be8bb906fe151c675465b89961b8c1e6463382fa2ee4545816d013245f436945e586fe1b8c267816d0a3a4a94ab7456b8e260d7a227c6950d121a3c34b889e888f026440580a10882111c1de83c119ae179429d844f0da2186c2b590b88bcb026440580a11516111c1e08cd722fa05f45dc955b197617942dc8ce90c2218ca2f2c0991016028454584470782335c1de917d02fa2ee4aad8cbb0bca18ce22584230a8a30b22f2c6050c2233a4368856b84ca15fa227c53b0da2186c929871b0afe15ac0f4844e8ad703a4879444f95162d7408a856b016201dc0948f0c888f113c2ea84468ad72a2c01380232a8a049c5ae81151e191386a5a95552a5512062ae855b0b910e5e382888486af0ef41e0927f19ad0aa6675817d17720aa42eb85cf06fe1cbc4478afc855333ac0be8bb906fe33ac154863119ba18e4583835719c6577466b86c513c90aa61ab8ce319d61c240be8bb906b608cc2f18235160e18641608afd111e33ac85e914b0dc632648c88cdd0c8602648e387490d02127c856820523320f64154848118590d6e894835b0d1a) (q (ReplayFast.packedGroup 6 0x33d6a6c84631b412d766ca8da30dea2d72671cda319c636544de86f516ba09646cb4b5d8be217a45ae867f02f9338ea4182fb1b2d06561839474832315842af804b011a00bc35986b5032a06440854a4d995602623d8c5f10bd233ca39ecc950f621cf45264c339b625112526c55d08ea44946ce847b19c51ec63d88c33192a26f42ad855f192a4dd405985f10bf233ac24e8e170ab615745264cf38cf650aa664c55b25aa384a619c7b1016632542f885f90ab615741ec8c33179e26f424e8e1d149b293c6648a4c99e3156c2af83d51c3611042318ef71a451df63e0877c99af156c2ae8cd699d3100c85b4ce3937a367a66bc677226130ce1ec87b1016617c42fc849f093a30cc64a855b0abe4dd42ae8a4f0ab629346d18cc98b42294a619cc9519ae1ec40c98c9507b217e42f880b3093e127445d803f247a30cc35380b30d661a8445d86b5007e1ab46744c3387b21a9c35980f909ee291c52284f914952f262758d748f63325466487b117924cf46d04bc9808602cc2f885f90ab6157c689803116be03246d08d97187a33ac5e98fe31b3e12746ce83d526ea365423d84411b46055c37a8c328f63332464a8ce30f62511403d88e8977338ac5dc8e208f63325405985f90bf6027c01f86a70d661ad435686a10f62042c9228bc919df01a40e247b1816600fc02687b099d7156c96a4ce983324912671ccd719293376873886e99af03940e28cd580fe51121e8c55b0abe10641e8473d8ab632542af8db107a51b562ad855f011e118c39e94f68203013408086d49993064c6cb8da10a4a3322619c55b0aba30d4619859f0b46475a664cda5198f1c6c29a4cc38e3614da3bbc0fb288a01fc09140a38eee028a64cc6a70d66013402884f6992b384464a8c989977117c29d41758f3205d264ac5471c22325429a8e0c9957156c2ae8cd4994b03e48ad4c998e923256706871b1be532260d784f6990b0b945e14c838ce6170a634c04b18d1143e28795eb0a251b562b0855f00721b5214ac221052a460263ec6b50d4209641898df08fe71fcc8c84c7b8196035c69c4c79844a2162568c5f90bd22b4260dcc1b009e17c42fd838b23aa306a63bd2a72701306e35a8c1a98df14f449a4c69807615842af809501f600ba631c1891a2931166b58d770b0635c261bcc371c2530b66168d9c8feb10443fa4c3d8ab6157ca344c379c3a160c6e34c2f82c64482616cd910b06368a2b6c60d0d8a15b49144c1f9a3e13946864c1b82f24bf25e9c2fd28a92f067158e110aca36fa0bcc17702f2456a5bdc1ab06d92da63eb8c1896bf2d7c58ec189030a3532583c5f10bd219f4340943b13cb08c442c47c9845e12023d7d38316d1056e042815a83370d148dd415b82b62c1c60d819b0ab615743d7823110b21f1c4f285f10bd21f223d7c5f10bd21ebc11695728f5f1f1c6fd419b8f5e2c740cd8b0704be30b23d7c15b0462066c58385f10bd21ebc42c874904be1a023d7c15b03362c1c11885f10d6a17a435081d510b20c5c12d87c88337056c2fd85e90aba30bc61b834d03360c0417d827316f600443d74b7b82b630bc61b819b05f62c7660d8dfa8f5f156c2ae885902ca1eba587cd1d1be6110c6fb49e582ca37f23d7c5f90bd211b47108d291c222b3c60f419b82b630bc61b834d18362c1c2fc85fb0ab617a42ae827504e20bf4160819b0b92106c33a867700da01d423687af13ca0df470383230d4e1acc35a86ad0d4206cc0d59244959f51cc6b149e5963a2c3c56784ed15d51ebe5e98bc116f613b45cc419b960e17ec2f48c2f186e09d40ad82fd17760b9460d8d271b7a372c0dc8d6124aa071c3d7878d0f7207cc61e832313ca380c1be8a33033606246d14c3d9aae35da61bc15b0bf617a4a41920c985f056c2fd85e9296200f4038827504e20dc48d94c1f88862fb25e4c5610abe01bcaf44b6ba9060bec13941a38bf617a4138415b82b6068c3a4943a95cb1b7460f445d844a081a0d1cc1b160e11740d18b070d4e1ad412f8bbb066e0e1c5724b5fa442353a572c6b5160e068c5b5853d06f1065e110918082b72c1c2ae856102b6065c11082c1040d11766fd86751bf9056e0cb86a70d6a2b9419c815b28be071403d807908b92b961978f6916cd0aae03d80790901068e58381a31be251d461641a3807a2c1c35386b50556089c160918103460cda155cae5183637ec11582ab16bd2b9612c8c1b160e079c1558bc903ce09642f885e9090210743e4445da3c6065c1978ae487a311741e841a38aba15841498c1923c61a9c35a86a11be2096412d831301f206b40d1923c983716745838c2d0ab630bc5838c1b13c233dc37a8de104b22daa617c55d185e340460d87491bdd2dae8f186a70d6a0b04162825f23022dac19b4c2f983630bc60c8749160e16742f485f10cf616842ae855b0abe05046598dfd04b236fc2b28e1108320f4486d84b31c320f7461e4c2f960e1674616c5e90be255ca60dc59d0bd22c1c2f895730e92306c583859d0bd217c433d8dfd04b236fc2b289bd1c21306e583859d0bd217c43a4867b045a156c2ae856119e2306c70c85831b9a4f141034c1b8ab603bc11686a70d6a1ab42ae86a1082a278ca47924698331a9c35a855d0ac20ce41499322972f524c6cb4b6b8d4e17ec35a85e904e22eec16082c506762dac09e8b969777) (ReplayFast.packedGroup 6 0x6e602f829500b2016c0638dbb1b92071c24780c504f202563df812c80bf035c06c8c7b19fa375c046811d1bb1015e2ad855d1905000664a855b0abe4dd464a80570ab6157c6a5800103ee08441e882a1192a015c61e80950372371c2a9805e837302541e8800103ee085c150820904360f54256805b064e06e2256d4a704b2318c6a843d58bf617a45b58daa837315742b0820704f20a540dc8d511a2a35a469a91f321ce355a0dcc25916e6271202fc05f00b6354c68b81b90312520c17283d483ef0f4400082a1192a015c61e8095288635840fb948305f637ea1eacd590f2d07de02d8095192a06e46718dbd04f2084c1938ddb1aee0a546ab8d470f2607dc3bd8d8b23e61b5469343d180020a8464a8057187a02542ad855f1a9652740b092d503724d3c19383d12886349c3bb8c2c87a352740dc832700b6085c1e88d150f6635a46bd8553030a47ba000cc9500ae30f404a8543012a00041508c9500ae30f43fa8b5d16d21bd40aa855b0abe12b4019876123da0f5464a8057187a02542a981550882118c691818916263bdc0d48d42895b025400085530542325402b8c3d0fea2d745b481550682156c2af945b1a9605841ea8bc90b46348c22080e18ec247b461b4001992a156c2af8cf7192a015c61e80950a86015c64a8c3d0fea0a8437a8b5d00022da404a8155068212b42b685a301c21d8403191ed103630dc2588d5b03de3612258cc3d0b6a52740b0944517924d3c03d8081096211ec6bd8d310ca6195c6bf8295059235f413c85a68b6b35746a6847b035234b2070cb69012a05541a085a300c6206c416885d01c115b699e8c94895b015c64a8c3d0fea0a8437a8b5d00022da404a81550ab6157c01980630eca206c416885d0f5612b46a580e1812a055464a8c3d0aba348c69084b108f6194c32b8d0b1a32038411682950592143c65580851a2e09e41ee85a70b6a15b466f44ad812a06240e1400196d202540aa8341192a30f401f855b0abe51141ea806d00fe118c51e85a30ec2018c8f6881b095a384c6918c371792361c0c480a51dee00046a184eb161635ca61bc18529c5168e01980350062168c6864b6999f60c9ca3049bd83062da22a1c0c70a8628f404694f68deb32542ad92d5012a325402b8c3d1c3a0364a2181550fea385c02486f51a4e00c43bb94488deb325499e80568543325402b855b0abe26f415086f51a96349a5b4c0f502211bd664a8057137a0a8404a8c3d0ab6157c1ea84631a46346c37a8553013126f635385fb0d6a17a42ae8561137a086c10e82170422373c6d68dc104b231f43eb910c937b37ac10c82151bb636f45b48c7c854302540aa8c9500ae30f43fa82a10eee02540688c950ab6157c1ea92d50882385c02480a88eef025464a8189030a35843bb8d8a8543025464a82a1137a06240c28d550eee36024decc9500ae30f4150809501a205543fa8ceb137a37925e4cd5d269e361a150c2a10dea02624dec0490ab6157c1ea844101510a8604a8c9500ae30f4a2189bd28b6062406880310d4e05543fa803f0d6615742a98de70dea08745898b5d1c2601249b787610ede1e0c5e484f919e251146a1806d01022c2c15084f7186e329a5e4c113034a35ca5aecceb19292c4e04a8189192a015c61e80d11d5e332404480310ab6157c9b7876f19ee02924dec09501a200c40aa8c9500ae30f42ad855f288a0f5496a807f08824d3c7578089030a02943b789bd26de154c70949bd8aa60f4202bcc95137a015a3d9d49d037236cc27583271ad1168e68a949d1a35015e64a855b0abe17a402b85f916250f4610e82171bce52746db4057812a32541e8805701b2386a02bc7b31c4a168c2ad8c950d662d7496a809502aa0f443d987f528f21a9c6af8e150066012464b8d89020213dc5e48056992f156c64a8b5d25aa38540248d5f00660f4470d85a3012a0554a3c8c97272e4dbc88f82111bd20c9c6e440578ab61574538805714dd325e6ba8bc923dd168e64a8b5d0ab64b543d983d1012a168c5fecd890306357a2d1c6b30d4e040427b8cf917f9015e2d185a100ad2ff6a3c8e1b0be217a46fc825f0cfe2ff464b4b5d99aa04a45ae82fd1bf132960268ca496bb33fc3d98c9507a217c435a85e90d422d7433f825b04be0c425aecc9507a21ecc70d8e251bf2097c5ae4cff8252335666a8c9499fb035c0688d1899f701240238dc499f32f2470a4ce3841246040dc4c85ab364e022a1c0d90a8531a662f85a118b930ce05e8b38985b362c70e8d77179e431a150c6a70d6a15742b0820705420ce25e7d1f71c2d2d76a438bfd02f9288633c874e812b325461980948f672f3c64a473d81ee288204ac73d192a156c2af8d3326ea26f46d18ce31b1e085c01a8d9f081e02546168d9316ba036c63487b321e2359c1938d91190a4952634cc691af21dbc6d0855b0abe352c1ea8d13088202249f14c2d8abe367c61680d51a26156c6a58da099eb0dfc5c14c2d99c60a5404a8d91008e368c6cf840f1b1e085c01a8cf50ec61f046c88da3042e156c96a8c2d268533d60a58dae812b368c6cf840f1a9e33d468980d519f205446718d8f052a36440238da3042e00d401f855b0abe1d848f680951af233dc9f34095852a364402585610abe0254585802f1ace03c49d44cf999ea338c0d14cf788820f520d3c1a7067d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24144c0922b12750d6e11a835a8f77507c49d86e3139625d23c4c05f130d1b2e36388d28c3f184c2dd41bb84de00e401f930f2296240431b93bf1205017e30f86cb04de017c489889d1295017e36d826f1c9e1b1c01d8039007a00fca5b878911fe05ac2ef83cd11fa0b2c29e927f068222b448583a3061649f40dd941900be06143d5c59d1c8638ea3c4c6db04de393cafd930e8ea30dc42d346cb807200fc365838125ae225c447884d217a4c3c8c886db13da1e24371896f13424efc96d875112be167487689dc8f1349343a9c9cb13411b2e137891304de1b0627d89cb120d187e137890f25ae223c85e83f10db605f22ddc03d007e16ea30ed1a70b4744f4676459f82820cd2276d0ed1239139e01e803f0c3a15fa271c83723390e1608a87aa848b09141c2951685cf184c2bd426f8b4609bc273807300ea484436082e70c4a187c4ae89a90b9a13b42d0936913cd0b9e90886c10b3e1cac13787090e8e168c27386bd0db61bec039807505ce26a42e69229111e42f49b491b713cd0b9e038803b007a00fc039857b24fe16741a8892f068a3c2437b8ded20de401c17384e28d83167c13784e70c56107e304841e8b47139c137859f007a00fc90889870e7216742d6959d1301139e137898b0d8e48440be86090e1a09bc908817d0c12167c315823b112e223c42f90bd236e27f44f6837b28f909be2cf8039007a09bc2d184e71316257c168823b281e1d4c4da837711ce252c266893102da0dfc166881a89cf168c3a985a30b6a09bc36586c109ce0d14039807106a200ec03a8947127648444a485cd116a16b408a8f0689cf167c0b584e713011b062da859f007200f4495891d0476484431282710ea624bc15886c112351b2e42485a384de167c01c803d007e27e44b0823b2422503c312827113e60ac42d1893324fe0dc44ef894d0d830dfc9dd45a38b3e1cac908874713f22634038807305ca1eea168c621007200fc1684567a17a1e72168c4310a5e11c2137cb6b04de262c2da898105a256fc49d84e78d7e167c36d876906fe1cc4451881f0dee499c2ce878885a30b4449d837521990b464bb88bf084e167c0b6851b22fa229c5d99211130d09be2da859f0df6168c42486cb0db61b04273807300ea168c42486cb0b6a00ec01f826f124e26c408a83c12422276c2e68f1e84df167c36d85b50df609bc49582d1128e13ec4e5899c84df433c41987ff106a213436083c10c1e2ef42b3826f0b3a04549b4892c89cf01c4037807300ea236446594250aae0f0426690cf2b6a20cc3ff887905ce139a365c5b513ba24c44da86cb0782133486788330ffe139c08a88e690930ddc2d345a3909201c403780750b6a110401d8039007a00fc5598bc92bd6277447389310782045471f8525047648440be85a30c4609c476e84c709561c6c89081851fd92f26559806f007600fc16985a70a7a1c6c9c18fe12bd606f447348498b6a00ec01f884913ba239c1e08f1d022a42041bb893090934d942da84410b3e01bc03a823b242202142d186232a5213041ba8bc9109204540b588b4909324ac4978849123d2f2601d8039007e3904aae8f1c96d727e4af5898c96bb110c8394b1393be16b44f94b0b884e49da51ec04524ad276e4d985ad13612716309857e93571af4387888f233e44744d584ff132526a690889da905f06f4417956892e7181430686092a86276a42ec4cf27a120b630892609037509c28c47bf807600fc3df47f59dd257047b147bf9fbe139477447ab837a3ba22cfc59f02b6263c4ff87ab0f7e472c50192d7111e467c27d89a70daa26e4911854b12e51efe3d5807300e2167c4ff898f126a1eee1a88345007600fc78484e520dd1ece71e8ee7030a3b6a2b6c2cb0ad91eae2cf92110e991dde1a2906c8b3f4b4c3bb87ab242205f4037803b007e01cc03a87b313f216d42e689dd139a4da44f6859f0a9e13144b784a72136139479247b3a4221c243a747ab8eee02f428387768f2f251c2da894c8f134da44c147778726262c326807300ea1da43bb87430b6a261c4c085cd0d7e4da44c1823b23811da61a083450ed224823bbd2110e9d1da6169853c8ea70dd42d144e39102138c3b446f593fe263c4e584fb134d028e04380c9014647ca36ac6f103ba0b4c34f45b58da253ba2d3c1dd05a626a22d1c23b0c4635ba2b6c2cd18dd150e027804b0c0217d4157441388264f22296c17705c64bf2258d3950f124fca256c7010e0e0de21e8cab314b90a6651895eb145106e622f80850a7506466ec80cd1a8905be01c819080bf1b6c3638e9b0ded017635386b309ee1054a45405380ba000406880cb00be014c51e8d0b05420a546938d1702de34841d685830372343c0d48d1101ee0a641f1938b29010a660b784eb1a4106e602980d1019606bc685405380be0364029825f1bed014e029805f0196097c69d41a789120f520b7c48b07a9014e02986a70202017c35a8295034d014e0258039011a456c02f82950542096c02980c70d6a06e424780c504f20a641e883d5027a03c400085f90d6615746b28d691ad635c4622811d038e0eb40fa8b830a5a05bc3dd43d58aba157c3c243d180be0a8412f8dfa82df000401b855b0aba071c2b2875302de3302150c41d19ad06e602f808d009600e48ad825b01e204740dc41f7875a0f7a02cc0590259) (ReplayFast.packedGroup 6 0x187c373859713ba48a44478b65296a252c30c910707120b6c24984f50671137e137807300e20d4419b844d122600e401e84df13ba48a4447861916ca52d44a5823f280e19d413844df84de006c01e803f00e6137a226c6c9068a11343069229112a207c2da859d0dee1a4436f854f0a9a151c4b393d1132516d61a2844d2452225440f9267003a270c2a684ff133d113601e803f089a0b9c278c9bb0a9a13fc4ce444d868a113401c803f0c2e184c334866b12b641bc5ae8e6c889b57ac4c0861f04de006c01e803f00e601d410385c9089a15fa26fc6130c3e15fc103844d8d3a113219bc2c313f20b0c4e984ff0a9a268a00ec6e70c7e007403a85970a9a206a161c33700e60b0c2d3807106a2137c01d803d24490cde16183370b4e24c4283892089bf0b0c3c4826f00de00e401e80730e860b2413642c386ee0b0a19bc97b13990b0e19b871f05861e2437583950e8209bc0378039007a01cc2fb863f0b750cde161801b00e609bc3d582070f121bac039807106a20cdc390844d8d4a57e219bc7890dd6179ca1a42c38586151c3c442c38e3601c403a84df0eee1bfc3c48743003601cc13787ab040e1bac1a885b500de00e401f87bf098a11ac1ca8337066a0b2c0a084f1046a0df43b482c313ba27b44d089b50fbe1b3422647bf8a9e1e223d5c7890b6a007403a87ab0e8649ec3df881b8a9e0fca3dfc54d0f111da6aff8921130e1da490a47ab94161e22278c5b504de242c48988fd11fe241c48489010aae1afc16687aa89bf01cc03883510f121efc38b826f0032007403986eb05b60e2419c833723024374278854709bd1efe039807106a21e24137801b0dd64b8c16d83890c8a4fba3dac2db067d1eae36f926a8f13017c3c4884912691e2602f88f705ca275c0de807100de07143c4807313fe0d441a287979f7a1c6c7e0478980be275c038806f00e627fc8e5893506a20d1447b81c5037a3f0a37ac1dd2795181602f857b8dea253a168c5ad20b9066e2ab855913be187c4f7405f85a2066c3d5805f0f1215ec302478984de01bc039819b05920b4401e916280bf1eac137806f00e6066c16482d10f12017c01e94cb0f6a458c3cb47b58f121eaca6582d10b6a066caf9857b12551eae0cd878902fa0e044fe82d104de01bc039819b059200f43d5916312951eae0cd878905a2228486a94b50af624c2302c6db03361e244a48233125d0b4602f819b13e61e2415b82d086bb061c7b942d185a2181402f89f900e201ccaa4835d129a0dc44998351068a40da302c19b04de01bc03982c88afb00f401f95430afa1814a6d42d183361cac3a34233859a28ba0cdc78900be08cc0cd86150b4e0b44aa48d6f056208fc40d44ed859a1b6c51742d18466552415885a705a10e161c1863909d9066e4fc95490c320ac46b785a7047e24cc0cd894c8467017c11989f90c321e2402f8039007a1b6c1ae894d047e0dc4138893307020fc41588345106d0d7636d87890c72017c01d8039007a00fc1c18235145e1cbc992930f0d1a0b2c1668881114224cc86a927f0a7a0d744ef88ef06820e841d186f7056a06f40c294190f5508ce038806f06ee0dd4119871b038a1ddc1c288b1125224840de87be870b01c403781c50f1200ec1668a2f0db6239c04c838513151dde039807106a200ec01f894b12361ddc49d423386ea1e2411982b10f6a206e4a5891b0db60d141c08837261d1ed615882d18f1218e41c182d109db163c43842d18f1208d431c8383264a22c41d281bd125108ce039807106a218542da87890c7200e401e8271240e08cc2ce87b507061cbc423881b125622c449886db26b2249c16884ed1241206e3c4863907064c9401d8039059a28bc34386db11ce206c414884d28be3baa426c115131520a601d81b7073e273c1748f0090373a3c736818907451ed63c4805f12961e5c48d86db0d7e0d144bf86f68af709bc037807306ee0b24aa4405f80be194c2bd86c10f69206601e803f2b291ffe3128609007200f401f826d2a5a0ac4236849f0f7720a467647b58f761e261378753920a57ac48946c184de01bc01c803d00e6189411f85bb859209c22bdc5bb0702017c360857b1316168e2d192ae8af71e243a9857a8f131b0402f86090c561e244af475380be49d444790bd255e453437187528d831af4363898a8b7709bc48989050d8215ee13785bb1202393c02f826f120a49d444790bd0af516ee02f860906b616ec1c0805f127649d444790bd112e217c36386090e1645345c186e3127a0adc3da8eff0b3a4b6c49c47bb80be1824315826f06b624ec4a586c71c9e1e2636d941e8b77017c304893706b70e0c1ad457ba55e244a032c0650032005c00e8a6c80bf00ec01e857b03ba017c0ddc37121d1017e2bd803f24fe06ec308826f00be23fc4a3863907021b14a0f86db1295017e0dd861100be09bc727835b120915ee0dd861100be15ec2dd87891032017c3c485bb0c7215ec0dd86110f751e2636489208b77017c13789048af7017c2bd41bb80be1ffc3c48955037615ee1378381120906ee30c803d007e06ec30689210d9226042bd85bb131616744c186db292106ee49086c910364a040dd481b807200fc9df826f0dc224144b28983283645e42ae863d127652bc4bb47ff80be1e2401e803f0c32442c2d383710ffe18344c047ff84de)) (q (ReplayFast.packedGroup 6 0x1254301431583ba0c52226d1f10a1d0f7e00b884523250f6600b912723410e36238846f0832038c26243378b7e4862185c0171789038601880e085eb032c64242e7952e2ab455294cb141d00363bd8803016e00341ef42d1875a0ffc1e342cb880e00dc06c81530ec10b0e01880c90ead0aa60588263012509ee378814109ed09be19a92cd067106ee061864f2415066e35e86c92315056e0688c36818b00cc0188e3880eb3c4c0c48e7680e7009c015818080e301c47ed83991f8501c61cf906880df038c9af406588120f0a02fc625048202b4138403f806a4c1a01ec1dd05b20c5a01dc4ab09462e0201cc5d50e21007675f82812039006e19c82930675006600b804d23f5005e13787530036006400b827b007e007493f89470c1a1b142a785470a9a24e44a086851279007601d827b003600e401f927f06fa08d4278827b05a614f41a080170d7a006c9148895111e207c5b2926706b21a6434986f70b3a153c2a3854d003a26ac4b5403b84f600fc93f837d13ba239c169853d0682005c18582a88073005c13d81dd12e600ec01c817d171e006c471816d0a8e26ca01cc039007709ec00b81dd12e6006401f8949129649fca598947071a225a01cc2b706fa005c11a827b03ba25cc01c92290e1a1a3436393fd0fc2217c4c389810c5e15f201cc27b111e226c5b2875d06b20e8416583410a79006e00b801b0c22017c13789190032253c1be815b04f601c4037803f00e601d493f89e30d8a23dc8df816d13721b544ff89a709f6263a00dc05f04de246400c894f06fa005c11a827b03ba01c4037807300ea258c27389e30c1a1b1447b8d370ada275c1a0830a80331d4413d401784f6077401d803d03760b0c4a682c304de245c13d82d30a7a0df41a089d3002e47f41d14017858609ec4fc801704de245c1be801900ca277c35f89610c1e066c4e982d30a7a0d0411a87ed0fd61fa440f90d5162e499c1ac897113de1a4c37b859d09fe4b6c4d140198586274c00c801712c209bc48b806f00ea27cc263874f09560adc82b40198586274c15882c3002e2584137891700be280c13d803f24fe277c2ab860f0b4e0dc4477894d037a0df41d287e9162e153c4b840178586017c501827b03ba01c400c8017007a00fc27389df05a227cc31f80c50b4e274c00d86750cf2093c568837121ee4484477894d136e06040de816d1ec23d742b28f6480370b0c13d81dd09ce274c00d89df007a00fc01c88ef28be06f47cb8fb30aca3ee201cc2c304f6077427382d113e6031430b8039007e00f433995ad08d90316161805f140609ec0ee84e705a258344f9401b807200fc161827b03ba139c16889f3277e00f4158826f122e0bd430b82710c0211b4a2f88ef13a606f44a6837d002e01bc06289df00be280c00d807313f20b9c00e820713de168475582811f550b9e01d80390ce63f6c72e8eeb030e06ac7b342d1858609bc48b82b70586277c137865300de01cc03a89f90b9a0b243a782d084f70b0c173827b07b2167419b896110322c4c4fc433784de0b9c13d857b066e1134480895d12a24dac304889710be57c4253895887b30b9c13d83d9089a25721ecc3d904de01bc03982e705920cdc1618071056e13041a889f9068a1d3c81b444d84de01bc03982e705920b0c360844c898320ec9b543d984de0b9c13d857b066e0b0c48b890f12062404364862d0d820de43ff42859d9e4264143902c84f715ec137827b12060b9c4b6862f058625c4308833726d60adc44b885f0cba12ac4b4427b84de0b9c13d890f094618b416189170c22108c03780750af6110426084df066e006c01e80730b6a16ec44b880f10be11fc32c83d90b3a0a14a798207121a160c7fa45b5807e0cdc01e900f00763c6c17485b520d516ee30892b0850b09bc01e803f0b3a1594ad5427b8b760b9c13d84a1139109ee17382c30b7627cc30883370d921be431d806f00ea15ec22084c109be005c13780c500e60a146a09251112e223c97b8b170592252475c838904f63b22142c5bb05ce0b0c4f98611066e1b2437c806f00ea15ec22084c10c0a0a0c142861f10c2223c386461f85ce09bc037807305923752302c2e7058627cc308806f00ea15ec22084c109be0cdc038803b0072506c4a4838f11c639e478a8189038a3f522ddc06f00ea0b9c2bd84410982137c00b826f018a00f425185bb1b6a36e47598605072a4032302c60b05060a1477f886110d516ee17385bb04de01bc01d807305920adc77e45bb866e0b9c137806f00e60ba42da82c9056e40c22dac07100e60d422cbc60108d915ee2a784df80be0b9c4fa82c3140609bc48c833726d6223c5b294b50c090cde02f89350a9e0b9c497826f11fa0b0c4998609123e24a425395f110da1d64ad3892085cf0b9c19b8930889b0de4aa4433785ce017c49a892909fe153449242e78586017c137807100de01cc03a83371232280c226859d05ce278c914888f16ca52d42bd444d8586017c50189ff068a1b2426f89e10c3e113226fc2c300be280c1a286c904de24649148895111e207c5b286f7296a1b7c4a78103134d113602f82c313fe280c4f886dd26650b9e01e803f05cd0cde01e803f09be0b9c039807106a20cdc22684df0b2e006c13782071226277430685b512960df4a0d45b58dd60e248ff459784de244c31f80750aba) (q (ReplayFast.packedGroup 6 0x9a43d449738bda56b2227c2b7089d1976afb865c84fb09f4051495192a23b9a4b8c60927f64daa4b7c14d1379257ea0e935512bd24c60248930829f053c76881491dc925b602480451ea525ae0198035006238ea4acc959042a087480849698a9e4a8a4b3cf15026a3d3a4b2c5ef13ed19a6375826e8217042c33449638cae3fba4adc04512b5172e2e585c3045657d20fdc0d703f524d649a81fa928305344a0493581b624d24b0c4011fcd257e2b086b892bb085410e8ffe8acb00d42b2840b28a502e616187750171256e02380431d292566801821720e9255610a821d1f3d25467de82e91f310f962c183e4929f069427b48db8066236a0a7c14f029a051479a44e79ee639a42739050929b03dc3ea494b929642a420290a09297103c20090a2927724ec75180c91ca925264a4894b01aa033c716494b9cb20324753494981a203640658e32928f40c41cd90469283054c0a38ed281bb012c06e808283f73a2c0fd8eb8927b089c1168314927703440658e2e9273182435e8efa926f1924ad74935819a3a9a499c553214924c60218e98925f03340698e2c925b185cab8492b90de4c4c0894929806e49ca493c78d1aad249602280db24ad248639f87488eff17a42fc846c83ef11ec6e9877f03ed029606a87570eca1dd43b794df0942029217cc1dd05f21ae248fc91f1242086c106901e9243247c80a82112069247e107821d04324062168d37905a1247607d8b2287cb13ac9b0938b07c9246e5908b4f07062ac248ccab318c1245e0be84ab094e2f623edc6ed09ed1ece3ed87b280130a040044915830a060c722491382961dca488cebd08f6414a487c215043240021aec35d1cd1243620c84c6912722b43ce42bb8576224a300c7df0c011116305885f10121114a018658921707742ae86ef26ad1cf6335914e8617058c076830a8a2703dc206873d2bd6144a484c15102aa055c772490781d21064a72482782aa209a20dc1c92246013c20d857304ba19aca66490583ba4a72245c6f3111e122a2f2c5990bc9113e1be844e9207413432b87ec90cf05b41af91c910cd24060da80c30aa123fe2a98f8e91fb3f0c2a9907291ef01340278334844b013c112808291df420c913908a908b20248b9875b10890b3e1678fc491cf12ac2508a5091c72a2451d84a3149500ee01d8b77176d00ee01d8b75094e2db246ccf731f1e195c7c948d39d9a16d474248cb82da2e7245fc16d0fc522d6a6794d1030122c62b2840b1a791fae86a917302da4d6c28c85e30fd51a2e2ea868b0a2d22b6453875b13d1227e25590ca913b1b6c5da42cf859e3c2a422c4270c1612ac422851a9127217c40784a729360ae4241847f080a31da448c2cd06b121f60b6956f26b51a3e21d868e90f71554448871090f30ac4271486d861e077403e822906060c4a434c6cf059a196a430c611279e45fa427cb8307db08141f6484d86fe452c86b9300909318c43158b1087670ecc1e94847845a08a4136482381d209543d6c0930f59144e0a58513104604ca1b6c36d27421ad417187aa908b15540c295a88fe303dc0b947e3a50602ea343c9af0175191e37086e30db62112223c447022a5632245c7110e1e173c34391a8812b02ec398919d22fa4b9a005c2d30621002610693850ef202d4004800b01290fb63238d2f07da030c1c882af048e090c3c4802f027a561205dc8a725ea27f405d817c848b10542458f428177229c8ce86390e621b8c8cb92f52322212442688a70e621a448ce85db0a2e467c41e87e3017618e431386e3232e4bd43f8872b037a15541d183a502ae103424f80db0562086499f957d0b3a213c1228846909f229c4fe92f5109e2b9c4888915161a43b48eb484990922a72426cc350a96329a424ca5314ea46645064847974a46645c348458206329a41dc0bd18250a261be82889057087cad148298e0218f430a86028efb439ca6f444f874a4804438441d883a131a00ac047002a16fa145c5bb0efa07ca144c44f046a1be4304862f056e1c4444b888f11361f0c42f886516ca1d7414582892be254acabf83a50742033c23c82112b1d206e21783ba903300c401a803700663bc471d84631ddd200e304931916891ffe1bf914b114243543ac870f0d1a224a3f6c87b22be49323f5c69906bd016607b87750f1a01649c04017802e32923efc017183505e600b81788d1f005c34747bf802e227a3d5c01725711e2600b88448eef005c43e4769802e52c23a9c0172a3d195600b86548ea3005c81c4741802e4ef238fc01724811c4e00b92428dfb005c92246cd802e21a2362c01721911b0600b90ae886b005c21a466b802e45aa334c01722b5193600b9100805f005c0174083802e020a170c0170d620b8c170823f2571187e34b915f2a1d183e3268645040d0d5696983548c0f05240964605809233a21d8c6ef076107f601a81fc8873181c21c46018e0e4a6a2e6c5610e250d8631c83608a7b1afc29e41f787fe07da2dfc20b105516ee06593808b6b03248f9413f85be04fa188c1dd06210c5e0ee83168627077418945a78bea33822bec6fd196915eeaf593d48adb077466c42778c2609da2abd599209114f636d94aa8a1f1bbc8b744f1806e4f4a273c44302b5137e7e8839b20c50e4e1c9864d259113061b990cc89631a7435184f68937071c25844958936) (ReplayFast.packedGroup 6 0x18843948a010d76077432d8ceb06fe02ec8be8a8f099a22fc04a85171142178c86a8891142d33ae1bf86e3099e1cc4450887709f22cf2674c37f0b7213849b286230d76280432d80bb22fa33a4867917f151f2a3c59a4ce999d22f745fa816b164d33a61bf86e3099e1cc44508ce910ef0b3443b4ce989f22c9232dc65b187e2d0c0b58c8c8cb70dfc66e82cd09fe196c62b4cdd89f22cda5cfccd90b72188c500854519ba2e7c86f816919c241ec1c08ab8973f33845bf8b71173e2e245d2879d225e2872670c4f919c1339e27c8b1e99c313fc5ca4cdd86fe337486f907a99bb0dfc2a293650b72337466f8a8f02d62fd46518c23143a44bc8cb4a8fa9e208cc5478ade99bf2d2c2838b3499bb15149b284f919ba2cf627f8b3c99bb0dfc3718731114e1d6c45090d5114a202427f82cd26022fa45328c17268a497266cc5692682313266bcb6b19cd33567e685532111332625d84b90105330603f94c48d8305ec36048b1842e22c265ac23d005d0db60f0830e85c30b842a842c38eea0b0a170c707047e1864170836d03564a62642c099017a14c40488b8d190a3192336c6630cd917ae2f685f50d0111ce2f584732ab126864d08f3c9957095ca1f84530c0525fe4bf8ea8994b11843404c979e2e3e140c38e7a98730e0485f83f0981330242508c389363086c109820d1fed155e2ab89b11f8132560a094ec990b0d6c5714c7d8c7e53aa5dbcbb706fe339a336c66d0c0526c62ab89b1206527ee000840b07fe385a178c6f105e1222e30b8c7c8bb727ec44585db11424672162c2c5058e020a43dd4b52392488a308c611094221ea345c7110d161c3a641c1bd14b500e62ef837f012a166445085170eb200e21f5c61707d531f6239868098f745d48bb870e98ef42f48704c6f89424c82631c7eb06fe30da55fc37f07022afa61bc8a1012922fe26688be8937346c6888d0d1a2a126c68b4c3198623c225edc6492ab10a6e14d846e96d730dc5b584a717b527c64f89096988b18241ad429b885e5582147c28f0536180a61ec55b0aba194c4a08ad6986f12ac5b5427fa04e09fc1418eb491a73c9c4698cdd1eb117f678c8e7d030e3e1a1aec35d1e0117ae2f585fd08d930d604c80bd17c10a0674982811e6530c60c48e6c941b28347804c2d90de04bc07b8ed898370a943284c038a8214ca600c1a91d790036437800d0f25247e10b821d123e0c647fc4bc984ca40025e2c0f729012ef63c4833885c31ad41704b8f844245825c0c60929350b0e02182c296ef05149d24a5181ca29424bac6eb12e9257610c895c9053157441449af843e26ba1ecc8f707b11126305844896eb18bc9564b6d8c86581a42dc033253d038606880e0803b0e7c00e46298c52216a5b5cc31094630024b0c40f12c1195e32b9094850b3b3c744828501452d9613281d0938701244e14b5f9e423e2c0c38e8096bb03b4262477d9d523ba479e8e5b0efa21ba4fcc1ab00e301c44fc904a94071c041ba8a0303012c76352913e962f0d8c89f4b13a6de1de2505cfbb1d5a033450547f181161fc24c1d09720ee0e6482d45a9930616a2588c90b17852c367878fcd03063dfa568c12106712a5e7488e35030e3a7a43fc025039a21fa544cff11d0e06147c845a98b523012536c0fb03012946a44939c9497275c7dd49ed86f2099418a493b819e036c75e40d381a6035482b407580ea3f4249ac9ed139d245690d8915126a3b823ddc6090f7524be497893a94773e4479481871d0d283e32a831693e341dc1cd8ff093db27c40c489ec941b06247344a0b9f763ab479f80091f59280e042810893ff3fb474281891e4d042e056810b13b5278e8e5853493b7189412b86028b07160c82e48d9939e23644ed818313c527e67dd839b206d27de35086b50d661bf2497c0d7125d27d60c38e7693e727ac4f749358312394a2c1d01b0b06414a32bc657213107ee0fd8934930303344c049c9806e00d4807499f93923f32092c1831e2103f609280fd133d27c67348e890cae3a124f7d2d30cd127b67808f2b0cae3c9a4f3cc7120b9278e78086571e5526a6775839f1e111fd64d487f493c33e3479181831fd5277e7f68f2703063e3a4eecf291fe2060c7c849db91b2273c0c18f2693af3c040c18f7293a73c8c74181871f19273e8778fba939b0e7c7e64981829200222cbc5ef0b2d251e7da8981128d272e219809e939339cc0c28f7e83b307647e749c3808a3d524bfc97f1d2111a62f485f908d127061cc8fae937b17a42fc8470931f263c7e749bb85a60c4a085c6b50d66042a4dccdf51b2d26de2a38534936b194c3a74931808a24c24d9c049008a3cea4d8c39d20cd26be0e4860e9357098490f49a99ca23b7c0c28e40934f441caac485d8c122172007c783001d076673a81891e21003e003811b001e03cc0ec8f3093472d7c6898b1d1a1a060c68849a19c96062476b499fa1fe57f41bc42758bd217ec13a426384a2098c301499d8bd217ec13949998ae202c24c9cf0d03063df24c7cfaf0cae3f2a4c6c5ed22cd262e2f38998930716b42d28c029283194c4c1414f9282053a4c3c7030212239e2a38b2291c7194c47188e7094e28d24c1c9c128b1099e129826693030e7c1ce906492ff062471a492785a60c523c0c9270f0125ee16e83d892ef3fec81782e91df125d61c4930a8f53)))) (q (q (ReplayFast.packedGroup 6 0x1b8c267848a87db24dc1f643dd88561664a118d3087b7086c15e435fa27a4c1211bc5590df2182435e85a50dba33b449c8897112a215c42f881f2b42161432c9597041a0f6c254847702ae1d8c43287c1046a08dc0f942eb8c6e1ffa145c3d102570a2c09596030ad504ae2b5828b27d60a2c2a7812b090900562d286dd0ab21bfc3618345059a2ed42e795011106134426990d50f9e0d7c1758239046e0052095c28b0a3e151c3758395013202f428d8b8d099e026436f816d0bc230ac66d843d08560f74169851d106a20cc42b8821025517860b684cf013202f441d842b0a3a20d442b926d18bd173e36193dc887b05b46158b5b08561b0c166843c8a3f1214145854f0ad60a2c1d886450dce151c04c80bd0a36133c5c68ae302da0df411a95870a3e1f842ea842b18560adc5ba451b817a313a28cd23502da14642ea851a8ad7026405e828b0a8e31046328091189e1af4342854f182504ae09586968ad34a8c0d4819d12291466386888f233e05b428d85190bc61a642b5452d8c4a1ea4236428b85160f4221ec5e10a390a2e1458530886f1b24416428b8d9e0a2c8b68569086e10f4145823f0a5a173c64d8b09197a18e4adc8b9c8a5b186411f87070fbe14b41c586430582519495992390cd6072413887491949173e2e78c8715de1d7c58c45cf8dc6180444787112556173c5a84569886e0a2c21e87ed0de6326c5848cbd0dc618e42b446f38de61f3444747eda9ea15423e6d0bd233e18046438bf115de50e41f846f3a5d24aac59446018dc642f4396863915f6133c37945afaa360cfa2a1c42d0c0110f62d7916d051510ee21e843b0a8600ba367d53b051516be242828b047e16bc6728c6118d656f465c45af8516578c2d7931702ce34822d7c28b2bc614d4315823f0e960e1c8ac909702ce0e045ce8afa8ad346a45ff4437abc60a2e6a5853105162acc62085e5189d0a2e2988ab5051610dc2978431013232745598701010a4d94a328568886f12141458ab50e0202142d79465086e2acc1c883b11826317c959837f03da187a2d7ce05156602445718be1046a22242a28c1285170a2c242cab318810a2e4338ab50dc62acc48c874d07220244315837f229641fc70388a510be188c11d828b28fa54a4367428b86fe0a2a1c6c5e312050a2e371808521f2189c8a588a510ae228429793650e024eb49ae84310c420e4414584cb16b62d6459886970b5e1fb40f68b570b3a452412c8265071a0a92145c6e32296228486a88a5101e09e46308c131672317c3f6861f109a22441ee82110bc608dc242828b0fe51b3e5f08c1318be128c3e644cb89961b3a433cab501322acc48c874d15c657cc8e58b388bbb05b443385dd1739178637f85e09a972acc5c64ab59aa214c455a839119092ad604c86bd193a2acc6428d4b156a317c0488631251135465598c648fe7317c6208c1312061fca6a5cd4b0a61353e05e8c609a9b1af4304862b1575352e04c80bd18c202646a580bd1719352e04c8d4b017a31926a5c0990c1218ac64e86bd157532ae36c861904be276c65585ea9a8f0b4c19f4d439a6a245264ec6db1939350632192a29a7b4f1c19a42678aee271432f82669a773e040928fce8d9f1b3c43b4bfd97fa368269cc643058253aa69bcf131fa2060c7c14d358fea1c6c3d94d33a4623eea5a8d1a916a134c61bf944f23393486371862b173a1cb46908cbc9a5b0de416b81e1062934a626f907e941b28347dd468fa93e1a3a693c2bf0669348e7bd8f0b030e39ba4aed4212349247e7358f03030e3dd2109c95d123e401410990349a43182498c46578cae412a68fcc0f0a0e308a68dc8f71779247e10d891e8eff00041de877e9a3340fc83c839920bd345e01980311c79345660b84ff181d344e47b8339177a1adc40d4b3d99fe2cf203bc07f00ee1312687cb9509fe2e2259ecbdd0a0e2fd2423c8470a0e13e45a54847967a2cd2180c84704da0c041a84d0b80020ef44de48ff91fe3d9a684ce5d0aa63a12682d183063117b62f685f50cfd272e12389ca8cef12cc32094dd28cd107607786770839340e4c590429a0317bc2fb867e99ff13fc67ec4f917d133de59f84f9169927067e289c11f79025e38285230a8a025c30146338c664112678c671097929b60478a6c97ff2c2c5ff4c9d8dbe3272675c4f914e933866708a64989b052c6264ce98a0e338627f8a58989b055c79a4c09806e00d47cd49a79316269a5cfc4eb00192dae31095e48ac71a742b14b6180f6541a573cb6b18112a3e1028334932f07749ab493392663fba45fc8bf0a0e13e457a48bf95ce13fc56f47e5909246721ddc419082a0eea25bd0930aa63f5a25ac6db26a510a635f86f685c337e417043bf896a12dca6842e1928a0b8421488bf0b7213841df93650c4608fc352816714024a6404c8531156653c41bd8c4f18822ce462e84cf0fca0d14440873124ce228462f91732a7e20a245fc4e126ca1aec2988ab329e2313c5c68c411672133c1bf89968d8318ac5b0851c88531b04170894509c24d94311869d0d46280404c8531017a1b6c2148b8d0ad32ce41198ae285c325142b482e1117e2802170c56905c21b042b448bf8bde44da32dcf3d09d63f922b4c945173e15a432d8b892bd62e9232dcce10ad3196c45f8569189922fe32d84f9239a29a232dc5b919d2) (ReplayFast.packedGroup 6 0x1544a7a8537070e45640b3836107022bdc563843715d90d6600a828b02ea08fc1a1813702f206f42a894f509fe13e429b838722b20d841c08359087a2c021b0c1931fad0d6600a8ae882f306f429b874b0d9e3fc209bc34302ea0054145835902f204dc11f91590716059c1b092ab111e467c85e884315da305460e4361991e111c612413782f213e409b417982f21d2491741378dc608fc8ac838b06c210f495586c9111e4d8c09b436182ce2b7437c4359802a0a2c0de8625068605d411f870706b215442a1910506c24aac44790bd0fca46dc1c08af086c32bdc5c88cac86b300541458625068605d411f87070dc613fc1ac8543220a212439688a10eb24aac424823f22b2059c5ce8cce86b315441a1d5e302eb00541bc8175068614dc4a24343802a0a2c1bc874902ea15446fe8dff037a3f449d68343245a3adc91781c5270609340af922486870054145874906f20d0c30e85d682eb00543a48174868706f47e8819f20fe0e041bf8abf10062b0a0bac01506f20a2c0de8fd10a2a334c789810f211e3f441828199033e06747c18f4d20fe3b1c6ab837f011605d43c74015802a0a2a184c06719dd005600a8cd882d32f441be8b1a802b45b40b480150fe6134200ac01502d206f41848b271696224c2a28b2e861306f42a284ff16560d64599401582d2005418487f306c10c2600a816919be15ac1c0837f155d005600a816906120d0c268cb2118c62d0a1a1c01502d21fcc184c64308624b120b4d16d02d1077e1a286db187105a60b481bd0612077c1a186e309fe1c443b186390bca2b020efc30902d20054268877703bd11de36d8345059a0dfc3b591dc83bf06f40ef834508ee224c5bf8c63183913460de84ff09da0d643bb84d1170d13b65fd85e516f10c260b4830886b322b49264309861215141ac447796e22f5c1bf90bf0f39077e0de81de86b306f40ef83591126141c5ee435996fe146c60741df97ea2e940ef8c228613151427c84ff037a2fa45ca8c1703bf0dfc31b8c6e826f04dc56a4169a2da077c0de816906120d0e2768c63174a11dc1ac4309837a0c241a1850706fe2e920b4c16900290d661a28c3915710c265c48adf29e208ca0efc01503be05a6042870102d2234215dc06b00d20d4447b41df837a13e437188bf046630e41a28b94802b45b40de835903be0aec5a78caf175232440b68309002a32ca184cc91184e1fac253919a8577077c1ac85d70c560aec1848b21164e2d0c3798732861306f4184893f17362dc43798b91089e46dc55c884f16fd0c2631581bd059a0dfc184851d17dd175e5d18c6319150aee0ef83590c560aec5908b430fd6228439942bb83be0d640de82bb17362e4455c844f16fe10b4889451f8e9a42e2227c4a70aaa20fc41e917318ed0aee31581df06b206f4166844f057610b4184911315d90c260b68d30857706f4227837f059a18ac698919d02da229445088a9132a264460e90d50eba22441d182bb0749077e66c81df06b206f41848b4916422c9c315837f0a3b12ac990430983be0d640de851d17462dc430584ab06122ae42a28b7f13d220f485e83b110950c261c083088a3b077c1ac851f0a3a311a28fc62b037a0dfc99085450fbd077e3a684310a5e06f492786a303be3fc21a1c52f022a1f3441042bb8bae178c1a182ba86b34d042ee851f06b21fca2eed3410e9a06f42ee87ed037a1d342ee87e10e9a1f3c2eec52f2052425c27c837f1a1d15ae29786e3037a1cc427c88a1114e22a43d0875b0eba15541d283a3093e036c27e821916d602840c6818f1246216a28fc1bd09f2147c2f2856b084e2dba28fcc550fc62f7a1c6c65d0aa90d660428701037a0d641c693ad0bba2e4427c8ab6871b0e349268b4517090e36450917309f22e2cab48b7c86b31b8c16685e506fe08cc4348731268a1dac62a8ae111421fa4435862b04764eb4ae590d5074a147c629838d06b12086774819f1e2d1f8627c8b6f0fc62e4a3e7c1bd0dc60b341bf82330ed621a43f4883d074a0e8c10c83430aaa036c27e882109561f849ef87ce904326244c282bc8fc312ac25387e08fe7339c2f28cdc8fdb13e459d8b250fc7227c5a247e189f22f523efc7df17ae12ac61047df894e2fca3e7cbed04662b123e6c76d024e137487147a589f234522c7c3830b1e4ff23bbc0c32bc11d8e5d88233160105e625987d30c8208fc8c681790efe097c705436196862c84558891b02da0d843f144ed97362bb42768c8c8bbb177427c8b928dff46f40d5931e8c3b1bfc36186db0c3a2e9c1198af68bbb1b8c16682330bba2bfa388c6e30e2208cc4658b008e232ec45858b788dff05f45d28cb1188a2bd237ccb9d18b11bce45288a1108a229a36ec07311ee060409e8bbc8d83133c36046cf83264562349d52112c62782322cfc11eee3c12300c33f0672380432644c3898650c22f0d1732446312a223c637047e45640b38c4b244620cc41c917d0fa21e944538eb1233a1a4c223438b87161ddc95945cf8352474a2c2c0232a1515ae5cc8ba1172500564d295f315f200541f68ca88ab301cc9f043dd8c6e0f72265c6e306fe132ca87451f8bba304228ec16b02f9146e611816b165d132e26588a087bb05b41ee44d18bca30a2254d1cb166d122e7e88e77030a3e0a242c7d70f6511de36d86e317490fb637783ec887b)) (q (ReplayFast.packedGroup 6 0x13461c68b330a0e2cb225bc0e321e911f664f8d968777417c7a4903f07763b0a161c2c30436055420891af0f2604c476a81891c8d07de2a981f688f305f42538b8687533c341d482ea865b07ec2748ee71e6e3f2c0fb814509e60cb400444739ce23df40c282ea83ef3d7c7528fc703ee3f22233c18d0e9911860e4887e8587086c7738ea51cae054414185b508220b0a223c99305d510de7868edb1daa3b9c212c5530a250f5603983f5082a449423983d50efd0f6e11e871e8777260481140099d4a3cdc7d280091f5d0ec65738cd687530624738438d986602621c5cea51f8a0a1c7d243638e5254e43528361811e0da40c04359881a1d9a1a1d4152b6d0b8e20a84c4831b153400a41878332067c4f9401582560054423417f84a24e8a08ac91f031a0e6469140d5830e3c3a053c45313b5017e412815f22421a0200ac0d5002a151c08a81ab034a029c0bf89eb0dd627bc19a8975269626bc110805f0db905fe05381150eda06940d5801502fe04ac2a380d50e061cdc39d82e306c2188438b870328c60e2a171c1bd1b2e27044a8824d05760ce431286a512f5029e08a81a5035206ac00a817f025606f42a7933b1c02029c4f5960d07f2131493792791a3d029e00a86eb022a1db40d281a9035605fc09581bd0a8e0354381873b05c6029c12f836304ae4b2419f822323024e8c23084b7266a3aa4087c283117d029e00a870301aa151c095817f022a06a40d2876d26761bac39d82e31c02153c05386210e861c6c38b84c51a160424aac90dd2a1211ba053c1150eda06940d4817f002a04ac0de854701aa110429a874f06f2043c774897f1342396c43791df014d0b8e0de84411b2e3b9c79b8ea51aae1e3c8f68fcd06b20c1438c93a30e2a08fcaac4115802a0e541718115002a27ac1a18bc3025201f44f74343825606f40bf82e3022a0d0c038825f12290b8e08a817f002a04ac06a87370e761cfc66282e31786049c015802317790b8e0de82e3031634d438d813984be155a08ac01502fe04ac0de854f26763804a2a8395027227acb0692d307f21314775856924f2045468a4139802a0e5415d94551c024cec0bf812b037a153c2a380d50e760e340c587431a6a1c6c262825f075204e4a6a869325e10ea638d854f0e8613144f08d3504be548406d87170e760e54095854912d209e4962823b2a2e0a9c132910f08ae172c3268c0913663f8c349893302860f6a1c6c7031b2e3d7c1b587b3161a3b9c23385352746118c22f81150e861c5412a82510afe298ca4b898e871725d4aac436192ea0de21acc0a71cad0d0e26f8fc485c727044a8825b0f65048699d8bc302c20484300417f802a04ac2a7854701aa064c0ce8199033e05fa0e7cf091ef2061c736417582ea3e0a0bfcf6906121a5438186eb02fe0cd419c8975039e1a9435b82df06aa183c335824905c618843a183430e36276c1e4846f1a3603b41dd84c4868705fc34a937b26e60d0c0c687a912ed0d0e97882b7117d0b8e1bc85351efe41847878345022a366a124c15f24bd05fe2f485f900021ebc1de817e831b3be473281871ed9062e1bc95fd04921ad4171873c82eb27d478940d5825600542a381bd002a05d40c680d5068612f43ef818b0d2a41cc1a28c2302fa2fd41ca862d0c160d6484a4343868603560c68175037a035400a8743097a1f7c17586950332155441f9173084a0d146118c8d2ace25d45d2435987320e32175cfeb0e363f2a0c6c175037a00541758359097a063434a819f09fe245c839909507324b4c9b99056831b12f40c68fec86b30bac1a1d60d00290bae0ba80d5002a1d0c25e873f05d6066434a84ff0686245c38d8d191e9213ac9b98db1210a2a3c1fc43438d2a12f427f891720e2424c7ab84eb0732427c82a93731b620ec41fc42eb8e8612f40de82eb0e3606347e542eb897a3fac0c6c4ff122d062e25e87df1fd9035600a8547051614dc0ba80d5097a06343ef818a831b0a2c29b817501aa12f427f891703171d3c85340d5802a151c06a41379982205a06ac0d502ea0a2c0de8537026e0de47e6869520c20d146678c0b187612844178cb0826f0a2c06a8175037a04dc5fb8c8f184a12842aa85e1107d04de00a828b0a6e06f4087c63f0ed254cc30c81a512ea380409b8493220d035600a854705164aac44c875b111e467c0de80d506f2043c29b8fcd033a06640c985551d8a3d2c7bf814b019e1dcc308847917de4d6c5b8410f85164aac44c875b111e467c0de84ff0a6e3f340ce8199032615547628f4b1efe140406787730c2255a45fd40d5802a0e3c175828b0a6e4aac44d875d11321e8c3ad888f233e06f4a9981a9034a059c0c9855512ea3cf40c5818d081a054406a834121fa00cc08780a1147a0ea43be91d305661844a188ac885d70a2c95588990eb6223c8cf8897101e05d40de84ff0a6e54cc0d481a502ce064c2aa8f3d28e23aa42758bfb185211f49a841758a9e005209bc193034a196a00ac28b002a336204ac64311a900561758137002a0a2c0ba8b4d16861d7c63d91b7012a2cbc5a3838107da2ac2175c28b026e05d4175843d19b90bae00a828b026e33da0bad5e3026e00540ba8b4d16422cd40bccc7525ad05d600a828b026e1514371817509f22c7c1758b2c82eb13e459f413786860054145813702ea08fc0de817906b2) (q (ReplayFast.packedGroup 6 0x4fd438087152b1634d2100c009036230641c88015033e0dec2a584670cde19e433282b1031a080412f8cd5013214c41c685c1068a138a111c015020606c40d58009033e119c33c84e906f233547bf8f4b0a264222100c0e727ea1c040fdc17f2a5d002600a85410011072e0e695e68027164422e4009802a040c378814108ce004c0c9819d033e0024256837906123da430c808523a61c5c1248695027e44fc19a826f0d6e0b7431e8121039625cc14f87530fb5072e31e80850c32094c18c897b196d0486072825712f654ba004c013033e1a540048467002a44fc352832d0c2a1ca2009c01502061bc40a0800908ce0cb43808615002606a40d580732b6e04842f087170b960b0c04291d3013a026c336846f04e234148c98335039638041e782668243119c15d8015020656dc03986f1028200240c684e92ac629b404780f109b21b742e583df2676380411183510b724d248e98143129e50f41e98ecb0882423483d8e050242086c0de845682433aec82794f91ffa3edc02180cb042e1592009c467065a1c0400a854b0de20504004818d002606d409087f5133e1c5c042958a82430aec38086f129b2023495180850476190c9598201258a10dcabe8465295a19ac6898121027d004e1968701002a1bc400480130e2e02140fd958b0fe907ee196801508ce004c04287170366185438081410012099412b8a7b2a4210dc0fd89e108c20c8418d94d709e607442b482810cbe535404980690e3d0a0600a814108ce194c27489b1050206f41ac446188ce0cb4009808504ae10dc2304281926215ac4b091af057a1e4c6168280886f1854380843688c30054196870100261c5c0428a7b00122784a908645043200540a0814f09d20e7c2eb401380122c34a2a812720c2273400944579d523cf47ef8c09019a102451e444788ae54d221bc66306c303a43d642c38aba18f4307413b80e643fc07d90fd04f601fc0c0833507ea026c8884009802a15040048532822b3da46d880e509021b62004c00908ce04540c680150cbe185c37881030e921c042a08715010a5562004c015028200242338015022a04ec9fa87150e02502c18486730cbe185c16186f10efe152c0cf83390d6e25ec27b85dd0b2d0b0ea058360827704540048db11ed20c2400a84670cbe185c1fd8463095e4fd409d87010e2a120404993a3047a10dc38f87db027e1d4a004c467022a19cc004877f002a4fd4380871514f634d20eacfa51e6e16d43cb400988ce045400a800908c6116432f861727ea1c0438a92c50de2013c5fc86030126562c0e6813f08ba1c7c01785911035002600a814108ce00241c892b28013119c30b81150cbe049438080150e2a075404986f10a964a8c00495af0b360fbc3c484f2801300542338617022a197c09282c30ce607ec38d87150de21c040ea958b088e1164301846309d210dc1048231121200242a98358886f09544e285c885871bc4700841723d21adc27b41d583aa4c8a092d3f5002904561618193058636c47b4812508ce00542a0843708c212ec4129383002a4fd438d819f0229146e1c683450131118630b867f0c02190c31e8207005a07249fa914907a510de7b4861701ca117c33f86430c7a14d4103871b08c10b0e00a818d08ce049416184370c2e1d2438085410e361c543b68d030cc61bc4081851a886f185c22f8d010cfe190c31e874908c6150438d92530632534c03c8207020656da161c2c3002a10dc5e18d3527e910de161812508ce00549fa804f0c2e1c0438a8d35024e04a4015802309b201f49e386430cfe01743df42c388be0054231854108ce185c33f85350e36049492983192079049600a8141024a119c30b86430cfe11440c692c50e910496092846709760b0c9c18361833e0cd2161c12508be0d840d4892f03560b0a1b0c467024a12e422f80152a7a0fac0c687491a6a049c01584d90c390496092819f0d2a0cd2196c18d0e91049609281a9035607ec19682c3860a1db438d81d9059e54dc4ad801509d2345c161432d824a06ac00a854108ce185c33f8d010a6a1c6c38a83610206023c00a85410be217ccab1807300421efa092c0150a82119c1f58125036a4a8c21b81270b0a04a2092c0150a82119c30b867f0be217cc092832d086f34d429a432d8a6a1c5453d4125802a040c00a84670c2e19fc2a084630a6a1c6c2f985f10e2a29ec2238015036607ec2a084670c2e19fc2f885f309d20cb40928569086e55942a9821b06b1196e31e95a28c431bc4137461d87ea09ea308ce611dea06247d243658e0e0d92307c6f102065562300c6170bda11b22b4c1550ad1082e7ca8fa304163e5a2f2cea51e6e3ebc7d289811f7915c612b826b0c0511ae235896516ca15c206ace7301aa3dfa2b8c66b0ae10ec603b812886c31adc26c8360807700ec1bf83b08bc354e43b6899e86b3026405e897912fa0d622ebc5d7008a3cf22eec3af24d1175e7748f3d00664ce43c68c2c8b971c5c50145b593023a922bfc40f124915ae01980351dc515a60a8814b1da11476206851c824b04947c04557881a10247ee454382aa313223cc4792bd62e4c2538b7c8a3b1024208909a8a375564280d4a71b2d13b62ae8bda89a3264c7e5444f871a134427684a70aaa20fc41e9173217a1404911844f168114065aa8bb316a513b60be85071675) (ReplayFast.packedGroup 6 0x106425f427f88be12f2110c17d25e2353a109c45f287d073e2468b5c829f505c10341438d021a0c31e85c882771d14b0b41258e8a2452090c5530aad031675081851c6d029e680858d2785026e378833a811f44241fa40158a6a2ff2007c831102100367f18eeb1d5a3cfc93c800d1fd1002608495628007048400480150006003c87e81930206023c05380850c461c042a095b700e61bc499d8e01035606a42a596170e3a280c307809d01360314116813b059213b414b83f50249031600781a50326000c87e8e010356023c99d8009002a153408180a70c461bc409085412c2e1c74501809b0ad202748a395b700e606a42a584e904e22834114943d0a6604ec26289ff08da15cc49a8bb7037a3cfc77580c51fe603cc10d857e82771bc48e9882907ea081c092c94f0d6e464a090c0090006003c87e8193011e01d2053c37900e9023e00a8541001e000c08195b700e64cec70081ab0576064c2a5854d0012023c9a4871f0f120f7c13d83f524d21574287859302421c043df812504be32ac053871d1546026470286571a9d0496001800f001200542a681930356040c99d82bb0a8201cc04787891c02152cadb871f04f60fd4287812107be4d242c986250e4e04943198fd082430de4847907f208248fc70240598d6e1c7c0e59192801f003c34a8002801f005408180590242152c2a080030012380499d800f098a24544ee85331a6e118c132825f0e3a4a84a4b88d902fa353c0de8f671fc2298a007c0032676380400a810300b204842a58541001204ec0428701122a2774132825f195614cc38e863d08c6117c4e2800e827701640048d36824300241bc8d3680b35154001400fa9861a0a001c01500120f3c2a08003033e44fc35287010de23da40cc8b6705be0b7435b859f033a064c31192df0e42003c127827b0a660f241ec8753052e1882007c3cf001200542a08003033e44fc35286230e424b7c38086f11ed206645b3824905ba1adc2cf8103033a3a741848db1032606dc2a5854d09d2003c2998121095e099422f846304f6162c2c9814310324a8409d82130c42113c13c814f039e3de47a38ec1206e41cc02c9338839f0e641a28f732af6366a0a7c27f209504ee8e9818d0bd620a4310400f86ba073c1cc85fc8007003c14980150356167c110913f0d6e1a9437881030a821b7404e808f2b6e06a40a08c190a960f3c380800909d2188c96f860f04b20a5c891813b0c420e348a3814f0586164c1cd82c926da3fa44a58f3f24f2255406380028527003c00a814118321bc41e7870100120a4c54482e912290a4e1e78623002a1bc400480e704be4b7c39386a5024a44fc8f38b8f0c7a0a4c01481271a6d0ba6174848a84473f0c1118f78801f003c18d8015079e1c0400480850de201c40d58a89122a0ba638e958a84470614736400f863600542a0800f03562c5a007c00904460cb452582190636099400a84e90282053c4d4839f1e7e3e8443780f305d21e3c3ea95eb001d088e1e7831b010a188c00a854b0e02002411186f104f6549c21b83b10642562c38e8aa30a3510de22b80e9082a10dc65544578d061a0420b84378c7a0fd21ebc6f117790da65bd836887a72764009438d871a097c83143cf802a150429a80150a9a040c1bc8944871b30c47e14363a9b248bc6a08ca4865b3e247e14321801241cc7bc801509d22f0c7a388fd0a250c6e00490b28633410403a429b9a12061447f4281a312300c392427f9ea23c6484c9095028a03cc2bf4253829228f2098c1311b4d088e35186af0d521accac5420184fe412c80d82871d79062e0c6818a83f74acc951418d8bde483a0c5c6830c32222c0088270827f3cbc0c28e4c826336340c28d2a824b1c0404280e703f5002623380090cde199400a8541044604940988193027e54e425686f102060de4ab585ca827f1db4098c0150012088c092813f0fea06342338675185e062c3a4830901d63da46d88083028606640ce866f0cf213a412c914905360f5c28e896b152e274c73f89590086033c8d787650f261dbc09893cd1c95062e0928223027e002400a87f5185e0a0209fc1250446080400a854b08ce00240c68bc31942267c0da8749095a19bc33282c1010a492a092c0150a96150423380090cde199409f818b024a1c0438a8e010de2040c161860f00e60fd4359894e8317002400a813f185e119c2a0822328aa08043328cc50f6634d40c58cc2827f00542a08467001219bc33285350e021c5409f81a51832183a09fc0150012119c11186750a8214d41298d351ed206640ce871b04022dcc29983c90de244fc137813f05ba1d4c0ff4253801232845e1801508ce00242a085350e361c0411182010a9619bc33281b516e6378c9254223840200542a5854108ce002433786790cca06340738267044605049c181b504be4d2487e825123a6094c3a4836302ee41ec66a8e0484a714d4380825285030cb4100818d163a15e2111c22300120054100832d04be2c74270426785824a8a129c08502fd08060048015033e06ac081820104a6099c1bc8125133d099e69a81612365094e00482010356067c12f822328aa2c32111c00901ce119c3378665024a1c0404281fa8403005437881b1035600240cf8c190402094c4cf87f5044612b438b958a84a700240cf82010362306400a86f10356))))) (q (q (q (ReplayFast.packedGroup 6 0x268a085c00300360bf417d800f0d4e17c42fd86b50bd215742b0825712420ba433f82c3071a474400083bd0be217e42fd86ad0bd209c4a6c8469060a042a174c00f0036095c490800305fa0bec2fd85e904e232ec35386b50aba15841e78bfc84af17c42f482570cf9006e135800f0d4e000c00d874312424452161c06d00d61202147c5fb0bd209c418389a28037003c35386b50aba158400d800f0be217a433e868118f24c8a135c00f000609ac14782fd05361d2438d829d84be0cea14dcda5111a358a147c00f183209ae007826b010a1d2213fc27f1b2a05246b3427f828e054c6b6426b8be217a433e868118f22794991425793ca1a020b4c16907020dfc0ffcab72bd62b020b4c1692bd62bac1be8b9883f707fcad140a7a786029c0828d0083171bac88a4187a74e4de43e541838daa14ca0abc5532129053e04c80bd0a620dfc5c6413983ba0b4c30782c30de2190c1c641259392154c604410f92da154c4d94093954604aa01dc5f70bfe17bc292891c801f000c0ee837706e2003c3a789210e9218fc30c87030e6e261c01d8db1033206742a3854d0a9e474c04986030926048429a810e8243250c88a410f86ee1d3c30c810f060e3284138410fa3a604ac184810f086610bc32a805f04b230bc18a410f825604dc4e98a9716be11ec06dc7a51a3d024e0958377049e095c049853500bd024e0ee93b480bf2a5c64b810f1ccd00ee01d800306ee003c07c87488077000c1bb800f0e921cdc490803b05fa543201dc00306ee003c3a787490c7e1cdc01d82570e0615c402f825f0c320d84821809304ca07741b889870ca624844f0952101b615342a7812b198a0ba4409813905e61ae41dc843f024a06d495181fb04f2440c09085690aa6270caec8f9c824b4ebc193846a80bf43dc294868e8077000c1bb800f0e92077439b874f0c7e18641b889870fea0bf4490950c801f003c01d805f12863da40c3405f8076049402f409d8006148437a403b801e000c1b8837703160a3c0018377001e095c135825f06e2055c01d91d905ee14d404e800303ba1c1429185450c061ae40a7818304fe06bc95194d9273653b213fc1b516220ccc60d41838e0a0d8c1ec414f8a8206c40d9812b0662150c0de8a0a80770a3c00183770a6a055c1478003001e095c135825f06e2077438285210a821514095814f05e61ae41928183053609fc4ef803b08c6154c7f08221094e345214dc363065606d20a7c00306ee003c1b8814e82af055c147c00306ee003c1b8805f031703944a181c502be053e16989ec80bf000c007825f00be0bf4ae3413b8bea0d842f5405f93ba06ac007825f13a1003e02f800f024b000c1bb80f98dea0276290853480bf003c00180f904b2017c8908c2f033e057c18a86ab24124b449b9405f81f2093c130800f0e06000c1b8961700be2a2407d85470a9a04ac0c08b23013a053c551405f80060dc40079617151203ec02f40f9801e000c07c81931ed206640cf92d313d628ec17e866881f32a24001961705fa27e202fc7030c7e1864473400f80060dc41bb800f024a017c07c81932242057c1d840f980be0494127826104b2003c001837702760bdc0c5813101f214d4098800303ba148429185410a8a1ae4301812b0fae0a3c0da829d0442336414d8b91117d0a3e147950481f303bc1cd84510c0612349b684c500ee0a4414789cb052e01b40da81d127ae03e4017439b8a6e4e2425e9529252d062e02f815782ae000a09dc05f001e000c1bb83050735017e09282590006017c8908c2f02be249a02fc00f00060ddc544805f0275053e077848d0b4e33c2092c00f00060ddc1b881dd029e062c0928f690332067c1ef91d9060e14d438285210a761894138939d047634f21efc00306ee062c1b883b18a6a067c2fe8db10a8215140958b5d0f8a33641bf8478824b000c1bb800f029e0dc409291d905ee01c409881b30761062e544819f14760bf44c1414f8006053c0abc3770609053e0018193001e0ddc09d94bf13f1003e0078259029e0f7c650800306ee003c0a7818b0a6a000c1bb800f049e0dc40a7818b02620fd412c83df23b2088c17b861903ba0b942a085450a42148c09586b9135618f4330853b0fae11b4892894b02ae349c0da415783660cc44a481bd1f42055c0fe8fac87eb0fd433884510a6d0fd638285230ce10f7e0018915185e249a0c5ca892242057c51d414f80060ddc182814e820f1ac40838b22829f064cb0b805fa97e06ac4f8400f80060ddc00783df033206740cf91d300be28ec29d814f031618f4a75414f9ed20ddc1b880ed27060b4c19a8d2d029d017e30c8307240a017a1efc00f0c32000c1bb8371151224548ec82f7060e09c42ff823b031a090429d922f20760ec41ecc7d703690ec654481dd0a6a06c454485210d720cc41d8400f80060ddc18280030c32064c0d481ab23a606941b89617297e0c1c07d8271001e17fc2fb823d164614ac19a890b08b90f3e2e7838c876334cc11180c50a86282a1cfc6db15f90e6e3a68914827f3ce472481851e59031609f80c513023dac0c28e62873306f4526438d8b5e0ce219dd44d1b410cb607690f48643009400f802304821eaa18dc7491a6d0ba62b88093088d09fe22f827e801b49bc00642bbab861c8213fc0e904fe1234a9741839fb63c640c18f868527) (ReplayFast.packedGroup 6 0x2a43c18c1f1a1a4e44688403d80020ef46cb8b0f1a3a07c46c1403b8092010c69f40298812000200dc1551b51005e41b8730801301b403384c6800b000c0ee800f0012007400281a50a8e1f5c29a8b0c8013003c00d80050fae002400281a5001e2c3400b845f08b20c6c2978141035e003c00181dd0aa24f0c4dd831f027a4bea00bc00f000a069400181dd161a26ec18f80118a4214ca004c005034a003c242400580220014004800303ba003c00e863f0e06151c2a7854d0256005c30b803b0052099c128854906c22a8a01dc011000a000c0ee800f003a00242a3854d002e185c3818535161a025c01d8969251e519411d936708a604ec2f6866b0e6e0c3201dc549211d005e31f870329b21b6429b854901d2024a004c003001e0024a03873f2269002631f870303ba151c5369563001200f439b825b29d609a44114005801e005c1b5800f000a006e38087491bfd0016008800f0006077401d80050052179c332872327ea003c00b8005002200ec014864104ce06d400185510a42077416994d704b60c42002c0030076005c02a93f5001e0774140854b09d2026c008801b08be118c22c82d30de213cc002830f28ca1344951852d0c7a197c69d857703ee027e04c80bd18d1015604d803b0022006c22c8017001e000c0ee8055036a027c9cd92b2813f000c04d834d069e004400b81dd001e00ec00d845f025601540da80dd07fa185c94784630882194c9518495092e11d41f58255021e16f422e8125037a082c0b488bf1f623ce47ea82b50296475a02ad4d72aae148469b80550aa1026e01d80110036117c2318459001e000c04f82d30de20bc404d800b10da196c296409f801e000c00580110076006c095845f08c6116429686410aa214bc0078749247d006e01d80170022003c00181dd29b214ec29981b50c2a14842a087230256006ca6b81b5132e0cc41dd85530bc900ee00b8011001e000c586809705c2152c01d8267036a096caab800a8077003c00b8b0d012e0b842a580110006077404f86170e5200ec951946504761d2409d403b8006003c00b81dd013e185c394803b0369027e00780170022000c0ee94d9036a138401d4097804201a4091403b9242423a014c0e702fe1b6200dc66301d2117c36c4017800654ec008800f000607740d581a9002e41042928a6d2ac656dc039803d04b60c1429987010c2a116400481390aa2029c75b4017801e000c0ee801a8023003c00b899f0006077400889b7003b18549f64011801e005c1b5800f002e000c2458749133e004433c84730e0219bc33a86650f66103400e803b00520584002832902461bc40788551036a24040958475092e05a42a98fd3027e3f641f28fa68077025c0da401d85a60774aab8311044e09742918533085a0e442a886f1013613cc0fd4011801e005c4cf80030022007442880f8803b003c00b87b3003a004401d809d82c20c0201dc003001e122c3a487010053445435493e900160cd448581c9043e24041034011801e005c014800f002e1ecc24587490e02555c00181dd002e003c24587490c2a1c0400e87b305a6002c00886f10136446c17c804f09ae1d02008c017001e000c4cf848b0e921c0400585510a664efc1f5934d1216004200ec01d001e005c04e899e80531cfc245401d801e005c3d98003003a00a4091816100160cd40e4803a8053003c00b80030f66047c014801d060200ee5b98074803b003c00b87b30006122c3a4801d024605844cf852f0a421c14169890b00fa01fc00780030b8a496c2e485451982340200ec00f002e267c00181dd0a421c14a6b800305b2003c188801703ba267c382848b0e921484a928b7303ce4f1c36a81b3025622fc00e81d4802f003c0d5809f002e214418240178356027c0018017007644d4001852501f6186429a87010172472a083d2df060902e63328b228077000c00781ab013e149400b81a9068600ec2c480b8807714940d483430076474405cc1ef00eb445400583350dde176200bc09f0a4a06ac0078003035202e403a87490cf20ea433a81d9081e1c0430a8665068604e42a8812b226a11d44dd81d903ba5564194895b020e06f47738f37028a005a083c611059e0e2c1438e8d031238c205cc00f0356027c0d4852500060774a9d8619131a17144c5826d03ce090403981070bfe060418989a70bfe0d0c1a781390aa20efc053409f80060774007801b2a7206ac0f7818a803715e44a240178c223a9472b82110171005604c89bf0b42271a007c015033200540cf800f0d4e000c090800f000600540c980170d4e067c17e9114802f1a9c35986b50d5a0774184819d0df900560078257001e021400a825f001e005412c801b0bf217ec001826b002e069404f415982b2005c0268001077a17e42fd85e9058a0a3c2368539013f06bc04f428f897206bc29c829e84d709ac02686b513460ba449e83150a72057466440158036003c14e828f002a02ae00b80ab015a14dc2a284550be217a433e8c930d01005600d800f051e040414e85f10bd2005465d84550d010a3e0078003051e003c00d8305053b09ac08087d717f909ae3eb833a8037003c00d8257810a042e3a78da507322b5a00dc00f010a000c00d82fd04d6003c085829d04ae097c174c001077a17e42f4846d0a72268a12bc00f0d4e288490481ab04be)) (q (ReplayFast.packedGroup 6 0x4260008eb6820b0004243410180020a4207ec001021103ee000830281f300049da40f180024e6a074c00126f5039e00086f481bb000498e40bd8002446a05cc00109e502ae00091068153000430140a780021ae2052c60926f9027e059848281371fbc62840938e5a46dc3718a70811f4c1496b92e917d102168c38a0680ff454cab640638db616da02ec8f707ad015e31c858e80a719dc341403d830a4cba014c14105e1006e02180a4802b05542264001802a00a400083bd00a611a402b8825002a389400083bd137a11a422080290bf217a42ae855f1abe00f42728151125a023c70a801b0cf2026c0b7819080af00041de80150125014e00a80290002015c712805d14a234940298443104a386a02ec0151c4a00040148d5f007a139403f805d1a4a110c70d80ed003619e49c1948714ca003c4ce405d802a38940008d5f09ca01fc0a8803d081200a401b80e51596536404291b51a8a010c02e801b0cf24e0c6ec8191290e086c6408c5710c24bca02ec0150be217a433f825f1bf1015e00a80290556015c4748d5e80af005402e8d250002018c22180571c35018e00a800109ca029c51b405d8aba156c2e186ad005217c408a4053802a00a46698001077a156c6fc8bd3060e521c58a8c048053000400a8063088215742ad8029013e51ec7138da100a605540d38e15013613e427295eb1abe02a43eb805d14e902a600a80a7801e37e204dc0150002039c278867904363762031c029013600542ae855b0052027ca3d81a700021a9c359806309f21394af583c11abe27546514063800200542ae855b0052027ca3d8da1034e38541d6804902aa014c713840b006e039c33c8dd90436018c40287e7078e029c27492f30b420f8a053c029002a15742ad809f28f6069ca468cf909fe0a74532409b802a15742ad809f28f636840d38e15009205540298001006e1a9c359807f0b522cf427295eb09ee357c4588bc31b760c1c6fc4029805200547124029802a00041de8029012711a402bc0571c4d00a60148057003500a600a947b186a00a42ae855b0abe368470d805302aa021404d8105082e3b2c27487c92986372404983588137005404c80bd1b42055402986a70d66026c62084f7053a113204dc099017a005463280010ab631742218d250d7e33e408091b523ca313a03fc55b0aba2a6a02acbe30f3e2f9201ec55d0ab6170c00a80011c4a357c27280e68037389c00ac0150036019c9c191e2802b021401e801b003e005408e8054807b00f400d4055803601a4033806b00da17ec35a800f08fa0da401d403d99320b0c028804d0ab6157446388eb11ba23842d08bce802b047c00a403b8a4a22d200ac01b05860144026855b0aba3264a37899b002a2f3a00dc0ab0076021404d8085007a006c3d8805501e202ac49087490fae1ad4353833f052a152200dc08500aa006c05586a70bf61ad42ae856101e211f412d8dfd021624843eb8887067d015600d803d015617a4350805500fe029c39186792951029e03f809b8156288400d8dfc80ff0214055801b00fe096c04d407f8d6a0c5c5cb80fc80ab1ad4001850104b60c5a00dc0ab003600ee07587ae803702ac12c800f007a00041de855b0036037401d807f0e36015203fc259144200041de855b00ab52145e08a948077003c01e85f10bd202e4055801b04b2003c01e86a70d6a15742b0803b12421d3c12f82c102b20e3201dc5f10bd219ec61e80a680370214182803d0156096400780e90582338c03f825f177619e40d389fb0076006c29d84411b4a014c02a80a9093503a63a780f880ff003c01e85f10bd201fc05cc71b19e501fe055825f013500f605587c900fe44842ae855b015605942f486a101721c8c3e4807f0542170ca3780fb01e217a4350872328de03ec01480fd01d209d40ac949d04fe00f2074c6b504b603a418840fd8132156c2ae800314362a145438ae5151903a612d82c1032e46cc17280e881f70c144dc83d0817302ac3e4807f054215742ad8165001e4484a3783d08157021405c86a70156057c07d80ed03324e0c07e40fb821e03ec2f885e90cfe1d3a087c0b90156209407d80b9015617a42f8867d177205f4a42949d07f6068a07ec19f15a103ee055855b0aba3da46d885c881e350bc3bf8538815703c40558921037e365a078c5f10bd203ec08740ab81720494090892117a603c40908921017217ec2f480ab285e09c2078c001077a1a9c35986ad0ab61a84183895f00fa03f2055c0f10d4e17ec35a85e906de0de418380aa824b048405c8921024a065407886a70bf61ad42f480ab84e202ac19c412584621f1a090cb0701e3003c2ad855d0b861d3c078410f8cfa042c078c5f10bd219f4a1540b9810a047c2f485f101e2043c2f486a10e460c142f8855b0aba170c34081b9017203ea08fc4550a69043e0878cc70e361152087c5f10bd2043c078c67d01e1043e2f8855b0bd215742e18681037217c42f4855d0ab6170c34085fb10b208ac13840fb8aba156c58385c281f30a6ca1540f180020ef45678ad701cf156c2ae8b6301cd03a66d28dbf1b9a014c0aa81fc81cf156c2ae8c7281bb08b43e340b98d4e1ab40ce819913ed029e00083bd0ab62f04549409b80020ef42fc85e906cd00ee01d829519f5024e107820d1b9d01560298001006e0ef45b480290ec2) (q (ReplayFast.packedGroup 6 0xfe201ec08d08a612dc085806e804f001c1a080271ed206cc0384027806a3af474e8e69003611040188007041201e40a9803d03e2038423a84a520ae0b8c30b8337224a1024828401b8062001c03c808100923a7475e8f690036122425f401b9f76032c0a98167041201f403c808120ae021c00d80b1004e008c23a83a70ef21d9401981231e01006e7dd8e691a66006a013cfbb0162009c1f984e901a604a627a8f4481a7032c07b94810f260cf45e49044810f101c136404980fa01e402481c51f750126018824520ae53647348209035e3d14206856e806300c401acf691f7500c60438f73006a414c0038341041201e404081b701a639a491880311d7a04a482b84010ade01247a24129810201e4104800720a600d40438f7301a639a491880311ede3af2018c0d10062054c0a4812920ad0526200801a825312fc23a83a70c0a1de2069d05b01a602046ef82670a82415c2a9828a81a700d42994087810e064c7dd4087835606dc029c007068201c2024c1ad00e100d682d90530092001c10480351cd200c40298fbb03323d140a4808720ae034c20091af03261e4c7b980f70c0d021e00380531f7606647a2844120a6082403e845b20a20ffc1d681931ee603dc303878f0ff20f0cabd95eb02520b944a64053806a39a422090530092001c104807d02a60344029905708b641441ff84f101c23dcc9a7957a80a7414c024840101c24e4c7b9877500a6537c60040538352244201ac44120a60124003820908be118c82b9051080e00dc0438fbb02a6036401a80530eae400423a89110f7208ac10f92a32036160c13c81f8810f414c00381991e8a05240438053033a24ea043c19d122100d682983ad006e101c0248007041201f403c808102a6036416587570ff21ee4aa5905d044a406c0e3805308ea244495182790069014e0248407006e08243ab880109e2124427c9522806b08240f9400780fa01e404090370c9a08a4118901b200241740e38f691f76021c029821320ae001c82980350882416c231905113ce0eb41e287fd0fee1f0440081f507c209e423a92a3122100d682b823100a608a48008079010201f4326901b041201e49a48f73006a051c0a6827f1e8900d606c8035008e1d5c3ba8dd304d5001e81b8f691f76084c82b80d90462021c0298229200200d403c808100fa193480d8047041205543b08007051e539c82e900103b64142147d037045208c4043905b20ba0a3c2318c70851f40dc118808700a608a4800803500f2020403e864d2036011c7b48fbb0426415c06c820902aa1d84003949505ca000c2a994488427021c040828f0426416a147d037010e0204147938720b50a3e32093b080a74174207840b080a415c8289053120e51441d78052810f40dc7b48fbb0452400401a8079010201f4326901b008e08c482e8e69010e0a3c0d881ab03663d147b98ebd08220344104807901021d5c2b780e10eea415c22094df08ea12fa147cfbb028e0c8c7a240879ed23eec7348229200201e4040807d0c9a406c0e382092096021c75e828f035e3d12147c20900f2020403e864d046208a4800901b038e3da47dd8e692096021c75e80d120ba051ca5087931d2e0a060d48f72810f034480d808729761de43de93b284d3377c134835c84ff1f5c7804275804e0ed44cc4273810208241f983ab125109c6a3592711d7a24ec8f0426da9ce4142135d4d91d7909a682d8267823a4e1c109861903b1098e5208cfd17ea098c0c188a10fd62fea131c37f233a46448cb8639180e2f648cc8acc808731ec5ea401b810e010c06880310036512212ed2ef19c9096e244878484af05541a483a2829f2acc048c091171a2974081812a81330b543db409184b6319c12b814f18c202643a680910b5a319462e861b04cd095e0a78c6104ae2ce404c825b18ce1d3439c91cb18c9053e131825d0d7a0262048c0990db61af439583530e1202440a78abb0e16321431b8c5f07da304a131cc6504ae2ce40ee826918ce098c00e426984ae2ce452e828b02c2152c62783dd1825099e12b8b3903ba1c8c131c00f14b9095e172825684bb0244386888f18da319c12dc54d0515095e0018a5c84ab0b9400141758d7a168a09bc749001e423a08acb3d17e1025631e920310c619f202fc74d239500460018005033e064c0ce819904920044381854710a218fc2a6854f025604dc02f82c7224205640af817480bf214429b863f0e0602540ee8c7d20861cdc08a80f900bd00467b48db1012a1864113928f00ea058c9c184af01da09cc1368d03031a17fc0f494c30e92242c0089364844f30bc1134249861200120bac0050326035429b845502e9089e65089ba8423000c14582d32bb5083621586c08417018c53c86df155507f61208cb48157186405541fb8822209a0fbc6d10dde09da0f3c3191a6d060e0b08002800300040c141d980020c820eac00106c100160008004839300041b241bf800209220dcc0010a59069e0009618834700041b641978002098a0cac0010cd906460008996831700044ed4189800226aa0c2c0012ab105fe000897a82df000439e41698002106a0b2c0010551058600086d482b3000436c415180021efa09fc0010d3d04f6000830e827700043d5413980021dc2092c001202d04860009556823f00049d6410f800254a2085c00128c9) (ReplayFast.packedGroup 6 0x12c026806b00da131400480e9122a04c424591d9023e088c2a182c91416031469940f58176009c04b80e913b903c6316823681d3034c39f874a817703849b28027003e047405d40e18006009a069c249004d02ee04b8d42816f013c02686eb072a351a020c6eb07120b6c8fa4027816e009c1c388b6804f02dc013839511f5009e47580bb016e0dec01388f30e0222ac03480410096013403586db01a60d04192835102720b940ee84c901c2281c31c823507e228bc61c93250e5e228434683a1110245cc12b86f709c20acc15a84112bda048429088db0eae233c76a8e8d223a0ab2070c391016d034e05b80d3072222ba069c6db017601a401082331166048c4dd40bb816e009c47980bb116e0e541c888fb140e23ac36d823306ee22ca05dc387016f02ec010801f11d6235c1848cc50302150405b40bb80d2019c0e28cc502ce05ec46788eb017623ec36d80d3098622ea069c04f0376152c5038bab118d02ee2a688d7016f13fc4634027817602dc472870901a6281c3a3802681a7034c0b380e1116e05ec46780b711ca182402781bb11761b2c46040e181761f7447d40d3817623ec05b88e50c561824027804b009a54cc45b837f06b622bc1c894ed054a0d0443c40b781a622ec07080b681a702ec47d80d311c246dc45087d30a8a22e440a88ce816f231c05b88d681c302ec47d854118f6233a069c051009e18f469740bb91ae153446380b789fe23aa013c65300ce01ac13c82b7004d02c631693c0811b10ac34686992265021e26994fc8103077432a80a680fb1894054824107b501c60de9195277101beaf58cea80a718b421184a3090501260018a22808f055c7ed403fa31e4b6c5b08224806b1834a59403185a20462013c2c9000d008e0239262802b047413380232949001e00a8ebd0502005475e805320ae038c0038fbb006239a4068802723da00d47a28147008a03dc0ad8441048a414c20193610f2606cc24786331926417401f80492001014e018802723da00d47a280151d7a001c7dd80711ee6139c21284e909d651ac8294031800e3eec02990570aa600c2029c01500a63af2018c06f002a3af4a6c80071f7600d47a280711ee61094018905680e3005460040278f1e001c7dd80351e8a005475e80270501014e046811d20b500d600a81af1d79005601a8f730356001c7dd8633006a3dcc003905b002a415c0d581a51e8a14940298071297e3c0409a957b08b614ca00ac0071f76014c0658553081a0054037c4e90515016e274812a806b00d4029c00f208900d60038fbb00de3d140a380cb00b6070c01a805300fa40dc17e904480fb00d4172806f1e8a03dc00380531f76032c1a0802721661e4c1839001121e0cf428687d480b701bc7a2800700b63eea01ac0071f7601f40378f45000600d40a380cb072a009c3b9878f08ea1e642a885150fe100d6001800700de3d1407b8fbb028e01f41bd8053006a022c06584e90a9a2f148f78f41280a1e3c3cc8171010e03fc215863b000e3eec040880d238e45cc86a80bb244652d45a04087824e014a040c27b0aa6461203ec05302ce02cc00383d880a7014c7a2806f806a06c4003904b00e20a1c193901a80b71e9c3c6802680a73c0407a80071f7605340b38a4b006a022c06580530ef21e6c05b817102e6016c3c78783272221ec08b405b800e009c7dd4053800e3eec3c88026806b001c7dd85bb0ef21e4401a80271e89012613293471cd100d601a800700920c9c0384049865e00d6059803507220a9201ad01b000e3eec2dd87790f7a16fc8008a0702ce001c7dd800313ae0c1c8224027828e3a5a00dc003140d001e0cc8f45033a064c7b9819f2096006c003901b1d7a0a1c274814b09d63a5c82987950f261f043bd938100b624ec0fc90570b024cda003c027000e006c27481991e8a064c7b980f7033a052c2759053040a04b41fc87930ef600d2013c00704f2006c0cc8f4503263dcc07b819d1d7a052c2759053082a415c49d9502800f064c7b981991e8a03dc0a59311003613a40cc8f4509d6414c0a581931ee6067475e80071bbe1dec01a8db101ee067c013820706aa04b43c7879907e615441db85151216000c3f840359d7a11d424483a71276415a013c02d04060fda00dc1931ee6067475e808b03323d1407b819f209604cc3c9877b0036415c49d8dd329764e0405b9053203609e423a8027006a0f4c0c98f7303323d1407b81330f261dec0ce8ebd0036415c6e990531276067c825808b2976406c9c08279004e13bc2a68513016e129c6ef905d0d065284800882b0206242c55f8003154d00d620b83e920ba20aca509000804f064c7b981991e8a03dc099878f0036415c289819d1d7a1e4c3bd808b127602dc2508475033e412ca5d901b1ba6414c3fc82711b6241446ef83f307f20eac1db859500ca0644669957a8037064c7b981991e8a03dc099878f0f0603b40b381c5270636c4412903704d23c0408993f320b655ec800845b121a3bb466086410c3219f2003c07900fa0714029800703563dca003c035004e006c003803188be416a003c0070aa6415a003c0071d7a00c414585410092416c4f18002809313a406591ef0251001e00381b7004e006c01883411bbe01bc02492a30932062c859406f88b2416a024c0c30062001c1a080811bbe03a40788649192a)))) (q (q (ReplayFast.packedGroup 6 0xa60218bed00e22b141c0801d00524abc5f4402980aa2dbc0148beb06ea08fc311804317da01c45628381003a02345f192dd17d10236454875d00aa2dbc0218bed00e22b141c0801d056e1fbc5928bc717d101c60148beb00aa2dbc26080bc80ab010c0474029817a010c5f6802916de28dc081804317da00a45b7801d17ba10f401a8099158a0adc1c080710515007600e80438122153467f8bdc803b00740468ac517da02545f286350dc20e045f5914b11421d640218b2500522dbc3f78054812b02f45f68be900522dbc5f38615120a024427f80010229023605e809516de02342a3808e812b0264046c08d012a0bfc5f64095811a034c5ee803517ce037404a8bea81bb18542998904811b2dbc046808f80522fb2046cbe7011a1b4c5f5408d803a2f940698bdd0dca2f7401a84cf17d2023c35e857d011a153c5ea40d382062dbc01480dc803b007405e4043a5562faa00ecbe700862fac00e8bed00522dbc51b8373002100760218beb03ba00740078a3680872fa4069804301bb15345f640438dda07740148b6f05aa04fc01a8043073e466456240d381a603745f680292b9a2dba06ec54701a72f745f486bd03ba00d404a8bed0dce09dc5f1860d0a9e1a145ea4095910a2fa2014c10b0052167406e8be526d202545628beb06b6182430680d281bb042c0148be90b421694069cbe301ee2f9a04acbe906fe1c0408580290b3a1b6c3779369158a08d431c82332bae0fc459288a51142242c3e190d5146e03740b68be3006a16b426e84db17ce188c04a921d26ca034c293819482172fa436d837f11464c3c0858ac480532fa436d881f176a2c9408b80f717c6044c5f5860d00520d6c562411397d2207c36d837f176a2c9408b80f717c610a41a081130dde0b4c09c84c90c2a1c040ee8be90db60ddc188809103c22cf40258cbf03b200d45828bd4822f2fa4395811682272fa436d881f176a2c943958113022f2f9c39c805f17d5044e5f4881f0db603dc5f18429068221545f286310b0e07b45da8b2505a6576c089410b97d21b6c1bf88a32322452c5f2863707da2f52014cbe901ee2f8c35f86db103e255c4a9865302162c941698029103a2f92014cbe901ee2f8c35f86db103e1bdc1a0885512ae254c329810b164a1a6c0f6802902272fa407b8be30d7e1b6c37b8341167a084451b410b8d7e1b6c1bf82cd068a11dc119876b021a05543f4888103ae0e845da80d70b620af207bc37f0216228408980f717d5044e1bf85df23222f9437782770d7607745928be9059a1b6c1e6410b8eb2042c0478bea821702f40fb8be506fe464445090d501b903de0fb919117c9037651b872b01ba017a07ac74d25bd037638080f5006a561c06e40f58122058459e40dda5962b1205ec003146d028621384ab0889025e151809680fb0504ac24035806a003c52d4035806a2e2c03e80a118b216e462884e126ca188c35d8b3718ae0b341a2811718b60dfc36d853d145e043462a8ae103a60b0495a40a198ae048461f87090216153462d407d98ae01f40898c5a813f027c1c9407d80fa2b8401a80f501222e2c1bf857b0142320c99040a1806a2e2c1bf80a111521d742a98477166e4c2401440a18db603d48a5407d812200d45c5837d022e316c31c86db0ffe452c62c88a121aa52d4254874d14b600d45c5811718b618e41be86db2296228486a94b5166e07743ff8c590eb203dc39188a90eba1c040de853309fe30e41d280a1187e0d04158865f0de226ec9478191017a008403e4035806a296a04dc18d018a20c2020c63f015500d6001812315c2315c0208c5b0db60fc4450875901ba316401a809a81bb315c0208c5b02462b8431c800303ba049c38387ef2522472c3118c510ada532c0f08c55012213fc0508c3f01ba197c092804a8083315c00182d503ba049c0908c3f0dd2010443a412794b60dc4001412394b65504001412189d215ea08ec6bd24da214c3ac8cec822f315c089c54d0af50436166837f06ae484a050c6db07e222a43ae88a10f420e040de8c39074a0d0415889bb021a063c99080a1093e340a085c72b14b614d409b40f78c2a184c30b8c5918a22b4c5ef40f58c6218dc62983ed182103a62ce9369140d038631c8c42816b1cb4453875b094e15540aa88a121aa229442f880f059a22440e093450bc608e4058949b0e6a11fc05a82b9162502060aa92f280130024040407d801201f2069c00903f90316004830a80b3002402c40bb801253fa05bc009141d025e004817e810700240b7406d80120542035c009027501a6004878880cf002432a4051801212ba026c0090ea1012e004871e80830024389403b80121b32017c0090d89009e004843480430024335401f801200ba006c08300130c2401d81ab0042009c00f812b00120144025804d012e245469b89df0aa6097c49d800c807701040108027003e04ac004806900ce01ac0368cc500762a8a020c0272a76000a010c0c5004e02dc001401f8612008400f804b009a02ec069853f008206042a440418082034e05d80c581a61d3205dc027001e0c24081802700d2019c035806d012e34dc2a088b480130024069806900ce01b426280bb038a01a4033804b009a01ac03681b50a8a22d205dc009226a0382027c1e7211d00260d58309003e009c07a811d01760e1c0698067009e) (ReplayFast.packedGroup 6 0x25c2ce85a50b5a46b454894b3112e203c04740978c5a1af430493f880ff18b435e860900fe4fe42d2859d085618b435e8097141203a49b588970f76203c158809e812f18b435e82b70f75023e215918529e501fe3048653144a4dac44b809712e1018e05e808f017618b4059860b00fe2ab45548073114a217c32c947f140e16742d2806280ff02ec059807f014e01cc45288a110be1d6421c80a524ea167452f91ad016a2852053c07f014e299203fc08f14d2023c32980bb0c5a02cc305927500fe225c04bc0970dad029e053927480ff182c03f9274811f02e405e8aa9017202ec0608547006a217404740c1a4ea223c8cf922301f902e605e80bb016657ac53386bd0c5a182c31492510172298205ec0b30882194c06080d301ea12f40a784ff0a0e296405e908881eb034c0a78a6509f203d207ec5471501034e06080bb0c5a182c0698aab029e299407e8a95143a201c404880b217a2104439919d13d20e7405840fd829e299427c8a750882300c2dc40d38182194c28f814f0176034c2838a5e81a7141c9fb8a690ace21aa060c0b30882194c06087170e3a12f485340c18216034c38d80bb0166110432984bd029e03f455586fb1c3e0302085c0d30e3602ec05984410ca612f40a78e231c3e042caf58a69018301cc06088a48217110407ec0bd00dd034e06980f78a9a01ba069c6530e9a034a07ac54d14e903a69b48a1e81bb1b6c3618345059a11dc0b5884d12de0bb2069c6230e410306211862d0c162024407885f10ca112c919827d016102f629f85328177294caf58a448173225c04bc85f012d02d6053936a8167110447140a7911e42f403940a194aa1a5c54f407380e60b6c3158b1913fa1cb4503837b0342191a039c62b00de01cc1bf919c812f1964af880e880e7025c1bd8381140e08ec03980698c920814856807d055e0fbc0608068812f4abc518407393fa01c68db8cf480db040c5184063a6d22a7a02ec90b26d242b403e83ed076e511a029c74f13d5007e03188a10eb2229400f8a0700a629dc304805c803f007c51583871606007c515838700c622843ac8a7726d644d450b401f9186231400f828914ed007e03188a510be18ac39582b7271e007a031c063234d014e3958053003f007c08a405390be18ac305823b2b96188c42f84ab0c16203c40482790c5629c45df8a6f0da202845358545148e108c02980a3089101769db8a5880b30b0411d88108087000c017ca8b005d00f627c8a78805f000c53440298122000a010ca19068a2a0200fc6530c4600bc00f852f08621d3415d401f805e110401480d3017a053c00f8b030ca6017c38085510de205040108db116ba06741e486950b3e0ce42b181ed0d6e0b7c16e81bf049609ec3a98b8314fa293c67a8599094e488c4b34021888200a42a881410de200bc0a7801f0ca6017c3118701036a008405780ad254608ec0218071016a099412f94bd00963224053806d007a0c741f394112756194c89282750b8e1c6c4e78047073a001a021c1410de2167c19c8563012d008600f8441005200bc2a88141036a1bc406980bd029e194c02e80210b3e0ce40f682bf0d6e092c6448a4f096e010a010c05d003e1104014802f0aa205040da86f1029e194c02f86230e0201c405a80591912029c2e684b7224a0b7c010846c80b3050437886b7067e0afc0e5951b0182016202ec01f088200a40178551028206d405986f101a602f40a78b030ca6017c31586230e02017403880b500e613dc85686b7140e0cfc1c081ed13fa229445087c322e60a3411a80dc80e7053c3118701096e13bc05c83ef0b9a0b7c03480bb01821c6c5038381008d01760a086f10b3e0ce410186b705be3224010875304824442017c01f1606110401486230e02064c01780730aa206940d486f101ea167c02e83390ac602b409286b704f6164c1ea40f58de213a400f8b03088200a406980bd029e194c02f870121fa01c405a80fd2ac6194c3a6933b1c021314023838106fe234c2538a26816b1c5c38e84b126760b8c5514071888200a406980bd029e007c581865300be188c07a8a01053212c438a933b06fe0b8c0234043894e251a017c541017a01ba00fc65300be000c32984410052017c31180430a5e10c45008391036606ac1e490e3005e137426d85f70ca2007c9c6826503c611c4a5185a68087110401480d30ca6017c8b6837b029e27f4450917321aa037403880430722281a038c62b01ee22f450a8a4500e202d4348911c81ef133491185171426178c44840f58ca603d206eca2d144e488c51440d3817a2af201fd5eb14d100a63808029023e00fc05e80dd22da034a06ec65300bd02f632980bc80df0a2c0378ce0807f45b401f802880e301c450a4043943221c4516403f8e02047c329874d2396000c503814f0702010c01f80dd11424354af580f6807f188c3809105023e281c8e5865300860adc003824f298e4a5c85c803f00dd03de02494b51461037695791911539034e5088a33155657cc51240298ca61d348e58029000657ac52040bd8e9a472c00140998a664d940014095809602463788190811f153452c408d801e142a021c0430db6194c395874d0c562eb445187d1103e000c50a8bb50b3a16b452f86d122924bb40e985d31451010e329872b0e9a472c021407190e228a2021c00314c9)) (q (ReplayFast.packedGroup 6 0x263789365003a009438083770012012c0c84025886614ca004c02d004a002200fc2d70345007600f8003005e0074395805e803f011401e814f005e150400f4045808a000c0b0802f009a0dfc022800303ba053c0de803d003a1cac2a28c21232e229c3ad89e9072e0452026c045000600f400e804d2b9a2e8a026c183008b00f400e854114e500f601e801d005e1cac3a685452396000c022804314a500f600e802f0e561d348e58003008a010c53286ff099600f200ec0552bd60154017872b009a150400e814f0a8a4d94297807100de13e461186370942023a02ac02f009a077400e837f029e01f48cb88a70eb6020453281bd13d2023402a4081803a00bc1bf814f00fa465c453875b009a07742a0806f09fe06f44f4808d022901f62a0814f0a8a3452026c0030a8201ba01ec04d146100762a0806f00060774046814f0006151401e801d010213e45be401d807a01f4453875b0006053c0de865313d2058408a84f9003901f6380802f000646dc58c807c810305845bf403dab9a000a017c14f0102151c534802f02c200f2017c0810a8e00ba026c043009902062a3800302c23362038c2631819010e172800301ee0b940018043010a040caf580710062281c1c28a2880e30b94001814f00861b6c040808500e2228c40f850d176a57ac3e888a510ae228408180870c62583c2d58a2908ee070406e4087868a1b6c3618a7d11be2e0c67a82cd08ee043443b82ed0382085c043407182061b6c1f88a07006201c497a408585ca000c037404385ca010a040c14f05ca000c2a08ce880d3488c034407d83fe008c5c1407b8a9601ba03cc7b308be1342039c2a50402281a018c03100fa42b4121824705be1d4a034c609085618b45c084a7016255a4241847f0aaa086c06684050101019e51c8a43146a083451f406580060112030c745002901763a4801480b74c64039404f8e121d2c1bc8014809b57ac50a40498dd60212022ca152bd6012201bc07b00f203b4075814280670e54aa84031872201a2011c2d300b9006636d838306be4c3a004c0670012068c0254013839a004a00ac015003200dc7e84019802a031c6ff819d1d8e033c06480cd211639dc8228023003236c40e7401980320592011c66702b200662298196802b00cc831814f006213e4011923f00ca3b1c00c8f4d002a3c4c0798c2f000e064c0cf81331f0641fc3c9808b05062812019c01500624a140a784f90046422c20680191e9a3c4c079803306820294129403180323d3400a8f1301e60514044805a804700647a680151e26027c011804f0269008e0a78061013e00c4843841500323d3400a8f1301e605140228dff01da0cb425f86170882008c27484fd24e20fcc99b849321060eac31e827312520f0c054800d0fce058c3c5906302360864912824d2089008e04f80191e9a0054789892b0062421c20a8193004500c603080191e9a005478980f3028a011420184eb013e013405380ed012e420c01880b3088209540c340b3802212f2018c0191e9a13ac20180151e2603cc0a28511273e00c422085b319264242053c0151e2600647a6804f1255027e24f80151e264a14272908f08b602d4477406180ca3b1c00c8f4d002a3c4c23a806109122e7c8434061829e0054789801900c23d3204bc419014d018627e850500c224aa032c14f00ca421c04b809e814f082405281630019025e00c8f4d09d6038c247819d002a3c4c00c8f4d009e423c495928508b60a4a032c14f002a3c4c00c8f4d092e025c032819d247e038c20a84bf211e116c942892a80cb025c24b80191e9a005478980f3028a13a427c946b210604643c387fb013e038c20a81eb097e0eac2208064812f025c04fc19d247d025e0d484150045018600c8f4d002a3c4c079814500c210342048411012e422c8419091009e0314831812f0f2a1e3c3ec8783013e48945bb85090695027e9bf845b211d022600c8f4d002a1e04789405b8232095408d404d806604448d780030f0e0d1a011cf83002a3c4c6ff8023211d005600a804d104a422a026c04d002a016c7c18089018e037c0728ec71cee027c23a847b210e49c484180a70f1e47b49e640a780b63e0c00c8f4d02963a5a04fc01912263d32044c8e90029013600a8dff273a03fc0488cd2802b027c7c1804d1fa200647a68dff211e053c91f80151cee0224274806e81132f143c791ed028e02240ad932b08821454299409f83de06ac694404d809a016e3b681dd020e423a026cdff1f06122c847804d002b32ec8e58014809b3f4400c8f4d211648fc02d8424806f03440538e768047099c4fa401983323f4405e80b9247e423c05980bb034a0c8c7c1907f035e05740aa8ec7073a411400c804d2106424401b80c127021de4011809e81830a1c04f40b99fa202e40aa81b1034a06bc83f8f831d8e0bd41439025064e137a052d063042a029480540bd819606bc76340bb836234a205cc7d7034a34da05ad0b90a7502ce20484110806025c8419091210e116c209848904b610744d684bc814f37fc06c80d70196422c8228ec729b218942298251020a040495140a5a0c637fc1078219043a409482290910aea05a204fc3272049025e2018409210e0ebc8414019845a10640778018811f06f41bf932080ff18b435e860900fe023c9fc859d0b5a2a62047c62d0c12) (q (ReplayFast.packedGroup 6 0x2294450885722e61d64045819b0e1a1754a068a4914fa0e0430f402f8c4e082c01c80270e5a22843ac936b00e20e0415b8345002d009e55584fb14d1007e01481ed047e45640bb8167226e54ec00183870206578c03294bd040a009c00f80310c4e00bc01c804701262aac0228a57023a2a82023c8a51142215c3ac936b011500e6036805f083e29e2018c1a92591007e00f829700c6020c0238114804f05dc8a2864f004e09840e4402985b608fc0e8953b00060e1c8ac81032bc644dc0d281a90f6a0cd434e86ef1c0200a4009803100e64e6412f8941050900a60bb823f0e0e00a401c855080931bac04040078ca6001a00cc05b003101060208018808f194c03340018ca6000201bc0370031010e05580188023004400c4005800a006201fc95d003100f63298086807301ac00c40318ca64992017c643003100b63208018805718f400c40298c320062012c6170031007e1608018803b1a0400c401ba26a006a003d591000e01f40078048800f01f411f91590dd60e3c13c864b00a6053cacf81a50352064c00e803f008e0a0c00392ff236625d200ec27900ee4ddc1a8826e803308842a682210032007c63f4019803a0094363802d005200640158ccc803300940a7801d06a61b1c28c8018805300bc0a7802d0a9a00a2017c025029e4b5c447919f0a9e133488e84f90a9a3082016c547003a00b40a78057004a00741a98161009d00b60bc8024805731d4387401d8056151c00e402b803a0094363802b175e153c3878b852c22223a015c01d005e059c02e401d805e059c01286c70e1e223c8cf90bd003a54cc0a780250d8e2ebc5e684cd223a502401c8b851746466402a401d804a1b1c387888f217a01e400a802f02ce00f45e68055236e1d541c8820507da00c4324945d005600b400e403d804a1b1c387888f217a4c5c030402f804a1b1c017803d00861c3c44790bd00c315142a0806116322bcc9268ad880c3053c02bc4f9195d01560ff8b191799010e2a3802e807b00bc01286c70a8e1c3c44790bd2b7e2f348db875507da00c45c2924d174500be01286c72ba62ebc0a78103005313e4645401f80ae0094081801e804b010c081802f00c200f41bf817d0db61cc445090d522e600a4012887d00a901862a680428053010c26a87050052015202ec07d25c1010e0448042807f00fc756405b8136171201cc06100722284425405980c230da02bc72b001e017201fc5531d9900d627f80708047053c00f80710a0e015a00fc14f0033006400f808d140d007e07b801905322aac01c8a81010200d40118391003d00d601f8547006900fe01a865300de013a01ac0590ca603dc14c8079002a182402d93b911ea23e401a8897111e2264144880f10be467c3ad806914ae129c01f4069940e047c32780c31a92028c695825f07224b2202cc0f70c12016c521807b00c500fe03f8068804700640be401f8c3208ec0d393c51a72043c05f401981ee00645038391053203dc00f837f1579007e07b808100b20a6402e801f0032281c7048023007e02540ba808f00f6024204acaa7007229fa02cc0f7012900fe011805903d22db200cc299003200fa04ac05d003e01be0b0806e811b0a6407b8aab011a223c96b8a64811f023c550409191ea011447c8a3301e2295a047c6db1a9901b60368a74811b08d41c186390e5d01b6036854f1846000c0738547099232349ff808c80db01b46598003011e2e94046888f233e42f456d91b701c232346538af50e0a008a047c00300da023c450875924521fbc651408f8e0e32cc8db8ca71632008c57a408d80da4b5c6244061a2e61d6434540598c86186411d8d3903aa016201ac0352bd63342000c00100c1014e000805280bb000402e408b80020282044c00104b9021e00082e6810b0004476408180021d2203ec0010e9d01e6000874a80e30004554406d800232c202fc00114ed015e0008a6680ab0004552404d800223c2025c0010a6901160008aac80870004656403d8002341a017c001179500960008cca803f00041bc401d8e0a08ec21d8189054d004e00089b480130b74ad24001800201bc004801d01310026004800f00120094001802f00be50dc7b48db10002007c00e87010aa206740cc819f007a10b42598641021212742e480130b1a351a01ec001003a154411383ea805f0024012801f0006472c3a181dd1b621c0437580f90a9e26ec5ae82d301ce4e0c617813d076602bc4c6873b037100960a7800900020074012804300ca13fcaf5857b037a45b45c4816d18c63d7c66c855901cd009600480032a76002400191cb03ba053c00081bd003a188c380800500be05f439b873b0a9e061406d84a705d6009403b80fa803f0024001936506ee472c8d690d30cea017c9b2837703ba188c380927f235a07a42e890d3079608bca7d823b04824bfc37380fb016d00260378001803a00040018065008600242a6854b15562a045188a530b32007a004c2db0011009603c8b0c80131534000801d00060194021800915020004032804300062aac000800300ca010c03680430e020b3402b8599140e047c529801fa4462992004c00100ca010c001814f003a2a045558a4114ca1a1c1bd837f2c0228c2000c6230e02002400080a9048208f404a4001a3960ddc9b2870100020244378801f009602b44c586652931) (ReplayFast.packedGroup 4 0x1c0078009000a000c169800106260d3c18b82291b62014401d80090032005c0c9804b01a90006000800980260052000c0050012000401280108003002c00080028013057c412800b0fae0022005c15f1b623da40289121013900260018009000300cc00040098006002c6d88f69001a037c8908051003600240f28049006d006e001801b072a02044c5801c8037445403a8049007d001e0038022802f151c0404007aa7608fc00180652bc6040c8ac8167002e001c0a780410842006c036805f14d61b0c177401b806a066c27f8a81246a503200bd53b000608fc89b801b04b2578c081915902ce005c50391450aa1005ea9d80030416019401680270c72005c2ea801f03364a2200fc6390e5a22a43ae88a3103e0214038804d070213fc1a281df113a095c01784e2803754ec0018103041608fc8ac8167070e578c032802903da007c00d802b005a008431780270e5a005c45084210eb245049b5803d00e10086a9d80430842009c00bc6390e5a228c45088a9103e45cc3ae940d150223244668021070213fc0ef889d04ae005c017c5032b9d00b6036805f14f229ac1c080590d860d140ef86390bb6138c25a80d703f500ae1058627005e00b4015803100be29e45358c7b148d00c60188a8314ae1a2455040318e5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36714 : (runProg 6 (evenMask 217) (s36714,get4 s36714 0) p36714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7511 u64 64),(R u1 Z4 1)⟩,⟨(R u91 Z954 91),(R Z4727 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),(R Z5692 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R Z6586 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3858,(R (R Z7744 u30 30) u46 46),(R u68 Z173 68)⟩,⟨Z1135,(R (R Z4880 u78 78) u124 124),Z1135,Z1135⟩,⟨Z2000,(R (R Z5786 u106 106) u124 124),Z2000,Z2000⟩,⟨Z2909,(R Z6865 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z424 65),Z4206,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R Z5289 u124 124),Z1328,Z1328⟩,⟨(R u44 Z2249 44),(R Z5867 u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4566 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1562 32),(R Z5535 u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2613,Z6250,Z2613,Z2613⟩,⟨Z3412,(R Z7360 u30 30),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7588 u30 30),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4795 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z5721,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z6670 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z228,Z3882,(R Z7822 u64 64),Z228⟩,⟨Z1172,(R Z4897 u78 78),Z1172,Z1172⟩,⟨Z2032,Z5803,Z2032,Z2032⟩,⟨(R u121 Z2932 121),(R Z6931 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4274 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1372 91),Z5331,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2322 111),Z6002,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3205,(R Z7154 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z742 79),(R Z4610 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5554,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2668,(R Z6334 u46 46),Z2668,Z2668⟩,⟨Z3452,(R Z7410 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R Z7648 u30 30) u46 46),Z88⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4846 u78 78) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1924,(R (R Z5754 u106 106) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2835 117),(R Z6744 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4012 u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u86 Z1212 86),(R Z5232 u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2079,Z5823,Z2079,Z2079⟩,⟨(R u57 Z2949 57),(R Z6991 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4390,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1394,(R Z5381 u106 106),Z1394,Z1394⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6077,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3259,Z7202,Z3259,Z3259⟩⟩,⟨⟨(R u32 Z778 32),(R Z4653 u112 112),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1729,Z5576,Z1729,Z1729⟩,⟨Z2704,Z6406,Z2704,Z2704⟩,⟨Z3505,(R Z7440 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R (R Z7693 u30 30) u46 46),(R u4 Z157 4)⟩,⟨(R u86 Z1117 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1966,(R (R Z5770 u106 106) u112 112),Z1966,Z1966⟩,⟨Z2892,(R Z6808 u30 30),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z366 68),(R Z4032 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5269 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2140 44),(R Z5846 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z3010 57),(R Z7067 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4506,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R Z5402 u112 112),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6162,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7299,Z3351,Z3351⟩⟩,⟨⟨(R u86 Z895 86),Z4690,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1788,(R (R Z5665 u106 106) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z6494 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,(R Z7467 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7522 u30 30),(R u1 Z12 1)⟩,⟨Z970,(R Z4775 u78 78),Z970,Z970⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5704,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u53 Z2755 53),(R Z6600 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3862,(R (R Z7755 u30 30) u46 46),(R u1 Z180 1)⟩,⟨Z1151,(R (R Z4885 u78 78) u112 112),Z1151,Z1151⟩,⟨(R u111 Z2008 111),Z5791,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2916 57),(R Z6883 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4222,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1332,(R Z5296 u112 112),Z1332,Z1332⟩,⟨(R u44 Z2256 44),(R Z5872 u124 124),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3158,(R Z7127 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z663,(R Z4575 u106 106),Z663,Z663⟩,⟨(R u91 Z1592 91),(R Z5542 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R Z6278 u46 46),Z2639,Z2639⟩,⟨Z3418,(R Z7373 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7606,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1881 53),(R Z5729 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2807 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u22 22),Z3886,(R Z7842 u64 64),(R Z254 u22 22)⟩,⟨Z1178,(R (R Z4901 u78 78) u124 124),Z1178,Z1178⟩,⟨Z2040,Z5810,Z2040,Z2040⟩,⟨(R u121 Z2937 121),(R Z6942 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4286 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1376 91),(R Z5356 u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u111 Z2332 111),(R Z6026 u64 64),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3209,(R (R Z7169 u46 46) u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4621 u112 112),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5558,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2674,Z6350,Z2674,Z2674⟩,⟨Z3470,Z7417,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3776,(R Z7656 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4851 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,(R (R Z5758 u106 106) u124 124),Z1947,Z1947⟩,⟨(R u117 Z2845 117),Z6755,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4017 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),Z5250,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2083,(R Z5832 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2953 57),Z7003,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4406,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1413 32),Z5386,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u111 Z2444 111),(R Z6100 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7251 u30 30),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4658 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5581 u124 124),Z1738,Z1738⟩,⟨(R Z2716 u124 124),(R Z6434 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3547,(R Z7446 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R Z7704 u64 64),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),(R (R Z4867 u78 78) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1971,(R Z5774 u106 106),Z1971,Z1971⟩,⟨Z2896,(R Z6828 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4039 u78 78) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R Z5275 u106 106),Z1302,Z1302⟩,⟨Z2189,(R (R Z5850 u112 112) u124 124),Z2189,Z2189⟩,⟨(R u121 Z3037 121),(R Z7078 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z605,(R Z4526 u112 112),Z605,Z605⟩,⟨Z1495,(R Z5412 u124 124),Z1495,Z1495⟩,⟨Z2582,Z6178,Z2582,Z2582⟩,⟨Z3357,Z7326,Z3357,Z3357⟩⟩,⟨⟨(R u86 Z908 86),Z4695,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1799,(R (R Z5669 u106 106) u124 124),Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R Z6518 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3614,(R Z7473 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3686,(R Z7562 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z4783 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5709 u106 106),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u53 Z2761 53),(R Z6626 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3874,(R (R Z7768 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1158,(R Z4889 u78 78),Z1158,Z1158⟩,⟨Z2013,Z5795,Z2013,Z2013⟩,⟨(R u57 Z2921 57),(R Z6897 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z450,(R Z4241 u124 124),Z450,Z450⟩,⟨Z1336,Z5303,Z1336,Z1336⟩,⟨(R u44 Z2266 44),Z5966,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7135 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4589,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5546 u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2649,Z6298,Z2649,Z2649⟩,⟨Z3425,(R (R Z7394 u46 46) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,Z7637,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R Z5737 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),(R Z6721 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3986 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1182,Z5199,Z1182,Z1182⟩,⟨Z2056,(R Z5814 u124 124),Z2056,Z2056⟩,⟨(R u121 Z2941 121),Z6947,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4302 u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1385 91),(R Z5366 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6038,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7188,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4626,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u65 Z1692 65),(R Z5563 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z6370,Z2680,Z2680⟩,⟨Z3489,Z7425,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3784,(R Z7666 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4855 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1952,(R Z5762 u106 106),Z1952,Z1952⟩,⟨Z2857,(R Z6775 u46 46),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4021 u78 78) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1254 57),(R Z5258 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),(R Z5836 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),Z4470,(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5390 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u111 Z2448 111) u112 112),Z6114,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3317,(R Z7264 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z859,(R (R Z4664 u112 112) u124 124),Z859,Z859⟩,⟨Z1761,(R Z5585 u124 124),Z1761,Z1761⟩,⟨(R u53 Z2722 53),(R Z6454 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,(R (R Z7452 u30 30) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3830,(R Z7719 u46 46),(R u68 Z165 68)⟩,⟨(R u86 Z1125 86),(R Z4871 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1975,(R Z5778 u106 106),Z1975,Z1975⟩,⟨Z2901,(R Z6842 u30 30),Z2901,Z2901⟩⟩,⟨⟨Z387,(R Z4043 u78 78),Z387,Z387⟩,⟨(R Z1314 u30 30),Z5280,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u111 Z2228 111),Z5856,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7091 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4546,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u86 Z1531 86),Z5523,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2601,Z6206,Z2601,Z2601⟩,⟨Z3376,(R Z7339 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z930,Z4706,Z930,Z930⟩,⟨Z1808,(R Z5673 u112 112),Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z6534 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3618,(R (R Z7485 u46 46) u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z7576,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z4791 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5715 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6650 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3878,(R Z7796 u64 64),(R u65 Z214 65)⟩,⟨Z1163,(R Z4893 u78 78),Z1163,Z1163⟩,⟨Z2022,(R (R Z5799 u112 112) u124 124),Z2022,Z2022⟩,⟨(R u57 Z2928 57),Z6910,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z462,Z4250,Z462,Z462⟩,⟨Z1340,(R Z5310 u124 124),Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u47 47),Z5982,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3198,(R Z7144 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4595 u112 112),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u32 Z1611 32),(R Z5550 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2661,Z6314,Z2661,Z2661⟩,⟨Z3443,(R Z7401 u30 30),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R Z7643 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4841 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),Z5749,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z6733,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R Z4004 u78 78),Z304,Z304⟩,⟨(R u32 Z1200 32),Z5226,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2068,(R Z5819 u112 112),Z2068,Z2068⟩,⟨(R u121 Z2945 121),Z6976,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4378,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1390 91),(R (R Z5375 u106 106) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6054,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3244,Z7193,Z3244,Z3244⟩⟩,⟨⟨(R u32 Z770 32),Z4646,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1703 65),(R (R Z5569 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2692,Z6379,Z2692,Z2692⟩,⟨Z3498,Z7432,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3791,(R Z7683 u46 46),(R u4 Z152 4)⟩,⟨(R u86 Z1113 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1959,(R Z5766 u106 106),Z1959,Z1959⟩,⟨(R Z2880 u64 64),Z6787,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4026 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5264,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z5842 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),(R Z4486 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R Z5398 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6138,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R Z7282 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z885 u22 22),(R Z4672 u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1765,(R Z5660 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z6478 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,Z7459,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,(R Z7735 u30 30),(R u68 Z169 68)⟩,⟨Z1129,(R Z4875 u78 78),Z1129,Z1129⟩,⟨Z1981,(R Z5782 u106 106),Z1981,Z1981⟩,⟨Z2905,Z6850,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),(R Z4047 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z5284,Z1322,Z1322⟩,⟨(R u44 Z2243 44),(R Z5863 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7108 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4561 u106 106) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5529 u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,Z6234,Z2608,Z2608⟩,⟨Z3385,(R Z7352 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z942 u27 27),(R Z4722 u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1816,Z5682,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3633,Z7501,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7518 u46 46),(R u1 Z5 1)⟩,⟨(R u91 Z958 91),Z4730,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5693,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u117 Z2752 117),Z6594,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3859,(R (R Z7747 u30 30) u64 64),(R u68 Z174 68)⟩,⟨Z1137,(R Z4882 u78 78),Z1137,Z1137⟩,⟨(R Z2001 u47 47),(R (R Z5787 u106 106) u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2910,(R Z6870 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),Z4210,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,(R Z5292 u112 112),Z1329,Z1329⟩,⟨(R u44 Z2250 44),(R Z5869 u124 124),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7118 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z653,(R Z4570 u106 106),Z653,Z653⟩,⟨Z1568,Z5537,Z1568,Z1568⟩,⟨Z2623,(R Z6254 u30 30),Z2623,Z2623⟩,⟨Z3413,(R (R Z7361 u30 30) u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R Z7591 u30 30),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R (R Z4796 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5722 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6671 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z249 u22 22),Z3883,(R Z7832 u64 64),(R Z249 u22 22)⟩,⟨Z1174,(R (R Z4898 u78 78) u124 124),Z1174,Z1174⟩,⟨Z2033,(R Z5804 u124 124),Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4275 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1373 91),(R Z5333 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2323 111),Z6006,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3206,(R Z7159 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z743 79),Z4614,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5555,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2670,Z6342,Z2670,Z2670⟩,⟨Z3456,Z7411,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3762,(R Z7650 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4848 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z5755 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2836 117),Z6746,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4013 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1218,Z5233,Z1218,Z1218⟩,⟨(R Z2080 u112 112),(R Z5825 u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2950 57),(R Z6995 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R Z4394 u112 112),Z546,Z546⟩,⟨(R u32 Z1406 32),Z5382,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 Z2441 111),Z6078,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3292,(R Z7228 u30 30),Z3292,Z3292⟩⟩,⟨⟨(R Z780 u15 15),(R Z4654 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1734,Z5577,Z1734,Z1734⟩,⟨(R Z2713 u124 124),(R Z6410 u30 30),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3540,(R Z7443 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R (R Z7696 u30 30) u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1118 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1968,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1968,Z1968⟩,⟨Z2893,(R Z6817 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z367 68),(R Z4034 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R (R Z5270 u106 106) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R (R Z5847 u112 112) u124 124),Z2145,Z2145⟩,⟨(R u57 Z3011 57),Z7068,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4510,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R Z5405 u124 124),Z1479,Z1479⟩,⟨Z2560,(R Z6166 u64 64),Z2560,Z2560⟩,⟨Z3352,(R Z7303 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u86 Z897 86),Z4692,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1789,(R Z5666 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2735 53),Z6502,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,Z7468,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R (R Z7530 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4777 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z5705 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),Z6606,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R (R Z7758 u30 30) u64 64),(R u1 Z186 1)⟩,⟨Z1153,(R (R (R Z4886 u78 78) u112 112) u124 124),Z1153,Z1153⟩,⟨Z2010,Z5792,Z2010,Z2010⟩,⟨(R u57 Z2917 57),Z6889,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨Z1333,(R Z5297 u112 112),Z1333,Z1333⟩,⟨(R u44 Z2258 44),Z5954,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7128 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4578 u106 106) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u79 Z1593 79),(R Z5543 u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2646,Z6286,Z2646,Z2646⟩,⟨Z3420,(R Z7379 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3730,(R (R Z7629 u46 46) u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z4817 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5734 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z6710 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u86 Z257 86),(R Z3894 u78 78),(R (R Z7851 u46 46) u64 64),(R u86 Z257 86)⟩,⟨Z1179,(R (R Z4902 u78 78) u124 124),Z1179,Z1179⟩,⟨Z2044,(R Z5811 u124 124),Z2044,Z2044⟩,⟨(R u121 Z2938 121),Z6944,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨(R u91 Z1377 91),(R Z5360 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2334 111),(R Z6028 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3211,(R Z7172 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4622 u112 112),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1659,(R Z5559 u112 112),Z1659,Z1659⟩,⟨Z2675,Z6354,Z2675,Z2675⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3778,(R Z7659 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4852 u78 78) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),(R Z5759 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6760 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4018 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5251 u112 112),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5833,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R Z7008 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z4410 u124 124),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨(R Z1418 u27 27),(R Z5387 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6102,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3314 u96 96) u112 112),(R (R Z7253 u30 30) u46 46),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4661 u112 112) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z5582,Z1744,Z1744⟩,⟨(R Z2717 u124 124),Z6442,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3550,(R Z7447 u30 30),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,Z7706,(R u68 Z162 68)⟩,⟨(R u86 Z1122 86),(R Z4868 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1972,(R Z5775 u106 106),Z1972,Z1972⟩,⟨Z2897,(R Z6829 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4040 u78 78) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),(R Z5276 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u44 Z2198 44),(R (R Z5851 u112 112) u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7081 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z607,Z4534,Z607,Z607⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2585,Z6182,Z2585,Z2585⟩,⟨Z3359,(R Z7331 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z914,Z4696,Z914,Z914⟩,⟨Z1802,(R Z5670 u106 106),Z1802,Z1802⟩,⟨(R u117 Z2739 117),Z6526,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3615,(R Z7475 u46 46),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R (R Z7563 u46 46) u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z4788 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),(R (R Z5710 u106 106) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),Z6630,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3875,(R Z7783 u46 46),(R u65 Z208 65)⟩,⟨Z1160,(R Z4890 u78 78),Z1160,Z1160⟩,⟨(R u111 Z2014 111),(R Z5796 u112 112),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),Z6902,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z453,(R Z4242 u124 124),Z453,Z453⟩,⟨Z1337,(R Z5304 u124 124),Z1337,Z1337⟩,⟨(R u44 Z2267 44),Z5970,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7136 u30 30) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4590,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u91 Z1597 91),(R Z5547 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2658,Z6302,Z2658,Z2658⟩,⟨Z3427,(R Z7397 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R Z7639 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4825 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5740 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),Z6725,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,(R Z3988 u78 78),Z281,Z281⟩,⟨(R u32 Z1187 32),(R Z5201 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2059,(R Z5815 u124 124),Z2059,Z2059⟩,⟨(R u121 Z2942 121),Z6953,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4306,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1387 91),(R Z5370 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6042,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7189,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4634,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u65 Z1694 65),(R Z5566 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,Z6374,Z2681,Z2681⟩,⟨Z3491,Z7426,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3786,(R Z7672 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z1107 86),(R (R Z4856 u78 78) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1954,(R Z5763 u106 106),Z1954,Z1954⟩,⟨Z2859,(R Z6778 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4022 u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5259,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),(R Z5838 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2979 121),Z7042,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4473 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5394 u124 124),Z1447,Z1447⟩,⟨(R u44 Z2472 44),Z6118,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3319,Z7272,Z3319,Z3319⟩⟩,⟨⟨Z864,(R Z4666 u112 112),Z864,Z864⟩,⟨(R Z1762 u106 106),Z5586,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2723 53),(R Z6456 u30 30),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3569,Z7454,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3831,(R Z7722 u64 64),(R u68 Z166 68)⟩,⟨(R u86 Z1126 86),(R Z4872 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1976,(R Z5779 u106 106),Z1976,Z1976⟩,⟨Z2902,(R (R Z6844 u30 30) u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z389 1),(R Z4044 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1315,Z5281,Z1315,Z1315⟩,⟨(R u111 Z2232 111),Z5859,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u44 Z3062 44),(R Z7094 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z621 u15 15),Z4550,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1533,Z5524,Z1533,Z1533⟩,⟨Z2602,Z6210,Z2602,Z2602⟩,⟨Z3380,(R Z7342 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R Z938 u27 27),Z4714,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1813,Z5676,Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R Z6538 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3619,(R Z7488 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z7577 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R (R Z4792 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z5716 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z6658 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3879,Z7806,(R u65 Z218 65)⟩,⟨Z1164,(R Z4894 u78 78),Z1164,Z1164⟩,⟨(R u111 Z2023 111),(R Z5800 u112 112),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2929 57),Z6911,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z464,Z4258,Z464,Z464⟩,⟨(R u91 Z1368 91),(R Z5311 u124 124),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5986,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3200,Z7146,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z739 79),(R Z4596 u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1612 32),Z5551,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2665,Z6318,Z2665,Z2665⟩,⟨Z3445,Z7403,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,(R Z7644 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4842 u78 78) u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1914 117),(R Z5750 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),Z6734,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4008 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1202 32),Z5227,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2072,(R (R Z5820 u112 112) u124 124),Z2072,Z2072⟩,⟨Z2946,(R Z6978 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z526 79),(R Z4382 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u91 Z1391 91),(R Z5378 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6062 u30 30),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u111 Z3245 111),Z7195,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u32 Z772 32),(R Z4650 u112 112),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1706,(R Z5570 u112 112),Z1706,Z1706⟩,⟨Z2693,(R Z6386 u46 46),Z2693,Z2693⟩,⟨Z3500,(R Z7433 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3795,(R (R Z7684 u46 46) u64 64),(R u4 Z153 4)⟩,⟨(R u86 Z1114 86),(R (R Z4860 u78 78) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1961,(R Z5767 u106 106),Z1961,Z1961⟩,⟨(R Z2881 u64 64),(R Z6789 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4027 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5265 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),(R Z5843 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3000 57),(R Z7058 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4490,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1470 u30 30),(R Z5399 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6142,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R (R Z7289 u46 46) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z887 u22 22),Z4678,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1771,Z5662,Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,(R Z7460 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3840,(R (R Z7737 u30 30) u46 46),(R u68 Z170 68)⟩,⟨Z1131,(R (R Z4876 u78 78) u112 112),Z1131,Z1131⟩,⟨Z1984,(R (R Z5783 u106 106) u124 124),Z1984,Z1984⟩,⟨Z2906,(R Z6852 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z418 65),(R Z4048 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5285 u112 112),Z1325,Z1325⟩,⟨(R u44 Z2245 44),Z5864,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7110,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4562 u106 106) u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨Z2609,Z6238,Z2609,Z2609⟩,⟨Z3386,(R Z7353 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R Z943 u27 27),(R Z4723 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1817,(R Z5684 u124 124),Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z6562 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3637,(R Z7502 u30 30),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z7520,(R u1 Z7 1)⟩,⟨(R u91 Z961 91),(R Z4772 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1828 4),(R Z5695 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z6597 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z175,Z3860,(R Z7748 u30 30),Z175⟩,⟨Z1143,(R (R Z4883 u78 78) u112 112),Z1143,Z1143⟩,⟨(R Z2003 u47 47),(R Z5788 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2911,(R Z6873 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),(R Z4214 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,(R Z5294 u112 112),Z1330,Z1330⟩,⟨(R u44 Z2253 44),(R Z5870 u124 124),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z654,(R Z4573 u106 106),Z654,Z654⟩,⟨(R u91 Z1590 91),Z5538,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2634,Z6266,Z2634,Z2634⟩,⟨Z3415,(R Z7366 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3726,(R (R Z7596 u30 30) u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z4798 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),Z5723,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6694 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z250,Z3884,(R Z7838 u46 46),Z250⟩,⟨Z1176,(R Z4899 u78 78),Z1176,Z1176⟩,⟨Z2035,Z5807,Z2035,Z2035⟩,⟨(R u121 Z2934 121),(R Z6936 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4278,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1374 91),(R Z5353 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2325 111),(R Z6014 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3207,Z7161,Z3207,Z3207⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4617,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5556 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2671,(R Z6346 u64 64),Z2671,Z2671⟩,⟨Z3458,(R Z7413 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3763,(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4849 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1945 u46 46),(R Z5756 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6747 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z330,(R Z4015 u78 78),Z330,Z330⟩,⟨(R u86 Z1221 86),(R Z5248 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2081 u112 112),Z5828,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2951 57),(R (R Z6997 u30 30) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4396 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),(R Z5383 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6086 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7237 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4655 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1735,(R Z5578 u124 124),Z1735,Z1735⟩,⟨(R Z2714 u124 124),Z6422,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3542,(R Z7444 u30 30),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3806,Z7699,(R u68 Z159 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1969,(R (R Z5772 u106 106) u112 112),Z1969,Z1969⟩,⟨Z2894,(R Z6819 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z371 68),(R Z4036 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,(R Z5271 u106 106),Z1288,Z1288⟩,⟨(R u44 Z2151 44),(R Z5848 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4514 u106 106),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1481,Z5408,Z1481,Z1481⟩,⟨Z2576,Z6170,Z2576,Z2576⟩,⟨Z3353,Z7305,Z3353,Z3353⟩⟩,⟨⟨Z899,Z4693,Z899,Z899⟩,⟨Z1790,(R Z5667 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2736 53),Z6506,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,(R Z7470 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,Z7533,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4781 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5706 u124 124),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u53 Z2758 53),(R Z6614 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3868,(R (R Z7764 u30 30) u46 46),(R u65 Z202 65)⟩,⟨Z1155,(R (R Z4887 u78 78) u112 112),Z1155,Z1155⟩,⟨(R u111 Z2011 111),(R Z5793 u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2918 57),(R Z6891 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨Z1334,(R Z5300 u124 124),Z1334,Z1334⟩,⟨(R u44 Z2259 44),Z5958,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7131 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4582 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,(R (R Z5544 u106 106) u112 112),Z1594,Z1594⟩,⟨Z2647,(R Z6292 u64 64),Z2647,Z2647⟩,⟨Z3422,(R Z7384 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3732,(R Z7632 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R Z4818 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R (R Z5735 u112 112) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),Z6716,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z3982 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1180,(R Z4903 u78 78),Z1180,Z1180⟩,⟨Z2052,Z5812,Z2052,Z2052⟩,⟨(R u121 Z2939 121),(R Z6945 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4294,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1378 91),(R Z5363 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨(R (R Z3232 u47 47) u64 64),Z7179,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4623 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z6358,Z2677,Z2677⟩,⟨Z3472,(R Z7422 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3780,Z7661,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),(R Z4853 u78 78),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1949 u46 46),(R Z5760 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6763 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4019 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5255 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),(R Z7026 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4414,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1422 91),Z5388,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6106,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7256 u30 30) u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4662 u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5583,Z1750,Z1750⟩,⟨(R Z2718 u124 124),(R Z6446 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3563,(R (R Z7449 u30 30) u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R Z7708 u46 46),(R u68 Z163 68)⟩,⟨(R u86 Z1123 86),(R (R Z4869 u78 78) u112 112),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1973,(R (R Z5776 u106 106) u124 124),Z1973,Z1973⟩,⟨Z2899,(R Z6838 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z378 68),(R Z4041 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1311 u30 30),Z5277,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2215 u47 47),(R Z5852 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),Z7083,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z609,Z4538,Z609,Z609⟩,⟨Z1498,Z5521,Z1498,Z1498⟩,⟨Z2599,Z6190,Z2599,Z2599⟩,⟨Z3373,(R Z7333 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z917,(R Z4698 u124 124),Z917,Z917⟩,⟨Z1803,(R Z5671 u106 106),Z1803,Z1803⟩,⟨(R u117 Z2740 117),(R Z6529 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3616,(R Z7478 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7567,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z4789 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),(R Z5711 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),(R Z6638 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3876,(R Z7786 u64 64),(R u65 Z212 65)⟩,⟨Z1161,(R (R Z4891 u78 78) u124 124),Z1161,Z1161⟩,⟨(R u111 Z2018 111),(R Z5797 u112 112),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2926 57),Z6904,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z459,(R Z4243 u124 124),Z459,Z459⟩,⟨Z1338,(R Z5307 u124 124),Z1338,Z1338⟩,⟨Z2295,Z5974,Z2295,Z2295⟩,⟨Z3196,Z7139,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z736 79),Z4591,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5548 u106 106) u124 124),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2659,Z6306,Z2659,Z2659⟩,⟨Z3428,Z7398,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,Z7641,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4838 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),(R Z5744 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z6727 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3994 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1190 32),Z5224,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2062,(R Z5817 u112 112),Z2062,Z2062⟩,⟨(R u121 Z2943 121),(R Z6970 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z522 91),Z4310,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1388 91),(R Z5373 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6046,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R Z3237 u47 47),Z7191,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4638 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5567 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z6377,Z2690,Z2690⟩,⟨Z3493,Z7428,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,(R Z7674 u46 46),(R u4 Z148 4)⟩,⟨(R u86 Z1108 86),(R Z4857 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1955,(R Z5764 u106 106),Z1955,Z1955⟩,⟨Z2872,Z6781,Z2872,Z2872⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4023 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z5260,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R Z5839 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2981 121),(R Z7043 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R Z4474 u106 106),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1458,Z5396,Z1458,Z1458⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6126,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3322,(R Z7274 u46 46),Z3322,Z3322⟩⟩,⟨⟨Z873,(R Z4668 u112 112),Z873,Z873⟩,⟨(R Z1763 u106 106),(R Z5653 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),Z6469,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3581,Z7455,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,(R Z7728 u46 46),(R u68 Z167 68)⟩,⟨(R u86 Z1127 86),(R (R Z4873 u78 78) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1977,(R (R Z5780 u106 106) u124 124),Z1977,Z1977⟩,⟨Z2903,(R Z6846 u30 30),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z392 1),(R Z4045 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R Z5282 u124 124),Z1316,Z1316⟩,⟨(R u111 Z2233 111),(R Z5860 u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u44 Z3072 44),(R Z7097 u30 30),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4554 u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u86 Z1535 86),(R Z5525 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2606,(R Z6218 u46 46),Z2606,Z2606⟩,⟨Z3382,(R Z7343 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z940,Z4718,Z940,Z940⟩,⟨Z1814,(R Z5677 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z6542 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7578 u30 30),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4793 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5717,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),Z6666,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3880,(R (R Z7814 u46 46) u64 64),(R u65 Z219 65)⟩,⟨Z1165,(R (R Z4895 u78 78) u124 124),Z1165,Z1165⟩,⟨Z2026,(R Z5801 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2930 121),(R Z6916 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z466,Z4266,Z466,Z466⟩,⟨(R u91 Z1369 91),Z5312,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2320 u46 46),(R Z5990 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3203,(R Z7148 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4598,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u32 Z1614 32),(R Z5552 u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2666,Z6322,Z2666,Z2666⟩,⟨Z3446,(R Z7407 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,(R Z7645 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4844 u78 78),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1917 117),(R Z5751 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z6738 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z310,(R (R Z4009 u78 78) u106 106),Z310,Z310⟩,⟨(R Z1205 u22 22),(R Z5228 u112 112),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2077 u112 112),(R Z5821 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2947 57),(R Z6981 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4386,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1392 91),(R (R Z5379 u106 106) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2438 111),Z6070,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3246,(R Z7198 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u32 Z774 32),(R Z4651 u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1712,(R Z5571 u112 112),Z1712,Z1712⟩,⟨Z2698,Z6394,Z2698,Z2698⟩,⟨Z3501,(R Z7434 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R Z7687 u64 64),(R u4 Z154 4)⟩,⟨(R u86 Z1115 86),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1963,(R (R Z5768 u106 106) u112 112),Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R Z6792 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4028 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5266,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),(R (R Z5844 u112 112) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3001 57),Z7060,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4498,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1471 u30 30),(R (R Z5400 u112 112) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,Z7293,Z3339,Z3339⟩⟩,⟨⟨Z888,(R Z4682 u124 124),Z888,Z888⟩,⟨Z1782,(R Z5663 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z6490 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,Z7462,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3841,(R Z7739 u30 30),(R u68 Z171 68)⟩,⟨Z1132,(R Z4878 u78 78),Z1132,Z1132⟩,⟨Z1987,(R Z5784 u106 106),Z1987,Z1987⟩,⟨Z2907,(R Z6855 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),Z4190,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z5287,Z1326,Z1326⟩,⟨(R u44 Z2247 44),Z5865,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7112,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z644,(R (R Z4563 u106 106) u112 112),Z644,Z644⟩,⟨(R u32 Z1555 32),(R Z5532 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2610,Z6242,Z2610,Z2610⟩,⟨Z3388,(R Z7356 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R u91 Z948 91),(R Z4725 u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,(R (R Z5690 u112 112) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2749 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3639,(R Z7508 u46 46),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R Z7521 u64 64),(R u1 Z8 1)⟩,⟨Z966,(R (R Z4774 u78 78) u106 106),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5699 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R Z6598 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3861,(R (R Z7753 u30 30) u64 64),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z4884 u78 78) u112 112),Z1146,Z1146⟩,⟨Z2007,(R Z5789 u112 112),Z2007,Z2007⟩,⟨(R u57 Z2914 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4218,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R (R Z5295 u112 112) u124 124),Z1331,Z1331⟩,⟨(R u44 Z2254 44),Z5871,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7126,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z657,(R Z4574 u106 106),Z657,Z657⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5539 u124 124),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2635,Z6270,Z2635,Z2635⟩,⟨Z3417,(R Z7369 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R Z7604 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z4815 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z5724,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,(R (R Z6698 u46 46) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z251 u22 22),Z3885,(R (R Z7839 u46 46) u64 64),(R Z251 u22 22)⟩,⟨Z1177,(R Z4900 u78 78),Z1177,Z1177⟩,⟨Z2038,(R Z5808 u124 124),Z2038,Z2038⟩,⟨(R u121 Z2936 121),Z6940,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4282,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1375 91),Z5354,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2326,Z6022,Z2326,Z2326⟩,⟨Z3208,(R Z7162 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),Z4618,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5557,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2672,(R Z6348 u64 64),Z2672,Z2672⟩,⟨Z3469,Z7414,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3775,Z7654,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4850 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1946 u46 46),(R Z5757 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6754 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),Z334,Z334⟩,⟨(R u86 Z1224 86),Z5249,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2082 u112 112),(R Z5829 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2952 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4398,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1409,Z5385,Z1409,Z1409⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6094,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7247 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4656 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,Z5580,Z1736,Z1736⟩,⟨Z2715,Z6426,Z2715,Z2715⟩,⟨Z3545,(R Z7445 u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,(R Z7701 u46 46),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),(R (R Z4866 u78 78) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1970,(R (R Z5773 u106 106) u112 112),Z1970,Z1970⟩,⟨Z2895,(R Z6825 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4038 u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1296,(R (R Z5274 u106 106) u124 124),Z1296,Z1296⟩,⟨(R Z2161 u46 46),(R Z5849 u112 112),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7072 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨Z1487,(R Z5409 u124 124),Z1487,Z1487⟩,⟨Z2581,Z6174,Z2581,Z2581⟩,⟨Z3355,(R Z7306 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u86 Z901 86),Z4694,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1793,(R Z5668 u106 106),Z1793,Z1793⟩,⟨(R u117 Z2737 117),Z6510,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3613,Z7472,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,Z7540,(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4782 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5708 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6622,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3873,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z206 65)⟩,⟨Z1157,(R (R Z4888 u78 78) u112 112),Z1157,Z1157⟩,⟨(R u111 Z2012 111),Z5794,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2920 57),Z6893,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z446,Z4238,Z446,Z446⟩,⟨Z1335,Z5302,Z1335,Z1335⟩,⟨(R u44 Z2264 44),Z5962,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7133 u30 30) u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4586 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u79 Z1595 79),(R Z5545 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2648,Z6294,Z2648,Z2648⟩,⟨Z3424,(R Z7387 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7633 u30 30),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R Z5736 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),Z6719,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z3984 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1181,Z5194,Z1181,Z1181⟩,⟨Z2053,Z5813,Z2053,Z2053⟩,⟨(R u121 Z2940 121),Z6946,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4298,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1384 91),Z5364,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6034,Z2382,Z2382⟩,⟨(R Z3233 u64 64),(R Z7187 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4624 u112 112),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2678,(R Z6362 u30 30),Z2678,Z2678⟩,⟨Z3488,(R Z7424 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3782,(R Z7663 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),(R Z4854 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1950 u46 46),(R (R Z5761 u106 106) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2848 117),(R Z6769 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4020 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z5257,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z5835 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R Z7036 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4418,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1423 91),Z5389,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6110,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7259,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4663 u112 112) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z5584 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2721 53),Z6450,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3564,(R Z7451 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R Z7711 u64 64),(R u68 Z164 68)⟩,⟨(R u86 Z1124 86),(R Z4870 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1974,(R Z5777 u106 106),Z1974,Z1974⟩,⟨Z2900,(R Z6839 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z379 68),(R Z4042 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1313 u30 30),(R Z5278 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u111 Z2226 111),(R Z5854 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7087,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z619,(R Z4542 u124 124),Z619,Z619⟩,⟨Z1499,(R Z5522 u106 106),Z1499,Z1499⟩,⟨Z2600,(R Z6194 u30 30),Z2600,Z2600⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩,⟨⟨Z924,Z4702,Z924,Z924⟩,⟨Z1805,Z5672,Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z6530 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3617,(R Z7484 u46 46),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7568 u30 30),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4790 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R (R Z5714 u106 106) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),Z6646,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3877,(R (R Z7793 u46 46) u64 64),(R u65 Z213 65)⟩,⟨Z1162,(R Z4892 u78 78),Z1162,Z1162⟩,⟨(R u111 Z2021 111),(R Z5798 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2927 57),Z6905,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z461,Z4246,Z461,Z461⟩,⟨Z1339,Z5309,Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u47 47),Z5978,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3197,(R Z7141 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z737 79),(R Z4593 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1599 79),(R Z5549 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2660,(R Z6310 u30 30),Z2660,Z2660⟩,⟨Z3430,Z7399,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R Z7642 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4839 u78 78) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),(R Z5747 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),(R Z6730 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3996 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1191 32),(R Z5225 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2066,(R Z5818 u112 112),Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R Z6972 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,Z4374,Z523,Z523⟩,⟨(R u91 Z1389 91),(R Z5374 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6050,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u111 Z3243 111),(R Z7192 u30 30),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5568 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2691,Z6378,Z2691,Z2691⟩,⟨Z3495,(R Z7430 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,(R Z7677 u64 64),(R u4 Z150 4)⟩,⟨(R u86 Z1110 86),(R Z4858 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1957,(R (R Z5765 u106 106) u124 124),Z1957,Z1957⟩,⟨Z2878,(R Z6783 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4024 u78 78) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5261 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R (R Z5840 u112 112) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7049 u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R Z4475 u106 106),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨Z1464,(R Z5397 u112 112),Z1464,Z1464⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6130 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3325,(R Z7279 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z879,(R Z4670 u112 112),Z879,Z879⟩,⟨(R Z1764 u106 106),Z5654,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),Z6470,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,(R Z7457 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R (R Z7729 u46 46) u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1128 86),(R Z4874 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1978,(R Z5781 u106 106),Z1978,Z1978⟩,⟨Z2904,(R (R Z6847 u30 30) u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),(R Z4046 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,Z5283,Z1320,Z1320⟩,⟨(R Z2239 u108 108),(R Z5861 u124 124),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3074 u64 64),Z7101,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4558 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1544 86),Z5528,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2607,Z6226,Z2607,Z2607⟩,⟨Z3384,(R Z7349 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R Z941 u27 27),(R Z4721 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z6546 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3632,Z7499,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7586,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4794 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1865 u108 108),(R Z5718 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6669 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z225,Z3881,(R Z7819 u46 46),Z225⟩,⟨Z1167,(R Z4896 u78 78),Z1167,Z1167⟩,⟨Z2030,Z5802,Z2030,Z2030⟩,⟨(R u121 Z2931 121),(R Z6928 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z469,Z4270,Z469,Z469⟩,⟨(R u91 Z1370 91),(R Z5330 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2321 u47 47),Z5998,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3204,Z7150,Z3204,Z3204⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4602,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1623 32),Z5553,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2667,Z6326,Z2667,Z2667⟩,⟨Z3451,Z7409,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,(R Z7646 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4845 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1919,(R Z5753 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2834 117),Z6740,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4010 u78 78) u106 106),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u86 Z1209 86),Z5231,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2078 u112 112),(R Z5822 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2948 57),(R Z6982 u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4388,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1393 91),(R Z5380 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2439 111),Z6074,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u111 Z3247 111),(R Z7201 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4652 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1720,(R Z5574 u124 124),Z1720,Z1720⟩,⟨Z2699,(R Z6398 u64 64),Z2699,Z2699⟩,⟨Z3503,Z7438,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3800,(R Z7691 u30 30),(R u4 Z155 4)⟩,⟨(R u86 Z1116 86),(R (R Z4862 u78 78) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1965,(R (R Z5769 u106 106) u112 112),Z1965,Z1965⟩,⟨Z2890,(R Z6805 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z365 68),(R Z4031 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5268 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),(R Z5845 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3002 57),(R Z7064 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4502 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1472 u30 30),(R Z5401 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6154 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R Z7297 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R Z890 u22 22),Z4686,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1787,(R Z5664 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z6492 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,(R Z7464 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,(R (R Z7740 u30 30) u64 64),(R u68 Z172 68)⟩,⟨Z1134,(R Z4879 u78 78),Z1134,Z1134⟩,⟨(R Z1998 u47 47),(R Z5785 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2908,(R Z6859 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),Z4198,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1327,Z5288,Z1327,Z1327⟩,⟨(R u44 Z2248 44),(R Z5866 u124 124),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z645,(R (R Z4564 u106 106) u112 112),Z645,Z645⟩,⟨(R u32 Z1557 32),Z5533,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,Z6246,Z2611,Z2611⟩,⟨Z3390,(R (R Z7358 u30 30) u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z952 91),(R Z4726 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),(R Z5691 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3641,Z7510,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36714 ok36714)
