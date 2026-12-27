import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25971 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 819754097153851444) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1022405085738827788) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 8559964868217642598414) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 8117423177522647384120) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403045515) (lf 117659287601196) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 1044959918186889238) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 8560009907512451268628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800631)) (node (node (lf 963853893275631750) (lf 112162400469046) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 1022438074040942648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155916) (lf 8191147084731138834454) (lf 123160135155916) (lf 123160135155916)) (lf 3195173)) (node (node (lf 4228128795) (lf 1144039658134208596) (lf 4228128795) (lf 4228128795)) (node (lf 14161584323) (lf 5903651734897633214476) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 8191102054232423186464) (lf 128108474179749) (lf 128108474179749)) (lf 3211609))) (node (node (node (lf 106501) (lf 123154362794068) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1022405085873045518) (lf 15637749925) (lf 15637749925)) (node (lf 1826959) (lf 8191075022739054264334) (lf 1826959) (lf 1826959)) (node (lf 1974385) (lf 1044956066809086012) (lf 1974385) (lf 1974385))) (node (node (lf 79174434898054) (lf 837769590141796398) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282388627) (lf 1022407286104293408) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 7231952420594004721684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643491687329514818043960)) (node (node (lf 10805780631) (lf 1035927977907241014) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 972881979761164350) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 8191246163922941165590) (lf 8523604055) (lf 8523604055)) (lf 3244337)) (node (node (lf 6375858199) (lf 123159664394326) (lf 6375858199) (lf 6375858199)) (node (lf 1630279) (lf 8560009903114404757516) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 8191210140623480274976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408231))) (node (node (node (lf 204807) (lf 15033475168) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 1022408384810631188) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079569) (lf 8117423154432903200782) (lf 16175079569) (lf 16175079569)) (lf 111830139851395718072385586)) (node (node (lf 1319057) (lf 1144037459110920238) (lf 1319057) (lf 1319057)) (node (lf 134702591025317) (lf 1022418281489170468) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866572952) (lf 8117540251321749930004) (lf 123159866572952) (lf 123159866572952)) (lf 1148555359906676926)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124077) (lf 1044959922616074328) (lf 4094124077) (lf 4094124077)) (node (lf 6510338081) (lf 6789149501329412243482) (lf 6510338081) (lf 6510338081)) (lf 3326265)) (node (node (lf 12013854883) (lf 14630715482) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 990868890009960460) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 990882084149493796) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359091))) (node (node (node (lf 1646725) (lf 1089656) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 1044959918052671508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133264076821) (lf 6789095454835348815892) (lf 51133264076821) (lf 51133264076821)) (lf 2007157)) (node (node (lf 1220629) (lf 1144013269855010868) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 1022435873809694758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675162) (lf 7010483406417541988374) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178761)) (node (node (lf 6241624091) (lf 139651667968076) (lf 6241624091) (lf 6241624091)) (node (lf 17114325175) (lf 6493920523659648335884) (lf 17114325175) (lf 17114325175)) (node (lf 827491) (lf 1044919782925107226) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 8412526037914533249156) (lf 15301804132) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 6124985643284297842702) (lf 13758980291) (lf 13758980291)) (node (lf 2056431) (lf 8117540261217354580006) (lf 2056431) (lf 2056431)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1022418279878557708) (lf 3288670245) (lf 3288670245)) (node (lf 14832738445) (lf 693632411967373326) (lf 14832738445) (lf 14832738445)) (node (lf 7584211047) (lf 8117540271112959230008) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 125355869110316) (lf 13624369291) (lf 13624369291)) (node (lf 1080961228892078224) (lf 1022413882771505178) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415303) (lf 8560027921910960783380) (lf 135804250415303) (lf 135804250415303)) (lf 17114783959)) (node (node (lf 1253401) (lf 12214501430) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 107758783856700) (lf 1515577) (lf 1515577)) (node (lf 14832845004) (lf 8191183113528157863958) (lf 14832845004) (lf 14832845004)) (lf 3162407)) (node (node (lf 6375612439) (lf 1144040757645852756) (lf 6375612439) (lf 6375612439)) (node (lf 1613893) (lf 7010456379322219577356) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 828750296393383968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440987))) (node (node (node (lf 1155205) (lf 981902375571374166) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1022418280012775438) (lf 1400875) (lf 1400875)) (node (lf 1974477) (lf 8191093037137563779086) (lf 1974477) (lf 1974477)) (node (lf 16175194289) (lf 8191345268403510935620) (lf 16175194289) (lf 16175194289))) (node (node (lf 3288473615) (lf 12214255662) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 87967574491168) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882133) (lf 855765297222090772) (lf 66526426882133) (lf 66526426882133)) (lf 2089211)) (node (node (lf 12416393365) (lf 1144014369366933558) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 1022425980218163268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101321431) (lf 8560280124589605617686) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 747674507984289804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129454243941) (lf 8191327234213792120864) (lf 62129454243941) (lf 62129454243941)) (lf 3178857))) (node (node (node (lf 598033) (lf 1035953267681312868) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1022418280415428628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 8191345238716696985614) (lf 6107603027) (lf 6107603027)) (lf 2007219)) (node (node (lf 1812111379) (lf 16107044910) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1022424878559035428) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 8560280123490093989908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8523751521)) (node (node (lf 119859250946194) (lf 963882476215369804) (lf 119859250946194) (lf 119859250946194)) (node (lf 34638576148527) (lf 5460875833932270125068) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 8560036932408750424090) (lf 6510288929) (lf 6510288929)) (lf 3473723)) (node (node (lf 88253503491431971867082756) (lf 125359358771296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646791) (lf 8117423153333391573004) (lf 1646791) (lf 1646791)) (node (lf 909411) (lf 792724797909237798) (lf 909411) (lf 909411)) (lf 3506547))) (node (node (node (lf 1384601) (lf 17046741118) (lf 1384601) (lf 1384601)) (node (lf 34637904994319) (lf 1022408384944848918) (lf 34637904994319) (lf 34637904994319)) (node (lf 102762089264516544363790356) (lf 8191048004439824875540) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852564565)) (node (node (lf 810731505810817156) (lf 123157382692916) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091735) (lf 124806381404208) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 8191075027137100775446) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 4093911053) (lf 117655797940308) (lf 4093911053) (lf 4093911053)) (node (lf 12819308705) (lf 7231790286609372577804) (lf 12819308705) (lf 12819308705)) (node (lf 1876195) (lf 8117450182627737239578) (lf 1876195) (lf 1876195)) (lf 3457357)) (node (node (lf 56628540203047) (lf 9372026979807314968678) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794251) (lf 8117234003248553295886) (lf 1794251) (lf 1794251)) (node (lf 1859755) (lf 855780690384879664) (lf 1859755) (lf 1859755)) (lf 3178881)))) (node (node (node (node (lf 1597575) (lf 12483338298) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 1022425976460066828) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 8559982882616152113166) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 972881979022753852) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552835723) (lf 131952938975276) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959873587) (lf 137999044542490) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 7231871355800711905300) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 124809065988156) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825498701915) (lf 999881586957058070) (lf 69825498701915) (lf 69825498701915)) (lf 3375405)) (node (node (lf 1812127759) (lf 139646433427540) (lf 1812127759) (lf 1812127759)) (node (lf 97926681115941660810297348) (lf 8559982881516640485388) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 855771894291857440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163))) (node (node (node (lf 122887) (lf 1080981567373705302) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 1022435872199081998) (lf 11611234467) (lf 11611234467)) (node (lf 1843345) (lf 8117360104038119899150) (lf 1843345) (lf 1843345)) (node (lf 1085498367919587504) (lf 8560280160873489334360) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9731956877) (lf 1144016568389681198) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 1022425977802244128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 999880487445430292) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523604031)) (node (node (lf 14564139161) (lf 12482936890) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1044959921273897028) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 720660606801412122) (lf 140202699612375) (lf 140202699612375)) (lf 3424567)) (node (node (lf 15100813465) (lf 131955757547606) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 8117360102938608271372) (lf 15503777987) (lf 15503777987)) (node (lf 108807456308923179341512744) (lf 8560036937906308562980) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342697))) (node (node (node (lf 1106053) (lf 126452897874022) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1022424877485293588) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 6051207677487115059220) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 12013707411) (lf 819754093865517108) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1044959919126413348) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 693636810013884438) (lf 122610379350227) (lf 122610379350227)) (lf 3162371)) (node (node (lf 2214813709) (lf 8486466156383682871372) (lf 2214813709) (lf 2214813709)) (node (lf 69823216705583) (lf 6124958620587021942796) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 8191147086930162090010) (lf 15101321433) (lf 15101321433)) (lf 3350935)) (node (node (lf 125905692565667) (lf 131956428636256) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 8117459182130410602508) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 8117396146029278461990) (lf 811051) (lf 811051)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1144008871808188460) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 124804636573718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 6493974571253223391252) (lf 1761367) (lf 1761367)) (lf 16443539636)) (node (node (lf 98966248267908) (lf 9371981916323250487348) (lf 98966248267908) (lf 98966248267908)) (node (lf 135802102669463) (lf 1022438073504071728) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398294605) (lf 8117306065240637866006) (lf 51133398294605) (lf 51133398294605)) (lf 3293463)) (node (node (lf 6241296397) (lf 1035951066443415636) (lf 6241296397) (lf 6241296397)) (node (lf 12752191664) (lf 8559955859918876213260) (lf 12752191664) (lf 12752191664)) (node (lf 1876069) (lf 8117540254620284813338) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 127005875314855) (lf 16107110512) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 6493929531958414721038) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 8117450194722365145136) (lf 7584194661) (lf 7584194661)) (lf 963864887317676076)))) (node (node (node (node (lf 1335443) (lf 13691314252) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 1044959917515800588) (lf 12416524455) (lf 12416524455)) (node (lf 1827015) (lf 720654009731645454) (lf 1827015) (lf 1827015)) (node (lf 1974511) (lf 972885277557686332) (lf 1974511) (lf 1974511))) (node (node (lf 918828891447050372) (lf 819754091852234798) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170915) (lf 990876587061379098) (lf 12148170915) (lf 12148170915)) (node (lf 8191327264458147414166) (lf 8191147083631627206676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8121032793)) (node (node (lf 3825475609) (lf 8486529194683838267446) (lf 3825475609) (lf 3825475609)) (node (lf 12416639129) (lf 122052435230780) (lf 12416639129) (lf 12416639129)) (node (lf 8523620447) (lf 8560145016600784257046) (lf 8523620447) (lf 8523620447)) (lf 3408175)) (node (node (lf 6375563279) (lf 9371927891819419615318) (lf 6375563279) (lf 6375563279)) (node (lf 8412634141899923931268) (lf 7010483400919983849484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1044923081459990560) (lf 135805324288167) (lf 135805324288167)) (lf 3424613))) (node (node (node (lf 1171591) (lf 14362402902) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1022399588717477908) (lf 12550758539) (lf 12550758539)) (node (lf 16175079629) (lf 8191183109130111352846) (lf 16175079629) (lf 16175079629)) (lf 974931)) (node (node (lf 10805715085) (lf 1008923970718318638) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 1022439171941974048) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627905540248) (lf 8191210134026410508308) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 140203773386943)) (node (node (lf 745499) (lf 9371954898024021098554) (lf 745499) (lf 745499)) (node (lf 1126002723126591642) (lf 1044959921408114758) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 8191075029336124031002) (lf 1843297) (lf 1843297)) (lf 3211577)) (node (node (lf 11208532131) (lf 9371954915616207143002) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8117396131735627300876) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 7010591500505180471332) (lf 132506789404841) (lf 132506789404841)) (lf 3285391))) (node (node (node (lf 1646727) (lf 1144040758250029158) (lf 1646727) (lf 1646727)) (node (lf 792728653582860428) (lf 972858891627593748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 7010438369321756573716) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 14161207443) (lf 8264979113515059462196) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 124805710315558) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 8559982887014198624278) (lf 121510733373595) (lf 121510733373595)) (lf 3449251)) (node (node (lf 4093861909) (lf 123158993305676) (lf 4093861909) (lf 4093861909)) (node (lf 8523341879) (lf 8117206980551277395980) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961569) (lf 855768595756974106) (lf 123709890961569) (lf 123709890961569)) (lf 3293509)) (node (node (lf 125906229469349) (lf 126459138850916) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 8560280119092047478796) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1044926379994873894) (lf 1941731) (lf 1941731)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 9371765739143089799212) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 1022435872735952918) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641372183) (lf 7231844334202947633172) (lf 52232641372183) (lf 52232641372183)) (lf 8121147479)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322647) (lf 124806918275128) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 8117315072439892623382) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 10478164998020239933452) (lf 1035953265466703956) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12349472928) (lf 7010438364923710062604) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076771388835266596) (lf 6789140497428692369440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 1022395190134030348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285601153036) (lf 7305586271203111387150) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315693613) (lf 972878680487854136) (lf 7315693613) (lf 7315693613)) (lf 9060679726))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080685108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1022407284762116108) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 5903651735997144842254) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 8191210153817619808312) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 119858310889516) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 1022405086678351898) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 738671706776043540) (lf 119311441748119) (lf 119311441748119)) (lf 7986798647)) (node (node (lf 7896026202252887867526) (lf 1008906378532257846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 1044959920468590648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160135155916) (lf 828744798835245078) (lf 123160135155916) (lf 123160135155916)) (lf 3227941)) (node (node (lf 6375612443) (lf 1080990361923141716) (lf 6375612443) (lf 6375612443)) (node (lf 14161600707) (lf 6125012663782550487052) (lf 14161600707) (lf 14161600707)) (node (lf 134705543946405) (lf 8560036935707285307424) (lf 134705543946405) (lf 134705543946405)) (lf 3277145))) (node (node (node (lf 172037) (lf 126452897726548) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1022407284896333838) (lf 12416589993) (lf 12416589993)) (node (lf 1958031) (lf 8560009904213916385294) (lf 1958031) (lf 1958031)) (node (lf 7584161841) (lf 8191237178713918963774) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187857) (lf 100061195714606) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1022408385615937568) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7969822183543728963604) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 12416393367) (lf 126456051843126) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 1022435875420307518) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025195735) (lf 8117540252421261557782) (lf 123710025195735) (lf 123710025195735)) (lf 3260721)) (node (node (lf 6375858191) (lf 9371954913417183887446) (lf 6375858191) (lf 6375858191)) (node (lf 12027664485213765386246) (lf 738667308729532428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076843046387410583718) (lf 8560172043696106668064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424615))) (node (node (node (lf 204805) (lf 15033491552) (lf 204805) (lf 204805)) (node (lf 33538393350157) (lf 792714904921833492) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069563076752) (lf 8191210130727875624974) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2023669)) (node (node (lf 1450129) (lf 15301640238) (lf 1450129) (lf 1450129)) (node (lf 134702591025301) (lf 90166597746724) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 8191327227616722354196) (lf 1794139) (lf 1794139)) (lf 9408965512754617893054)) (node (node (lf 120409073868939) (lf 12483231802) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 1022439175968505948) (lf 4094074925) (lf 4094074925)) (node (lf 6510321753) (lf 747682204565684250) (lf 6510321753) (lf 6510321753)) (lf 3359035)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 999876089398919180) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 999889283538452516) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391859))) (node (node (node (lf 1253521) (lf 1106040) (lf 1253521) (lf 1253521)) (node (lf 1062946280693858444) (lf 1022401787874983958) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972254741) (lf 693635710502256660) (lf 48933972254741) (lf 48933972254741)) (lf 8121131109)) (node (node (lf 5704687637) (lf 963869284357554228) (lf 5704687637) (lf 5704687637)) (node (lf 105015777091763) (lf 1022438072832983078) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956933029609626) (lf 7305631311597431685142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 2214764557) (lf 981902372551442516) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866551) (lf 6789068428839538032652) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 7969849208440028119066) (lf 843875) (lf 843875)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 1144039658134372452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 666610814203101198) (lf 14698520779) (lf 14698520779)) (node (lf 1958091) (lf 8191345251910836518950) (lf 1958091) (lf 1958091)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 76972458213388) (lf 3825541157) (lf 3825541157)) (node (lf 15906480269) (lf 7010456380421731205134) (lf 15906480269) (lf 15906480269)) (node (lf 8523751535) (lf 8191327247407931654200) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 9371972904725949218860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1022418280818081818) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 6789149498030877360148) (lf 119311441649815) (lf 119311441649815)) (lf 17114783927)) (node (node (lf 1677910037) (lf 1144014369366638646) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 124807723647036) (lf 66524279136309) (lf 66524279136309)) (node (lf 15034196172) (lf 855766396733718550) (lf 15034196172) (lf 15034196172)) (lf 3211559)) (node (node (lf 4228128783) (lf 131949449314388) (lf 4228128783) (lf 4228128783)) (node (lf 55531042086981) (lf 7969687071156861091852) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 7969822190140798730272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473755))) (node (node (node (lf 1220741) (lf 1008923973335646294) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 78071969841166) (lf 3154485291) (lf 3154485291)) (node (lf 1843401) (lf 6789149494732342476814) (lf 1843401) (lf 1843401)) (node (lf 16175177961) (lf 8560280149878373056580) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214731789) (lf 1080966172666970158) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 124805307662368) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769431) (lf 882786895388966932) (lf 66526963769431) (lf 66526963769431)) (lf 2056411)) (node (node (lf 14563877013) (lf 139650191573046) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 1022435875822960708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 8560289131788860375062) (lf 140202833862871) (lf 140202833862871)) (lf 3506485)) (node (node (lf 270353) (lf 1035945570093285462) (lf 270353) (lf 270353)) (node (lf 14430052551) (lf 7010510422517748121612) (lf 14430052551) (lf 14430052551)) (node (lf 66527500755045) (lf 8191345248612301635616) (lf 66527500755045) (lf 66527500755045)) (lf 3211625))) (node (node (node (lf 335897) (lf 15301910628) (lf 335897) (lf 335897)) (node (lf 97318390292645) (lf 81370504724500) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933443) (lf 8560280120191559106574) (lf 5704933443) (lf 5704933443)) (lf 2056439)) (node (node (lf 1812127763) (lf 983086) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 1022425978070679588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825608357357895706) (lf 5903651740395191353366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8121098337)) (node (node (lf 119859250946186) (lf 1026932871938080844) (lf 119859250946186) (lf 119859250946186)) (node (lf 4228341815) (lf 5682236762817187397644) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212121) (lf 792718200839471130) (lf 123710025212121) (lf 123710025212121)) (lf 3506491)) (node (node (lf 88255274378863047984037892) (lf 8855473106447699329120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270279) (lf 8191210129628363997196) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 8560081975002093977638) (lf 909387) (lf 909387)) (lf 3539315))) (node (node (node (lf 1646745) (lf 17046683655) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 1022413882503069718) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762974726248130400632852) (lf 8559982885914686996500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852564533)) (node (node (lf 83572884127876) (lf 9371954894725486215220) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505339063) (lf 1022424879364341808) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332555817045) (lf 8560009908611962896406) (lf 53332555817045) (lf 53332555817045)) (lf 3195157)) (node (node (lf 6241394701) (lf 14362001492) (lf 6241394701) (lf 6241394701)) (node (lf 12819243169) (lf 7969660049559096819724) (lf 12819243169) (lf 12819243169)) (node (lf 1892579) (lf 8191237158922709663770) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 88859811084653856798556166) (lf 15436021862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663115) (lf 8191020979543525720078) (lf 1663115) (lf 1663115)) (node (lf 2056363) (lf 990888681219260464) (lf 2056363) (lf 2056363)) (lf 3211649)))) (node (node (node (node (lf 1204363) (lf 12483354682) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1022435872064864268) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 6125039686479826386958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 990896377800671292) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 11543707692) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405347) (lf 855768598240018458) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068439) (lf 792714902304587796) (lf 135804653068439) (lf 135804653068439)) (lf 1144050110474928310)) (node (node (lf 2214797333) (lf 119858981978166) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 120952923586620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510338139) (lf 7969849206241004863510) (lf 6510338139) (lf 6510338139)) (lf 3440941)) (node (node (lf 4228079639) (lf 17046683732) (lf 4228079639) (lf 4228079639)) (node (lf 125907571876035) (lf 6493974566855176880140) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 972865486348320800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795))) (node (node (node (lf 188423) (lf 117655797940229) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 1022438071222370318) (lf 12550774955) (lf 12550774955)) (node (lf 1974417) (lf 8191147080333092323342) (lf 1974417) (lf 1974417)) (node (lf 958547) (lf 8560289168072744091736) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 13690830894) (lf 10805715087) (lf 10805715087)) (node (lf 93091568007182266614972436) (lf 1022435873407041568) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622509769) (lf 1044916484390223892) (lf 123709622509769) (lf 123709622509769)) (lf 115457101795695841518534718)) (node (node (lf 7969822190145161576596) (lf 117660227125306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 1022435875957178438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587355) (lf 7010483408616565243930) (lf 17114587355) (lf 17114587355)) (lf 3473719)) (node (node (lf 15100813457) (lf 14362280022) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 8191147079233580695564) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 7010555471708161441828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359083))) (node (node (node (lf 1187975) (lf 15435874309) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 1022425976996937748) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 6124994653782087483412) (lf 14430134467) (lf 14430134467)) (lf 2056419)) (node (node (lf 14161191059) (lf 8264961099116549947444) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1022413883576811558) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350219) (lf 7010456384819777716246) (lf 122610379350219) (lf 122610379350219)) (lf 3195139)) (node (node (lf 4093911067) (lf 963882478497087564) (lf 4093911067) (lf 4093911067)) (node (lf 8523341883) (lf 6493893502061884063756) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 828746997858500634) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 125906229436579) (lf 15033368672) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 8117540246923703418892) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 855775192826740774) (lf 614443) (lf 614443)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 8264952087519248678956) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1022424877619511318) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 6789122476433113088020) (lf 52232775721031) (lf 52232775721031)) (lf 2023543)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 1022439173015715888) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869909) (lf 6789149499130388987926) (lf 6241869909) (lf 6241869909)) (lf 3326231)) (node (node (lf 6241624085) (lf 1080987063388209236) (lf 6241624085) (lf 6241624085)) (node (lf 12752191648) (lf 5682272791614206427148) (lf 12752191648) (lf 12752191648)) (node (lf 57731139018789) (lf 8191327230915257237530) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 127005875298467) (lf 139654083887216) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 6789077437138304417806) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 8117540266714912718896) (lf 7584194637) (lf 7584194637)) (lf 11543814188)))) (node (node (node (node (lf 1597587) (lf 1144026464598868044) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1022398488803180558) (lf 15637749927) (lf 15637749927)) (node (lf 1958087) (lf 7010483402019495477262) (lf 1958087) (lf 1958087)) (node (lf 17114718439) (lf 990899676335603772) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 98961684070446) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 1022438072027676698) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8560081965106489327636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8121032761)) (node (node (lf 5972959257) (lf 1026920778652483638) (lf 5972959257) (lf 5972959257)) (node (lf 12416622761) (lf 127550328954940) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 8117450180428713984022) (lf 69825364451415) (lf 69825364451415)) (lf 3440943)) (node (node (lf 6375858203) (lf 8412724221582542372950) (lf 6375858203) (lf 6375858203)) (node (lf 1026930679425286276) (lf 7969714092754625363980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 7305766425083811184672) (lf 128108608413863) (lf 128108608413863)) (lf 3457381))) (node (node (node (lf 1237127) (lf 1144031962157006934) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 1022401787740766228) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101173905) (lf 855761998687207438) (lf 15101173905) (lf 15101173905)) (lf 974899)) (node (node (lf 11879456909) (lf 14362001454) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 1044959918857977888) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687640) (lf 8560145015501272629268) (lf 123159866687640) (lf 123159866687640)) (lf 1148555360443678942)) (node (node (lf 3959644171) (lf 125356808634426) (lf 3959644171) (lf 3959644171)) (node (lf 9224227823600260169882) (lf 990910671921840216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338141) (lf 8560009910810986151962) (lf 6510338141) (lf 6510338141)) (lf 3227961)) (node (node (lf 11476967587) (lf 125358956118106) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 8560117989505461846028) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 7969822192339821985828) (lf 132506789388489) (lf 132506789388489)) (lf 3441009))) (node (node (node (lf 1187973) (lf 16107217008) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907620) (lf 1022438071625023508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 981902380672499858) (lf 8117243013746342936596) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859763)) (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 1022421580158320678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066907) (lf 6493974572352735019030) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 6241345557) (lf 126457528238156) (lf 6241345557) (lf 6241345557)) (node (lf 8523341871) (lf 5682263784414951669772) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 972862187813437466) (lf 15101304993) (lf 15101304993)) (lf 3342661)) (node (node (lf 125906229502117) (lf 9371981942711529554020) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 5534689832924518449166) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 7969849215037097885734) (lf 1941707) (lf 1941707)) (lf 3359103))) (node (node (node (lf 10403029131) (lf 102266124582956) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 1022438071759241238) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151174) (lf 7969714097152671875092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147447)) (node (node (lf 118209782161559) (lf 8264979114614571089974) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 1022421581366280248) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 8560036930209727168534) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 10478164998019837231116) (lf 1080989262411497556) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4765294659) (lf 7969669056758351577100) (lf 4765294659) (lf 4765294659)) (node (lf 134706081112293) (lf 738678303845810208) (lf 134706081112293) (lf 134706081112293)) (lf 3490135)) (node (node (lf 1035927981128999046) (lf 1022398488668962828) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344827939107644646129676) (lf 7969669057857863204878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 990893079265771576) (lf 7315497005) (lf 7315497005)) (lf 1089582))))) (node (node (node (node (node (lf 1138821) (lf 100064484294710) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1022408384273760268) (lf 3825541159) (lf 3825541159)) (node (lf 14832738501) (lf 6125012664882062114830) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 7969876246530466807864) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 123156845821996) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 1130491477735243802) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 7010501419716539875348) (lf 122610110881991) (lf 122610110881991)) (lf 7986667575)) (node (node (lf 963870386017198214) (lf 1026920777310175286) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 104460248924220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15034196186) (lf 7010591492808599076886) (lf 15034196186) (lf 15034196186)) (lf 3309861)) (node (node (lf 2214780943) (lf 126451891093588) (lf 2214780943) (lf 2214780943)) (node (lf 14161633475) (lf 6789095450437302304780) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 792721499374354464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359067))) (node (node (node (lf 303109) (lf 1089620) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1022408384407977998) (lf 15637815465) (lf 15637815465)) (node (lf 1071978770662473870) (lf 6493992582353198022670) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 8560262132181328658494) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 1008906378532012078) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 1022413883174158368) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 8117396136133673811988) (lf 53332287348821) (lf 53332287348821)) (lf 1007707)) (node (node (lf 14563877015) (lf 131953610063926) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 990896378270679102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321435) (lf 8191327228716233981974) (lf 15101321435) (lf 15101321435)) (lf 3309873)) (node (node (lf 10551960982613844508694) (lf 8486529212276024311894) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12027736542807803314182) (lf 7010501415318493364236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870067985174806694) (lf 8191246169420499304480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383))) (node (node (node (lf 204817) (lf 1144037459715145824) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 1022413882368851988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 8560172033800502018062) (lf 1728595) (lf 1728595)) (lf 2007267)) (node (node (lf 1204243) (lf 15435874350) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 124805576097828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52233044189211) (lf 8560262109091584475156) (lf 52233044189211) (lf 52233044189211)) (lf 8523817073)) (node (node (lf 102264984453258) (lf 1144016568390189114) (lf 102264984453258) (lf 102264984453258)) (node (lf 1423171021246464044) (lf 1044959922884509788) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555800609) (lf 7010510430214329516058) (lf 53332555800609) (lf 53332555800609)) (lf 3391803)) (node (node (lf 55528357404707) (lf 8486529217773582450784) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047159881) (lf 1044912086343712780) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110232232) (lf 8117423166527531106340) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424627))) (node (node (node (lf 1384593) (lf 139647037456504) (lf 1384593) (lf 1384593)) (node (lf 34637904994343) (lf 1022405086409916438) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132995510293) (lf 7010456383720266088468) (lf 51132995510293) (lf 51132995510293)) (lf 8121131093)) (node (node (lf 83418980840614172431630340) (lf 117659824472116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 1044959919260631078) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 7969714098252183502870) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260681)) (node (node (lf 4093911061) (lf 1026938369496236116) (lf 4093911061) (lf 4093911061)) (node (lf 139650796044470) (lf 666609714691473420) (lf 139650796044470) (lf 139650796044470)) (node (lf 811075) (lf 8191210137324945391642) (lf 811075) (lf 811075)) (lf 3342663)) (node (node (lf 8412526040113757855876) (lf 139653278580836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13758980235) (lf 7010429358823966933006) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 8560280133385698639910) (lf 1958059) (lf 1958059)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 1144014369970962486) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 124803965485068) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 8117261024846317568014) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 8191345261806441168952) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 126455380754476) (lf 5167521805) (lf 5167521805)) (node (lf 3691421747) (lf 84669039607834) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 747678906030800916) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 2214797335) (lf 8265105215404137693238) (lf 2214797335) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 108858295500860) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 972859988790181910) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 6375612431) (lf 16107044948) (lf 6375612431) (lf 6375612431)) (node (lf 97926090784102505085681668) (lf 8117261023746805940236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8117396142730743578656) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 1351813) (lf 1026938371845161046) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 1022424877082640398) (lf 3959791659) (lf 3959791659)) (node (lf 1974473) (lf 747675607495917582) (lf 1974473) (lf 1974473)) (node (lf 16175177905) (lf 8117540278809540624454) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473613) (lf 102262634922030) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 137999447195680) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769429) (lf 972858889278554132) (lf 66526963769429) (lf 66526963769429)) (lf 2056379)) (node (node (lf 12416458905) (lf 112162668904506) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1022438074846249028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114603743) (lf 6493974574551758274586) (lf 17114603743) (lf 17114603743)) (lf 3359031)) (node (node (lf 794657) (lf 126458199326806) (lf 794657) (lf 794657)) (node (lf 127008023060679) (lf 792710504258076684) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 8560280130087163756576) (lf 66528037642343) (lf 66528037642343)) (lf 3260777))) (node (node (node (lf 598041) (lf 1144039658604183652) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 124804502355988) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 8560289127390813863950) (lf 5704933395) (lf 5704933395)) (lf 2023651)) (node (node (lf 10134659219) (lf 139646433427502) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1022435873675477028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584816600607743361050) (lf 6493947550754970746902) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 211114689233008)) (node (node (lf 981886983751221386) (lf 112158239785036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 5903597691702104670220) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 7010555466210603302938) (lf 15101321437) (lf 15101321437)) (lf 3522875)) (node (node (lf 88255274414891845003001860) (lf 126458870415456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 8117450174931155845132) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 828753594928267302) (lf 909355) (lf 909355)) (lf 3252619))) (node (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1022418280549646358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974708232082422267924) (lf 6051252713483388846100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7852433461)) (node (node (lf 810731505810817156) (lf 9371972909123995729972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 1022425978875985968) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817037) (lf 6789140491931134230550) (lf 53332555817037) (lf 53332555817037)) (lf 3326229)) (node (node (lf 6241624097) (lf 14630469716) (lf 6241624097) (lf 6241624097)) (node (lf 12416589985) (lf 8117234002149041668108) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 8117459189826991996954) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 88859811120682653817520134) (lf 1144040757646000230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 5682272792713718054926) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 999895880608219184) (lf 1663147) (lf 1663147)) (lf 3277185)))) (node (node (node (node (lf 1335435) (lf 963882479503720524) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1022438071088152588) (lf 11342766245) (lf 11342766245)) (node (lf 1827019) (lf 6493974567954688507918) (lf 1827019) (lf 1827019)) (node (lf 16175194343) (lf 999903577189630012) (lf 16175194343) (lf 16175194343))) (node (node (lf 918813498284261508) (lf 1144008871808794668) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282405043) (lf 1022424877887946778) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 7010555462912068419604) (lf 135804116066455) (lf 135804116066455)) (lf 8121147481)) (node (node (lf 3825410069) (lf 123157516910646) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 124809334456380) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 8117423158830949711894) (lf 69825498701911) (lf 69825498701911)) (lf 3457325)) (node (node (lf 6375563287) (lf 8265123247394833252438) (lf 6375563287) (lf 6375563287)) (node (lf 125907840311491) (lf 6789122472035066576908) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 990879885126238240) (lf 131407277777095) (lf 131407277777095)) (lf 3375461))) (node (node (node (lf 319495) (lf 117656804851798) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 1022439170734014478) (lf 11611234443) (lf 11611234443)) (node (lf 15101173961) (lf 828740400788733966) (lf 15101173961) (lf 15101173961)) (lf 958515)) (node (node (lf 11879456911) (lf 688174) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 1022438072430329888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509721) (lf 7969849205141493235732) (lf 123709622509721) (lf 123709622509721)) (lf 140204310388927)) (node (node (lf 1269787) (lf 119859250413626) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1022438074980466758) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17114587351) (lf 7969714100451206758426) (lf 17114587351) (lf 17114587351)) (lf 3522871)) (node (node (lf 123156108083344) (lf 139652339056726) (lf 123156108083344) (lf 123156108083344)) (node (lf 15503909063) (lf 828739301277106188) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404901) (lf 8191147092427720228900) (lf 132506789404901) (lf 132506789404901)) (lf 3457387))) (node (node (node (lf 1253511) (lf 15436128358) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 972858890016981012) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 10403111059) (lf 819754096281436212) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930775) (lf 1022418281623388198) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 8117261029244364079126) (lf 122610379350171) (lf 122610379350171)) (lf 3293443)) (node (node (lf 6241394715) (lf 117661435084876) (lf 6241394715) (lf 6241394715)) (node (lf 4228309039) (lf 639588116927201292) (lf 4228309039) (lf 4228309039)) (node (lf 15101321377) (lf 8117396139432208695322) (lf 15101321377) (lf 15101321377)) (lf 3178821)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (node (lf 1777865) (lf 8191327223218675843084) (lf 1777865) (lf 1777865)) (node (lf 109412288176133264657432618) (lf 990883183661121574) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3187075))) (node (node (node (lf 1812045835) (lf 98967589650476) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 1022425977131155478) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 720657308266528788) (lf 52232775720983) (lf 52232775720983)) (lf 8523817079)) (node (node (lf 5838921751) (lf 12080578612) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1044959919931719728) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 747680005542428694) (lf 6241869901) (lf 6241869901)) (lf 3473693)) (node (node (lf 6241624077) (lf 15033172052) (lf 6241624077) (lf 6241624077)) (node (lf 12752126112) (lf 5903633720499123699724) (lf 12752126112) (lf 12752126112)) (node (lf 107598678076773038304280644) (lf 8191345245313766752282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 819747502366670982) (lf 17046683768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132458639373) (lf 675618013457858574) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 855785088431390776) (lf 7584194605) (lf 7584194605)) (lf 11543830572)))) (node (node (node (node (lf 1597603) (lf 117656670355540) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 1022399588314824718) (lf 11879653541) (lf 11879653541)) (node (lf 1630351) (lf 7969714093854136991758) (lf 1630351) (lf 1630351)) (node (lf 1958119) (lf 990910671452045372) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 1080962874132037678) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 1130524463084568602) (lf 12550856883) (lf 12550856883)) (node (lf 9076770979996205891734) (lf 828743699323617300) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8120901689)) (node (node (lf 5973155865) (lf 125356540198966) (lf 5973155865) (lf 5973155865)) (node (lf 12416622745) (lf 127558583386172) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 8191237156723686408214) (lf 6376087639) (lf 6376087639)) (lf 3457327)) (node (node (lf 4228046863) (lf 8486511197877514797142) (lf 4228046863) (lf 4228046863)) (node (lf 1026932878448541828) (lf 8117288045344570212364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 7969849211738563002400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506533))) (node (node (node (lf 1368199) (lf 14630821978) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1022405086275698708) (lf 1417261) (lf 1417261)) (node (lf 16174915729) (lf 990869989521588238) (lf 16174915729) (lf 16174915729)) (lf 811059)) (node (node (lf 1187981) (lf 14630469678) (lf 1187981) (lf 1187981)) (node (lf 99517816152213) (lf 1022408385884373028) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311374549144) (lf 8117450179329202356244) (lf 119311374549144) (lf 119311374549144)) (lf 1148555360443678910)) (node (node (lf 6107389979) (lf 9371972912422530613306) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 1022438076188426328) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338137) (lf 738675005310926874) (lf 6510338137) (lf 6510338137)) (lf 3277113)) (node (node (lf 12013838499) (lf 126458467762266) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 855760899175579660) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 855774093315112996) (lf 132506789388457) (lf 132506789388457)) (lf 3457393))) (node (node (node (lf 1253509) (lf 16107233392) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1130524462681915412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 8191029990041315360788) (lf 46734814781461) (lf 46734814781461)) (lf 1728691)) (node (node (lf 14161240211) (lf 1008905279020630068) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1022424878693253158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245001371) (lf 6789122477532624715798) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 4093861901) (lf 131955086458956) (lf 4093861901) (lf 4093861901)) (node (lf 12819325111) (lf 5903624713299868942348) (lf 12819325111) (lf 12819325111)) (node (lf 15101272225) (lf 990876586591354906) (lf 15101272225) (lf 15101272225)) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 131956697071716) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 5682263785514463297550) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 8117423167627042734118) (lf 1941675) (lf 1941675)) (lf 3383707))) (node (node (node (lf 11476770955) (lf 94566053740588) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 1130524462816133142) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151126) (lf 8117288049742616723476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800679)) (node (node (lf 118209782145171) (lf 837769594302578742) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1022424879901212728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 792716001816215574) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 2214813719) (lf 125352379449428) (lf 2214813719) (lf 2214813719)) (node (lf 13356277955) (lf 8117243009348296425484) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 6789149504627947126816) (lf 134705812644037) (lf 134705812644037)) (lf 3539287)) (node (node (lf 1035927981061849222) (lf 1022399588180606988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 8117243010447808053262) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177957) (lf 999900278654730296) (lf 16175177957) (lf 16175177957)) (lf 1105966))))) (node (node (node (node (node (lf 1204357) (lf 963870384741597238) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1022413881831981068) (lf 7046766631) (lf 7046766631)) (node (lf 13758931085) (lf 6789095451536813932558) (lf 13758931085) (lf 13758931085)) (node (lf 15906480301) (lf 8117450199120411656248) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476885643) (lf 9371954890327439704108) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 1022408385213284378) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881943) (lf 7969732111551181389844) (lf 122610110881943) (lf 122610110881943)) (lf 17114783975)) (node (node (lf 963870385950048390) (lf 1035927976699134006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 138001460478012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160135155916) (lf 8117396137233185439766) (lf 123160135155916) (lf 123160135155916)) (lf 3326245)) (node (node (lf 4228128791) (lf 15435874388) (lf 4228128791) (lf 4228128791)) (node (lf 8338874188302428700867) (lf 693631312455745548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 8191147090228696973344) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391835))) (node (node (node (lf 565253) (lf 139647037456468) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1022413881966198798) (lf 15637881001) (lf 15637881001)) (node (lf 1843405) (lf 738668408241160206) (lf 1843405) (lf 1843405)) (node (lf 16175194345) (lf 8117540277710028996676) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731791) (lf 100063611633710) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 1022418281220735008) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 8560117993903508357140) (lf 48934106603593) (lf 48934106603593)) (lf 1007675)) (node (node (lf 10805780629) (lf 12214796342) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 1044959920871243838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 8191345243114743496726) (lf 140202833862875) (lf 140202833862875)) (lf 3375413)) (node (node (lf 10551960982613441822734) (lf 1026938370838528086) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 98531217821732469624815622) (lf 8191093036038052151308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8117540257918819696672) (lf 1908841) (lf 1908841)) (lf 3539303))) (node (node (node (lf 335889) (lf 1035953267547095140) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 828743701940862996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 8191327224318187470862) (lf 5839167571) (lf 5839167571)) (lf 2007251)) (node (node (lf 1543675923) (lf 131949449314350) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 1022421580024102948) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357961290) (lf 8191345242015231868948) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523817057)) (node (node (lf 119857170497674) (lf 139650460008506) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564735) (lf 1044959923018727518) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 8117315074638915878938) (lf 6510321697) (lf 6510321697)) (lf 3440955)) (node (node (lf 55528894341157) (lf 8855464099248444571744) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 7969849200743446724620) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 8191210142822503530532) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473779))) (node (node (node (lf 1646737) (lf 17046683653) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 1022407285433204758) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 8117261028144852451348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131061)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 96763667513392) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956382669815962) (lf 8117288050842128351254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293449)) (node (node (lf 6241394709) (lf 1035945568885194836) (lf 6241394709) (lf 6241394709)) (node (lf 12819308721) (lf 7010429357724455305228) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 8560145018799807512602) (lf 811043) (lf 811043)) (lf 3440973)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 7231790287708884205582) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 8191183127821809025072) (lf 1859787) (lf 1859787)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 963872583899070522) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1022424876948422668) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 8191048001141289992206) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 8560289150480558047288) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167751181) (lf 9371981911925203976236) (lf 5167751181) (lf 5167751181)) (node (lf 3959857203) (lf 124804905009178) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 7010510426915794632724) (lf 122609976631447) (lf 122609976631447)) (lf 16577781943)) (node (node (lf 3825410071) (lf 963870383869182006) (lf 3825410071) (lf 3825410071)) (node (lf 94300641405253634983526424) (lf 118753900298300) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690034775) (lf 990874387568099350) (lf 53332690034775) (lf 53332690034775)) (lf 3326247)) (node (node (lf 6375858209) (lf 983124) (lf 6375858209) (lf 6375858209)) (node (lf 97926681079912863791333380) (lf 8191048000041778364428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 8191183119025716002848) (lf 57731273252903) (lf 57731273252903)) (lf 3539291))) (node (node (node (lf 1613957) (lf 1035945571099918422) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1022425976594284558) (lf 3959808043) (lf 3959808043)) (node (lf 1974497) (lf 792711603769704462) (lf 1974497) (lf 1974497)) (node (lf 16175145137) (lf 8191345279398627213400) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288604689) (lf 12482723886) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1022424878290599968) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 990873288056471572) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 14563942553) (lf 1008908577555513402) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1022439174357893188) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 6789122479731647971354) (lf 14967070935) (lf 14967070935)) (lf 3408183)) (node (node (lf 6509830161) (lf 1080981566367072342) (lf 6509830161) (lf 6509830161)) (node (lf 14430036163) (lf 7010555458514021908492) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642341) (lf 8560289137286418513952) (lf 66528037642341) (lf 66528037642341)) (lf 3309929))) (node (node (node (lf 79791760605869320014184452) (lf 1144039658738401380) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 1022421578950361108) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 5903633724897170210836) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 10403094675) (lf 17046683694) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296204436) (lf 1022438072698765348) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825607806998102042) (lf 6789095455934860443670) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 211114689167456)) (node (node (lf 2214813717) (lf 13690896460) (lf 2214813717) (lf 2214813717)) (node (lf 4228341807) (lf 6051171644292049518604) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212065) (lf 8117360110635189665818) (lf 123710025212065) (lf 123710025212065)) (lf 3244349)) (node (node (lf 99517413499043) (lf 9371981940512506298464) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646789) (lf 8560172032700990390284) (lf 1646789) (lf 1646789)) (node (lf 811083) (lf 7010591501604692099110) (lf 811083) (lf 811083)) (lf 3408249))) (node (node (node (lf 7379454317793767374980) (lf 11543101484) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 82470016352278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400518164) (lf 6125039689778361270292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443547829)) (node (node (lf 98966046916740) (lf 126455917625396) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669479) (lf 1022435874480783408) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321755) (lf 738672806287671318) (lf 6510321755) (lf 6510321755)) (lf 3162391)) (node (node (lf 4093812749) (lf 1026943867054456916) (lf 4093812749) (lf 4093812749)) (node (lf 104465954111648) (lf 8191020978444014092300) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859747) (lf 8191246166121964421146) (lf 1859747) (lf 1859747)) (lf 3424597)) (node (node (lf 88859811120685952352403462) (lf 139653412798566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504331) (lf 5903633721598635327502) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 8191210149419573297200) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3342721)))) (node (node (node (node (lf 1597579) (lf 13691297868) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 1022439170599796748) (lf 11879653543) (lf 11879653543)) (node (lf 1663119) (lf 6789122473134578204686) (lf 1663119) (lf 1663119)) (node (lf 17114734831) (lf 1044939574134423612) (lf 17114734831) (lf 17114734831))) (node (node (lf 7527046280383705464964) (lf 139649520484396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 972862188551864346) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571270) (lf 8117360107336654782484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121147449)) (node (node (lf 5972893717) (lf 9371954895824997842998) (lf 5972893717) (lf 5972893717)) (node (lf 12416639145) (lf 138003473989692) (lf 12416639145) (lf 12416639145)) (node (lf 6510338135) (lf 8191210135125922136086) (lf 6510338135) (lf 6510338135)) (lf 3506477)) (node (node (lf 4228079631) (lf 119861129461846) (lf 4228079631) (lf 4228079631)) (node (lf 918844288368394372) (lf 720652910220017676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777063) (lf 999887084515196960) (lf 131407277777063) (lf 131407277777063)) (lf 3391845))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1044959917650018318) (lf 12550758563) (lf 12550758563)) (node (lf 16174915785) (lf 7010591488410552565774) (lf 16174915785) (lf 16174915785)) (lf 974947)) (node (node (lf 1187983) (lf 139646433132590) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593222676) (lf 1130524463487221792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687688) (lf 8117423157731438084116) (lf 123159866687688) (lf 123159866687688)) (lf 140204310257855)) (node (node (lf 483355) (lf 123157785346106) (lf 483355) (lf 483355)) (node (lf 1126004372998013082) (lf 1022439174492110918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1144037465621479638) (lf 8117288053041151606810) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178809)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 7969822179145682452492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 828752495416639524) (lf 132506789404873) (lf 132506789404873)) (lf 3539307))) (node (node (node (lf 1384583) (lf 15436144742) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 1022435872601735188) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 675621311992741908) (lf 14698569923) (lf 14698569923)) (lf 2056371)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 91266109374502) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 8191048005539336503318) (lf 121510733439131) (lf 121510733439131)) (lf 3416479)) (node (node (lf 1812111373) (lf 119860458373196) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 7010402336126691033100) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305049) (lf 8191183115727181119514) (lf 15101305049) (lf 15101305049)) (lf 3195205)) (node (node (lf 125905692598437) (lf 1035953266674679908) (lf 125905692598437) (lf 125905692598437)) (node (lf 1908937) (lf 8191345237617185357836) (lf 1908937) (lf 1908937)) (node (lf 1958125) (lf 999890383050080294) (lf 1958125) (lf 1958125)) (lf 3219847))) (node (node (node (lf 1812062219) (lf 9371756731943835041836) (lf 1812062219) (lf 1812062219)) (node (lf 11215841098488869093392) (lf 972859989528608790) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 7010483405318030360596) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 84023517546404981246148614) (lf 1144013269855305780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 101161714024504) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555767885) (lf 7010510428015306260502) (lf 53332555767885) (lf 53332555767885)) (lf 3490077)) (node (node (lf 10478164998020239933460) (lf 1144037459110920276) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 104465954111648) (lf 6493929530858903093260) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076773038304280612) (lf 8560289133987883630618) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 1035920284480454790) (lf 16845135932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153092) (lf 7010438366023221690382) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315693645) (lf 882806686598266936) (lf 7315693645) (lf 7315693645)) (lf 9060384814)))) (node (node (node (node (lf 7158066364012550996100) (lf 117656804573268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1022401787338113038) (lf 12416524453) (lf 12416524453)) (node (lf 1958111) (lf 8117288046444081840142) (lf 1958111) (lf 1958111)) (node (lf 2089199) (lf 1044953867785797692) (lf 2089199) (lf 2089199))) (node (node (lf 3154255887) (lf 12080021550) (lf 3154255887) (lf 3154255887)) (node (lf 12282388643) (lf 1044959918455324698) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061472918) (lf 7010591491709087449108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66527500640313)) (node (node (lf 10268893333) (lf 9371972910223507357750) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 1022424880303865918) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523604059) (lf 8117459187627968741398) (lf 8523604059) (lf 8523604059)) (lf 3522863)) (node (node (lf 6375530511) (lf 8855446079352376918102) (lf 6375530511) (lf 6375530511)) (node (lf 1026932878649892996) (lf 8191075021639542636556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394278) (lf 8117423164328507850784) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359079))) (node (node (node (lf 1630343) (lf 14630838362) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 1022407285298987028) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079625) (lf 999877188910546958) (lf 16175079625) (lf 16175079625)) (lf 679987)) (node (node (lf 11879587985) (lf 15033172014) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 1022413883442593828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 8117459186528457113620) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443547838)) (node (node (lf 6107389979) (lf 126456320278586) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 1022439175700070488) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018337) (lf 8117306067439661121562) (lf 53332690018337) (lf 53332690018337)) (lf 3309881)) (node (node (lf 11476983971) (lf 131956025983066) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 972854491232043020) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 972867685371576356) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3482023))) (node (node (node (lf 1384581) (lf 983045) (lf 1384581) (lf 1384581)) (node (lf 1062946280693907596) (lf 1022439171136667668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076869) (lf 5903651739295679725588) (lf 51133264076869) (lf 51133264076869)) (lf 9224480056518695862450)) (node (node (lf 7748434236364146507923) (lf 1026919677798547508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1022425978204897318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 720658407778156566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3383707)) (node (node (lf 6241345549) (lf 13691191372) (lf 6241345549) (lf 6241345549)) (node (lf 17114325179) (lf 6124985642184786214924) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764448) (lf 999883785980313626) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211591)) (node (node (lf 8412490009117514285188) (lf 9372026978707803340900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679563) (lf 5903624714399380570126) (lf 1679563) (lf 1679563)) (node (lf 1958115) (lf 8560145025396877279270) (lf 1958115) (lf 1958115)) (lf 3408255))) (node (node (node (lf 13624254603) (lf 8265105209906579554348) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833321) (lf 1022439171270885398) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215052822) (lf 8191075026037589147668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523800663)) (node (node (lf 819738705199775878) (lf 102266795671606) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1022435875017654328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 8117360108436166410262) (lf 123709890977997) (lf 123709890977997)) (lf 3178789)) (node (node (lf 2214813711) (lf 15301640276) (lf 2214813711) (lf 2214813711)) (node (lf 13624713411) (lf 8191029985643268849676) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 747685503100567584) (lf 134705812644005) (lf 134705812644005)) (lf 3178841)) (node (node (lf 1384489) (lf 1022401787203895308) (lf 1384489) (lf 1384489)) (node (lf 13758980237) (lf 8191029986742780477454) (lf 13758980237) (lf 13758980237)) (node (lf 16175177933) (lf 1044936275599523896) (lf 16175177933) (lf 16175177933)) (lf 139647037456430))))))
set_option maxRecDepth 524288 in
private def p25971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26204ac02901290e1e2b6838681df00ac07740eb805603aa2d2c56b0b49392e0158e4a820300ec08041038076040a083c03b020d041601d8104814300e405040978052025a04dc029013503b601580ec81ff00ec07f40f1805603c22c3c5690b0d16262b485888b4715ac2d145a18ad616822cfc56b0b3d16762b5859c83bb00b40ee41e5805a07920f0c02d03c1078e01681e2873300bc1cc4397805e0e5a1cec02f07390e6e017839a873f00bc1cf43338d5a0cca19ac6ad06690cde356833686731ab419c458b8ad2162a772c6ab1dc91ece01e87b29d37027c74d46d18da2000a042c0a1010602142f74f4b89aa05221c1c3b70ada0e0c32f44558bd208e411b865f08a7114c22a801e811717a42f3808b1d713d2630785929e8f1a9435389349e8b146428f89b69e8700fc24c425d8ade17a40f0825c9e8315842b189d89e7f32f44a784f312ad3cf60a7816317192f5e5eb816702d62dba5ebccc702c62f5a79dc03b007a0c1a79ccd3719ce064460f4f37801a003c0a34cbd89fa13d44b64bcd997a35a40ab8bcc8e87158c308868303d2164a36fc6df0e853cd6759826c9e6707a46e94f319e46318a38ac7bf0e293cbe0ab8a829e5b07a46e74e41845e3902795c27304d93ca630a86309e4f0d8c78d4f25889e146c2644f239e422e5c0ab8d309e43053c0b18b869e3f1a9c117834906493c762ae81b49d6b0a0c1314e659cca1902137c6110d0607a475a826e9e37185c35e4f198c2a167a3cdc7bf0f353c0e30785908393013c78181c89e2f048c03746ef8faa1bba3e1c7d90f861902375c7d70dd513b678b84ed12b213c44ba44ed89d613b44a74f17936e255c27b896c9e2b1cec3904441888201ba789c349119d1cc63e887309e2319ac3e2c7d10f8a1902787c7a50e913c361a4892a9e1704bc05f806e9e1303040374f078c5e0de2782c76b08d53c0e38086e2909f391439747038f9a1c0a426c84d109e01ba780c1e706053bfe098806e82971aac35681498296004c0a44efd850e0a140374efb860e0bfc06a812302013be610481c89def1aac30f83e90d86193c26f4ee98d56138c27085e31dd13bd677284e50bde116422b82350462007a779c6a5052204fc72884c90e9a1d4c3c74ef18d521a1c30d86bc9dc71a1477147798fa21de276ecedd0d793bbe061806e9cdb1a9c09e84f51cd93bb63a9874c9dd71ccc3d2c7bf0f493ba632786c29dcf3ae42f74ee58bce19642724ee381ea0b82770c6ad053a0d7419d4edf87a601ba71cc6ad1c6a0ce471c82a3054a3afa372c6e5009d38d635685ed046e08e471a473b8f9a1cea39fc7910e7d1c46227847c8dbf1b7c388449f8d5a185c24f4edd8ca20cca3dac7b50ba93b6e30b86ba9db318041f48ec89d7b1ab432e82a3054a3af42734ed78d5a138432e833a87d70fac3bc47858fba1e12730c6ad02860fbc7308ed58d5a08e40a183389da7019c03581b49da3185c3604ecf8c323a0274cc04f1d320c4a766c0d5020d12ee252847c896f12dc03584ba9d9703d41aa81e919ed127e1af86c08933127c32784989d9318642f743eb8fa21f821f3c3eb07ce007a763c56b0c3a0ed434685a49d8b1a2435d4ec3979605bc70a4ec1843608542c347b38ad615bc0fb478d8dbe1ecc2ea46db8db61e323c3c7d90f0d3afe1f78ebd87da007a1f2c3e507c2007a36bc6d70f0d3aee00d81469d7315b42b7801e8ed31efc3b44eb78c0e3a0238fc44909e2131a36ec6dd0e3d3a9e14e8ea69d6b164c759c71b0f471f443d14eb1845e09b2757c22b04ea09b2756c5e50bae096a2f0c5e50bc20cca755c4b300dd3a763598e9d04d93aa62ea878b0f7e1ed2753c5e50bc20d741994ea58506096a751c22f05220cb2750c12501fd1c763df871c9d3f1a8c117835104e21acc74ec71d0f7e1f8a0fac03d03e93a6e188804f1d331cf4372c7b90dc9165e01e859703ed0b3e016821503720782162c2c50c920b3a74bc03d042e07d274ac45109c13a4e06980d10cbd3a4614b83329d1f03fc34881009d1b0a541804e8b8ca2197424b4e89805604a40374e878372077c0ee866f05913a160dc81de9d07085c10a825a9d031ab411985ee9cff00f410c806e81d3033c0744e7d841e0c3273dc145028e0cc426e85ee9cf3033c09480e89cef0f8c2f74e75807e0f340374e73819e0afc0744e7181260254737c60704b5024e01480928e031f5c380475d842a00f40dc81f88e8b00f410b81fa8df31f543ae4435886a01ba0d3c32d034e1d143ec86f89cdb0cac31f84cc9cd71a8c34083590d6539a61eb806e9ccf19041928e658f8a1f443a34e4b819a03ba3b3c6ab0a4a392a36cc6a306a6394c72386b287f713f41c58669011e15842bc87990db21c4c3b38e430ba60fea731c7dd0e851b5e36b87de9cc3197427345c18b82139a72fc3af003d39763568233066d390e2fd8e429cb7038c2354e59852e0b322c2c5690b09395e348865e9cab1aac1f184e49c771aac71d4e538d460d4c09b8341045a0ca2728c13f0659393e07a81a49c9b1aac228852f1c970fa426f4e498d56114429783e909cd391e3ef8e458fb21d12721c08f0491390614783249c7f0f4c2e24e3d827e08bc264863f065938ee1f4845109cd1f6e3ee87da9c73139432e83389c6f023c0bc4e3589ca170622b8459003d16fe2df806d0b81) (q (ReplayFast.packedGroup 6 0x40ae12881dea05329841578ad089030e842404e578d5a0a7472b5027825603c280fc7e120293f5609784b900ce06d225dcfd50a4a12ea805c2a5067112ee7ea84d52016407c4e889b10cfe402449288c9202a1f843bc80f509762632805d00b13e5396e2528e5aa04b111c23550238172026a810c1210209407e2978fd4a03b18740f985a4a03718742f750198e5a1c9a80bc081028d40561ad90138c261aca808c1911835403e07182b0a01b0d7c801500b86be3f5426a90029fab3f544df5009853a0d7419a50078a621412802c4471f79400e19a83370ca2179435e50018bee15e27ffc0d502013ff614682dc86c71a2c1b186bc9ff7179419d4e878c263a1a7fcc29d06ba0cca7fbc61d0d1a0ed42ce4ff587b2171a335c1c70cd615da7f9c28d0f893fc62e9832c9fab130c7ea4fef86ba0c541b94fed924a3fae34583611fd3187c35e4fe7869e358a7f2c6770f893f8e14f81f69fc30d3c11787d89d4f0d8c3458ea70d793f7e14e83329fbb04e47edc449099115e61c585789fb3076c1664fd7852e115474845cd85220d2c2e64fd58a0a3f4e21385089dc707a47714fd187ce17ba7e7c7350c813f36390873b06253d463378f509f97115419c45e18d7e1b0432885e09f9319bc2c24fc783d20b6a7e2c35f1f87187c3604fc180f2007a7dfc1ad1a71231e30988c69f7b03d47ddc4a908f93ee625484669f6f047c07f4fb5852e0ce22e6c78f0db63bb43f287d90b9a39aa7d9c6c713e13ec60ed85869f5f1a0c0f487431dd73bac16d4fad8ac61a0c3e24fab852e0cd27d4c239066d3e9e07a8d129f4b0a447714fa380da01a4260477b8ef611f27d0c0f50d0a12ee22384ba9f3f17b412f4f9d81ea1a143884f9b824a0412455c355069622aa7ccc8f3067e25027cbc60303bd3e562278e73845e39ca7c9c21903f53e46032806903693e3e32186490bc21af27c6c8f306862242773c14302820cc47734f159e2a09ea7c5c06308853e2609b83269f0f0a5c1644c479a4a06146234f85824203fa7c1c1db1f0318142c54f7f84660cca7bec2970cbd3dee1198e909ef301f40494f77839e096a7bac12d00dd3cf61f18f3c9ee713d42654f7187020e5a7b7c6870c361aea1f5c3eb08f93db63cd85748eeb0e2c2fb8669088e119c3b8876b0f361dd42ba847b0b4e0e842ce4f6b8db613227b4c1bd03b91dee3bd87b69ecf198c22784a91e493d9610d85c69ec7086c0fa43ab80d6114471d83ab0966125c24c8f6181aa3a3a792c38b1e493d7e04080a09ebb03547adc12301fd396e2238e5a9eb3089c2e24f578ef21e22392c7250dc53d5609480ec9ea73a4c0764ef38b5638ce2fb8ef29c1f1a7434c8e0e9c1738cc7054f2589e23c9438f4f5183b60b1a7a7c7df0f0e1c7a377c0f70dde1b5271bc1ad1c6d3d262ba84670ee61e72719c69b1c65131e1ee84c69e7b13fc26f4f3b8c3e14b435d4f27850209f40374f2588ce3c863b787889e071a2429a8ea29df7035407f4ef98dc61c9413d4ef58a46114426f4ef3871615d276ec0bf03693ad6117832c9d5f08942e24ea38c3e1aea74fc6d10da91c7e1ee871e9d3b1aac77a4e878d463a720d3c6a7034d38f61a78e3c810b00e4042425d8ad20972736c3dd1cd939ce1a58ef29ce33cec77d45c18d561702728c02d1d0d39060148e7084df158c13747ef8d523b723eec6131d3d0fee2fd83fa8fb31a9c72847d78ac63d223eac6a91e4d1f460b38f3c8f9b059479047cb8d4e39023e4c5631e051f1e3008eb48f831a8c79247bf804a3be23dec60d1d5d1ee61198e828f5b0d24751471f8d4a1c7a3cfc1291ce50ca635383288aeb15842ba45918ac616420e5c0250395073601281cc871f009c1c7438d804e0e321c8c027072103de01980f681cb008c07241eb806a07aa0f6c03503d907be01a81ee874b00dc1d243a7806e0e9a1d1c03707450ea601b83a88b27158c2c9476d8fb21db23cbc7d90f2d1b9e3ee86e68f271f743cf47758fba1dd2396c7dd0e591d863dc87ac8e471ee439147538f9a1d8239ac7530e691bf63a986fc8ef71e4c3bd47738f261dca37dc7930df51bde3c986f68f6b1efc3da47998f7e1ef2394c7d10e511dbe3e8876e8eb71f443cc47518ea21d6a3d8c7510f611ebe3a887ee8ecb1d443b247918f221eba392c7910e491c363c8870c8e0b1e4438246d38fae1b4a3abc7d70ead1b463ea86d08e131f5438446418f9619023dbc7c90c811ba63e386408dcf1f0432045d58f6e1752027c6e9009d1b8e373804e8dc31b8c02746d58dc2013a001c6d500051b4e36980028e9b1d343a987e70d650c963538324865b1a9c19643278d4e0c9a195c6a706551ace35186b289971a9426544cf8d4a133a263c6a5098d132635284c8899b1a9426645778ac215da2bcc5610af13a8601d8ea09e371aa478d4f198ad63c62768c6a91da13b6e3548eda9def14cc77b4ec58d523b12747c03b1d1d165e10b85969e9b08540fa4ec18ad23b02766c03b1d993a563558e949d231ab47484e85842a3a1273cc02b1cf103a601580e883ef00f40fb41f9807a07e20fec03d03f90ede01f83b68d7f1aa435f46bd8d521af2360c6a90d811aee35486ba8d871aa436141fb807a07ea0efc02d03bd138e35584e289c31aac270433b8d5a0cea273c6ab09cd137e35584de89cb1aac27240998052) (ReplayFast.packedGroup 6 0x3bdc8ca918d132546561a3836106be242449888b50d4e04dc14887ad0e8e1cc429984df1ede11444c38ee312d5464e00b801b08ae05142724ef79dee264c27d894f231b10a48c64ef789d2462c77b896ca32302e48c7c07b0125462e277918aa31b1b244c6518b89e625d28c4c12305d203fa8c3c7830961238e34f82ad11c5025e2038096a0c303748305185814a2eb28c1c6030b0d460612785eea2ff0c1404a517d879601ba8bdc555036945e63b2804ea2ef1a642585103817a440a8bac3d70c0a18ac2e3517380260282131c559025e130212cc2590bba098a379c0f70de60e9a8b8c68f0b85108e0978422a2df1354282516d8026024a8b5c131063d45a61bd83a2a2cf02e42068094a2cb04c48b1c3d90979458605c8094a2bf02e4049515d86fa0f1c1cb515b8d1214d435f5159844e01ba179c2f305f2197a058c079016202528abc40701290bae066810085c70bac171865ea2ab088473a515387aa157425f515180f639028a7c0cf22494536003800f00dd452e002800d00dd0b0674980ea85730b0415c865ea293018c03384c086ff0dfc1cc5147857207828a2c2270b850b0e07682bb0586197a244c37d072e12248a1c427096d450603e807f0bdd44fe2439134a27b0f5409284870971414e1e99052a1930854864513b80ca01b404b9139802e0e5a89bc37b0b1e0e9289ac1251ffd44ce0588092884700a405c806e882f105c21185ee871b0eec1bd83a3071a1d5c3af51318a9e06d2897c57f059d44b6371873f061944ae38681eca253123c06c8100a24f03547505125825603aa891c201036e0732890c227043e161a734c0c31cd1447e01383c10dc941461e79050a23b0b0c86d47cd8f9a2d6c0a98b64a22344440b4815313fd446e12d82610176025288cc4771501445e2bb87978f2e1e82741ce8303ed2d1e5a0853f168d44560408eb8a2272c740a98a9ea20f00ec01e90409583441c5608af9055e29224bcc5ad12f1444654781511419443e57c816914114436016802904c1442e372869f0e7a0c4a80dc5690ade406a4d7c12b098126ae2b4856b135e26ac4d35109823e03340755107a20e29341548a3ea20f0aac1568ac4a20b2b641558a40a207102404a41c9836e0722880d10102ca054c51d5101949a053c547496592ca25a2529ca53141a058c5264a5382ca294a87fc00d00a6025287ec2bf138d294e0b489fa890b0f2c2424a3994a611dc51c50fb8f6a1d2419550f984ce28da52fc46314bd43de5278463163d43d609380f0864f0c9c0bb90f38dee1d2a4c2c97d0b522612878c0cf01dd2cde05286e4939703a402a90d0938f15a42b78b36938b271c4e285af1395271e2d585ad138d43be7318726a1db004c04a50eb8ae62aba4b3c549157525962b4856b12ce16ac4b250e98c9a196424e841909352c0e58186990d362bfa581cb030d3a2d02873c5d3099943962b4856f044207827a4c5f707163d22871c5690ada0e6a242c56b0ada12141db50e184fe089c31850df85ae2992868c02b21a143765688a61055a2c0a86dc12901e143661e780bd080e110a86bcac10ae62bf2869cb4502aa434a836c0bd20d92cde10f81e094ff2cdc59f847714fd435610b81f6a1a72a7c5a2816702d6298450c90d1819e01ec75c4fb18cde3ec2867c6050b0943361e584bc892b124424a865ea19708640fc50c9837207726e4c26b1b91431e14e868f0601431615182370665430e2d28f630b3943062c582210b0934f669e8ba302ae320a844c663211142fe06080c306e9370e5e18dc3048237b285ec0b31ebd42ee31686290bdd3af632e8ebca17317b411b82390b8142de22784cea16b00640f050b18c2e42c2859c1210201136e32e84d109b638d419d50b186be1af2857c6890d7d42b609181049d7b139c1f78ebca157114424b50a9839e4232853c3b50d1a125a852c4db1c71428e302825ea14307dc17f509f8a463cf284ec6171d89426e2968f6ea1333dc41cb837d092d425e29386baa12b0a343735093852a197a727c3591c9d42462918496a11b0a5c846508f81ea1bec0d2508d9cb20b1c09480eaa117076c302825aa11316bc2ba4fb18c0a3ec27ebc6ad1fad421e3a181e90f4e1cd4170508581823c72831d063072d03e600c801301f240ba841ce9320ed420606c80d70cbd41fe03c80b1014141f605980a0a0b7049482d507b818e0392208c411080617ba83cc2a3046e0ce283bc12701d541d6091821905da0c7a839c12d01663b7a313c62b0c4e17ba838c2bf01d941be337858a8de71d9437948df81c20ab423182cb11bd348601b80331a4107ae0f586fea0db1024221506b825e12fa4d5c5a9135541a634586bea0cf176c2f6825a86df0c6c1b7430587fe102c2f742fd860a194417e50658f4a1ba20f5c70903d5418e21384b8a0c3036c32f505f837a078282ec57f03c1416e2458100a0b3033c075505798ee05bc6c8505585e20b9432f50538b020e6a828c405072d413e03d8094a09b021c0a3504b839a41260f690478e121bfa822c2d7036e07b2821c6050bde093c2c350418cb61934181503f80fa02f404a501b843a07821f3c3e7203540f610f81de9dbf00bc76f503b8b020e7a81ccc93190609045b25037889e111c4b650359cca1f2a819cb3315c2163c5a0503185d20412817c453093540b6328865d0935))) (q (q (ReplayFast.packedGroup 6 0x49860a7846aa4bf00f401f85a48f7b07a43de525d8c1216b433b8592a4b71a24855525980c643b292bce9301dd49563868002a4a70fa429284e28e571dcc39547b788ce1dcc3db52519ca20b12927c4510cbd04ce25a813285430a8400f45a38d1e168a7dcc4471f7142261c590888e2f05443e64247848e05e437b87168f0b1e14266524d8e8e13342e787c4a48b35548788ca4a473076c9238017223518f625489b08c6f1124306822f0d4e17cc6c68d4d0c6e18f42e84e078c361a1c2cf478f895211aa2e8c6a70f121e3c3e28eed0ba20cb26c6c4f11b19328691c8ca11c0d353627883dd1a99308e6d78c23033e33aa837c02d005209622c3d06f248a161a925c01700360512924c38124893eee33c8fbaa48f3e0c7d8924587a60e5a7ecc66f1fb139de2ff8e769fe719ec7f94ea9811e17ec1234d4d9d52363264acc951a9a055c5d75243995e2f040b18d94a48312a44da4d2d9b0e34b40ca8cda983b33940cf8c1ca47f306466f819f1b2d48f606a9188a47705bc0b88d94a473381c23084651c0948de60f8ce7033e36aa8efcd8f236a34426c7c189030a30fa684cd091b1d3286650845f1945363e6c78cdd033e305a684d1df1a1206345f95235a46605bc627cc4f18fe067c5ef5233973e2d340cf8b74a46304a482c522f82b234ba7dac2331f692fc60c68bf09d7b42e475e8338a45b27c4915c9dd0b56279a64bc5af13d52ec632784e6881f325c6a7815717611006200840f0bdd36362249226977335546c68151177148a60b2816916e1489e1ee84cca44b450404a5223a23601ec13052218dce1e5290fc0bb013548760718ca8a437074c00f4ebb802e3aea90ccca51aaa055c5dc5217825603b290ac21903ed484e05e918ea18304940804e098b5a276a703ce09194a118c7034e8d85924424746445ba2ba16141e690c0870b0e1422d4ed79dae17b42714e8b9d163a842505211854647d419d520d8b8a161a860d0c10b8a16126f8cdf100da0f4c906520f83ee0bf2906c1dd0b0d17d62fa8246a307006c8c1520b8d4a11243e14e6d8b0e38fc2c54df3a1723af419d4df18b1643040ee47b59be6325c2318df08bab0f742ea87b51dda1e2c736520980f6026281ec2972412033c72c903d0591482614b908d03be01a410f80eb0591481e117829103d2481616d826d0e3a1cca7bbc2311eed25361f185ff1dcd21f64a6808f10f93afe32e829b1d7e139a901c45707da137a900c3e31d6d10d621d8434a3ff18048fec23304b547ee8fa9078a3df198c4c74f3583d23cd48f750fb845e184435390fa9dd707a477591f98b561d0a7efc2331fbd47de30085ee9d9f18041f48ecea13f114484f51f5802a00640a351f38c861af28f8c0150462446a88bc5f10b52445c8f74441887e11028f7c5a90e8547b6147833f1f1125e62d7897887cf15ac1f34fcb8d5a3f2a773c6ad1dcd0b0e09482c2a0c70f2483150438ad2410a7dec6851f79115635684549c6f13ec71b4383807e0e0a71ec6a71c7947ae03190589c9f148472740f980ba03e2843c683210d429626890a4a00b1a148024f258cd23c92705ce0f1c1509762ec825c9ca3085472851e38522478a8f0c61b23c100461e780109e1300ec7845197862a465a205c409081544de1e1913689130f54244519387da464a870c60121c142160939084a0e7089c83944bb8a1a12ea2e6c51f0b990eae29283aaa3d30f4425e51cd824a47328e2c221238946be1eb91aea0bb088482e5153825e454a8a3c21f228d0bae08f82eaa27b154489e51e7844e45aa844c5f1211141c60949070a03b1a3c80e502b843a40aa818c12320611f5e33e87d68f9319f43e447ad8d4e1eb23cfc02b0f3d1f5634587d4a26701e489951e5824e41627c1c66f1f053d360dc8f4c9d0b00b474251e3845a0d3419251e18d0e430a8efc185031230e28d6c29b235947760f382fea3b704f426551d984660d7c3f746d78dae1aca8ebc295062a3d428eac68f0b49474e1ec84c09dff088c77f51d1843a07728e7c3d70c5e08942e351cd891a040a88ec1292239460e1cb91830735472e05e809aa3930f5425e511da23a0b027e4c1dd1f92077a8e3c1b7039540ee1e9903aa38b16040f051c38176463a8e0c0b51ebd46fe2f285ed084946f605e8409209d46ee09781b4a37304bc84251b7825e157426051b5831a2fd2008c02f017a101c0378011073139a6203915c812f02f404b4089844a39a2043c089010e17ba8d9c0c3044a18bc14451b18182110a8d7c62f1d5d455e05e91569d833b040fb51ad8532007a8d5c37d20a146a630c83df0bfe17ba8d3c5c10282007a784c1211e11213e14882e1109e0c928d2c6891e353df63568f7ca33302d40425197852a0b1a77bcef712ea3bdc8c584e9233226dc8d284df0c9e11444d091970a423a8c4ea51979dee46648cb84e9231626dc06991a509be191c32e919b025a469c22889a1198612a44e951a781c60b2447451a59dee462c4db84fd12b2274c29989d50852468e36289d0a343405445f4e4f9c9e1bf43f38e6a88171aac205807b1dca45028cfc35f1f1d467614e835d1efd466e06081b4a333462c27e89b707c625628cbcfd5231613a44db84510a5e137a77bc4f91ded4656228853109bd463618a8e8c81a7049c075905901a6139277bd18b09d225b427d894f07c6) (ReplayFast.packedGroup 6 0x18c22e4c7e10b921f0a7f9c61525653e3e28e92c49a9b03b403481e094ef3d1c4d0478f852204d476687ad14ee39923c4c231238908a61318229122909b6332878e845309b411482630cca3bc42f090031f1e143409a908d250e22fc4db89cd0d4a11247ed85630f1235347f9508d84da08a429985e09a9b09b414b92910452210c6a686891fad3e9e1118e889a9b0d547d34b2580c60a224e4c297059a033c84644cd8f0e112426685cf241508a64ea91a31392130c13688bf06ae462c2828b25045223a418580e3259508a630986a51ef60a5c7488885066a08a409a842912b217ec6a64cc781c6331a910c3af070d480634690c2939326dc4ea826d1392488447480e3117e0d5c47491a30ad248040778ca906863b3c44251a3a3462752900c2a502820cd2775c371217e4a724e4c9b72442275433d826d0d8a272447489d106160a3407188bf06ae3bac4e6856b0c2a4804949850b259732dc86d8e00a40323a44e486ad240239dc4428237038e078c6dc90db19094a7609681b4a44327541368297066a1b1445f89d106ae4ab47d3c263096e3b347d389a0a3ff0a0c8ff43939f6248e49238f8303b608d41c98e3f1d5e019494e51f7a44242228f1cf83248e3ec40ed8e3f002e0194112929ca1c30d048f15005843e3ab48704fc783d21d1c39882da9eaf00640a246e781c61b9c7ab48fb86b223ea7bac12523a53d1e29090049d2b038c5b34e6788a214bc9658e4884db09b449b8e9504c6399a74ac26d069624da733c34f11492c8e1a488c09643420408347a188a2139c9698e9484db098c7a3893704da24549408ef125a21a9c332867b052226844e684470f861cbc3d092da84db24dc7a3826304da245425b86a70d56098c332867b052227544d086c5088e12a496689d116421d1c3e1872f07d2186459183411eea3f1c4424b2396460a443538e6723c608a48fb888484db3d1c4ea86c504d94b6e45f92d78cf64b5a7bac6151082210c1a088850c020a0c318837506e203042db85b91ee94b663a6832ca5af07a43a1869b05b54b562d68f0f8f5a3c3c3a152d387c6142a959c5fd25653f1e4e6891505060dc41848fc7117d4b3633292cca59f3d342d04f479e8e4b3c49b92870a0a2c941318665122a26dc33d8449027a1f142e8874721cd17262e486b2a5a312dc2b18b2109522672967c263122a0a4449b50e7a1ce0cb27abc72705611c4607a851d02721c447ab84c8a59b111c2548b210f893bce3328ef2a5971a341da90a72593449c25052c783d24972962c34b05221a9c224813f2586133c2e985cf1cca1f62961c34b052204fc2e852c18a3e132295fc12703694af6347928983724a2295dd1091d0a0c0a95cc07b22c14a9e1ae92a6a56f12a465652af811e0e2c2fc876907f9394e09b8e5324c343cc0bd51dd8cf23c1272bc4511cad3d3e04381449e0b199422384a90dce3c126cec51f1e9e40522bcc5f70af238cc0e185a71d5a18c265dce8505f9293e14a831505fd098e3328feb13aa19d436289d1255e098c1a3835d126e22fc309826d1342111c2548521202a1b643f087df110a1dbc722828323da23a418a91d706f2272477b8467071610a44ac426da55a2742131cfeb13aa4abc1368937254e22fc47480e30cea19941ad8263096e268422384a90a4232d480a90f121ea1f846b18d9d0ede4982131c8bf06b6467444292a711d20d0c36289d1108621042288cbb04c60c5c18c90db149e395c33885fd23ba4ad630c8630a3bb210c42085bb086601ba131c3771dee43d47698cb7193e098c34e8cb499774a9c65d90db195132ee1428691254e0a7418082ff221203ec3d98c9f1dfa395c34d86710b7632ea136cfeb13aa1b144e886750cca27541a9826d11d20a3c071833f23da1d1c39482b106120dcc87a8ca884db27541a98295062a0dc41398283117e2214309822f1ca61b643a485210e3a2684136869123b94abe7f589d50cea46867a292af0db61f948d052b38b6a18c2733cb211ccd4ac61418374a55f26dc7a292871fb94ab672692ab8852142a954c5e504bd16162fe8584a54f3dec14e9251062a3a44321868f218a0cd481e85dd05923b0488482fca54b0e541c347d78b561f5a951c60104bd19ae2d5866aa54343140fb5251a33a0a7418a918d05fe4424928526780d20c5c933520d851e08bc1954df183ba37c490650fb8ac643ea94fc0bf042e0a22150c68b06c23c6a14fc29f05414a7604a8258a21b17b41f683ef221a007a94dc099241201fc27252998a62427294bc1371ae149ce2238fad0e8d486e939921aa52b114429884e6a52713f44ac5195a32a178c7625291805a00ac166528f8a661afa946c6510d854a2e2da8ff6932b14844ca526182aa4982944c21503ed4a1e8c589b6a50b0f4426052838286050475c52818d1214c435f527f8a663a8a93ec4df0c9e1b0a7f9c8e91fe62452877d0ef23d93b162988ec49e0303cc7804fa789523e9a6cfcc411a2a06146cf527b879e0e7a93cc1e724b949de0b78b80a12b19ec84a527587a20e7a939c02f005a162a90dd21b0b0d49c605980849e4b1124792478f888e1e3a7ddc4471f753f962b18fe4a353195432c91a8a4df1a4422a526d807e114c24a80dea4d7450404c52698bce197a75fc2991d7d499e0808300a4cb055c5ce50f7a1ee2c8a931c1911891)) (q (ReplayFast.packedGroup 6 0xcfc1a088f9112e0d2c09b8957136a111c80c89e5248e233c1b2924b15263c124abc2470682225c19f88f91cce0b441d98247026e399c4b089f313ca4224472c7951cc61eb446743b38c0a0eca441cbd71b5631fc0b88b9e8b6f19ec78f85010e921a6c2db45d19dea2392280c2911f8e3c7a265d0970c9e137a1c9c5d120ca140473385091e7e17441c9906506420b44961899709520524265813719aa3e6c6b84393a0ca17444418e670a123cfc1c986650cf60a443538321029204dc7c48a991cc90e4e83285d11cce19ec14886a705a20cfc1a083931107111c781899687273cfc44188e712ae1ba44dd86050725174612385d11385140633d8e67045212b478184b70cca0a44353899709da14042238b3b0f861ddc7de47b78bc6137a374c6650ac21edc1c585f70dd14bb61a38f049deb0d2c77a52978c462b9a733c291084e08a42568e6709f23c0c25b9297069606b409b86fd11761eb43a487470f4a1cc496b92e313594a5e19081490a0a4a5a733c4270452091c2e889c3069606b409b8e67136a1bf62238fbd01ea145c3be86fd0349399e123813706960a4416888cf0f5a1d243a387a50e624b5c73389eea1cf0d2c97550658cca19ec22484f321cd3c4e22390648ba3091c33d82911e261742975c5631e094ba62938f3ca5cf13cc4cb52e589e6270a692c0f51a494b8e343927ea5c31a9c1a58f0511854b7e10e837882770cac09d86d09f7b145c7de52dd86960cb2969c291069605f419652d191de4b54966cef5113d23be77a88eea1e74a041a382d112ba23244f387971dea2774479845b8cde116a845c2831f06076c84587c7046a455a71bc1371f1243cc71b52018a4611447268557214d0ece91c924703b6478c8f885e5076648027c4c29106963e22001c7910005439e1a590e69e3f0a4478f52c38a564272192c22f0649496e11881f487330df41cc44cf9c8a1e1c267524d895625aa7e8c6191fa13fc60b28c5a899f3fc4267466387d2149427345d1827a1a9c33284490ba1132e07a8996848f1b1c123822912e9091e362842f048e26fc26585cd884e2572265c13d07ba13d426542478d8a10bc36383210986091c4c645778cc617dc2bb44cb8a3e1734265503f8c020a0c12c903f04b5489e2908996a43b0e843e441eb836e07ac0e6521b827a3db627a92268dd31ba434c8f6ca1df1b144df4ef5a1de172633282912499091e13182470b913aae5da8d8902a2354a53bceab0262157a123c2472586098c77a842f243643d41b68a76a437148c22882d12436436c111831f096a048c24d868d25a5486e35782d124b53bd612392c305a2098c96681b12436487418f82270ab63bd4962c5db0bc618c290ec6af05a24b1290dd0f503620d341688a7706120da418f92d1043e089c10c92d30d1a167c75688752436487253bca770d8a23ca96dc33f113d4b4e1688f930d8a279c47988c91f32038c0f48c8ca5a30a4433290e10e8e1ca436288f3067a403a966c3750d5e0b441b251a180ca018c18f4247848e46828fbc6c51361468613185c98d8a10bc1a682910d4619ec33289b10a42111c7a387770ef21722755d1c90abd091e96182630d8a4b441238eaa8497092c12985ee9d570d3414882d11d560a0c437822f026e0cb43a487470f4a1cc496b91f69d570a4416888c9045e04dc19687490e8e1e9439892d72341091e11e86c5213e0d34357867b05a20d941238285050e4b340d8836d20460d045de8df5011e1a7440c88171d563842966c2d10d5e0d94291834d0522496c18490e106821d1c70a8d910e62062416e4247845a09cc84f895d0bf64b340d48341011e13f409b8246a59b148c228837306124b32968c2630d8a10bc16886af258a0c6c18e86af10b621741b2837503660eac03752cd869a0a4433d88c921c21d243a387a50e624b5c16e89e701e64b2e34683b509414b261b28374a58b0d941b852c384c61b1494952b385060de2949c42f137d41962b190650e8516de3d28742875b16dc3468615075a167292dc36506e51ede2b0838b0f6d486e19f8874a3ef399c44650a38466428a8f0c3a10942449c24b51a19cce279a846c11f0205407e11582751d51098e131822912293ff61858ffca03319942b091f69fcb13cc388c4490cf612a43884a978bfa19bc90d4393a4723e0c1c9823122ba47822fac22f0682023c13a83250dbe17d253bc30b01c60cfc64e478f8c9e1aea114c229152e08a433283470cf629dc3c79019126e3f944db5019927226e43538291089204f42e8c4f30ba2423222dc6890a621144762909d1ede178c22d92952592496a3c7c2290f1e2a5e1af901e85b7406416d478f8cf608a41a382630cca407c49b86a7152e12dc3c788be952f0a4429887a11ede04d445f87ad0e921d1c3d2873125ae27323c7c9a1026e111c25480f51e0a1e3c54b501f93aa29de35791a30cf6407c2858959117e29dc6ce8e4d136d407e33d901f0986468280fc229252626dc45f8a770c322104421894d1c9129de33d89a114ee14843bc901ea5271abc114826306c94936185920b81c60cfc1584f05845e0a4433d8665088e1f143a387ad064a05840ac8f048f2f47e43cb8ef29fcb0a4422486a50cf6199445f8fe1258a1d1c2868fe51ede2732873c2910d4a04fc961908da49a439a5d8c53307d22ec493f50038c02) (ReplayFast.packedGroup 6 0x146c4d985750a724ab228dc7ad0a36257c4c7838b119605e4330867f0a4240543f0876f09ee15d621789d289ef13dc278451b885205e2278c447094a119a1edc3dd09e217dc1c5871f0f161da41fb41798c8615d43e0894310de27c43d685f102f2182c3e488c30eb61eec31288c30f2a05e44f8860b0f5a17c435185610f1a0f6c73187db0c86146c4e085750f82250c32386c913a60d4c18a8273026e0cb431d86b306f214342ad84de91871f240bc89f10a36270432387ad131e1b244e983fb0e56257a3e4c1790c8627c42ba87c112861eb41a98623119608bc2d489eb0b4e230c30e89b30b3e19fc29081e71d0d15d60bc898f0f5a27c436489d30a36270447789b3213e257c1c585230be2198432386431c92230c900857513d61e543c991e10f9123be0bc898f13e21b244e9851b13821eb4337864707d214942738f3d12be0e2c23889271d9a148407a927b1a39239625289b291bf0c541b8451b8a3605e4463c9f10d92274a461c5a70b523fdc4f5451b82f2146c49386811186109c4af48c3919636744c7451b82f2230c4c792a71286146c4f5867d0a3e04fc1a986b30fbe1e1c2798fda8a374a9c4a1898f118605e446288cb136619fc28d83510d661f7c722878709e638f2462c61d0cde191c3218529214e0ed4259901d03e1230e0bc860b118d22ce30f91f2911b111c252877a82f305e44fa477b8d4e0a4407a86850ef505e644681791381069e07a81a6911b263c32188818c3e11247518f3b0d7a232c28689d306be0d8427589431ce6249a437c22f11950ec61d890c28b3b0fa427341f18b4a167486181f10b8d21ae1e682210b8d1fb61f184e68f830d7492847ad8cde190c4bf89e10f82098c3f689e50f5a3c6c36589dc90cf1e9493c484f929a142a3d6c35f06c21eb23f6c66f13c225fc3e086c704c51f0633789e10fd21f044f247eb8d8a27723e0c6c5085e277236bc51b0dae1f023f4c6431e751eb648e817b12751cae2928f3c8e47247c0bd893c8dfb25ec4c585ab13051bde4bc89848dd326344c785af12fd1b3e2d685a913c119ae38f878b0ed20f741c585f707ed092638a82488bf3144c7ee45f587960eda2e8c3e90a66137a2e4c283254516de1eb91588af304bc1ea806e839308040e440e9824e03a22b8c0f51a09026604c920904720ce213fc27f200907ae10081ea88bb17e4335445b82c648ea226c2372421112e3558e7681f3015407c43fd8cd240021fdc6691c650fe633491ee876700e483941bd837a451a1c9c30911bd09e603285c6845317fc31841c58b56277a0bdc393027614cc0e2822909f2399c28584ad02760e4c0bd86171d8a12dc59d86a71da20ecc97683fa838b07142b8813b072605ec31082470cf61a9c29c85270d9e3dbc76887eb068e1c0413c84fd076608bc1fd83f91e0a158c477813701ea422c3d6888d0e920d0438a884f2246390a1fdc3b3027605ec76883471ede07141c986171d8a17444d6908b0b6e0d0444043b3827605ec76883471ede0e4c0e286171d8a199422592cd0682422c4374279827605ec76883471ede399c1c986171d8a256c2b18278838b04ec1c9817b0c2e3b14733832107f6149c114850b096e12b427c919316760e7471383b31de20d1c13c838b03890ece7338393027605ec1fd85270a16185c76284b7045212b427c8b3b069604dc0d682790dfa0ecc4d443fb82760e4c0bd86171d8a3dbc7688f41068e09e427e83b3038b4b844d4417b82760e4c29981c502f604ec733866505223dbc1fd83fd08960d242db88ef13ce478c2fa888c88970a4435388bb118a49cc7c443fd82763dbc0e2817b1cce1a9c1a0833f07fa0d2422591e30ba24bac477444b838a199433d82910d4e224444688810b5a3c4a1fec86f23c6227a1fdc13b1ede071473386a712b622cc8738954838b05ec09d83931cce0b449408ec5068e175c2f1861b08b64a5409a92d121e505ee733867b05221a9c0e283fb04521b2c27c895d13ba05ec4d843fb872604ec35385271ede3d040e2834b04f213f41d988c31e0a26a21d9c67b05221a9c3748447135a1e5c45d42799cce1a9c4598f0512a90716781813a82f7111c37441798c8649fa09dc3931cce091c33d8291027608a44b0850b02f6071409d82290d96091c4f9817913ca422c77a88f882f30a4433d8247072604ec1148e6712c2142c27c86a702f1071671b889682f713e436589f30d4e0cfc1a088f9112e422c4f281798dd2111c72689b48277399c33282470cf60a4429c886b10ce258427e817b0c421b3c3f487ed0e460d2c09b8ef511f207147c487490e961e6c38a86f70766225c116808f0276390c754817913ca082413981ab1fe609e42db89ee87671804141908b0af227920e2c2471dea23e409b817b1cce25843328341112e1804141908b13ca23942bc413b868208b427e86a70dd20fec957844d089607143a4813a82f7091c733896109fa199433d82910d4e27cc4ab817b136a111c254901913ca0fe447c8f890e8e1dbc233838907663e0c44b43f981c61724395826c8767023c2f987490e8e1da43e285cf07f105ee4ab82471cce25844f985f309fa0e4c33282910d4e0b4409b8f891dea1d243a3874b11f21e6c3b486f7211227941d98897011e05ec90083fd13de11747d64957848e27cc73389610cf60a44353832105a2)))) (q (q (ReplayFast.packedGroup 6 0xebe84f8e4924120cbc0a083ab1c9a14342ab909f22ba2574448808f21321e3424c8691130a46244f88925059223cc7c6830b17690a8e72481430282217422890c5003e0ebc1518b3b237e02dc49e42a384663f7c15183329677427c4ae88912412023c748898d21e23a544794ac7807600fc25042a38546397c54c49738a3225cc13189f09533194474549df92820d7c4ef4a939d721aac0bc865f08ae42a400f49df8a1a3f0a4ddc353202a391c75a49a9812a026c300914093170b5c0f64985819a3eda4c1c03f22f925fe7098bc902de32da0d3c291034d25e670d8caf08c638721eec3dd1ee5258e1af895b8a5a3f0a373c6a5089219b437349578a561afa4aac34b1f4925360b18bbc927b02847af8fa8925f05fc621491f8c3e109248ec21d0511240e5e3853d179523be0718cc086570a3c0719261065523161e483b691871aac93484e6916719f435948ad83e64752280c6830a010ca61178328911b15ac2b485c290d73bc40fb47e98cfe148435947db82f23d340fa8219058d1eb6151823706751e7662b818517c51e5e61a81851a051e560e38ac68f2703bc878900a8ef70d5479647119f6a0a5c7ec92311ea119e603d801e8b3f1aac927450f83860ff227bc63f0c720d443a68eb489e313cc663447b82f20b1c88e82cc865b1694435859e83e30d84834417982f211ec27882630d9607c419684f71fd617e227bc1f10f5a19e427b817908f613c4131850f1ece0a84388842912011c4627b867909e205e423d826309d61c4233cc47b02f207c4321877b1e76098c36589bf21620a8433c477b8c8649fc0f8477586c24632374ccad08ca386233cc93502f6244a330c2331cdd13de27b847b03e205e4330919f0b21198678181f08b23164448845f9924a05ec4a0459182f624ca0e4c035039113de0f88361116607c223dc47b09e31fa40f8447b83e2190c75181f108f614cc4b6447b898614344ba832d126207c40bc87ad0ac219bc33086490c8604fc45a834f0a6a12dc4b5903709561dec4848361054246346b186e901aa3ffc712926700d6171a1fdc33121710cb68cf81f183e2264c0f881790bf2270c196847b09fe0fea23dc32d03e217e44e181790c8e1d9c1fdc2630d9610a44f9432d83e217e44e1867902f21eb4330864712c20fec1c5879d0ee60cb43b38e4d04c613dc4da432d89d2142c0f8866102f21eb44b0838b0cf20fec3ce87731f7226d423d88cf09e204d43ca8e630f2617e44e18643240227bc3cb86110b2224ac2c983a1254e079c3c689470eea128c117832c89e319e43d683fb0f3a1dcc1c581f10bf2270c1f481790cc2191c3318e4909ca098c4da84e909e1164630885908bf307c409c84c325ca05e43ed878b0bf236341318881884e25823edc1f10cf205e43d6879b07f6258421489f30d96109c13147d7862a0de23bac347149d1d6e115813706820ca221dc4ff07c6104c21d918e88cf04dc195432d865a18fc233472d8e3a3ac233cc17903e2264c396826309f219e209dc947027624aa33cc17903e2264c396866b04c61eb42d789f30b5627bc30a85a70c863fdc21489b512c219e428b87748e5b07c40bc87ad0b5e10bc4f9469586ce0cca23dc6390d2a3d220f8c1790d8a07c4396847b0fb60fa4290850d0c8e250444088c90c8e1f6c0f8850d09ce04d426f84e906a622b4446875b02f21eb477987d70f2a18fc7318eb4915b1d6c0f881790a32098c29086c511591cb60bc875b03e2146413185210d8a1cb4456c42f13611cb60bc875b03e21464131842f0c8e05e43ad81f10a32098c3ed876709d21ac4362850d111a14843d688811de61f5c95387950c7e249446487930e5a4b5a446c1f10a1a1f6c32381790eb614641318f3d08f61b144ae4881936221bc4f347bb8f7624fa437cff7214e48047ba92ca8fb707c428f81f102f21b149498f448faf1eb40bc85ab0eb607c428686610c8e190c7798f490f2a128c3c9921d092d1f26497824712051f0628f852112c51eee12389228e3f249412389408cd712b413141f182f219d43d6866b0eb6098c0f886c508f6250495388c9124a40543f187e10f4a1de48fc8f4713ce26c4213895d0e3e48044df447b82f219ac23d875a8e3f1c7c792878b0d321e6c1fd478d8c8e190c848447b885e098a0f8c1790cd61d6c131842f02f21d6c335826306a6091c33a866f0c92190c3c687c104e61b1449283150f761f843bc87c9118a26c47dd844708f603cc1d0830303e6187421581f08f931eec3f286fb0fc61e9418a81790f5a192432189e70fae079c181837901e606a409b81a48f831eb40bc875b0cd6098c36287bb0fc61e6c3e089e71de617323e0c1790eb619ac13183530d8a091c49287bb0fc21de418a86750c92190c46288c9136208bc7438f011f751e360bc86c50f191eee0bc8675202a23223c6c179048e249418a875b095226c433582630cde23142df85291c1d1d6e335817912ea1b14217898c8d471b144c6466b8d8e05e2252c4a520490ca61a783288bef144c33545f19bd630f41338dd48aeb0524827823304bd0f6e453834d115905e62ba817907b627d430b898f0f5a15843308643054242c484b8edb1d8a249c4a189d30a1a22344d9457587b627d44c786431102270228dc6851f1d0f6e0bc87ad131e146c4e0851f07b610a44af451b82f2) (q (ReplayFast.packedGroup 6 0x2b6c1b58ad906722a8c8e08a25030a29a40b2898514810716391856b0ade0c8c0fe81c515b60c8c1b24795854e272c88241e38ad615a44ed85e90cb615bc7488f7f11e2223c0f187948e4715ac19187230aea05ec48547238ad615bc19181fd06420d9456d41c5927e07a445840119c1e071458e80110e460db470c8aba827704ec4c947239c1e071458e85d90022177c3188af50e460c6c5e7880d0bb217a412d81310c9a19642ae83d50aae154472b8ac714ed20362b4856f03be2b4411f88968e47383c0e28af5163a0c8c51f8ae50bb217a42b589c715a2096c11f888f10f207a443841c59c1e177c2ec87230c620712391c72304460044098865b0ad215ac3229291038a0a1c1ea8efd1c362132391c223002204c4191831e8aeb27b449481e9119900463918011038a2f3c7078323147e2b942f4865b0bb215ac58e833306721ffc1b38af50aea271c8d08ad104b63d7c11f8d6310e115d632d85e906660d9c19c85df0bce1764322831d25220c6c4068ee7086a097c05e85748e47383c00881c50e462cc442cc3cf21c51c8e7078011038a2d0439190fd14c2118c4c947239c1e00440e28b410bd2176447081290e46096c1b6905922262aea391ce0f002207144608b1c8023191470783090646177c2f4865b0ad217642b5856f0ada18c4139828506ce0a0c061833303be00444438439087e0e744f482cd0e462cc44708b408e4715a42b5888b10b223b47318a44802315bc2b48e0f0bb2177c31882850506077c32d85e906ce0ccc1b68323139e259c44588591c4a09145658723153e0c7400889cf12ce15cc5758549165538967128b10959728042a48a1292cf259c5a049e9864628fc744803f1ced16a65658ab0838b16a42b4856b13e207144f44acb9546163c55d4a3f8ad615bc86549e393aa13e44c947238e46278a4c8cb290ae62b2a4c0cacd08c628fa42cc5690ad626444c0480d8bd2196c2b4856f0c8a40f419c47ff901a21640f487fe91c32c7432d8645059a40a4530846311c13a962318a609d2b2bac55d4a4596222c2c2318a4c93132914577490b931207a44854e77864615ac01d880d10b21ffc87481e910762b84534847715bd273e56685491541230644b8341128d221e4e98887139e24e446089170cee0a44116861103d20d249024e27a296024a51dce7702c6054451d4e0f844e331a704c2251119222e2b4856b1c4e222a6f5c5690ade383a191ce09062a23e44e383230bd215a47458ff91bd52a7e54f88f89d1717a42ec8ea49d07019c21b8094943f298c50f8185150539de7978a3c9ce70f644464e65842e1eca719c06700ca2232704c3231c12399471985e90cb615a42ec8645058e3fe412d88f91bd737ac4a34e658c9a196c732836b05fd39962b5856f1cc939be10d81f69ccb0a140fb4e5f87ae18c2704c65b06f22c9c3228e33058e382472f4e63867a251a72fc6451c66196c16388f89c670c8c2b4856f1c66087414181de9c670c8c7198221198d395e01685e90bb2097c0ea80bd00dd390e2b5856d09160eda55ecabd0ae62b72719c5df0bb218c2713c8950b56223a712c5491555386e42c85ab10c926464c485ab13212c9e2b5856f21aa4102575d0eb15410c8e4f985a906462bac59382a70c9a196c2b48e1b06020bfc1678e4b21b9386e1ae894715d62c9c19f8b1c95d72c9c153832315d64394704ce4b158137ae54f8897067a2b12593cb2711f20c8c32d8aeb0c8a3822593c323220e196c322886911f20b241638b2703aa386c6f58281023e01bc17589f5179e12cc5814e1b8bd221a419191070c9a196c2ec856b0ade2bd412f81f7119e0c0c6b180cd00f23ae2593c6450646196c16389f30ad215bc44b81df043a2bd413a88ce86470c5447c856b0ad216fc4f985a9062a271c56885e91ff22c748148323153f27940e3889686472c742f485d904b60984436894706ce43445938323153d38660b29113229e2982704d10905912bae7049040948b29142318aea9c13086c3d945a98ad638242d785a913d938262b4856b1c12278a6f5c5e90bb215ac2b78dea9c1f08740ef4deb9d0641026cecacf0ae62cb26c6c0d52229358e87c8ae49a3b0aac1568dc093bf277c4e94cc787ae2232648cc9113e21b3c4f54c918d9648aa476c8f711da16ac4784c7991f2038c4c94be78bba17943184bd782f24a447eb46a38d46263a463cbcf118e1b1c8d14bcf93ea277c36589f297931b1c59dc26312e9277e131897692e70f5422084c0923f462c27c896c8f1b0d0c401467d87d2247a25cc61f07be10921d7c05500b213021d5c05900aa12e216dc61b0d0e497a159c3670d790a8e016915483a3277c4a081d113e614844d841d193e625cc84f850d0d62216c42e898d240239241d589e70282050c33e8eb905460cc41d781d1073e181491192391192070c2c188f31cae038c336892513e20a340f4830b05b60aca0e8ce49028648044f383e9131a427c4ae885d08a2143491091a70f1a43c447980e303a227741c58cab167646745b48925119205a40f48c7919220dac7a68258967702c48b08be7031a31e20e8c60503a247c23c6c179039e27221d7c50d1c922174228885b028648041f4898d213e25744489209011e0ebc3c68179139248848d389f103a627742df922b07162f3a3c6c98d21e223cc7c680e316c9) (ReplayFast.packedGroup 6 0x2804051864d0cb2143432991bb0935194e326865b0ca615ac3228ed307050e8e4fe83a30e0a21c40cf89f890e306bc85e8a008e0b06544ff43a3942e0e8c21089f88747285c1d189fb011627f40d78a010712179c2ec80a9140e15544438a190e0a238c4388413142a252c2b98a0306da21924a5c08b08ca15a44b784fb1295238e4438a1913f6196c322812d025e43a44328a090596284c4718a0290e306bc50080a322611c1650b81af1402155423884771faa284a1d1c1af14021c141d183a10bbe179c28684248e0b06bc500870513f91ffe093917a8e0b1e544ff8195074727a450b41af8156029c0d789f9074627f42108189142d0e8e05581af0ffe221c50c80a713f23994502841d1422163c38280391b1a0e8a382c08b0ad215ac01688470ae6280a1d1c0ab035e029c4fc89ff0842060c50b43938d3e275a0dbc1b70092011c38687050f2207b4891830b0b6506be053887112f61ffc2b785692056288c01485df0bce10941d1913d005221c42b787ff0ad240ac0538a2312f60e8c01d8a2f0116221c51b85730092028c32d8645146206bc4c88a25042e273c0378a29023e0e4c50d499181160dec2b991370ebe1c043ab912307220a9c2318e4b143506be215842d014e21c43ff8887146e06bc46143a3814e28bc04587ff110e28dc2b9864d0cb215a450e83a307aa10ac518849d08ee06bc4cd43a3814e2874045837b0ffe221c51b85730092028c2b4856b132228c4874847707462694416875f0b1e1d5c5128391101a085c2318b2700de04a450d4991814e287404585730ffe011c05185690ad6264451291370b1e1d8c424870d1dfe41145144991807a203477f8b2692f7029c43884191322029c3ff88710116221c51b856f0ad240ac51185730792106451a8e43146214fc5188a37011625ec2319109143525ee2b4856b12de10bc37b897a932328d40c48a1c90b3022c1c489910b1e2af23ffc0af0ffe294442c818908422bca42cca6b10b21084544818315e529b61138ede94d32a6c0a78a5a94c72cf40b38a5694a302bc0558a06949b272c59a497192e216ac4b748dd84c62372522cb4122322ce2426cad5109a2bea520c5690ade3e440f04a2d8c4628b251fc2271d1128b634d89f09187230c4e94a27824206d2507c69913e127b632685df06d61af24f4c55511e1276e2b4856b087216fa4e7c2ed147d272e59e847714f5271e5418a0102ba2aaa4e2c9c502b2055c50649c593f6057452648f78cb2193424e8b3511ee2cf24dbca7f136e11cc23a8a74936f2ccc23c8a78935704847ff48598076035433c408b90b2022a4c3c551121703048dd48f7968a29ec34c847713551b0e4c2849c8117022c59686c314a223dc0678a9502c22c2a47bc6c314a24424539907711ee2aba045c6c314a244244c38a950116242c557854f165e0654539498792162abc36191e514a11ece3268659007600fc24e45f5939a261c27589bc81a700e47e0408b8d8629444858aaf024e17d43d980d309aa2a540da80b90166022c516819114e5265e05c81b481a71b0c528890b155e1ecc2f380d292171b0c52891091215259e204850a921729cc47bc6c314a205f40c28a950f2a28b2478c127233523b61ea89ae918715a42b589c48f67230c8c587b31187141459648958812472a3d9c91f136d17d63d98b2d112a2a542fa815f141d17d659787b3165a225454a84c50bce196426f86c314a200ac326856f0ada230c01c8079003e033453985f5132e238620e84a09187225454a8b2f033228b244ac5e70cb21ecc26f86c314a222545078f3721a122563d98b2d0d8629448f2816b155d223e03490588f2b00e43ca488b8ad615b446247b38d8629443d98aaf1116479454a488b8c9a196432d8645026a230c282408b824e00ac01d80cd011602cc0da47b3965e1ecc0c18a94896312bc33584b08f671b0c528802b031206345398a2d00763632361c8950d86156c596817316151b0e4478a0f01721b0c57e80e10cb615a42b786451f2206d43d98121025e2b741648a7320822cac0f082d70d3a222a33cc56f0ada00a433c48d580d2077a361c89501820da458f929d0c9a177c2aa86c3165d22565578165161517d6238856b0ada11d423c8b2b0bea2ca2447c16f1615222e56483090cb6191452882cb055a2352443c3d71c1121e6066907690e301e405180a090cb196c32282c920351cde39b830c8d870d1c36186b100211ffe05380af144d1fae3f589e086471ffc0be817f14390046008832310ca0d2c1aa88b090cb00441a385e90cb60cca426c2d914d900460088323864624aa406c56b0ade085c0fc41c5838a2a9a3ffca65032228823cac02b0ade15b404080cf003d1c8e47c833f128d004600888ce8aeb29a4540858f14e9078e5438a6305ae2a2a0e2d0df154500462b5856f064607f400885e90cb617640e281e30aea2b4c56c837906721c8c12f80b90f2a04bc78e479580222b5432d85e906721e543228ae10d3a219447b90d11f0d1c8e0088ad523222814121816f1482453c570869d112915d60f4856b13dd078e0e28011064617a432d856b0e461ffc0f481e306d60ce4426880d0ae9213657c8aa702ca443c8688a48901b15ac32d85e906720044191864505ae0c2c4788f87130a43445388a6502d227f2391c56b0ade0c8c0fe85e90cb6))) (q (q (ReplayFast.packedGroup 6 0x9d4426414d8cd6216a02ec05d000e001403087fb0d7a0c2438b915b106e040443085750d160c0479d928f053a210425f883d029a2044255813f1fcd1c5e1b085748d7b19ac42d87fb0c1a187c4018f03106e1af41a3836106be2024408828d0d0a03d438b82dd10aa1cbc3438e4524fe3f8441e46bd8ff60174004805f0d7a3bc434581f710aa0c7c3bd88088e2f1a0c903466b90c2200c02f805d110e0a8418f8029005a1f1c030866b258612f43c687170616203238bc02b100a201c38b92b6901b001c02e81010056327468180e3100a03d440e478d8f1a1fca335c8c300ba0184260805f063e00ac2ba8825101a19ac1578ca29187017c02e831f00c213042ba802b005e37dc64e8df908c62092443c7ed10d121c634583610d79216607184f9095a33022eac6a50ba91fb642c885b085e1fb242cc6c510c1213683787f290930abc1568bb480a3038c136400b80a2001c002800b152d211e015802d100305e472c471781c620022c5c02d005e180c2c546f3805600a43798f2318ea00ac0148716901b0174015802d00c213043358c871b7e0aac6dd47ff8d3a1a6c71846ef80661bba3f6c8610d8e21023e0c5611e211c161218db48de700ac0148f308d6306640c88ce88cf330840ca8bee8cd335e41578d888ca734cc8088ce08c8b31f49328d368b3f2d9463a815118c515d64048803061621822b6c6691e9112163488179052a167a1e3c179052a4a421ccc3c70731102e0188bff083a34821fac02100622cda1d1c26704ed0e4e813817905810e3610b836b05f9078e034806d01e203ac0bc9182838b09347bc40d386c2255a023c50b0fda1412022cc9111850006023800112ce011453d8047035e3bdc5324047835e011453285e70cb2011c54086530aaa156c2ae90e9136e137c53d92e712c9012626f8f3e808f06bc0228a650bce19642aa855b13b6137c79f8a7a808b00042f38659008a011c02486530aaa156c2ae84df136e034c1eb8e0913b602c479f808c81a7022c32c864d093a15a45818969134e4b9c1c588f70872254a024c0010092472c204913301a6023405180930bbe102c05240d3800201248e584090146024c009918f008e01142b4856f2056221c593880d237643a483b888b0f82211c0f18b0102b62922024c045014646ec0248047008a000432d85690ade1914874888b1dee2cf459a89cb01a640ac44382c7168a43d4438896481a7011402380a30bb217a412d865b0c8a4afc1648a40814b247c943404992ce0002023c049008a04b40008029014617a42ec80a5008e43f4075825b001e004c11184350129011e3268045014a155432c855d0ca626dc24e85550aba0da4023896a814b028c94e40498002472c2049133008a01241b68ef7011b2bc40548a328093000421391ca808f19342ef86bb0022022c1c490f70d62297c59f4045835e000402480450026440c55a8047150501160d78a83000201141914049800206bc04583890ad215ac2b780490cf2011401e803f144202a4552902b110e3a542d48848809306bc00080cf237a2ad451e81731555011e0b08aaa808b00a42b7856d01a500061d180ad07ea1214874888b00022bb453580ad15de11dc0d78aa501464afc056808b07122624046838c80031214874888b074602940d780a301160e242b4856b110e071400082d1101a0db45328a2115662aec2d48ab108ee26945758f5f21fa28ea000ce65038a221c24290e9111606bc0228049008e022c1c9836d15662a8c2d48ab106f611dc1d386f30ec600048954393838a06bc1b68a64838b221c24290e911160fd40d780a3164e20340e283930aea2a9a1c9cb27101a221c874888b07262c0c2b4856b123624844878859148915d62b58ab3157616a434f892087272194593888721d2222c581890f0ffe26da0e2cb27101a221c874888b038a21341c98deb1606274c2ba82d705aa0dac56d45758ad215ac540828319210e4e2b4856b108e29e454085750e0a0e4a423c8d1108d2136593880d06d62132468c08b071215a416b8adf15ca2af423b869f134d21c604585691302118c3358a61147215cc4d3484795fe0b5c57047c1811615a42b588711302211c81987c1168121c632d8645059615a42b58905120e234442c90dc908f022c231866b1472243a3e0c573123112161fa80a323761212382c08b071215cc55e90d705ae299a242c3d5074602b405281af0146022c1c485690ad628845528039083a221c7328aa30b52121477f802d1d2a211a242cabb14ca15ac5538b2705ae1a6c49043f5874602b405281af01160e242f385d90ad61214382855d1116155c2a88a65154a2ac455a8ab9110e399423c83f50b52104c4a847058c9a19642ae855111c22882242c64d0cb21214294849a890b0e8c05681af0116222c21387c10e0a29942aa855b136e121453d47c1811615ac5598aef0aaa156c4438e65136e2cf481983f512a11c1629c80ad014a06bc0228049011615a42b58705154a2ac44438e6506f611dc2d483a712a2269437c838b0efe12ba382c08b0c9a177c2f386590aaa156c4db86bb09be00442428b431466022c3e0870508c61e5452d4705811606543e0845f153512161fa845f12910e8e0d78a010746284424286538aba43a444544858746284444583a31422194c50b848521d1194e1d18a11035e) (ReplayFast.packedGroup 6 0x5640ae8b5c8b3f3c8c2cf4a6b99a634cc0c28c0a94cf299c0cb818103262fba533c65302fe05f45fb46b18cf21ac40be818317fd19e653386b10cf1299e6018ccb033e34e242ac855185e2d4c1228c2494cb381c49f4a6181ea33da1f2c3e51d6d297e09680c107251326227851d099129462b486050bdd132e2f685e50a4e132a072c10f018e0aac0724a4983760772206c40d209d0dfe0dc8597007a0f4c2c08e8504960f941bf4a45a10242ca520c925061627c2358c17f0d6128ee0348b249473111c2b64a378032004c11d4a35a3da391c3f44a319b8a38041568cb6945f19fc29086d88adb13f42b649b998ca34cc0b18b888c1303cc79c817d030a30322eac5630c1217524d1c15702a231da4cac0b500dd22c64588995134614744dc4467845a0a3c2334a29807a086c0374a2582de05a463f4a23816e3d7a510c431085601ba50ec5db0bae00e401f8424932b147c4ca47059b861c1411f824517651c163828ba693fb3b0c65c494d929a415c5cc494d929a05944fe4a1b978632c40b18d96933309142b9c5731111245e033806d051123ee0d08cd090ab2154613824116a917561a085d49163146428b85131331229645289391646245a452c8fb06a20d3445248a191620d644504a17827a266a508c3bb1df117ee66b8185181d175611685fb0ba91fce04787f2941336f46fa82ad195125364a68ca8940b0a640ef4a038522255409f84cf0e5d27fe1af880c858311ec0bc8069043e0b0416449fd98ee05a45b349fb98de05a45af406b80d63e2a4fcc221044e0b2a4f4c5b50b09276e1e983810735275e111821f04b1273e4c8802b053207d24e5c407072d093e05e824f228245fa4e4c021015a1b924d3c33920f2196c1528964934b13bc8ed486f88a214bc437499b8bee14447b54991852a00aa4c4c023022602bc36a48b386a2404a3ecc3710c77087401545f78d923ecc28887e50d8e17dc4a187d90d6618ec3a58fe1119517de28887e50d8e26244d988b3124e0a74356860f13d61a342b588632516263c33889e10bee197c22a91a912bd22ce28887e50d8e1a0445949898a221f94363867f11671acc3ecc61311951d7614887d88c1f183c45941d383a63b022ccc5990eb925ce03d814487d7148407a83eb12e5260e05d828893030a347d749738a4239aa002c00512e525ee0028a9292df00144c14969800a37ca1fdc00507f515e60028578909f00144274965800a3f424abc0051d790a7e002829e92a700149374951800a49b221ac0050869252e0028ebe888300142204949800a3c22490c0052359247e0028efe9237001485c4089800a022248cc00521a5136e00284da921f001485243e7800a0f9a483c0051f952416002902e88a700142294455800a115212ec00504b9238e0028f2691c3001478548d1800a38d2461c0051d3922b60028efc910f001471c43e5800a0f92434c0051d71170600285c090c3001473f485b800a39d200fc005003d01be002806e90ab090c11f8b4e87b7097c11a823302890d5e1ed835706a223f2426c6590c9e19543238b209097186c0fb4847800a0f5477741d780da101c89d81d7073d078e0f1806900da03ac078801b03b20e6a0d3c34b034d1fee0bc87fa90830d54771483d852e2f5a41bc65d1531072601281c88bef13ac2fb47c984c61f2236bc67f0dad185627c8614904b195401640d38d12034a27bc61309ed207628e8f9c8a030d24280477b8cda1dea40bc3bb22d1204614b802a901b1a244ab47758d161dd233ec5330cf920260bc8f86900f05e47be480582f2465a166c17905990b260bc82c88ce305e4338440b8066102a401c17920b91fee14a8e8c810f021c73d47f38682394a3f6c3411c6d1e360bc89c88ef70a3c90547258cda403a38bc5db221919be33390948b0f19bc2c346f386fa418a36fc00507b2089478543838b360e0a35ec179225d19ae12891c28c672cec4e946158cda396a2e3c00525063b92194c137065116e60bf8bfc8b6f1b144e9458b84ce312a1d1c2030e4a0e8a2bac18b030e2ffa165c179059511be2438f9a88d3048c894905501fe04142499080878f16e4794407980f245821c9c0050b6d0c364e084f512bd0b1e08a82ad06190ae61bd83bb0721053610f865f057241742bf85c7228a18544564061843e0afc85a907080bf472c04a82552281017603380650b89016e17e8fe3060100be65c8be5033e3162016c12b072500ae0bc82c6805302a40568b58801711bc31984688013001401d8f16800f175c2f28260800b0174423800900c2205c3fd8811045e00bc40480291e3e1d2438a906f0fe63aa4004906f0fe61fec408802f101200a478f87490f4a01843f6886900ba09d442d800b10960014343885523f22182002c00920de1fcc3fd87ed10d209d442d8f1b005201740158007000a00b41628369028a1bca014c811001200a4016825906821fca017c3c700b9002602e802f001209cc03088170ff61fb4434805d00b6017c14487f3108e0a84408880904560d0475486df1e3d00267c180090506216a030c05d02f2162c004885b0fda21a442382a1102220244308e67104900263fd800904e615d2004c84b0c42017c03085c70ff618343f6886900ba002402f8847078e20440fa8809045e0d247038f3510a901763f68869029a017413987fb0aeb)) (q (ReplayFast.packedGroup 6 0x6746744be58c023b225f0c8cf1e1a251a5a8cd651972055c5e545018d8e140253acbe118fe2e7c0ab8d3886af29d41ab826504d22d421abc35716ad29d653a815717ca09941348c0497cb302c1338d4494eb29d4647826717c92f865f08c6902a22dba5f0c163029e2e3a5ecc98f0d8e264a5ebcd2724c635d25e4cccf180e06146974977979225da5e8cbd1030e06146204bd19a2a062c5fe4bcf8c3210925d9c12b250914064a388f9119e24ac4f7830b0a012eae624817f1ae92e9e72388b2974300547ab4725851a1c9259fd237167e349c0c28c4894cf392428246b18332306a1bdc37b07760e9a33cc6f9074d17ee35886790bf606245334b9d8f4214125c9c18d18892e468ca814896b3477c91f499b9f262d62275c4eb13351ac609a86b0858f082c163438d862e0e325c3c20120892e06085907a80d702e40354b75824e265a4e5c3cf13952da610091c687c30f8495248258c9e2092425c2151095254600c8950874700d41d148a186b60d4c4504b3f831206345fe49df8306063460648cd919a22d24a2ccbf1ada055c5e847c993a61f244ef492985aa0b4c67c48cd917e13ac45e435784ce2eaa1a4c357119a25141a48928919b0d5c4664b2da1923da417f4b0b96d22c2c5968c7d02a6319a596cb2d02c2317a585cb69167e05945854b6996d231d45968cae96d32cfc6ca814f1ab92d7672e8f7906752a46548815302da2a72548cb1702aa2a425accf4d03fa0a640154919a386116a3e8c9191575182630487d116b22e040b88c5e96b3057c0ad8b5c96a728140f24b3b97d22d640ab8c0c95ff056c59d41bf802a06fc7204af99cba3de419b405f80be04ac8e44a9f97022dd40ca8b9e8ba304dc09c893480d743b483b405f80be2d4c2e8405fa28601ac54f80bb16a61aa4751861f0c9a017a54fd15300d641fc5a98f6f0c422a7a538c937067e23a2035d14316a601ac2e8c1f11f3501ae8a9806b0ba247042cf45d196a63a8c7e1806b06ce3dbc8a9835f0c9e18845b491af0ba2052454985b91a121a6c186406b96a63dbc8a9862100d610c457f8f5f15f229c43118a6a95ff18845a98f6f22a62a7e57c8a9f0c462a4e5498c2294d729ac57f406b87aa01aa551caa30d7d2da61ea855700d52a8e36086511ff52a7e5518a9e95d32ba491a923e95d32ba40b4816515162d22574cd8f236a286a551caa317e23402441c88316d248dc0c48ae896d32da40c6818902ce2f6a5b4d23302e2313a538ca711a590af615e822120bd2d861af8f7e96bf181c740814896a714b425b4b4f89aa116a59fc173165a056c6984a1f814a16e2191c323143d1f463e8860902aa05ac5ad4b3b82e205cc5c34b3982ae056c0ac8bc0966330445988d66966f31ac0b78b909667181c12f4b3184d63522597c9370d96250a569c0bb15a512fe25f891495d743fc471921e95ab30c467f81911a9d1f365768aeb1b2919160a9814f196512fe365892680d701ac25f46098f9a19122dccad50c1216e479c4b2d82ce05b40aa8c6295f7339c0ce8c1e95df2bec5778b6102d2324a57dcd85172605bc6384a9395262bec6004b2ba4063aea577c16302ca2eb204cc29701312bb65768aef178205446ae4af382c205d45c04aed82a605b45764adb95e62b6a594cd611966055c5e24b258bb2179c2094a05859228141624b2389aa141a06fc65b0cb2037a58fc2310b812c2e0ac8d36924324841644aff99d636bc0ca8d3a95fb03348464afb8312313257ac06d15e92be61ec85c515eb01a425e4ad58c123352425c1b9109529c656a818902fa35423e6c7d118ce05445b6459f8f9a167c538927718bd2bce9148bc502c632ca577c16b02aa2e1a4cac22513292bb60b48b8c95d72e740ae8d3695d32df40b18c5a95cb046474c42618bb217a413045ef849a09542f74ae195c22b945e2816d17b12b960b4816b1c412b865d08d9902ea36b256fc5db1f3d2b762eb92a888b72b7c56e845b16ba05d463e4adf95be05a40b2816d16d92b7e921816702d62d9222dc17308b62e7256ecb9708b631d256dcd99190205bc5d049d99a0637d416c8dcc84af095c8c046698cd231b463982a918e91b3e3678c9713b12afe011802700422da2535ca6b02fa060c6954a6b99b206246bb4a07811609645038ae915ea266455f486985aa0b646e8465394d6194a02dc68b00b5037e06f886895b3064c6984a67831a2fb2329c65314ce300c0ce8cca95ab33340c18d0095a7089454a4889847e2222568c70103992b2e01e821700dd2b2655e8ced055e340a334c66905560ab46bd4abd85560ab46774ab98c1a1cb2558c03117f92abe46586cb117d2a261098a88932b00e44ca4a6b94ce29ac0c5818717d92a9e0ea831b05892a9610e822305892a8e0c281891865025e1e78096953f305466d819f1b0d2a6643186c510d9025e05e8096952f083c08a8fcd04ed2a562e282db00dd15ce1208572952706340c28d2a951706340c28c5c812f452c04b4a89878a442a53ac26504d22f822dbc621179e29d42db4a8786da00ac8158251002a457a3ecc31b0fb12a0635486ab0a6d29fe5cd815d1a6929e60bc82bd0cbd160e2c1839e94ef0aac1578db894eb14e43648bce92a70a744a943eb8cfe0faa40ec4ab1039266e224899a8f9b167c0b487cc893b1a3424e4a73983234c40c88cde94e3) (ReplayFast.packedGroup 6 0x5245408b0b190e141a540c3791eaa004c4638a25886610a404a45ef9616289469d43df84aa02ec540922507be17ba512c505014a2892080c101020a006406b90a096c735440fa4b1796c632ea54ec50709da21d44354a5d94ba2a740ac8b169a770714283426584ca34ea664c96f093522fe65c81631b41229669788be869322941a486c717c131ce6648a70913731cc44d4d49a1e238ea5cbcb971a9205840b98c609aab32a46ac815b1c25333e1198f7893b3333c4ec8d0b05ae374a5dbc69b0d322eda6a9c6c5027528c62fc89f0913331342de83431a5514061568898848f091c2808d2b069228c2697c8cb0d8e233a664c33f1a552e1605d8cc896c72d8c0ae816f18c12d8e5b1815917092cde59b815902ba2dc2106c213041a36da667c9d905aa0b4c67a4cc9838a48922cdc59b1cdd327607880ef00c645b2645cbbd02e232a2123c247114a28c2434c8691252341a5dacc9d176a05c46fd4bc1919e333c457490789362f0432e890696b705d40b08b5a972b322c6648b949917054c0b48b8485b3315464582d9193d31ce6398165245d33260ae8d2e84cb09946a941bf9ec63d340df4ba9975232340b18d7e994b32bc6fd8d1d0be1241624c803f12092f063218647093521ae5e0886b1ab92e5e6fd8ca502b235522c5c58b1bc92bce6648e3108c638aa576d21915da057c0ad8b6295db2e140b88c608f9b1f345768af3172d315e6ad816d02ce315a6adcff11a1d321612081ca9907008c0128c82977f364c6428d5a91b300cc0188bf491a7356c5df81571959091e4e988eb11a6091c46c4d63a2222aaa642c151177d31ce630815318e529de53b8c850552327a6a9c269185934f642482411a7935460dc81be9a9f08840ee4b999a3a32ba322cb990c8922d645a88a902f622ba2fcc5f91319237646e89d299473754709826b18792ede6c58ca302c62eda44dcd53193a053c6c440f981e203bc81380f88be31ba42f8889a874702a41d14d4b995a0ab46df4d499bf6354c0ad8c9c9a7737246174bc39abe32c40ab8bc2838b02ec0e2841090d7055c65741c18d160bf418081c110d534c60938f529927045c62b4bad99262eb40ab8d4a9a5b43c407784591ca930ce61989b49a5723e436388f499971b1c4d989430cfe14546654d218a72231a64ccde71b6a0ab464c48759a4221d446d4d2186860cfc43d447b928211ec4644bb9977234840b5815517093486697815f1729347e21491ca9a2f2574362895e9a031b144934cef91f20d0c44b471381c61c4c3b7826c92d71d2438a901e8b2326cc2c8896a83930f040e44ced8d9e48b2675c8cf11921b144654875867e0d0443a4ce3a1de270266dc98f048e242266cc6a7051e19b481a4ccf9152091c4654c81851e32021e3c06f115a0f1a666c6c51365332e47a88cb06a30cfc1a84c8181c64772635c47508e6347a425c84b05951e162e78784974f48541834b9f808e13825cccb9902a605646404b9998d6059469d46459ac219146cc4a698d0a0a443e24a2594d22ad23e5d10115550d461a88ba70f9526e621490fe934726e44d18b99029e2d9a50dca1b144a2e7c0b28b6e998335646548157177932fe2f184e499772ed464e81571aa532561ab8c948bc71aac2ed85e307c6489265bcd31032a337a655c47508e6338a590c283200523960bc89bb1641136e26d84e4895b32ac25688e4995749344c74ba3804600845b2484996ca21245d14c9781160e2459245bd912e1b1c44945bb8b7a16ec0374c91879e3dc263ec62d0c52466258fc549163d310e6218d650322345a61fcadd04b2180480186bd059e06e47f98ec0981f0f4c5144be5852a0b225a1cded187e099c6eb492f968606044974b439aca062c6074b1f8a7a34e246ac17f02fa2fd2458c6ab07d22c7c5f2454195162faa13cc2790a82029445885371685150613c8ee501160e2463e854124262c922a0cee50cb619642b4856f2536116c2a0923120b223540154c7d98fa321e21488c698fb3b9446385e90582172263bc2330b9125e66218d17030a36824a5c94b059109e613c89768dd31ba44bc497793a6098c4bb4c7582d22df2638c885068224da5e8c79f06f12bee5e88afb1b3d2e5e5cb815f1a6131be18a8cbb132131b6878845a989b22141a188e892b3256427e8974989723a4442833d126d1ba6374845f08c232aa13cc53b04f214da624c257188b02f48e58f790609192e32586570601310669182d91bc130ce36389b2986310b42198e88984b470c1ba4c23863a01ba60ac3511d692a2627c898c858302f482742798582231a033c06704f126ee0bc9092921f047454442c1885214ec1608887121e3b3c30c84192412116c2a09231254e201c3c68f07259e1a4a23dc28f13750b062148c230d560fa42168c1509ca464c1cb84590c9e19743238433085a3094160847b00de0c741b98f0705920d942c292ba984b03bc5854387879e0f241c34c238866413c30c86ab08b648c406783790c5a3d3a60ac61907d21804461413b827627d2496c319062e01ba480c92d12be091c4804c1186a60d6c4574c07a5b622ba602c54916791506878920908b514ee29d854097ff10f421b806e8a832ffc29e85411b4d2fc6118801e8a7714ec5f84c018d563b625ffce2f0a9236aa5f8c5430a8e36a25f6ccb91c060ab46e34be99842))))) (q (q (q (ReplayFast.packedGroup 6 0x17bc8d28ef712fe1d4c687819d18791d4e62684ad188212b448488ef11ad17be0148c7701d209ea29ac30d1dd631b2280c2fd218e07da186c02918ee31b4074835f04f72264186425d8c5218b4043424d8a6a17bc56c8cde847700540068013046a25920fec6010c2e02f4912407d8c46283a014c1fd049a01f413d802904ba07f41268c9d00fa0a1c95f87cd09a61aac43a8d6301de0064009823b21751056208869d1bfd104634d86991bf1093603e828304990f7e3cb8d8884bb43c40fe420d841644b20fec0290a66231c014875300fa02fc0fe820d036a01541418895082108360148533118e01f43a9836d03fa2c5c05f91bb144e0dac7c88283041a0a84778887503f6234c66089d90d3a229c1a788fc841b01f4141875306da07f458b80bf036a04248dd8a2706d63e4401486ab10ea2e8c4698cc107be10548d990bb18fa229434e83491652292412e88d905a20f141068e9a83fb00a4299807d03fa470c272c283118d07f67a5875300fa02fc51381fd049b0c6401441fd974202fc8dd836d06d63e4414191c110ea07745da824d09ca0a8477881fd1dee24a46e08ca30a0232ba272c4e51a56352c2a18b988ea700a4299802900fa06fc3a988c716160a0c44a475380fa00a40df91c305060c6629988c6837f2d3c2cf407d837e01f40e490db005214cc964831906e9192e668818518110c66325807d161606fc1b088c706320c5c05e9103085a452a325c0290a66231c1ed81be8bff2ffc16045ef830e060466845359b22342c0be8d5889db304439141bf80fa103c03e90db0b3e01f420781be89cb22941a78936849b322c70941bf80fa39e401484d506ea0da422d407d805214cc4638029049a06fc03e837888231aac77285e309ca18644d485ff2352230c7bc407d817206d402a8f910d56104444a91030c020054009807d12ca096c2b481e088231aac7728619085226a21efc9c5151d09765f18b5502ae30220afcaff16ca057c63141bf84ba09341bc81bf084221d48cd812f11a621d45d68b170d3a274c2de8d2b1a7a43241ef425d86f23e4456e825d0c0209340df80290d5603040428c3f07bf22944bb8bd91a56038c1ef872318e61b1c4a143df975a32341338be2849b09341edc07b14490c8e4808960849b0de401484d5037e093443a830d9dee25dc5ec8caf01c634aa126c37900523e4426a8ed3037e25244c382590c020f6c00c81e101b60dc47f9830d12ee332c6958bd910b227d2123c4b704f1037e05e89671dca32fa03fc1ad14e5016e0678972805300a402d836d0292436c06f405b864600a405f8a271f2213b41268ef100b6091c1ef8411029201fc66085d118ca05bc5c443df80520c8c05f8f91048e0a24191802909da27b430f853507bd13b612388c6882300a41918401817e4afa191c373049b00a41268247029218241b588c70d521ae42f7424d80520dac0a4824d080109ee51d80f082a72efc53f816902a62e2a126cc9d00520dac123824d20fe231c35486b91c96052428285b906460c14276424780520a0c2088247085209ea304c36b0b3d091e208861900520a1c0a4860906e6289c1418875048e1aa43258349160d091e1418287012600548e8809b0bfe4504282856b13da2c9c77b82468c130dac06f441180520a1c95f8283193a0524200c5050f9901fe03f84bf06962cba03fc8ab124900a6200802900fe05242cf840f81824a72200d0db005300a40608378861b0d940fb82318d220c0a014c2310ea600a403f827b82922a72118c42906f246ec1188753005201fc0a48371162e0d840a48875175a234c209869d155e09d4449423180fe00a43a983792376052443a8b1711a6231c34e8429061a141c435402980fe05242008507005208c4060860884631044014c07f080213b4283827b02921d4c3048ed3088618240da810915da103c107823d0c42180430b8b2108422cec0148419006225141188abf14222f323a9d2bf06f1104e52088f28803100403f860702920de456e8adf1dee1414207886b082608c48018b370be3188c7cc44018802104603180f08803392c303827b0d5201fc0a492bf06ee1ae42828c971772021481385b908021a742a189d2880310045c5816b1a6910060aa815f173509ee03f823d029214dc23881bf190e141c2768aed081e231c2db820f0c024ad421084190052251413d87210ea6205c5e6823184b21e2412f41bfa1ea0de203fc07f150229740a481bf03921aa41ba8b0b06c21ae48d08f790136104443a87ca837f1aa41bc83711f22457c1b086b9002a07d47c8915f002a077405c8f79204646ec89988750a0a3bdc58a8401194901fe03f81bf039302e494e41bf9502052406fc505161501fe52e86a906f20dc47c88ed301721ae406f8095002a01fc03e8a5103c240fc8d840df86f202e40da805514ba0dc483f8a2723761adc35c83611da63e4454086a90292024406f8505172e06fc77b85f11c8208c492d8ad521b210640e490c3155e188c2e2858a8be3181c12741c99f3229042f841bf82922e5c1bc80b9036a015404880df0c0e04241b8907f23760d8411e86a90452101c12781bf1dee2b542e88c67181a35c469f8d691a8e347405481c895032dd486d837894bb2a0452e8c87204529765408b750292231c21486192006180428384ed207e439452e824e9503) (q (ReplayFast.packedGroup 6 0x15a42df807d221223dc79f812924623b92094c07d0ad215ac2df88f71606257c27e898e80fb17bc094857300f904a603e85ef0252223401f803d0076193432c85690ad62b1c1d589b7106a20ac416882f0b562d1c2d4412980fa0034881807d033a135479b407d84c204a42f7840107fe0f2c130812900fa17bc2f48535081e2c0c4e981d30a8e0aca207c0c321fa3e9c0e983c90c9a196424b82eb136e26821e5c12900fa17bc3268659096e26bc1e59109094109861ff807d0bde09821ffc5ef0a0a331c034807d0252179c32c85fc825317fc1ff807d0bde19342ef865b06da219416586bb158234ac09443ff80fa17bc13085ff0bde0c667c88cc684c317642ef863104c10ace2ef82618c9a1aec46341d3811615a413083ff091e15245a08a1313322b32094c65b10ca0b2456088dc80fb01f42f7807e80fb01f409485ef06da196c0158deb13da1392094c07d09a617bc2f4865b0ad215bc03f8129005640ac0ce81d306663d2a0e9c40f03a504a603e822309a604a42f7864d0bbe0c6444a819d16462ffc159431989a643f42f7807d04c2102414183190a0d0ace15988c689a717bc269807c84b7030c12d45358bde259a269c65b0ad215bc03f853520560b3212dc3d5123d074e20c88ed0c9a19642f484d51e9614dc7fc86c280fb074c03e81270bde466a03ec1d30bde23b42ef85e90ad217642dd863106f243f412d889507fe281c03e84d28b7715a42b585bb0b7d103e1af8f4a83a717bc32d916f00fe074c20782c88bdf17bc2ad85ff83a646f429a45fda0b2139a2f7c4270aae15342ef85e70cb2442428490e909ce222c3ca84248b7722641bc44438ad615a42df808b0d4633b4221458f8fd61a8c1c58d1684c715a42b586f70b1d01f62b585690b7e098c0b4807d1431163e2b4856b0df915ce02a8053036911a6234808a8a8f17246f545438bd2176412d808b071215a458a8af1168a2b3c6ce888887ff0984045856907fd134e0458569141a2b142b98b1c8927124c55985431569124e2a38c04891f1524588446988be119452b44439d4a2d0221ec22100550ffe5508aab1402266455d426384c62aca1a4ca631565098e50981691621074e3e591011506056451e419da222271a04dc05900a6110a031c07f01be018c04d819d091e1f54766409b80fe018c06f809b033b05e4354910908d22c2c16486510cba401c472409b84c60672031c0df00fe05e403186ad221211a4404406381be0d241ed81d301be0d2403f8179221211a41628be505920a6c07f8063087a026c12883fe887b037c884834907b6102458543ff81be01fc0bc846922122f9442c43db81aa25ca1a4c19d2212167a0cecf4b2212116a06fc0df0d52067483f83db0c2e02f41a48c4513522c2c30083ff048e230c50f43db80fe185c1ed826380f6185c3548149028a016c26e829b18920b3212ec9d304c625c2123c00f0925074e355850504b9037e955819d048e074c83f8a1f08a2037a1a4c0bd081226a212eca91156e2a140b08aac83a706740e9807f04ba1e34918866b06f1097603f88011012087c18e897704ba17fa123c9b9048d074e0ce807b00fe3d2c0a4814520fe003c12384850f920d943cb8afa83772f7c0b78b4c833b10f4143819d03a61aa430b81bb0c5a0214329424d8b1e20ba0e9c07f087a0a0c0ce81d3050e22ac0dd87cd1f56134c1a48a670f1212dc0a9824d04ba30cc2a48fa708ee0f246cd424d98e20932269c19d06e5074e63783150bfa05e46378991231a0bf434781d2883f210c12ec86d0d8e218a0ddc8ab033a48c41b9419d887a0a1414188ab00fe05e431082a706ce067435786a90d6e3a4c0dd87cd0fde107c8928a7902a6134c4e7869d236616ec18987410f5e1b320ddc35f0a6605220cec43d115609743e688d7050a0a0c31691b30bde3f240dd819d0a09235e03f843d06ce2014015829706c90976067814b04b910f645588d70f9a01fc285843d086e0de4094831b229a03aa46bc8ab24620de2455c59f22de116a44cc5df0bb2383c318488d80b2015c446449380aa03aa247c493091e201a42cc36506ed16ee1098205041636c22c2c287115a16ec1e78584902f24ac36389268f2f278c27c8cdb126112fe25f89248bdf101428544d382321e5a20fc4d10a09067635584d3217501fe03f819d0cb617a4014833924260674014865b0bd20ccc1af88c70bbe3a2c14190e5200506760ce8029201a321c0ce8029201a01fc0ce802921fe1ab48e588c7046618044d343db8d5a484c160823306090676014807f033a4ae405c8ccf0d5a107c182419d87b601fc014819d06be0dcc8d08ccf0bdd0f6e03f8029233a0d74612419d918e0f6c03fc07f0cb6067401485e9067101fe0ce8029201a01fc463427b817e0a2203fc07f033a4034014407f80fe43d403f8429005231dc285827a80ff06742cf90db033a167c81381531c9600a463b86ad06f21fbc34e89d318fa226403f47ef972a3aaa3cbc10f023a33923c4cce116f20544669475397921d4c60b819119b91d4e0bf817d17e514d65298a01155605bc51e430d974e0c020ced16f005231b47c8819d061a14d405f88c7051208cc2f7c61f0fdd14d6014830d1f220dc4463812d1d4e0c7a186c35f118d06766368f9101d200a463b830d218a14d414391c106da289c8dd850103ea) (ReplayFast.packedGroup 6 0x4ee2a69109081615bc1538431085e019c68b86a31ebe1814684840f10be27c44d98927094e182c2f9859d09421f8c0d58799121e2b94107862480cf15cc4e182f908a2153409d8691093642ac21789f3079215342428d490d2211444fa84ff08623924437841b060224b48de89ef06e616b40338ada827715cc4e182f90a9a04ec4fa842b085e3924437857f13e627bc6a485ad0ada3d741bc8eaf0a6915b624c841d0c0a3d6454942f98ae6270c4c989b5088e09744fa84ff12c2153427486fd0ec20c5417c927b13ca0e2c2b6869b1c091d864c988f908d231e463d8cc314aa29640c78c81196a0d744a342f98d5605e47f791d7052a251c44a8897026e023c5c58bd51736135c0c4818f0b522dec17c8bc68dfb09744da89f5125604ec2bf899311f211a463c828d14aa29648ee457f886210ac4ab857f0ade3d7c30246f7a496005a377c20f1e2a0c42338c91b1dc11816207869d1a110bce302867105e51b36218842b0ade0a5c2bf880906f200ac24c90591476106c1254229a37a286a0a8c22907fe0bac0a8423b9ae61a746ab4001800208ea313c0010c4d07f600081fc8d87000493840df8002037a031c00100c5071600081c48d7700045c246b1800234c233cc00111610bce00082f28cbf000453c465b8002311232cc0011801193600089ba8c7b00047a745ff80022d7a12bc00104ad0f9600083e48bfb0004522437f80020dfa127c001049d092e000824a829b00040a645ef80022092242c001090900b6000802c8bd3000492b45e780022542225c0010895178e00088068bbf00048a044178002105a2edc00120c10b8e00082e28587000416145d9800242ea24ac0010929171e00090808b770004841430580020c12042c001010916ae0008e92810f000404345a98002197a2cec60b0d8a39ac4934573884e15ca2bfd10910120c6c004457b84661e4a2b9c4c30a110e4e6b986990d3a35dc6ab831d07250dde18d831d08810c0614e835d125a1a441bb82ff060203ec565456f86360c74510456b8ac63f3c4204569861626022a4c13925810676058819c8a8f00041ba837905c60d922a1c761230d005e00b801d07da17020ddc1bb129915061ad88ca8a6b27cc4fa892b13de23e463c85ad0616329a14fc98f12be26cc47a829f1125134e4c789b3124e23d429080f501c63172247c48f09a5125e24b89c089cb250c870889289b7250c4af87f31125134e4da851d138510564a183411125104620884151c3d06760ce865289831eec4f744a185a203d47668ce8892f250c4d989271f2a232a249c541189d123e28f922688d303bc87884590b39103e2078443983a06340c48bfa881f311c6d441bb8376286a200c6af11410ffe1148a7487974424228849b09321a341e685c5111e38ea1d5ccb70306062466843498c7a27c20a8ccd716fe054467443198936126432889f910b506ee0c781a30375019e00086ab05e619c42bd824d0b3e019c93541bb83763062159c08f16d50a7e0718521011e2dba131c263053e066c0c781a318050a7e131892f1a72065c610426384c60a7c3588d32853f060c0c68c0a84c724bc6d04261862a2f9212ec9f52482264a126c00105e60354338857b1e9d019e00086ab09ce176c2f683ed07de178c88d829f00ce15fc32f4229816206742fd41f9917e2f2a0e9c255243d06760829259020d04a626d8ed6811b0a4496e408b8a2e3e8203ec29712f501261558a96808b2464585402989de285a008c35314690006000805900aa0674260800100220122000c0010023067477b8010800301f40148b450002067400885df0bb2011431883d5050a2382022c5690ad60112014c19d0252000603e8b3d033a004404580270712196c2b48029164a02345a281d321ea4424153800114f600cc4878a870a8643f458041d380fa2cf40458a5b08c6074c5a28389164a177c2b4856f045240ac34c8d9d12f9023618c8010805301f4008808d03f201ac0148a1483f301f41268a15167a022c52d846303a62d140fc869910f909360e98011204607e62ef8b20811b01f40ce80111c66023495f8a5a811b01f40468a1502de2c52046c56b0ad216fc310808b00fa2cf41e08011004e408c058806b047a0a0c519808d14b62bc401881171df2083c44c8b00833b109c03e819d0022179c32c8f3f0aaa137a014c07d0022479454d815d162900462b58029007a00fc44680110b52215a008c029048e00420d7c6790da90046014805500b2004403e84c1009211a41a48545104104a67d18e72805300440fc807d02520f540d780110bce196432d84c102620b2405284df0b8e00a20fcc8ed025106be03e8ab5035e04a400884b722923e8c23881f907aa01ba0fcc08b00fa39cc5a283c3004e15ac2b78109025604c40928a5b160229ec06382130dde0b4416b81f915c504a603e80110ad615a4094849304b904a6094807d0fa104a62b4856b0b7e10a403e80111c1e124c4e9895900fa2cf434e8b0080931ecc446803f007a00ec03e856b168a2b8c59a8a4d04990046094819d002210e40244011884e177c32685510d76004404585690b1d01262a885e70cb201f4024419d885e06720e9c56b0ad216fc03e808b167a2d1452d846304c506762b585690b7e01f46768b44825310bc03e855f0252193479d41298832004422184270ad6))) (q (q (ReplayFast.packedGroup 6 0x1c5404984291031024e029800d047a024c01e8039011e3aa45a582671705134e3fe885703d2202a171c17905c62642267cff71d8e086c346861d24be12d451043f79fee3b1c10d83f701f6288225cc039007e12e404d44a79f623e0c7a8831b1c7d12860c68be2892f184c3f440018c021aac0008678891b1af42d4447d83360654685440188022f82165c5fb22120b2a23dcd391abe05940b48c69171e442483f85fa84df09bc2468f9a88631a7469a442b8b9e42da1ffc0d51f090d362c089db0cbd0a6e090898501fe0a6c16442c386e242fc6114103819a040c8e6848305850c061eb8a2885bf101c95c42dd89aa033c80b4255a206225483686010001036e0da84ff028e052406d8f7e827b089c42d4029827a00a42fb86390c7e1b6c4d285d30b964b62115c34d0d0217dc36d89a50ba6172c3a6875c82f706cc0d8806e811b3c0c04640df899e1dda046c08d04aa037c170836106be0dac2c8868501ea40dc11584e905ba18cc256851708fa125c3bb817b116a1e1c7228e3d12d90b762ab806684570b841b0835f06d60b74217822b14610b76046836106be164481b825501ea1a1430f80df05220dac1a38633096e12b428b853b08fa1adc20c877d0e6a255416e81e70b4a46bc16f88cd108217d216fc7ff092d09be2e38ea0811b14cc170836706d6187c5d883e9045a109406183c9011909561b3836106d60b7c13792990a66249c5d8822d1d9a3424317869b04a909be16f842f06d60d8406f835f1226245409f851304de1adc0a48fbe84df0dac13782df86c22494170836b05be08ae781852d04550b7e1b084be81bf0d841af80df11fd09be0318eda8457017c0e9c0670abd071610b830081bf0d7c06f8687127e1a24339836706d60d1c0e2828310f6250c4578933045607a430880f507fe1c6c39887a305be1a6c2c941c586be037c343893f06c21d141b3836b068e07140e9425594d608b454941d384e6250c4578941085616b404e826e838b037c35a868906c20d7c1b586a9068e2614766825481bf3a8c06f86b906c226141af86a9038a3d2c5c88ecc838b0dac58586090d7607140e942559616182435d8255017625044578943122e28ec43d8ad315960a6453240df86be250c1af8431127e037c7b7894108f6128449a447b8a4e11ea250cf6f094224cc7f2893089432504295847b8d9624da06fc36b06be10c449f8f6f1e76037a218c35f115e0d7c4a181e906c216343a2836706d609cc1a3842b013a470413784310d3633cc0be8d4088631a6c6be442b83d2163413984310d3646bc21544319afa30ac0c28cf2885707a421542e186be0b84409442b84de360c0c28cfa85c30d9c1b0836b068e202c16d842b05c21fe40bd87f6885721440bd882285c308bc148868303d218441ff871b0e321cc472282e11d6a00f401c92d30322304a20dc54f0499102e0bc89531ff10ffe1b98379068e3caa1fbc03b1e850f2e03f849e876f0d5453043ab85d62f921c9c7750d160d844388a4f052a0c54175884a83f7041c06b81fa869301fc0f842718f4e421c36e819104e10a660f4925d1d661ef20e7c299039d0c9e4a186c7128d0c6615f80eb0036161a180cf4d139d0be60ba816d24650bce11a8bf085970b2c63f8bdf0332317a165c2cb17d605fc63442cb831a060c5ee429fa0fe167a126c54b00cd09261d58d5f1a2205f46cb422da3820de20fdc985215a0b220e7c1cf0055076633d8ffc83571a142b54151851e038c193413b9ade335c23b8d7282670d7c55140678a9a019c21584311fa602365d88fc31e063dbc1af8f5f0dee0edc33e40678ae6019c0a8813b0a9a019c2848e49237a11443558431085602340d581330d2224b41808485215603e424d841b06e609345db8ada826710bc09983210d8a07420d5c13b1c9246f4033854d053e06ac217857f02671b142fc408d8a1239248de84510d5610c4215854d09d2263c04681330d2224b418084852156126c47a841b01aa038c31e837305e6136a099c13310de263c724846911ea038c0ec8efb00d2249c4f581fb119607a44fd8ba883b3126420e8c4f031206345ed4133924e257c21789f10be621bc72483e908a21aac218842b0ade1b3437b839705f204cc77d80691ebe17140ec858f19da2e4c6d141d9928605e44af92470b121054272889303861d24047822d049104ce2188499093604cc20e8651063228841658a9303b21b3a17cc9f101c244241e58f5f09b62a4c92386ce811b142472491bd0a9a13a4046829f9c9246f42a68691090a03e450d408d885e27c4493859d0fc61f7c3b48e45011a06ae2348a1a811b257c21789f10be6392409a83e90d561b3437b894309ca023492385d30b1e0fda09dc0670ae604ec0a8c4ff0872338a09dc13b00ce1534215842f086205444968509035611a414f8e0b06920e4c17c823a872719d409a86c508f623ca1a4d19d06f228ec044429f93e226cc47a860b0022250c338919d237a0a7a0d5c92d1fde06ac13091090c0a3d7c1c982f98d8a04dc4a041ab931e27c44af89b31286182c1a98a2f0fd2224c3f191d7100a1e6c28789e08277109c21780670276054629091f7136504ee217850900ce153409d846907fe3b3426986a30d8a24944d883491a4904ee217850900ce15340a891bd0276286a0a8c15112ae164451880f51a01) (ReplayFast.packedGroup 6 0x424554804b23d22c244d589f70162191c2fe40b1951a12dc2ac85531626138458c8465098a25b2025c10915520bb457b82fb05ea010c525802305a201044fb85650ac611c4241848b0b522c3401b810f16120eec1d3875f0df21d5c36a804b01461194058410f824a0f440878b1b0afa474c7b2843924e9043e0118125009a04343b180a30e7e003c1638215158504362458b0d006e010402683bf22f1042609282f7160a04240c08fff15190426243818f1631040e4fb82050426082c56b8b1b15860bd417d848c816346ec2ac8b12809b15942b1847109162c341df83a6809715942b0839105720ee4586855d091641aa021c04b00862bdc4fb82050099012e72582d113ee159c2b1804b0e1207b4026cad705f600b2025c043054e2bdc16880410e6d010e4fb82f1005901062b38563009601045548113023204345258af714de010c16882ed1c962b5c82482ee80870104554810d14de044c525811915ee046c587810913ee040a020c11d00820ffc537810b23ca292a020c11d00822bdc08a810f149626145374041951a010c02085670aca0134525811701922c3c05885c10f52078e2e986d08163042c5378117161e04744fb817904dd013608e804d13ee15942b185a70ebe02c45378afd1c9611c40bc82bb074e125458640b180860104026804b0212159c2b285610222032c58785c705de1bfc38386d10ea201dc03a8a2b141602cc05883f1071e2c241e883b303c6003a2e3c5a70f56170608e804d0096158c2b091e7163645ac2d88223252d169e025870121b60bbe2b385610b4d047602585670ac6158416882ef161e045c088811d149629bc57b82ed15ae07b438587011c96169e15382bf0b810bbe16880430082012c2b385650ac6169c537810b021e292c57b82ef15ae07b438587010b8e2a3406585d58da6174e03b80750b9f28ac2e5d07f1415171e2b3856101d21e7c2e342ef8b4e29bc0878af70216292c4fb82ef0059171e15385c1839a2b0a2d3c2d10086010402585670aca158c2d38a2b0b82031406a80cd151a292c03b81150da62bdc38582ed03da2b5a2e0c2d1009a012c08489f70ace15942b190b320b63a3c2388483161a19341d387630e1a07b42e045a7809a012c08489f70aca158c05991732166416c747847109062c3432683a70ec61c342d385c195ae0bb457b8e4b022a292a2d3c5670ac607b416880a100263a822c9ce151a16067c61d45919c06067c61b458f9886163c0cc819517ed163e605819f19a5065e4bf8b3b10d6065c5c6816f18cd0aa623880f51d9a2b2462a82a918a116262ad80668b0f348449c458585fa15fe7b082fe89371b244ba423189361974118413b8a3a04ea2bcc1591b2d15ce2ed897287630ec41798094876318741d8456f862a293c17e869105d50f1e21f83c700ca08a22b6c4e517cd0fde3458a4e876b0ed429484cf07ee12622b5c5e50bba02dc042454f824a10d22a6d0c1226a1164331400d8aae019a000c00d00010936006824c83a700340e9417b801a05ea161c00d0585102e006840a8837003420d42f3801a0bca1bbc00d06ed152e00686f68a6b00343384067801a019a00bc00d002d14ae006894a84b7003412d450f801a1612272c00d14bd136e0068906878f00341e34129801a04a2269c00d1f4d12e60068c3084f3003413c4479801a2ffa230c00d12591156006892087cb00341f24453801a2882220c00d14d910d6006884688470034211441f801a1b7a201c00d147d0016006800480fb003403e43fb801a25a21f3c00d07f50ede0068578875f003442742e1801a255a16dc00d0e2d091e0068434845300342204089801a0222099c00d1079026e0068ede812b00341f3406f801a114a02cc00d08a9015e00688e280ab00344704053801a234201fc00d115900f60068886807700342e04039801a3a2200fc00d003d003e037800d876e00341af800f00aa014c04d81b506e9003e1db805500a6026c0da803f007200ec17086530cfa3cda006c00f001a051401c805500a6026c0da803b0266194c04a803d00ae016403f8179076e1aa416d86b9152a091c2cf864521fe389c201904319d904ce02a8053013606d4007800d028a04ca04dc09b076d04ce1238b0a813714b404ac09b012a01540298039007606d42fd824704520eba04dc3b7007e00340298095013600f402a800f007200ec02b80590cfa051c54a85fb12b60da47058862812b287401f8039237e00ec04d849900a6003c006841f084e025423082db0cfa051c2fd895b02660dac12f84790a3a20fa23cc03d106220544178829101e17543f84461807e00ec04d8499107200fc20f8427013600ec290881b104e13f4230855b18d638b423c8d2288c3026c01f80390076103c655847308ea06345fc441f807e00ec04d8499007a12e420f85210a2e211220fc82b0a3220ea1d7c247007e00ec04d849900722cfc207849302ce118440f8da508ee33a204dc09b084e0eba1dbc03d1532217204dc00d00a6025401e803900760edc04d8557048e220a1dbc05300aa3c72194c02d0591024e0c48c1a807b024c3fe803d0076107c16d82a121620d7c269880b0d120edc41c409390261ff404987f5026e0ca420fc42f083d0ca616d86170542215c590880b0b4e3c3a049c7fd001a204c1a0822f001e051409b83290e92)) (q (ReplayFast.packedGroup 6 0x2bc027820f040608441048af715ae2c6c56181b905ce3d8a01ac7590e1a009c026803723722c3c2318a4b024e416401a8a8c809b0024537856307820f0c1dd8b0f16362c3409780c106021394151804395ae2bdc5c38ac2806f1d5437c8027001229bc01985670aca158c01b8a4b018e1b440218a0b00e628ac1d2841d1619010e01b87510dda00245378a4b0aca009c3aa80330ace031c3688b8100862a34020907f232228ac026812d15ee0ab4561825115ce083c054804e809b010c5468997084e4ae2021ca4b02ae01dc2e740378eaa009c0048a6f0066159c2b29077018a033c36885d3151900d63aa800914de00cc2b385650196078a004c035001221e45254009808600d40908009161201042b1902108e200dc3af878106f62c342458b0f0782118c2578539233500de021803507fe2a3406480091612009c2b385650ac21d5c0878b0f09162c3401b83bb0da60e3c03b807507e228ac03c8a0a806b2aa402189850136292a004c009161e00d4554855d079e012e7c88948806b00245878043224e11bc5468183163100260048ae7079e033401a804b00d2048c57b820f155202bc020804d145603fc5868037016e11cc081c421163103fe02680d7883a28aa026c00915ce0f3c0668035009601a40918af7041e2aa402180af008200c4026810708e202dc5868419022502de2b28563077a06ba034caa90086003c77d80b7151a05fc515404b804600845258a0b023e02f4007403583fe01a403280cd15520f3c0048ae70086159c2b28efb01fe04144c28a8d0026031406b8a4b0096008c57b844110c22c6c56b83c5006a02844c48a2b00ee1b42066c3cf00122b9c02180410ace1594090894907fe03040ff8a8d20423e144c28013018a035c525802300962bdc220886116362b5c1e28035014228ac05480771d3d012e525801303fe158c2b0804b163608841808ac315ae0ab40f58267012f0284515404b9496004c2388a8d079e27dc2b28563078a03643d487ab0df21c041d3815b02062c345898ac30bce10142c1400980860f3c0048af7012e2aa40908949011207fc10e8b1b1586012c58780d90f561c0408189851495012e025855d20d5012e06181250a9e022456581ff043a2c6c56b804b158500261118008814f1a7c1e2854301b1026e0b1814f02ce282c54691bd1625025e8848a4b02c6053c0b38a0b151a2c4c05d840c809b2aa406a817f1519012e01285630ac2013408681b70ec5010e0258ad70212048c1748b05014e2c2402181ff040e080c58d8ae7013602fc05a8097155100261e780c30011010e0848043043e029c58482e9160a0f3c4a48009155202dc04bc18b1455010e16885670ac6012c56b81ed0e161c040538b090212048c0218b0f0ac22b0c5b4823d019a0f1458d8089044e2b9c04b82411415033616885670ac6012c56b81ed0ac20424066870f0f621c345258023014e2c24091803500862c3c02086e30146110458d86990b650336084804b15ae0b442b385630ac203347259071054e2b0c100904a814f029c8848a4a814f010c58783c102120ba4582812300962b5c16885670aca158c05387590eaa1c3437c81ed03de081c101826b16362b9c5158995079a0e94586410980962b5c0218b0f05a2159c2b18af7040a07b438587572212292c0848b09021f0f04053410985a22bdc0258ad7040a159c2b181ed0e16010c587870f0f62036458d910914962f94380810315860f4c2c091c5003a0e6a081c5670ac20ab40e640fb87a626441a682210b0245c206cc5630ac21a7c10983c50b65012e1768af700862c3c16880410ac615840258b1b0d3e084c1e285b30f621d0418840a78aca1584231839080970bb457b82fb05ea0b444fb85670ac2012c06c82fb05ea27dc32380fb021e029c573804b04360bb457b83d712922aa40578103161249242028407162605ac50540fb814e2b9c025821b05da2bdc0218b0f05a201042b2856308e212445868037077a0e9c3b186f90e7e39f41538e4b1496262455483d71291029e07d804b05da2bdc17d82f505a227dc2b38561014e03662d4864d0d7a392c5618a4b055a07343808739058d029e17d82f513ee191c06c80a70212043e58683cd0705029e10d83d712922aa405580a70b9d04260218b0f077a00dc02582ed15ee01044fb85670ac2040c584837f13222b0c725802514961b841568ad08207010c58783bd006e0b4402085650ac61584013911f009e1cf43b28751074e0e442548463061e292c1538e4a80970bb457b82f513ee040c105820f01b22b0c57381b90b2e03ec0258e51023e022207dc0fb011102c683b80668097092c16d838480870494021804b15ae0bb457b81030426120c8b18b1a8097010c4fb82050402081c0258af715862c6c348848309160b941ec814c809708141038af722ca2c6a021c0431496008c09282d10082159c2b1804b15ae00d40f6870901622aa4084810f1456029c36a83b90979044e0c68b18821f042416885670ac6012c56b81ed0e1600d40218a4b0046159489a8a8d01921b4c03a85ca82130b442b3856300962b5c0f6870f0eca159408440b185a2159c2b1804b15ae07b438787650aca02c4084c47109160ea458640b185a2159c2b1804b15ae07b438580350086292c011856513562a3406485d48097010c525812505f6) (ReplayFast.packedGroup 6 0x3a5a044c36b0e8a3bc4200407786da0712003c555000d018616c8061191e0b5c62c406185aa0b4c629403790d200da003c1b100c203c4003836d06d602bc04480a704fa087410b809b00ed029e0d8845281370dac1b680bf00c2001c05785e1014e06c40788043009e33ac04d835b06aa24aa05bc5d119da35845988c06814f464457c409f866a0a947c2407790ea01dc406902113b2249402f841111ea229c47e834f006101de20080311bea385c038c69b11e900c653b8a08800f06c4053800700620a0c01f8437204500c6053800720fe01c40d8806101e20b441b6836b016e05ec1dc807719d6028c04b8c83187632a45048dbd0062027c6fa8115041901de34580768147028c67540b7a0fe029c03081b106d601b413e8217071a2bac8c8915f002621d4859880d213e33ac2e88d43181209ac6ac40a783620db41b58fdf053a0cd4053827b253e15fc1c640a79ff217741b5829d066a43140d8836d050a0f1c05392a105fd001e00380af850a06c411440a79ec21a3c907400780e201841b6836b036203c4053887103e2001c20d852710ea0524055c15f10d501c60d8806101e20db41b5821d00e22cb41418251233a01dc053c097009e33ac04d80a3869e0d6c4a3409b995237d45de80e302e223d44bf869d0ab2384204bcf990e461b1447a833f128501de4068ef10202070203ac55b00e501c603081b1017e0db41b586910d1e1a2c94482fd1ec242cc804801922e64744141825100e2106c039c19715fe2d6c0af407180d633045a88f990e461484666406b89da2f0c0d1819b181101861b6836b00c220143fd8261257a15ba030c1b106da0dac14d855500c2470482c82c50cd6202416486510d7e01a6200802f8b2600bc0b78bcb16ae067c5bc4061885e01841b58fab0aaa0db40d880bf053610042c780a1002a004c07582c9058a2a9432b8651051201ac12983b100d101ae32e8651199220da034c4010d2601a424785d11ac901a60bc86ab0b7614aa030c36b12b5015636288c0809f1a8c4c9404d809a34446af81931c29013623e88fb1ab1010e7c68cef0d8a23d41a18892805b41fc01687cc808315ac20b402d805a00e6059917320ed00de6ee88691a2a0b5c700403597a6057470e402d805a21ac59c815d16d900b66338b8d02de21aa013c267217a2ff2012c3cf072d008618d92df0055007610e80548013154452a4003804e2c240018a4b009a2aa40048b13003a282c16f815b151900760018a4b001205c45894009804e2c241e784052272013455480c100ee2c3c012800914de000c52580c7004200cc2b385650ac6007458683a90ebe1b4c0388096803b106458c800914de10740cf8a2a8007009c58483cf0ace1584001812b003a00b45058407017a01cc4e5839f001e2b0c00d913b242e08f47d881cb208e00da016c0271612000c09583cf001229bc0208561006a00b4573825b0186022421a8acb043a00e457b8b1b15ae2b0c385870d077e0b5c38086f1161a448c37982a708e203b406280f6805b00d40138b09000627dc0218b1b077e2c34244802c80870074001812b004e2c241e785670ac2013c007803704421c2c5618701190900d600e80030042009c58483cf001229bc0198041006a1c2401c8ae7015a1b8c3c88043163600dc027c0c10135010e00e85630ac201a201cc0030256009c58483cf001229bc2b1825b018610d4565821d008500d600e80030042009c584800914de00cc02086d501562aa42ae8bb2803b009c5848003025607fc21a8ae7041e08441048af716362b0c2c080608007009c584800914de01045878025003a282c0018b13080a46ac8288b0d00360ef405790770df22aa43bf817d151a019c28184b109aa02da00ec02716120024537840700d60b040274003806a2b0c01c80351586028c0138b09001229bc4fb85670ac62bdc00180751636414c2c0801d07020df415e8d4d10062c342d480fb077a02bc2cc876315ae1c344c54075804a0104053854520ee2aa2001c021004e2c240048a6f0066159c2b2801b018a033c8298a8d163601d400180d88147009c58489f700722bdc109820f040a2c6c5738ad720a6006c1bf4039857e436a01ac02716120f3c01a820904162b9c57b80c309a500d601c85451552479401a8a8c80730094020803916360f140538af701461e0c8bb40a38042009c58483cf001229bc01980410dca272405184d315cd00e601080271612002453780330ace15942b1803915ee013455480c1024e47946078a8d15ae032c03a9255170d00e6272809a806b00245378195032200d2012c00914de11d423b8b1908322c32010c0271612008c5258025158600845058073161e02f4203856310a60f3c0048a6f1cd2075c648903b161a00e424e8b1b08ee2bdc34f883280e702f41e7812b03ae003a038c027161201c40399167141502be2b2856308ee0e9a013c02700ee2c3c0878a4b015e049c04d40b78a7e2c62057c077161e15842b2802707820e4422f8b1300f2026e0268aa880f3156c8cd407787aa01348db8aa880d3188c2d8404f955205f4546404d801229bc0c28189006b040c5154027806a2aa401383bb161a0024537818501ad00de0048a6f0ace158c095840314522bdc4c58ad6804f00d45548751004e00245378033008205f40c28187151a28ac58291c115ce)))) (q (q (ReplayFast.packedGroup 6 0x8a404184d3007a039c0244083800e0112024c3730f9a052c043403d800e00cc031802708720a0c8e590f10f9900ce01380070abe14ec3194027800e008c14180332382052c01384d9007a453c884804906ce2d64302841507ce1762024c03d050a12e400e403d8066009c26c80070506008c8e1814b238218b431485d9007a0f9c0dd403d946e0322013c0270a0900ce0038023006617ec8848007004600cc13182831a3e182201bc47b0596053c2bc4033804e0a1c05080830c32142c2258504804f001c00640238836018a009c037007a29f40118033004e004c7bf8f7b19ce192432885e918ad00ce011800715f5008e0118033000e02a2019c023007a0cbc0a08d0f00662df43358367005603ba011c0270092316c01e8d0f18ae339c01181048093012401e80dda3ca39e41bc4049809220241b480a998ae339a024c03d23ca339c02480a917a21982054c03d23d6413a024cc751a1d00de01e8d0f20fe2df4019c16f02d2316c8f28ce6804f343c01e81430066009c6734033a3ca457c0828c5a804f343c0b4921316f9008e67f8bfd015200cc0118d0f047a02e41b492b91a0e0454155820f004e00dc89683a305a22d8c67c40378772108c69183c1080e346a013c60701c2343c67f8f91154e00dc0138cf904361ee421c85f11a5100de6878cff17fa02a411e80490d3a157469140139a1e08f467f8bfd0152479462d8d1504d2043405c92b90026181c06e8d07022a0aac10782770e421cec73e82d1006e35440fa87b9180d03766878d1517fa09a409681c9048e09fc113821f1a5233c431182af1139004e8f28c5b021a34547bd924b0212004c06e8455025a3dec0a492b9132e4ba446f8400821b041468741099a1e25cc082c16f16f900d601a8d708207345c4b04101805e00744308264806700cc55840ff92c203ee4c989b51472279207bc5e3254e1a4a078c44f140500ee268803a81db155403f40ad815a02a48c240ad985e02b45aa40eb852208bc30881e90e8609c478740e5867e054206cc3650039035e3538a68819b1a4411840cb8d5207f2064c14b0c7900a62888028818b144411540bf867a119a057c41b22dd029e30b8b20813f0d841fb40898aae162200ec01d06e101c6127865a807f142c13c401d86e6001e038809f000e0dac05f808900e20a1400e800706da0dac04d806120120a7409089ab1ec20bfc01f83ad25410226038801d000e022445282a1115102260388283013e001c1b6836b011203240628d2b0b7a0c9c19e834f1bea02bc193834f1a5616f419e828f064a3bb43f389f50a32184c05387e90a5e26ca064c071013e001c1b580be811301c404f800706d6022405fc07f1da102261b58007013e01c41418285003a02fc1b6809b018a34ac2de8327069e031c04485370d222cb495f8030818f146428989c2818b274c6258937069e37d4057c69b0d3a385c20f8e10814f34ac2de832701130d3c19e8e1480e3001c05f8a2706d6001c00e8071097e0db4044409f800e02fc1b6809f257e2f9204fc01d000e02fc1b6836b013e026c78d8651257e0b2204fc01d000e12fa04dc817122902261c681c080ef0d6c4544061a18a140200ec01d024e022200ec36b003a43141688e97003a0db4030809b10120dac168807706da276404f8d0506d6001c05f836d127a01fc2c8409f855623d434d869d015e0b5c689841f1a3101de1ff809e803b029c04d82d106da0dac00e80771de21d146e781e9018a46948108d0501ea26b2062c36b1de203144f386cb13d5031600389cc80ef026c1b6836b003a029c16880770e8a373c0f484c113d501de04d836d06d600746fa82d1000e01c406280770f910316142828306da1a3443a8179038a0b145028f190b0227a203bc2d1204215c46194071800e231a00ec0a701360b44003836d06d609cc00e807700e20a4419287490e3a031c06281e71e9a3ac401886131a5623aa062c0bf0189031e16880bf1de21d14062ca2713b101c616880711de21d14799893e80e30b4405f88db006208747a688c705a227646e98121204207a400783ad127d0076053809b00c20b44003836d06d6007403881c505360b241628aa50ca2031c67b81e9127e3bc446382831e3216d45a940718556236a00ec007017e289c053801d0522018404d836b00e20b5c155827302b23ad443a874905062ae44794071855603140388d18818b0aac20f8d130d3a23d200ec29101360184168800706da0dac0e2829b058a031c67b8205003a031468c401d855604540d4869b06261cf40ac8eb519a61d2c85e86fb17ee0324689812f003a265c1dc83f516f103264e9853d0349031e155811505ae02bc4e980c51bbe084c18987390dd603940ac84f902de351448580370cd645bc48140c5a39e076c8d940af8d361a746ef841f1bb5029e03080c5014e02bc155889e814f026c168800706da0dac03b80c711ea00c47a689d91f0a00648e88283014d031e185889e818b026c1b6836b1bea301c057c00706da0dac1648651114a3c6c053409b86d60db4003809b10120d641aa88cf00fe1782053caaf119101de168836d06d60a6c03b89d881370d2c1aa88ae80c301840908089800e3b72030c36b06da01841688089038a0dac1b68c9f000e02fc8dd8cb50d3a01fc4e9853d197102261b5836d00c20b441b58089218a) (q (ReplayFast.packedGroup 6 0x31c068895b06c20d7c47f40d1818e03444b188ae81a3031c84d80c701a2258c49f40d186aa0b4406386210b5a07a496382990f4e1cd44b1887b0ad2236c4cd80d10c6a0a2c14984a7127616fc88b8ddf1bb202341a28dcb0e9e1c0c3df40d190823c0c49940c78d9618ca05cc71f13e502de0448e4c81670ffc89381d281530f5c060800e812306540cc8bfc80f30c141604015a2be408c00a8f970bbd01de07a851d19ad01d6175826103f501ce2f7804680df006400e406d89f613e44a7405983122dca026c3e90c4d00fe0038917147612f4033403d9e062ec42a58a23118a19f201dc03b04d2326201dcc3917d60ab46144033837208549448ff303bd00be036806513f2003c201843c800b05e4019802f000a0a5c95381fb007a3b5401f82c9059a0c7418d8377009a09e402c8fb5067241e42f681df007603dc2878ff280b3288c8de84d515d1013600383690ada3a4201fc033005e0014219842f085a01340078127007d013614b8058807b00cc0178005009a10cc214842d007a01a4035c8f1101101a618e831b001d01667c88020809b00bc0198043000a0a5c21f837703a62024015800702f606c41108be720b20ce2021c42f0a6d00ce14b835f003a1f6485f831d085a003a017c433052e00bc19c8033063600848f28808806700cc14b802f06723fe477d80050452003c1e484992336018a017c033052e05e42f68239046608dc0378043018600bc287800f03be0e1c01582cd003e0d9c0678faa80870a5c2f285dd0066013472f805901820da4021800e80b3179414b80330bba05e402c804d1cbe1a34035806500d101ae2f286ad0466196c14b85dd1cbe0cc423c8be706f245140358319059901ae15f859e80d30a5c0198021001d0136019804d0452466c1ba404d806601941b781b506ee0072021c5e50bba00ac11086308067001418e8809024e00cc1bc403f885210bc01f403d8a0e09e2002c297007a0b2409882cd043e001201ec12b000a0a5c8428020805f088c31d4019825a0062012cc0d033e335200cc019004a265c95c8439007a091a012c043003203a41b4800700d2031c8dc919b00f2030421f843901da2cac2308ed1004a0ffc02686e9020200bc4518359116d01a6076803d08a600f418f81f1118d0136017806b19dd010e85e80198032010c01e84530391010e00c81c9087208a4811821f207d00661b4800721b60064063856d066e21d40484019807a006418f403d86d20194021804d00f201a44eb8875007a24f403940698086019410f80ed009a0da40038af910ea3ab43608096809b010c032836900f203b40268af920fe436c6aa822704320da40518ef10d823ba435f85d7016e190c890404d8152010e18b8f91043e01940368369000e0ffc074804300f203b403a90bd009a256c0344075a372464495c807b22ae419c75685ff0dd249f4027404d8bc2040467540439f22087c0328369009a275c43a804301da1782035c35900ed013600391912572454403d80db20ce3ab42ff82330996025a00cc0b906d201343458ef103e201fc20d80ab1eaa392c06880190619013602680b306d2231c86d8074809b001c15080b901660da403588a500fe0134725907506ae2eb2035c0b9054202cc1b4900921b602ac660841b00d502e68048007017221d4063cadd09ca400a05cd009000e02e456e8871012d02e68048874816702cc0da831708a502a686d809180f202aa043d1b9233a01141198087066e0ce4170907f06be19441528f8509b602442848f3f091e2f5a048d1b90466021c19c8651233a0a947c284db1f6a1ab432486b105c2197419b836906be41e4022860701220f948fe801f015207841ca83e1219e0f342ca84290b8902a61108f910872013c2478e0b081223d427889c0810f011404392b9084e3e42043c045017208cc8a880a92572467400e835f1e9a039c0a08087020a18ca043c3ff0a723bdc28285390136031c04340e7808a02e41199151015201ec95c801d06be051c07381058362091a073c659118d02a68ce812d06d2087c7bd831e810f349c6f182d71c1901160438045101208cc054865101ce0ce2022c2330152194419c808702120414043837921462b7456f823316664a8c02280870152043446381030ca20ce485e864f084a46e4044839909be013c65e8af3145a1ed2086c8c70ca208cc19c90bd084a46e404483991942013a082c23304b2097c1109174815304142bd80a8821303a41bc410581523ed404380e7a3ca0de2054d19d04b2428c56e82332546021c40482cf065a16fc0548ced01cd03be6fe8d03033e30d2073cbbb1bfe05bc65340a9810e202411992a30826021c404825921462b7411992a3059e0cb46768087101209648518add04664a8c167832d015216fc02280e711ea1b1447c40e7918e33ac0738bc5196605c40448e2081cf0aac59b8c9b16e242f404481750b1502a61bc8087a33a011412c90a315ba08cc59992a313ae06f419983390f3e021c2df83690642116c5778adb1436142431181d0810f3d341b4832d0d1a021c0988ff5219a1682043c1d3007d011656e835f0089020e59f82f916b101266278a8b17b606242494045a51a3dfa01ece791eaa034419a40278066009c1418285000e011409584348067009c1418285050e001c01980630c5a10e421f91cb0c52) (ReplayFast.packedGroup 6 0x98403b812701522c8203bc2830fad017e81883aa80bb000c5184051805a16e201fc03f13aa145c4da403f8a3214844d0403d807a00fc5d7823f174900fe12282431b6500f66de8de904822ef2009d1f5028e0354482401189c6137c22c80c8801349fc29986870079000e00480030022250c1af8013136627fc34490af026601fa009c0031196000c004801112860d7c30f91d911260d8c493895b13a63bc44f583550f7a1c6c3bc808b131d004600188cb0006017c4d9805113d6017401f80090726004c49382910021017e781800880a30024001861b10e2232c493805105223bc41a38f6f0a1a186c343868501ea4b8c4e08fe101e2113c3a381e70ef212042d2405d80061834465403f800623d401f898e8023210407581e900221cca01fc00300120a3c336803f088e014201fc003001200fc028cf03136500fe0018009007e249c28d89c10d4e232c0d592e313d500fe7f5800880270d3c46540098012109c2db40118c461cb2004c0030c42040c2db803f1382149400480030c4201444d985210cfe040c01f89c10c16004403a80131286152c09b83530db21fa444987e30fc21e6c35186ab09fa111c92389e1073a15841fc838b07fa035c7148d6b1c46070c49384d705c5004e00480030c4200fc4e0860b0b6e4a9c1708927026a013c07a8e4f09fa111c0d4801307d6128c03340118012000c310803f1382182c47a801112860b8402790f101c6000c004860b0022250c29085b719620d0c449919d124e02cc07a8c5c80a3000c3108103007e270405b85b6807f002430580030b6e13d409c851f07ba1b6c3f2859d0a821b5c30789b3076a27aa004c9f50007017c06386c50c42000c00489c3016e26d407a803f11f2013c028872f00ba0762028c8f90eda014427e8880807f000c02f82d11aa61b1402f862119d6000c0638009138602dc4da80f500ea01dc44b8275084e013c081809909fa023c5bb803f002501de14b8ed5016e1c447da89e5028216bc03e864f04ba1cac07f405583a6002e003808680131b1402f8009128e002c14b800305a2130c8fd87db0c4233ac063804f1fca26d402a878b0f4a4b1c76389ee80ab1b1422481391eda2202005c4c3000619ec02f86c50c4223e4146830b0272013c22492e500160154392400b8c421b1402f80030cf600244a388f9051a0c2c09c8097009e199c26192e5099a1f3c2248c7900ee002c35280c719de08cc0518793094612cc25a86a108d6015c311876b148619ba04bc4c3009e4b9463c8007003243d404b924518c233bc0578086814714a40e94097803223e40278c7921ea291c373407780be1b14001805d86aa233a02ac6e70f0a1c9a005c4c3091e26d414686670d4a19ec07a844f03b21cbc3c3842b0f85002600182d100be0c846a9400380be031c362892b001627bc1da862100be1b140278003138624ac4da8009128e4a9c09c809680131b1402f807700071aac02f86c51256002c4f7868f018e000c0bc8295062a098419485bb00ce14942af40038d8a017c310804f0cca002c4f7892b018e23e463c805d128e1c8c3538137051e000c675920d0e8e3bb43b787290ef60ad434e8697038601544da844700a2190423687c109d213f41c489e512c23e041f18d2d0c8e002426f40038d8a017c47c8947051e1a9c3918665001627bc4958897017e000c3a387290ef61a5c3e2844700aa26d202ec6c500be23e4310804f1256002c4f7868f018e0d748ce829d112e33bc6758055136a01744b083e309fe04a40a181411ce207cc00f84570e55017627e8713203d01561da80c68017017c362892b018e18842c685ad0016251c1ae92a7233a225c02a89c318f2028c2918691213e03e41fd81032412023c5b38b7116de01740d18f5f1691028e95386c500be31e4310919d112e23e42d6858d018e097405189e50b7e03fc0e384ff1a5a33146448af503c9028e02f86c504ba26d49538c790c42013c47c8667233a225c1ae86770b5a031c05187710ee61e943e9925d0d42079c1848525084e0bf41fd81032412392c2a682b28147111c333805108da13a427e838912c20f8c301843b02510156362805f254e467414e835d098604e402a8cef01461a44362805f0c42013c63c92e506ea06a400c817705fe219c37a40a380be1b1431080a313690156362805f027216b42c6862100aa26d409c92a70147013c04bc4c318f24b941368f210991015602f86210d22130c8ce835d19d6245c51d8eaf00aa019405a8097089a07da04bc691053a0d7418382ff166203f4826869480ab0a741ae846115960bfa005c05f0d8a24ac06d80550d8a017c47c828f0cce1884675822f0642028c33b8563018e013c04b8c79026e47b466c8747088a1dbc394872b0ece0ac408184e90d3a17cc195800b07e643ea02ac05f0c4233ac06d85ad0d8a017c31084850642031c213810304ba03ec8eb889700aa25ac3ad40db8d8a017c03bc9c3027e01da068c251130501de06386c500be270c1908621014633ac02786650c6e220202fcf03018e14b402f80c701a20c840f88f6f03a606cc81081b100ee248c48885ad026e036c48981490a3a04ec11d813d1aed036e7b7803c80ef07c4063805f03a640840d48f6f01a20c8401e8321026e052406d88bb00ee22f206dc34b05224b5475a89bd135a1d2c28e908e81a3))) (q (q (ReplayFast.packedGroup 6 0x6cc0d8889102720094705805f047629041ff88f3093240b404b405f9aae0ffc8c880a3093100960d9800706d200646f780251c2a090c5e5405b8042015c02589bf099e26344f384490c1e1f7c3c3805c80af012c4df80210a3e013e78189f28097008402580b7118d012e781802180b6232402789f30c2626c4290867f06b61acc3ef878700be27440258021124a015c4798295062a4a9c4a0813709ee2f9440292890d1e01944df921b0b9901960bc86ab24a60ca42d580b080af016c464804f13e6184c4d885210cfe0d6c35987df0f0e017c4e88021124a0d444a080570a4a14d202bc9bf089e015a02dc8c9009e27cc30989b10a4219fc1ad86b30fbe1e1c02f89d10042249402d894106ba4a9c4798521131a43c422380e300ba149465c405b9192013c4f989b10a4219fc02f89d10096079c010892506420d443ee814911e6027418a8be500ea14948a7805b23ca019c041405f80422494464804f13e626c428a867f00be25041a888f3062a22cc3ef8e450fc21dbc09b8be5182a038431a898d1512129202fc04f13e626c428a867f1192008449292a711e640543f0876f0c2a2632027c0211fd9012e0108925009627cc1b0895b013e0d22025c9b10a4226c433f88c90042249402f858d011a23cc1a8901506b625043f187e1233a013c3cd87290ef222444f8864308ba27740108925119201948ce89f106ba012c17e8309062e39e400c80850c0648240fc84bb08b5021647989f10cce3e3473681c3056e038c4c6404b809626c2032c29d233a0d7435687ad1dc217742f28df100ca0c5c5ae808505fa0bac4d180071929023602f858d1192184c4d8867f00422494953901512821f8c36c879b112220148eb81c313ba33b44f885770d8e257421389d080bf008449289e70d1e023414a831500be293a046c021124a279c347804f128223244d8867f06a223ca027c8c9136219fc80a87e10ef20084492835d053a0c1c4f8804b81e6012a010c9b105a2013c4f9803913a2145c010807381320d7c7f44021807227444a0802113e101764df805781b61522027c9b113e223242908685202a1f8407a877900973eec4c64021924a0a4419089b10956012c05c89bf026e0a4407a8685004211fc1d088c9045e069c04e867c80430d2c3bb8e450041012e1a58517089e207409f80de8073258c51840219d6a2322007c0270072003c00380c300960a5c01082888097030c02e8039001e2474402404797ca20241b24039811a231c0468007000633ac4f889f30cea00e40e9850d202a1f7c3c38529084e14944d88103012640dc65e84c680730234675800300e624941ae8941045e003c1b38be501c2201401c89f323ae27c433a828104fa0d1c00382730256012c023804f00ae12cc4d88521092e3a1c3f081e70ede168c1368ced09d22b82039c00f06ce073c046800705a20d94356881110121c447da823304a6033c463800319d627748a7800313e6184c4f881d30a1a39ac3f187a523f202544f340598936264a029c0eb0b0d003e02c800f21e201cc001802700b2003c8e08367000e02ec1ae805308263422029c027000602ec1ae892500b201cc00791c106ce001c126852908b619ac02988f3055226c2029c05311e502ee013805900e6003c8e08003000e3e640a4852516b101ce0138059001e47040018367000e392c05d8125224e44fc89a835d09663e645d083db00ae474450d807311e502ee06a806703a6116c29483db06ba041a02cc08d01cd003e02c8e4b00060d9c00380270c122c2c44d89f10176019c34d81250c8a08941ec800e80b3000c1b38007004e27c4063902700ce074c2108051016a1d4c0b080590861031e0038609161641fc20d85fa80e719a442481630941014e33483df0f3a0ab45648185184d012e095896e808f0f640958056807308740684025999e3a4200bc0171da6012a00bced3000e014c1b48025008e141428586470caa1974327801708b20b842dd82c900e6095401c8875178501ce0128b9d22a6011c323805306d2193c319850505c219542dd865d0592116400b850b000e102401c88750a7a234a012cef7005a0092029c0c1253a007201cc2f31665003683f82490b3e00e483f800d14461f32006c039001a0204067914f028a019c1168e7901e2031a006c039221241fc0298039001a41fc0398153163e18ca029c15d00a503de28c8cee81e3020406782dd1f8a0512075c9370d922502073c027118d036e4df84f31319035e06083b681932fd467a826719f9031e00288c6816702cc47440bf803a00641ba40b594e6235432540b391e61b2447c4091967e48f4057402597ae024401240af815e34dc60f81991b5502be4ef8baa80bf017c18140a385461c1204cc35f12b60d7c7e1800301461a1c4f3868b097e0d7c04c868900fe3eac766899b1d96232204cc6890ca20264057896316c221fa057c0990d161a1c3448963121a274c4ce88b906aa0a644cf849f0147001403f40998a721a2404c8003079626c204cc689000a000c4d84073a29e01ca04bc02f10b5024e00189be811f067c049405982aa05b43254053953e014c0c1805880a72dfc0be8b8e803f014c3d6812906760fb41f782a5003d022e585857308b501f603e8d0d021632b203ec111192501de13080770bca0afc959812716ea3b74951407783aa) (ReplayFast.packedGroup 6 0xd200fcf911da6000c00983690585007601280288037000c046800300020c5400d8009002202e200dc633064e006c000800d029208f41a0800d090a30cc28b83150006004c14a8021005642f445280331685006e000831500060a5403188f10591003e00d8369003e204400e800f01d20032007c01d001a002c8c8801b217a001c1ff800306d2007c408801d001e01cc01881b1005a00243828855068640e40cf8abd01dd00c601c919a803f031c00f8127003a4164006401f803a003400d80071e9a01cc0058009013622941b48047005a007c00e801b06d2003c0038e6105c241f41ff834301de2d0c06482d7033e30b200fcf9123ea077200ec55500360da4035807e8037000c00e401988360032003d2a7000e003403f8007001a0d7403985290836007c0018042800f001c953835d018e006c00c8f9100c100b669588e88037000c00392a7018e01fc1ae804b0035001e8ce92a706ba0a7401b81210032161486480e92322001c0168073007a00c443b80c700fe21cc28c89fc806f44241ae919d005a30944a6402d80060d1c00ec013003a0dd405f80bb1d2100a60a4800c804f01cc01281490a5a0032012c0390a66016c3c78b9f004e01b200dc0250035009e0298633005a016c0138037012601943288029144612b4207402986d2479401440378d520194009864f09be17b4026809c804f014c0138ecc805b016c76284b680530b2400040278d16019200bc69d082900360638017001a1414052802d015d003600683e909ce1144426853500ea0002006c017001a17ea012c037004a2fdc0c68ce08037006c4bc400b807e00a4286800f008a41fc005919d0466008401385fb06720a947ad4027a33a009c0058021234200fc014850d001e011483f823322a23d7410f916b0886015429e8632807f002c00180a2801700a4286800a805300a4013919d00e6031c03f8087008a41fc00180991e9a00fc6108d871b02099c452403f835a18ca013c0030009006e2ba8be880230004008805711e2006c0e482c50592195c038805b01b1006e47880010026015c7bb80111f2207d476980a901062b742f5823503b61b0c060806908aa0b2400d924b0ca2009c05383b10b85009e1b28401192a2f02008c077100900262de88848003009c004887500ae031c03f800102920fa401d805d0a160042004c0c70c66010402480c70032009c03f8001217a3b4c7c8800701d22e840a4800906ca34bc16883e90076027c06b8949257201f4056805913ea10442cd80cd007e2d0a02cc5190d8e37b46fe80850ddd00260048148804f00040a480090082012406383470352000409a80b3004e3bdc0728058809301bc020c0030082004c1ba4041800205240208049037e39e4010404980be00040a5807b0292010426e80210092095c35c8003012a02f4230836480bf0104024800300fe013c0474049a4260002020c00f000205240a58021247a39e404080030082025c03380a910ea288c5ac40418002008491e80030296010402f81ad0002008491e80031cf2052c43a8079009205cc0b78091237a48ca02fc00f0002008491e80031cf202045d081490296022c02f807916b20124538816f02ca3cf491980b7011e200c2a3405f801e0004010923d0006022c0a5887500832d6402f8040811700040108e790102052404e84df011218ca040c1490296191c32784d70115012e040804b014101e602b804080cf01e48de87b6806f00940c781a317dd000601b80c50002030c28280b4806f022405a40018a1a03140008037016a365c20d807e806f02d406281ad00ce167c83f8037083618ca033c0b5018a000472590270492019c03f40b5818a00043e68b0b1c9641fc05a40c5818a031e0018038818b03b400b40018006000401c807e800321d40018039000229c42e880c509de144c6ba803b0a0d0316473833f1269030e23480c30f420a7c2fd826320620082061d2530aae074a042c23d2322077438240538a620212013c62100a5004e013801280ef01dc009404d809a004a05dc56d002500ce0198012800b001400940238046004a021c043002502ce31080b2814f029c00940018002004a05cd2b3002502de065801280c7018c00940b19a3e004a054c5c90025028e9588012813f2f3c009409da58a004a04cd1ff0025025e5f38012812b3a0c0094093875e004a047d03f002502361508012810b427400940838f8e004a036ced10025019676d801280bf18ac009405d8c32004a02dc6170025015e3008012809f10e4009404b8866004a01dc429002500e621780128053009c014402f80da2562014c003002500960d0808e80430074007837880270084012801322b627ca009c6af0026231a012c3470026012c4e889bf027200944a0835f13e613ac4c640258026274402589bf004a249401080c5009d00961a3801313a2012c4df835d06c2250401489f280270084012801308160094009829513e2015c010894101a60c544f983530a52016c0e98e0b036200bc054401393e223cc3338025009626fc01080d313e6004c251898d0892036c071846b1e420172009c02111e627c4012869100ae012c4df852903a604e407c8019000e382c11d814923ea004c1ae919d1a9e02045f6803b119100964928057009626fc01089f1007227cc05c852906b2016c0e98055000e)) (q (ReplayFast.packedGroup 3 0x4c06e91a11eba3d7c063800316b2313407b80b11435001e0018011001a001c03f40118022155400640118022005c0448b0a8023004400c8011001a005400180228023006c00880c716e9006e0088017001a14a400180270002013c8e5819d00160d9200bc00300c60032008c003007600440178011000226140288015801e0022008c00d0aaa1f32003c005001100060638001254e0022000c0070001002631980030076005419380170006004c00d809b06461fb4004801106e9005e00a801b06c90056001801d00c623c40008003003a018c00f80111f2200940a4805b0d520b1400a8b172372141405280ab002e) (ReplayFast.packedGroup 1 0x3000a01cc0004005801e000e06380088003002c0018007000a031c000807f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25971 : (runProg 6 (evenMask 217) (s25971,get4 s25971 0) p25971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h79 h87 h94 h96 h103 h104 h106 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25971 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4254,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5970,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1957,Z6915,Z1957,Z1957⟩,⟨(R u117 Z2783 117),Z7701,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z5163 u62 62) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),Z6226,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2215,Z7080,Z2215,Z2215⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z5452 u62 62) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1390,Z6518,Z1390,Z1390⟩,⟨(R (R Z2395 u106 106) u126 126),Z7235,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3489⟩,⟨⟨(R u15 Z708 15),(R Z5778 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),Z6764,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z7420,Z2602,Z2602⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4564 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z6042,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6943,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2859,(R Z7764 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z5208 u87 87),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1277 121),Z6294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2241,Z7120,Z2241,Z2241⟩,Z3076⟩,⟨⟨(R u68 Z577 68),(R Z5500 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,Z6581,Z1447,Z1447⟩,⟨(R u15 Z2420 15),Z7275,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3547⟩,⟨⟨(R u15 Z724 15),(R (R Z5800 u62 62) u126 126),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1765,Z6791,Z1765,Z1765⟩,⟨Z2662,Z7458,Z2662,Z2662⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4666 u62 62) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,Z6118,Z1088,Z1088⟩,⟨(R u104 Z2076 104),Z7005,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z5297 u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1329,Z6358,Z1329,Z1329⟩,⟨(R (R Z2294 u106 106) u124 124),Z7163,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R Z3261 u128 128)⟩,⟨⟨Z644,(R (R Z5582 u62 62) u126 126),Z644,Z644⟩,⟨(R u14 Z1508 14),Z6682,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u64 Z2464 64),Z7321,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3587⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z6844 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u124 124),(R Z7527 u94 94),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1127 u94 94),Z6162,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2149,Z7057,Z2149,Z2149⟩,Z2946⟩,⟨⟨Z440,(R Z5381 u106 106),Z440,Z440⟩,⟨Z1367,Z6430,Z1367,Z1367⟩,⟨Z2344,Z7193,Z2344,Z2344⟩,Z3351⟩,⟨⟨(R u14 Z662 14),(R (R Z5707 u62 62) u126 126),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1586 96),Z6736,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7360 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨Z914,(R (R (R Z5860 u62 62) u124 124) u126 126),Z914,Z914⟩,⟨(R u117 Z1903 117),Z6888,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2743 117),Z7623,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4362 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5986,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z1965 104),(R Z6922 u94 94),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2807 53),Z7723,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z5181 u62 62) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1231 u87 87),Z6246,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2223,Z7093,Z2223,Z2223⟩,(R u121 Z3037 121)⟩,⟨⟨Z546,(R (R (R Z5471 u62 62) u106 106) u126 126),Z546,Z546⟩,⟨Z1394,(R Z6537 u94 94),Z1394,Z1394⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),Z7245,(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3498⟩,⟨⟨(R u15 Z712 15),(R Z5782 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1712,Z6770,Z1712,Z1712⟩,⟨Z2610,(R Z7434 u94 94),Z2610,Z2610⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4592,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z6058,Z1023,Z1023⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6956,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u104 Z2895 104),Z7812,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5220 u62 62) u87 87) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R Z6309 u94 94),Z1299,Z1299⟩,⟨Z2245,(R Z7128 u94 94),Z2245,Z2245⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z586 68),(R Z5507 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,Z6602,Z1471,Z1471⟩,⟨(R u103 Z2432 103),Z7288,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3566⟩,⟨⟨Z758,(R (R Z5805 u62 62) u126 126),Z758,Z758⟩,⟨(R Z1791 u39 39),(R Z6808 u94 94),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2667,Z7480,Z2667,Z2667⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4676,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z6126,Z1101,Z1101⟩,⟨(R u57 Z2089 57),Z7031,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5308 u62 62) u87 87) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z6370,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2318,Z7168,Z2318,Z2318⟩,(R u64 Z3272 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5663 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1564,Z6713,Z1564,Z1564⟩,⟨(R u64 Z2473 64),Z7330,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3594⟩,⟨⟨Z885,(R (R Z5841 u62 62) u126 126),Z885,Z885⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6852,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2726 53),(R Z7568 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4730 u62 62) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1137,Z6182,Z1137,Z1137⟩,⟨Z2158,Z7065,Z2158,Z2158⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z5401 u62 62) u126 126),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1373,(R Z6454 u94 94),Z1373,Z1373⟩,⟨Z2348,Z7199,Z2348,Z2348⟩,Z3359⟩,⟨⟨(R u14 Z666 14),(R (R Z5758 u106 106) u124 124),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1638 96),Z6740,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7373,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3675⟩,⟨⟨Z935,Z5865,Z935,Z935⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6897,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2748 117),(R Z7643 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4414 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z6002,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,Z6930,Z1970,Z1970⟩,⟨(R u53 Z2819 53),(R Z7736 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z264,(R (R Z5188 u62 62) u126 126),Z264,Z264⟩,⟨(R u57 Z1248 57),(R Z6256 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z7099,Z2230,Z2230⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5479 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z6550 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2404,(R Z7254 u94 94),Z2404,Z2404⟩,Z3527⟩,⟨⟨(R u15 Z716 15),(R (R Z5787 u106 106) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1736,Z6777,Z1736,Z1736⟩,⟨Z2634,(R Z7444 u94 94),Z2634,Z2634⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4608,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z6082,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6978,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2907 u128 128),Z7844,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5234 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1311,Z6322,Z1311,Z1311⟩,⟨Z2267,(R Z7134 u94 94),Z2267,Z2267⟩,(R u64 Z3221 64)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5549 u62 62) u106 106) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z6622,Z1487,Z1487⟩,⟨Z2439,(R Z7297 u94 94),Z2439,Z2439⟩,Z3575⟩,⟨⟨(R u96 Z803 96),(R (R Z5812 u62 62) u126 126),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1803 103),Z6825,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2689,Z7499,Z2689,Z2689⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4700 u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1114,Z6138,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z7039,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z421 65),(R Z5317 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6394,Z1341,Z1341⟩,⟨Z2322,(R Z7178 u94 94),Z2322,Z2322⟩,Z3317⟩,⟨⟨(R u14 Z654 14),Z5675,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1568,Z6718,Z1568,Z1568⟩,⟨(R u104 Z2485 104),Z7340,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3613⟩,⟨⟨Z897,(R (R Z5848 u62 62) u126 126),Z897,Z897⟩,⟨(R u68 Z1859 68),Z6865,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z7584,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3861⟩⟩,⟨⟨⟨Z175,(R Z5072 u87 87),Z175,Z175⟩,⟨Z1155,(R Z6194 u94 94),Z1155,Z1155⟩,⟨Z2189,Z7070,Z2189,Z2189⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5411,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1377,Z6478,Z1377,Z1377⟩,⟨Z2353,Z7211,Z2353,Z2353⟩,Z3428⟩,⟨⟨(R u14 Z670 14),(R Z5769 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6746,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2560,Z7388,Z2560,Z2560⟩,Z3712⟩,⟨⟨Z952,(R (R (R Z5869 u62 62) u124 124) u126 126),Z952,Z952⟩,⟨Z1924,Z6905,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z7663,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4508 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z6022,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6936 u94 94),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7743 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z5193 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),Z6277,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2237,Z7115,Z2237,Z2237⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z563 4),Z5494,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1426 96),(R Z6557 u94 94),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u15 Z2411 15),Z7263,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3538⟩,⟨⟨(R u15 Z720 15),Z5795,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1761,Z6784,Z1761,Z1761⟩,⟨Z2648,(R Z7451 u94 94),Z2648,Z2648⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4616 u62 62) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z6102,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2070 104),Z6989,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z371 68),(R Z5278 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,Z6338,Z1316,Z1316⟩,⟨(R Z2290 u106 106),Z7142,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3257⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5571,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R Z1498 u94 94),Z6646,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,Z7304,Z2454,Z2454⟩,Z3582⟩,⟨⟨(R u65 Z840 65),Z5822,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z6835,Z1818,Z1818⟩,⟨Z2699,Z7513,Z2699,Z2699⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4708,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1123 u94 94),Z6151,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z7044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z428 65),Z5333,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z6410 u94 94),Z1358,Z1358⟩,⟨Z2330,Z7186,Z2330,Z2330⟩,Z3333⟩,⟨⟨(R u14 Z658 14),(R (R Z5691 u62 62) u126 126),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u15 Z1572 15),Z6727,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2493,(R Z7353 u94 94),Z2493,Z2493⟩,Z3639⟩,⟨⟨Z905,(R (R Z5855 u62 62) u126 126),Z905,Z905⟩,⟨(R u68 Z1864 68),Z6879,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z7595 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5101,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),Z6214,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2207,Z7074,Z2207,Z2207⟩,(R u57 Z3002 57)⟩,⟨⟨Z523,(R (R Z5417 u62 62) u126 126),Z523,Z523⟩,⟨Z1386,(R Z6494 u94 94),Z1386,Z1386⟩,⟨(R u14 Z2361 14),Z7223,(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3462⟩,⟨⟨(R u14 Z676 14),(R Z5774 u106 106),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6755,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2585,Z7400,Z2585,Z2585⟩,Z3719⟩,⟨⟨Z967,Z5954,Z967,Z967⟩,⟨(R Z1948 u40 40),Z6910,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u53 Z2760 53),(R Z7692 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4244 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4306 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5974,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,Z6917,Z1959,Z1959⟩,⟨(R u117 Z2785 117),Z7702,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z5170 u62 62) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),Z6234,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2219,(R Z7085 u94 94),Z2219,Z2219⟩,(R u57 Z3014 57)⟩,⟨⟨Z543,(R Z5466 u106 106),Z543,Z543⟩,⟨Z1391,Z6526,Z1391,Z1391⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7238 u94 94),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3491⟩,⟨⟨(R u15 Z709 15),(R Z5779 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u65 Z1700 65),Z6766,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2606,Z7421,Z2606,Z2606⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4572 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z6046,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6944,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u64 Z2877 64),Z7773,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z334,(R (R Z5212 u87 87) u106 106),Z334,Z334⟩,⟨(R u121 Z1279 121),Z6298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z7123,Z2242,Z2242⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5501 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,Z6582,Z1450,Z1450⟩,⟨Z2428,Z7283,Z2428,Z2428⟩,Z3548⟩,⟨⟨(R u15 Z725 15),Z5801,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1787 u39 39),(R Z6796 u94 94),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2663,Z7466,Z2663,Z2663⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4668 u62 62) u126 126),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1090,Z6121,Z1090,Z1090⟩,⟨(R u104 Z2082 104),Z7006,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R (R Z5301 u62 62) u87 87) u126 126),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1330,(R Z6361 u94 94),Z1330,Z1330⟩,⟨Z2295,Z7164,Z2295,Z2295⟩,Z3263⟩,⟨⟨Z645,(R (R (R Z5584 u62 62) u124 124) u126 126),Z645,Z645⟩,⟨(R u14 Z1517 14),Z6690,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u64 Z2466 64),(R Z7322 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3589⟩,⟨⟨Z864,(R (R Z5837 u62 62) u126 126),Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z6845 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R Z7528 u94 94),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1128 u94 94),Z6170,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2151,(R Z7058 u94 94),Z2151,Z2151⟩,(R u57 Z2948 57)⟩,⟨⟨(R u14 Z459 14),(R Z5387 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1368,Z6434,Z1368,Z1368⟩,⟨Z2345,Z7195,Z2345,Z2345⟩,Z3352⟩,⟨⟨(R u14 Z663 14),(R Z5753 u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1592,Z6737,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7365,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩,⟨⟨Z915,(R Z5861 u124 124),Z915,Z915⟩,⟨(R u117 Z1905 117),(R Z6891 u94 94),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2744 117),Z7627,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4364 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5989 u94 94),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z1966 104),Z6923,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2808 53),Z7724,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z5182,Z225,Z225⟩,⟨Z1235,Z6250,Z1235,Z1235⟩,⟨Z2224,Z7096,Z2224,Z2224⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z548 4),(R Z5472 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,(R Z6538 u94 94),Z1398,Z1398⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7248 u94 94),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,Z3500⟩,⟨⟨(R u15 Z713 15),(R (R Z5783 u106 106) u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1729,Z6774,Z1729,Z1729⟩,⟨Z2611,Z7439,Z2611,Z2611⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R Z6061 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6960,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u104 Z2897 104),Z7813,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5231 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z6310 u94 94),Z1300,Z1300⟩,⟨Z2248,(R Z7129 u94 94),Z2248,Z2248⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z5508 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z6610,Z1472,Z1472⟩,⟨Z2433,Z7290,Z2433,Z2433⟩,Z3569⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5808 u124 124),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u103 Z1796 103),Z6809,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2668,Z7483,Z2668,Z2668⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4686 u62 62) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1103,(R Z6129 u94 94),Z1103,Z1103⟩,⟨(R u57 Z2091 57),Z7032,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5310 u62 62) u87 87) u124 124) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,Z6374,Z1338,Z1338⟩,⟨Z2319,Z7173,Z2319,Z2319⟩,(R u64 Z3281 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5666 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u15 Z1565 15),Z6715,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2481,(R Z7333 u94 94),Z2481,Z2481⟩,Z3595⟩,⟨⟨Z887,Z5843,Z887,Z887⟩,⟨(R u68 Z1853 68),Z6853,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z7576,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4731 u62 62) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,Z6186,Z1146,Z1146⟩,⟨Z2159,Z7066,Z2159,Z2159⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5402,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1374,Z6462,Z1374,Z1374⟩,⟨Z2349,Z7200,Z2349,Z2349⟩,Z3413⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1640 96),Z6743,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7374,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨Z940,(R (R (R Z5866 u62 62) u124 124) u126 126),Z940,Z940⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6898,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2750 117),(R Z7648 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4416 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z6010,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z6933,Z1975,Z1975⟩,⟨(R u53 Z2821 53),(R Z7737 u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5190 u62 62) u124 124) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1250 57),Z6257,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2234,(R Z7108 u94 94),Z2234,Z2234⟩,(R Z3050 u124 124)⟩,⟨⟨(R u4 Z557 4),(R (R Z5486 u62 62) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),(R Z6553 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2405 15),Z7260,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3530⟩,⟨⟨(R u15 Z717 15),(R (R (R Z5788 u62 62) u106 106) u126 126),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1741,Z6781,Z1741,Z1741⟩,⟨Z2635,(R Z7448 u94 94),Z2635,Z2635⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4609 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z6086,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6979,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u57 Z2917 57),Z7846,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5256 u62 62) u87 87) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1312,Z6330,Z1312,Z1312⟩,⟨Z2273,(R Z7135 u94 94),Z2273,Z2273⟩,Z3237⟩,⟨⟨Z595,(R (R Z5557 u62 62) u126 126),Z595,Z595⟩,⟨(R Z1495 u94 94),Z6634,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2441 103),Z7298,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3577⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1805,Z6826,Z1805,Z1805⟩,⟨Z2690,Z7503,Z2690,Z2690⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4701 u62 62) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1115,Z6142,Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z7040,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z422 65),Z5320,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1346,Z6402,Z1346,Z1346⟩,⟨Z2323,Z7179,Z2323,Z2323⟩,Z3319⟩,⟨⟨(R u14 Z655 14),(R Z5677 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u15 Z1569 15),Z6719,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2487,(R Z7343 u94 94),Z2487,Z2487⟩,Z3620⟩,⟨⟨Z899,(R (R (R Z5850 u62 62) u124 124) u126 126),Z899,Z899⟩,⟨(R u68 Z1860 68),Z6874,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z7588 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5081,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z6202,Z1182,Z1182⟩,⟨Z2194,Z7071,Z2194,Z2194⟩,Z2999⟩,⟨⟨Z493,(R (R Z5413 u62 62) u126 126),Z493,Z493⟩,⟨Z1379,Z6482,Z1379,Z1379⟩,⟨(R u14 Z2355 14),Z7216,(R u14 Z2355 14),(R u14 Z2355 14)⟩,Z3430⟩,⟨⟨(R u14 Z671 14),(R Z5770 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6748,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2576,Z7389,Z2576,Z2576⟩,Z3713⟩,⟨⟨Z958,(R (R Z5871 u62 62) u126 126),Z958,Z958⟩,⟨Z1931,Z6906,Z1931,Z1931⟩,⟨(R u53 Z2756 53),Z7678,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4182 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z6030,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6937,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u117 Z2843 117),(R Z7744 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z5198 u87 87) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),Z6278,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2238,Z7116,Z2238,Z2238⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z564 4),(R Z5496 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R Z6561 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2413,Z7268,Z2413,Z2413⟩,Z3539⟩,⟨⟨(R u15 Z721 15),Z5796,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1762 u106 106),Z6788,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z7454,Z2649,Z2649⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4620,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u87 87),Z6106,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 Z2071 104),(R Z6992 u94 94),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5283 u62 62) u87 87) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,Z6342,Z1317,Z1317⟩,⟨(R (R Z2291 u106 106) u124 124),Z7143,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u14 Z607 14),(R (R Z5575 u62 62) u126 126),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1499,Z6673,Z1499,Z1499⟩,⟨(R u64 Z2457 64),Z7305,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3583⟩,⟨⟨(R u65 Z843 65),(R (R Z5826 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),Z6837,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,Z7517,Z2704,Z2704⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4714 u62 62) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1124 u94 94),Z6154,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u106 106),Z7049,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5338 u62 62) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1363,Z6414,Z1363,Z1363⟩,⟨Z2334,Z7190,Z2334,Z2334⟩,Z3337⟩,⟨⟨(R u14 Z659 14),(R (R Z5700 u62 62) u126 126),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u15 Z1573 15),Z6732,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u104 Z2495 104),(R Z7357 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3641⟩,⟨⟨Z908,Z5856,Z908,Z908⟩,⟨Z1871,Z6884,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z7600,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5113 u62 62) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),Z6218,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2210,Z7077,Z2210,Z2210⟩,(R u57 Z3003 57)⟩,⟨⟨Z529,Z5424,Z529,Z529⟩,⟨Z1387,Z6498,Z1387,Z1387⟩,⟨(R u14 Z2363 14),Z7225,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3465⟩,⟨⟨(R u14 Z677 14),(R Z5775 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u1 Z1663 1),Z6759,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2597,(R Z7401 u94 94),Z2597,Z2597⟩,Z3722⟩,⟨⟨(R Z968 u87 87),Z5958,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1949,Z6912,Z1949,Z1949⟩,⟨(R u53 Z2763 53),(R Z7693 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R (R Z4246 u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4330 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5978,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z1961 104),Z6919,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2786 117),Z7707,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z5176 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),Z6236,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z7086,Z2220,Z2220⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z544 u79 79),(R Z5467 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1392,(R Z6533 u94 94),Z1392,Z1392⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),Z7239,(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,Z3495⟩,⟨⟨(R u15 Z710 15),(R (R Z5780 u106 106) u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1703 65),Z6768,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R Z7424 u94 94),Z2607,Z2607⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4582 u62 62) u106 106) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z6050,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2029 103),Z6947,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2882 u40 40),Z7789,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z335 4),(R Z5215 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z6302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,Z7124,Z2243,Z2243⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5504 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z6585,Z1469,Z1469⟩,⟨(R u103 Z2429 103),Z7284,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3550⟩,⟨⟨(R u15 Z728 15),Z5802,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u39 39),Z6797,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2665,Z7471,Z2665,Z2665⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4672,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z6122,Z1093,Z1093⟩,⟨Z2083,Z7014,Z2083,Z2083⟩,(R u121 Z2932 121)⟩,⟨⟨Z387,(R (R (R Z5305 u62 62) u87 87) u126 126),Z387,Z387⟩,⟨(R Z1335 u94 94),(R Z6362 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2299,Z7165,Z2299,Z2299⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5585 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1522 u32 32) u62 62),Z6694,(R (R Z1522 u32 32) u62 62),(R (R Z1522 u32 32) u62 62)⟩,⟨Z2467,Z7323,Z2467,Z2467⟩,Z3591⟩,⟨⟨Z871,Z5838,Z871,Z871⟩,⟨(R u4 Z1838 4),(R Z6846 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u124 124),Z7535,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4728 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1134,Z6174,Z1134,Z1134⟩,⟨Z2154,Z7059,Z2154,Z2154⟩,(R u57 Z2949 57)⟩,⟨⟨Z464,(R (R Z5388 u62 62) u126 126),Z464,Z464⟩,⟨Z1370,Z6442,Z1370,Z1370⟩,⟨Z2346,Z7197,Z2346,Z2346⟩,Z3355⟩,⟨⟨(R u14 Z664 14),(R Z5755 u106 106),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6738 u94 94),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7367,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3651⟩,⟨⟨Z916,(R (R Z5862 u62 62) u126 126),Z916,Z916⟩,⟨(R u117 Z1907 117),Z6892,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z7628,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z5990 u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z6928,Z1968,Z1968⟩,⟨(R u53 Z2810 53),Z7727,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z5185 u62 62) u126 126),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1239 57),(R Z6253 u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z7097 u94 94),Z2225,Z2225⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z551 4),Z5474,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1415 u32 32),(R Z6541 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2401,(R Z7252 u94 94),Z2401,Z2401⟩,Z3505⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1734,Z6775,Z1734,Z1734⟩,⟨Z2613,Z7440,Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4600,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z6070,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6961 u94 94),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u104 Z2901 104),Z7823,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5232 u87 87) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z6312 u94 94),Z1302,Z1302⟩,⟨Z2254,(R Z7132 u94 94),Z2254,Z2254⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z5530 u62 62) u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z6614,Z1473,Z1473⟩,⟨(R u103 Z2435 103),Z7295,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3572⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5809 u62 62) u126 126),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1799,(R Z6819 u94 94),Z1799,Z1799⟩,⟨Z2671,Z7484,Z2671,Z2671⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4690,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z6130 u94 94),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z7034,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5311 u87 87) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1339 u94 94),Z6382,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2320,Z7176,Z2320,Z2320⟩,(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z5669 u106 106) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,Z6716,Z1566,Z1566⟩,⟨(R u104 Z2482 104),Z7334,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3596⟩,⟨⟨Z888,(R (R Z5845 u62 62) u126 126),Z888,Z888⟩,⟨(R u68 Z1854 68),Z6859,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z7578 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4732 u62 62) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,Z6190,Z1151,Z1151⟩,⟨Z2160,Z7068,Z2160,Z2160⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z490 u106 106),Z5407,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,Z6466,Z1375,Z1375⟩,⟨Z2350,Z7204,Z2350,Z2350⟩,Z3420⟩,⟨⟨(R u14 Z668 14),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1649 96),Z6744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7379,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨Z941,(R Z5867 u124 124),Z941,Z941⟩,⟨(R u117 Z1914 117),Z6901,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z7649 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4480,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z6014,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u103 Z2005 103) 104),Z6934,(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u117 Z2833 117),(R Z7738 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z5191 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1265 121),Z6262,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,Z7109,Z2235,Z2235⟩,(R u64 Z3058 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5492 u62 62) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1421 96),(R Z6554 u94 94),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2407,Z7261,Z2407,Z2407⟩,Z3531⟩,⟨⟨(R u15 Z718 15),Z5789,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1744,Z6782,Z1744,Z1744⟩,⟨Z2645,(R Z7449 u94 94),Z2645,Z2645⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4612 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),Z6090,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2067 104),(R Z6982 u94 94),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z5275 u62 62) u87 87) u106 106) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,Z6334,Z1313,Z1313⟩,⟨Z2275,Z7140,Z2275,Z2275⟩,Z3255⟩,⟨⟨Z599,(R (R Z5564 u62 62) u126 126),Z599,Z599⟩,⟨(R Z1496 u94 94),Z6638,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u103 Z2444 103),Z7302,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3579⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5816 u62 62) u126 126),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u103 Z1808 103),(R Z6829 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2693,Z7509,Z2693,Z2693⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4702 u62 62) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,Z6149,Z1118,Z1118⟩,⟨(R u121 Z2125 121),Z7042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z424 65),(R Z5324 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1347,Z6406,Z1347,Z1347⟩,⟨Z2325,Z7184,Z2325,Z2325⟩,Z3325⟩,⟨⟨(R u14 Z656 14),(R (R Z5678 u62 62) u126 126),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u15 Z1570 15),(R Z6721 u94 94),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u104 Z2489 104),Z7349,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3632⟩,⟨⟨Z901,(R (R Z5852 u62 62) u126 126),Z901,Z901⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6875,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2736 53),(R Z7593 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5086 u62 62) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,Z6206,Z1186,Z1186⟩,⟨Z2196,(R Z7072 u94 94),Z2196,Z2196⟩,(R u57 Z3000 57)⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1381,Z6486,Z1381,Z1381⟩,⟨(R u14 Z2357 14),(R Z7217 u94 94),(R u14 Z2357 14),(R u14 Z2357 14)⟩,Z3455⟩,⟨⟨(R u14 Z672 14),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6749,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2581,Z7392,Z2581,Z2581⟩,Z3716⟩,⟨⟨(R Z964 u87 87),(R (R (R Z5872 u62 62) u124 124) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1942,(R Z6907 u94 94),Z1942,Z1942⟩,⟨(R u53 Z2757 53),(R Z7688 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4184 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4554 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z6034,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6941,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7759 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z281,(R Z5204 u87 87),Z281,Z281⟩,⟨(R u121 Z1274 121),Z6280,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2239,(R Z7118 u94 94),Z2239,Z2239⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5497 u62 62) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R Z6562 u94 94),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2414 15),Z7269,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3540⟩,⟨⟨(R u15 Z722 15),Z5797,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1763 u106 106),Z6789,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z7456,Z2660,Z2660⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4642 u62 62) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z6110,Z1076,Z1076⟩,⟨(R u104 Z2072 104),(R Z6997 u94 94),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R (R Z5290 u62 62) u87 87) u126 126),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1322,Z6350,Z1322,Z1322⟩,⟨(R (R Z2292 u106 106) u124 124),Z7148,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u14 Z609 14),Z5576,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1505,Z6674,Z1505,Z1505⟩,⟨(R u64 Z2460 64),(R Z7310 u94 94),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3585⟩,⟨⟨(R u65 Z845 65),(R (R Z5830 u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R Z6839 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z7522 u94 94),Z2705,Z2705⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4716 u62 62) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z6156,Z1125,Z1125⟩,⟨Z2145,Z7050,Z2145,Z2145⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z431 65),(R Z5375 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1364,Z6418,Z1364,Z1364⟩,⟨Z2336,Z7191,Z2336,Z2336⟩,Z3339⟩,⟨⟨(R u14 Z660 14),(R (R Z5703 u62 62) u126 126),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1580 96),Z6733,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u104 Z2498 104),(R Z7358 u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3642⟩,⟨⟨Z911,(R (R Z5858 u62 62) u126 126),Z911,Z911⟩,⟨(R u53 Z1879 53),Z6885,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z7601,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5154 u106 106) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1219 96),Z6220,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2212,Z7078,Z2212,Z2212⟩,(R u57 Z3010 57)⟩,⟨⟨Z535,(R Z5428 u124 124),Z535,Z535⟩,⟨Z1388,Z6502,Z1388,Z1388⟩,⟨(R u14 Z2366 14),(R Z7228 u94 94),(R u14 Z2366 14),(R u14 Z2366 14)⟩,Z3467⟩,⟨⟨(R u15 Z706 15),(R (R Z5776 u106 106) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z6760,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,Z7412,Z2600,Z2600⟩,Z3724⟩,⟨⟨(R Z969 u87 87),Z5962,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1950 u40 40),Z6913,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2780 117),(R Z7694 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R (R Z4248 u62 62) u87 87) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5982,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z1963 104),Z6921,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2789 117),Z7708,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z218 65),Z5177,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),Z6242,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2222,Z7090,Z2222,Z2222⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z545 u79 79),(R Z5468 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1393,(R Z6536 u94 94),Z1393,Z1393⟩,⟨(R (R Z2398 u78 78) u126 126),Z7244,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3496⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1706,(R Z6769 u94 94),Z1706,Z1706⟩,⟨Z2608,Z7431,Z2608,Z2608⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4588 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z6054,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6949 u94 94),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u104 Z2891 104),Z7808,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5219 u87 87) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z6306,Z1288,Z1288⟩,⟨Z2244,Z7126,Z2244,Z2244⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z6594,Z1470,Z1470⟩,⟨Z2430,Z7287,Z2430,Z2430⟩,Z3563⟩,⟨⟨(R u15 Z731 15),(R Z5804 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z6803,Z1789,Z1789⟩,⟨Z2666,Z7479,Z2666,Z2666⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,Z6125,Z1100,Z1100⟩,⟨(R u57 Z2086 57),Z7028,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5307 u87 87) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z6366,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2316,Z7167,Z2316,Z2316⟩,(R u64 Z3270 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z5586 u62 62) u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1553,Z6702,Z1553,Z1553⟩,⟨(R u64 Z2470 64),Z7328,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3593⟩,⟨⟨Z882,Z5839,Z882,Z882⟩,⟨(R u68 Z1848 68),Z6851,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2718 u124 124),Z7536,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4729 u62 62) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z6178,Z1135,Z1135⟩,⟨Z2157,Z7064,Z2157,Z2157⟩,(R u57 Z2950 57)⟩,⟨⟨Z469,(R (R Z5395 u62 62) u126 126),Z469,Z469⟩,⟨Z1372,(R Z6453 u94 94),Z1372,Z1372⟩,⟨Z2347,Z7198,Z2347,Z2347⟩,Z3357⟩,⟨⟨(R u14 Z665 14),(R Z5756 u106 106),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1637 96),Z6739,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7368,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3674⟩,⟨⟨Z917,(R (R Z5864 u62 62) u126 126),Z917,Z917⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6893,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2747 117),Z7640,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5998,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,Z6929,Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z7730,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z248 14),Z5186,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u57 Z1242 57),(R Z6254 u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z7098,Z2228,Z2228⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z554 4),(R Z5478 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1418,(R Z6549 u94 94),Z1418,Z1418⟩,⟨Z2402,(R Z7253 u94 94),Z2402,Z2402⟩,Z3506⟩,⟨⟨(R u15 Z715 15),(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1735,Z6776,Z1735,Z1735⟩,⟨Z2623,Z7441,Z2623,Z2623⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4604,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z6074,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6972 u94 94),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u104 Z2904 104),Z7843,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z6318,Z1305,Z1305⟩,⟨Z2264,(R Z7133 u94 94),Z2264,Z2264⟩,Z3211⟩,⟨⟨(R u68 Z590 68),(R Z5544 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6618,Z1485,Z1485⟩,⟨(R u103 Z2438 103),Z7296,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3574⟩,⟨⟨(R u14 Z773 14),(R Z5811 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u103 Z1802 103),Z6820,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2677,Z7486,Z2677,Z2677⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z6134,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7038,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5312 u62 62) u87 87) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1340 u94 94),Z6386,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2321,Z7177,Z2321,Z2321⟩,(R u64 (R (R Z3288 u32 32) u62 62) 64)⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u15 Z1567 15),Z6717,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2484,Z7339,Z2484,Z2484⟩,Z3601⟩,⟨⟨Z895,Z5846,Z895,Z895⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6861,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2731 53),Z7579,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5071 u62 62) u87 87) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R Z6193 u94 94),Z1154,Z1154⟩,⟨Z2162,Z7069,Z2162,Z2162⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5410 u62 62) u126 126),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1376,Z6474,Z1376,Z1376⟩,⟨(R u14 Z2352 14),(R Z7205 u94 94),(R u14 Z2352 14),(R u14 Z2352 14)⟩,Z3422⟩,⟨⟨(R u14 Z669 14),(R Z5768 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6745,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7380,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩,⟨⟨Z943,(R (R Z5868 u62 62) u126 126),Z943,Z943⟩,⟨(R u117 Z1917 117),Z6902,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z7657,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4506 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z6018,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6935,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u117 Z2834 117),(R Z7739 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z277,(R (R Z5192 u62 62) u126 126),Z277,Z277⟩,⟨(R u121 Z1268 121),Z6273,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2236,Z7114,Z2236,Z2236⟩,(R u64 Z3059 64)⟩,⟨⟨(R u4 Z561 4),Z5493,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1425 96),(R Z6556 u94 94),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u15 Z2408 15),Z7262,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3533⟩,⟨⟨(R u15 Z719 15),(R (R Z5794 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1760 u106 106),(R Z6783 u94 94),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R Z7450 u94 94),Z2646,Z2646⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4614 u62 62) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z6094,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2068 104),Z6983,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z5276 u87 87) u106 106),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1314,Z6336,Z1314,Z1314⟩,⟨(R (R Z2289 u106 106) u124 124),Z7141,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3256⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5570 u62 62) u126 126),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R Z1497 u94 94),Z6642,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2450 u79 79),Z7303,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3581⟩,⟨⟨(R u1 Z814 1),(R (R Z5821 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6834,Z1815,Z1815⟩,⟨Z2698,(R Z7512 u94 94),Z2698,Z2698⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4704 u62 62) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,Z6150,Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z7043 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5325 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R Z6409 u94 94),Z1349,Z1349⟩,⟨Z2328,Z7185,Z2328,Z2328⟩,Z3331⟩,⟨⟨(R u14 Z657 14),(R (R Z5685 u62 62) u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,Z6722,Z1571,Z1571⟩,⟨(R u104 Z2491 104),Z7350,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3633⟩,⟨⟨Z903,(R Z5854 u124 124),Z903,Z903⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6878,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2737 117),(R Z7594 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5087,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1203 u32 32),Z6213,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z7073,Z2198,Z2198⟩,(R u57 Z3001 57)⟩,⟨⟨Z517,(R Z5416 u124 124),Z517,Z517⟩,⟨Z1384,(R Z6493 u94 94),Z1384,Z1384⟩,⟨Z2359,Z7218,Z2359,Z2359⟩,Z3456⟩,⟨⟨(R u14 Z675 14),(R Z5773 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6752,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2582,Z7395,Z2582,Z2582⟩,Z3718⟩,⟨⟨(R Z966 u87 87),(R Z5914 u94 94),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1945 u40 40),Z6908,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2759 53),(R Z7689 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4216 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4556 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z6038,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6942,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7761 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z289 15),(R (R (R Z5206 u62 62) u87 87) u126 126),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u121 Z1276 121),Z6286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2240,Z7119,Z2240,Z2240⟩,Z3072⟩,⟨⟨(R u68 Z574 68),Z5498,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1444 u124 124),Z6570,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2417 15),Z7274,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3543⟩,⟨⟨(R u15 Z723 15),Z5798,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1764 u106 106),Z6790,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2661,Z7457,Z2661,Z2661⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4644 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z6114,Z1087,Z1087⟩,⟨(R u104 Z2073 104),(R Z6998 u94 94),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5296 u62 62) u87 87) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,Z6354,Z1328,Z1328⟩,⟨(R Z2293 u124 124),Z7154,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u15 Z615 15),(R (R Z5579 u62 62) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u14 Z1506 14),Z6678,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2461,Z7316,Z2461,Z2461⟩,Z3586⟩,⟨⟨(R u65 Z849 65),(R (R Z5833 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R Z6843 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u124 124),(R Z7526 u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1126 u94 94),Z6158,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2147,Z7053,Z2147,Z2147⟩,(R u121 Z2945 121)⟩,⟨⟨Z436,(R Z5376 u106 106),Z436,Z436⟩,⟨Z1366,Z6422,Z1366,Z1366⟩,⟨Z2342,(R Z7192 u94 94),Z2342,Z2342⟩,Z3341⟩,⟨⟨(R u14 Z661 14),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1583 96),Z6735,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2503 u128 128),(R Z7359 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3644⟩,⟨⟨Z913,Z5859,Z913,Z913⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6886,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2742 117),Z7603,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5158,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1221,Z6222,Z1221,Z1221⟩,⟨Z2214,Z7079,Z2214,Z2214⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z540 u79 79),(R (R Z5429 u62 62) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1389,Z6514,Z1389,Z1389⟩,⟨Z2376,Z7234,Z2376,Z2376⟩,Z3488⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),Z6761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,(R Z7413 u94 94),Z2601,Z2601⟩,Z3725⟩,⟨⟨Z970,Z5966,Z970,Z970⟩,⟨(R u104 Z1954 104),Z6914,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2782 117),(R Z7695 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4252 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25971 ok25971)
