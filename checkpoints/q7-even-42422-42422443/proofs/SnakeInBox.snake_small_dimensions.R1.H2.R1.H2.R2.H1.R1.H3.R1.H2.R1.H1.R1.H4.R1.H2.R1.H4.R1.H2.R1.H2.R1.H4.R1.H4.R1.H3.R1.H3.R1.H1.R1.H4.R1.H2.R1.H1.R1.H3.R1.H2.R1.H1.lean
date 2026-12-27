import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s9773 : Store4 := (node (node (node (node (node (lf 90117) (lf 48934106488855) (lf 747682204699901978) (lf 90117)) (node (lf 5436219409) (lf 2056371) (lf 5436219409) (lf 5436219409)) (node (lf 122056529404046) (lf 6862972508620426952734) (lf 122056529404046) (lf 122056529404046)) (node (lf 16510288038) (lf 693632412101591054) (lf 16510288038) (lf 16510288038))) (node (node (lf 106501) (lf 123160135155916) (lf 7674638256163890004000) (lf 106501)) (node (lf 810731505810817156) (lf 2089201) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3288670245) (lf 138003474448404) (lf 3288670245) (lf 3288670245)) (node (lf 1548449) (lf 720657306387398676) (lf 1548449) (lf 1548449))) (node (node (lf 1646737) (lf 1876195) (lf 990910676418101286) (lf 1646737)) (node (lf 10805780629) (lf 3227943) (lf 10805780629) (lf 10805780629)) (node (lf 846773498580123812) (lf 6493947545257412608012) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7047094345) (lf 999895884231999508) (lf 7047094345) (lf 7047094345))) (node (node (lf 918813498284261508) (lf 2056363) (lf 120960775290942) (lf 918813498284261508)) (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (node (lf 16174686381) (lf 999900281741705228) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989720716) (lf 122056528363542) (lf 990906280989720716) (lf 990906280989720716)))) (node (node (node (lf 286731) (lf 135804250415303) (lf 120958896783386) (lf 286731)) (node (lf 11879456909) (lf 16712130775) (lf 11879456909) (lf 11879456909)) (node (lf 1008894837821472912) (lf 16644292638) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16711622837) (lf 7674566188674247294990) (lf 16711622837) (lf 16711622837))) (node (node (lf 1351813) (lf 15101321435) (lf 999900283083882528) (lf 1351813)) (node (lf 10256777027746147745798) (lf 139654621692128) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11342766245) (lf 16846127292) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 6493947549655459119124) (lf 4765294659) (lf 4765294659))) (node (node (lf 1138699) (lf 128108474179749) (lf 990906279042613296) (lf 1138699)) (node (lf 32437673631771) (lf 3309873) (lf 32437673631771) (lf 32437673631771)) (node (lf 26941189316623) (lf 6125039685380314759180) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 122058408362004) (lf 14027399365) (lf 14027399365))) (node (node (lf 11745353871) (lf 1974511) (lf 1044956074325377112) (lf 11745353871)) (node (lf 18144022421519) (lf 3219847) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466515) (lf 990906276626694156) (lf 1466515) (lf 1466515)) (node (lf 14966907023) (lf 14898675734) (lf 14966907023) (lf 14966907023)))) (node (node (node (lf 1138823) (lf 9150593986187843141784) (lf 990899680496353306) (lf 1138823)) (node (lf 1543675923) (lf 2023639) (lf 1543675923) (lf 1543675923)) (node (lf 1315073083908046852) (lf 131956429193312) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1126003273486450842) (lf 7674638246268285353998) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 319495) (lf 17114587295) (lf 990906277968871456) (lf 319495)) (node (lf 3825410071) (lf 3326217) (lf 3825410071) (lf 3825410071)) (node (lf 11611234467) (lf 990869992742436876) (lf 11611234467) (lf 11611234467)) (node (lf 12027664485213765386246) (lf 6125039689778361270292) (lf 12027664485213765386246) (lf 12027664485213765386246))) (node (node (lf 10403029131) (lf 135805189808295) (lf 120958627594296) (lf 10403029131)) (node (lf 981871590588432522) (lf 3277113) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96218744414351) (lf 7674566187574735667212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679563) (lf 720660604922314774) (lf 1679563) (lf 1679563))) (node (node (lf 2214731791) (lf 16175194345) (lf 2214731791) (lf 2214731791)) (node (lf 34636696870935) (lf 16107233308) (lf 34636696870935) (lf 34636696870935)) (node (lf 103915996881045) (lf 990873291411587086) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065159822) (lf 14899970070) (lf 1071978771065159822) (lf 1071978771065159822)))) (node (node (node (lf 1335435) (lf 122610245066907) (lf 122060555894810) (lf 1335435)) (node (lf 14161191059) (lf 2056379) (lf 14161191059) (lf 14161191059)) (node (lf 10846892702916925472774) (lf 2031856) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12685090977) (lf 120955809021966) (lf 12685090977) (lf 12685090977))) (node (node (lf 1630343) (lf 15101321433) (lf 990893084097576996) (lf 1630343)) (node (lf 5972893717) (lf 3227927) (lf 5972893717) (lf 5972893717)) (node (lf 6862972516324592599178) (lf 666609714825691148) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416071) (lf 7969714097152671875092) (lf 5436416071) (lf 5436416071))) (node (node (lf 11476787339) (lf 2056431) (lf 122060556140600) (lf 11476787339)) (node (lf 18143888236565) (lf 3227975) (lf 18143888236565) (lf 18143888236565)) (node (lf 1369121227842846736) (lf 7674638245168773726220) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912724033677) (lf 828750296124751894) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 3288473613) (lf 2023651) (lf 3288473613) (lf 3288473613)) (node (lf 122606218076303) (lf 1966215) (lf 122606218076303) (lf 122606218076303)) (node (lf 846776247694688404) (lf 120955808694286) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16174948557) (lf 720660606935629850) (lf 16174948557) (lf 16174948557))))) (node (node (node (node (lf 155653) (lf 122610110882003) (lf 990883187821690906) (lf 155653)) (node (lf 9731956877) (lf 1728691) (lf 9731956877) (lf 9731956877)) (node (lf 1318945) (lf 8043564129339985739806) (lf 1318945) (lf 1318945)) (node (lf 171527639466008) (lf 6125039686479826386958) (lf 171527639466008) (lf 171527639466008))) (node (node (lf 303109) (lf 15034196186) (lf 990888685782564896) (lf 303109)) (node (lf 98966046916740) (lf 2040049) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825541157) (lf 138003474497562) (lf 3825541157) (lf 3825541157)) (node (lf 1515681) (lf 828743699054903316) (lf 1515681) (lf 1515681))) (node (node (lf 1384601) (lf 1892579) (lf 990893084902883376) (lf 1384601)) (node (lf 12416393365) (lf 3260711) (lf 12416393365) (lf 12416393365)) (node (lf 846773498580123788) (lf 6789095450437302304780) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13490512069) (lf 990893083023835156) (lf 13490512069) (lf 13490512069))) (node (node (lf 918828891447050372) (lf 1663147) (lf 14899970110) (lf 918828891447050372)) (node (lf 18144022454295) (lf 3285391) (lf 18144022454295) (lf 18144022454295)) (node (lf 1482931) (lf 120958896668684) (lf 1482931) (lf 1482931)) (node (lf 14966989003) (lf 120958627545110) (lf 14966989003) (lf 14966989003)))) (node (node (node (lf 286739) (lf 122609976631495) (lf 122058408411162) (lf 286739)) (node (lf 14026940557) (lf 2040055) (lf 14026940557) (lf 14026940557)) (node (lf 11208532131) (lf 16644669612) (lf 11208532131) (lf 11208532131)) (node (lf 2039993) (lf 990879888481452046) (lf 2039993) (lf 2039993))) (node (node (lf 1613957) (lf 122610245099679) (lf 120958896832544) (lf 1613957)) (node (lf 10256777031044749778950) (lf 3227913) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15637749927) (lf 16846127166) (lf 15637749927) (lf 15637749927)) (node (lf 13356277955) (lf 6789095454835348815892) (lf 13356277955) (lf 13356277955))) (node (node (lf 1006739467) (lf 127558718603460) (lf 990910677089189936) (lf 1006739467)) (node (lf 50031738724379) (lf 3178809) (lf 50031738724379) (lf 50031738724379)) (node (lf 34637904994319) (lf 6493974566855176880140) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270277) (lf 120956211675156) (lf 14564270277) (lf 14564270277))) (node (node (lf 6420178585566483398790) (lf 16175194287) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34636831121431) (lf 3416479) (lf 34636831121431) (lf 34636831121431)) (node (lf 12550824099) (lf 990910674673270796) (lf 12550824099) (lf 12550824099)) (node (lf 16040845455) (lf 120959567183894) (lf 16040845455) (lf 16040845455)))) (node (node (node (lf 1204359) (lf 122610379350227) (lf 990900780007997466) (lf 1204359)) (node (lf 1812127763) (lf 16712130777) (lf 1812127763) (lf 1812127763)) (node (lf 99517413499043) (lf 16107651130) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685107381) (lf 990888684574605326) (lf 12685107381) (lf 12685107381))) (node (node (lf 581639) (lf 9371954918371161194654) (lf 990910676015448096) (lf 581639)) (node (lf 5972893719) (lf 3162383) (lf 5972893719) (lf 5972893719)) (node (lf 12550774955) (lf 6124985642184786214924) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 6493974571253223391252) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 11476770955) (lf 132506789404901) (lf 990906279579484216) (lf 11476770955)) (node (lf 981886983952621714) (lf 3309881) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 792729753094504590) (lf 990879888347234316) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14698520779) (lf 84666556301334) (lf 14698520779) (lf 14698520779))) (node (node (lf 3288473615) (lf 16175194321) (lf 3288473615) (lf 3288473615)) (node (lf 34636696870927) (lf 1008893184392282117) (lf 34636696870927) (lf 34636696870927)) (node (lf 846777897163571364) (lf 693632409685639182) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1071978770662473870) (lf 6125039693076896153626) (lf 1071978770662473870) (lf 1071978770662473870)))) (node (node (node (lf 1597579) (lf 122610245001371) (lf 1044956070164627482) (lf 1597579)) (node (lf 12013756563) (lf 25636626494) (lf 12013756563) (lf 12013756563)) (node (lf 8486285992611741450374) (lf 17047617662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548473) (lf 122055320649742) (lf 1548473) (lf 1548473))) (node (node (lf 79791760605869320014184452) (lf 123709622460577) (lf 990888686185218086) (lf 79791760605869320014184452)) (node (lf 3825475609) (lf 3277079) (lf 3825475609) (lf 3825475609)) (node (lf 97318390243469) (lf 990873291277369356) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 990879888884105236) (lf 5973286983) (lf 5973286983))) (node (node (lf 11476885643) (lf 1958091) (lf 14765490238) (lf 11476885643)) (node (lf 18143888236557) (lf 3260743) (lf 18143888236557) (lf 18143888236557)) (node (lf 11879702701) (lf 990888684440387596) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 87965091233814) (lf 990906280989769924) (lf 990906280989769924))) (node (node (lf 5435957261) (lf 2023635) (lf 5435957261) (lf 5435957261)) (node (lf 87971601793166) (lf 2031749) (lf 87971601793166) (lf 87971601793166)) (node (lf 12349489318) (lf 122055320322062) (lf 12349489318) (lf 12349489318)) (node (lf 16175079633) (lf 990879889286758426) (lf 16175079633) (lf 16175079633))))) (node (node (node (node (lf 548869) (lf 122610110881991) (lf 990888685379911706) (lf 548869)) (node (lf 10805715087) (lf 1126035161941164210) (lf 10805715087) (lf 10805715087)) (node (lf 53328528793629) (lf 8264925058224903012382) (lf 53328528793629) (lf 53328528793629)) (node (lf 171527639466008) (lf 6493974567954688507918) (lf 171527639466008) (lf 171527639466008))) (node (node (lf 1155205) (lf 123160135155916) (lf 999895885037305888) (lf 1155205)) (node (lf 98966248267908) (lf 2040033) (lf 98966248267908) (lf 98966248267908)) (node (lf 3825606697) (lf 138003474546720) (lf 3825606697) (lf 3825606697)) (node (lf 1450145) (lf 120956211347476) (lf 1450145) (lf 1450145))) (node (node (lf 1646745) (lf 1859779) (lf 120958896963632) (lf 1646745)) (node (lf 14563877013) (lf 3178801) (lf 14563877013) (lf 14563877013)) (node (lf 1433647) (lf 693631312589963276) (lf 1433647) (lf 1433647)) (node (lf 14564270279) (lf 999900282278576148) (lf 14564270279) (lf 14564270279))) (node (node (lf 918828891648401540) (lf 1126030763894587562) (lf 990910678565584966) (lf 918828891648401540)) (node (lf 18144022454287) (lf 3252619) (lf 18144022454287) (lf 18144022454287)) (node (lf 12550840499) (lf 122058408296460) (lf 12550840499) (lf 12550840499)) (node (lf 14027382927) (lf 14765490198) (lf 14027382927) (lf 14027382927)))) (node (node (node (lf 548883) (lf 135804653068487) (lf 120956614328346) (lf 548883)) (node (lf 14027071633) (lf 2089207) (lf 14027071633) (lf 14027071633)) (node (lf 11476967587) (lf 1966260) (lf 11476967587) (lf 11476967587)) (node (lf 172627486793754) (lf 999887087736193038) (lf 172627486793754) (lf 172627486793754))) (node (node (lf 122887) (lf 14967070879) (lf 120957016981536) (lf 122887)) (node (lf 1677910037) (lf 3260681) (lf 1677910037) (lf 1677910037)) (node (lf 12416524453) (lf 5903597691702104670220) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 693635710636474388) (lf 918844288368394372) (lf 918844288368394372))) (node (node (lf 1812062219) (lf 127558718603428) (lf 122060556075056) (lf 1812062219)) (node (lf 120407194820747) (lf 3211577) (lf 120407194820747) (lf 120407194820747)) (node (lf 34637770711055) (lf 6789122472035066576908) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 990906277163565076) (lf 15638012101) (lf 15638012101))) (node (node (lf 1187857) (lf 2089199) (lf 1187857) (lf 1187857)) (node (lf 34636831121423) (lf 3408255) (lf 34636831121423) (lf 34636831121423)) (node (lf 103915996995733) (lf 6124985643284297842702) (lf 103915996995733) (lf 103915996995733)) (node (lf 1071978771065159878) (lf 120960238354454) (lf 1071978771065159878) (lf 1071978771065159878)))) (node (node (node (lf 1335431) (lf 122610379350219) (lf 990906277566218266) (lf 1335431)) (node (lf 10403094675) (lf 2089211) (lf 10403094675) (lf 10403094675)) (node (lf 125906229436579) (lf 2031820) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685058221) (lf 990893082621181966) (lf 12685058221) (lf 12685058221))) (node (node (lf 1171591) (lf 1843297) (lf 1044956070567280672) (lf 1171591)) (node (lf 2214797333) (lf 3244303) (lf 2214797333) (lf 2214797333)) (node (lf 12550791339) (lf 6493920523659648335884) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 6789122476433113088020) (lf 1646665) (lf 1646665))) (node (node (lf 13624254603) (lf 132506789388489) (lf 990910677626060856) (lf 13624254603)) (node (lf 981886983952621706) (lf 3391803) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1071953480082866318) (lf 999887087601975308) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1794251) (lf 120956614033430) (lf 1794251) (lf 1794251))) (node (node (lf 5435957263) (lf 1085498367650955440) (lf 5435957263) (lf 5435957263)) (node (lf 34636696838159) (lf 136350046150686) (lf 34636696838159) (lf 34636696838159)) (node (lf 846777897163571348) (lf 720654007852515342) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1513262256791027728) (lf 6493974574551758274586) (lf 1513262256791027728) (lf 1513262256791027728)))) (node (node (node (lf 1335443) (lf 9224362949183415074970) (lf 990882088712699936) (lf 1335443)) (node (lf 14161240211) (lf 17114783967) (lf 14161240211) (lf 14161240211)) (node (lf 3288670247) (lf 138003474382860) (lf 3288670247) (lf 3288670247)) (node (lf 12685025441) (lf 990906276760911886) (lf 12685025441) (lf 12685025441))) (node (node (lf 1253521) (lf 15101272225) (lf 120957419634726) (lf 1253521)) (node (lf 5972959257) (lf 3293463) (lf 5972959257) (lf 5972959257)) (node (lf 103915728511117) (lf 120955674476556) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 747678906165018644) (lf 5436416069) (lf 5436416069))) (node (node (lf 13624369291) (lf 1958059) (lf 14899970236) (lf 13624369291)) (node (lf 15944730714125) (lf 3342663) (lf 15944730714125) (lf 15944730714125)) (node (lf 132503030849709) (lf 999895883695128588) (lf 132503030849709) (lf 132503030849709)) (node (lf 936861435992506508) (lf 972865486348091414) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 3288604689) (lf 2023603) (lf 3288604689) (lf 3288604689)) (node (lf 999887088878043278) (lf 1966108) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 135252279705766) (lf 5903651735997144842254) (lf 135252279705766) (lf 135252279705766)) (node (lf 14698602707) (lf 999887088541499418) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 155659) (lf 135804653084887) (lf 990893083426488346) (lf 155659)) (node (lf 10805715085) (lf 16712130791) (lf 10805715085) (lf 10805715085)) (node (lf 10805829777) (lf 16107421726) (lf 10805829777) (lf 10805829777)) (node (lf 1515701) (lf 720654009865863182) (lf 1515701) (lf 1515701))) (node (node (lf 1220741) (lf 15034196172) (lf 990893083829141536) (lf 1220741)) (node (lf 10256524826167014998022) (lf 1974497) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7046832169) (lf 138003474677808) (lf 7046832169) (lf 7046832169)) (node (lf 103366442483872) (lf 6125012668180596998164) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 7379454317793767374980) (lf 1859747) (lf 120958090723376) (lf 7379454317793767374980)) (node (lf 12416458905) (lf 3244337) (lf 12416458905) (lf 12416458905)) (node (lf 34637904994343) (lf 990876589812301836) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012103) (lf 120958896734228) (lf 15638012103) (lf 15638012103))) (node (node (lf 81604190059559036492267526) (lf 16175194343) (lf 1044956073788506192) (lf 81604190059559036492267526)) (node (lf 34636831121435) (lf 3187075) (lf 34636831121435) (lf 34636831121435)) (node (lf 1532083) (lf 120955674804236) (lf 1532083) (lf 1532083)) (node (lf 14966988943) (lf 14764458006) (lf 14966988943) (lf 14966988943)))) (node (node (node (lf 1204357) (lf 1117012018962432152) (lf 122056125956122) (lf 1204357)) (node (lf 1204243) (lf 2023655) (lf 1204243) (lf 1204243)) (node (lf 11476983971) (lf 2031796) (lf 11476983971) (lf 11476983971)) (node (lf 1126003273486450858) (lf 990883187016384526) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 188423) (lf 140202699612319) (lf 122056528609312) (lf 188423)) (node (lf 2214797335) (lf 3293449) (lf 2214797335) (lf 2214797335)) (node (lf 11745468587) (lf 6493893502061884063756) (lf 11745468587) (lf 11745468587)) (node (lf 1026930679425286276) (lf 990876590349172756) (lf 1026930679425286276) (lf 1026930679425286276))) (node (node (lf 9597722763) (lf 135805324288199) (lf 120958897029176) (lf 9597722763)) (node (lf 837756402512576650) (lf 3227961) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97318524477583) (lf 720652910354235404) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638143177) (lf 990910675210141716) (lf 15638143177) (lf 15638143177))) (node (node (lf 1140973581) (lf 1958063) (lf 1140973581) (lf 1140973581)) (node (lf 17044242358287) (lf 13691314204) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916265447573) (lf 666610814337318926) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071971074081079438) (lf 120960775290902) (lf 1071971074081079438) (lf 1071971074081079438)))) (node (node (node (lf 1204363) (lf 122610379350171) (lf 990910675612794906) (lf 1204363)) (node (lf 12013707411) (lf 2056411) (lf 12013707411) (lf 12013707411)) (node (lf 8412490009117514285188) (lf 16644833376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 120958896685070) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1368199) (lf 53332287299617) (lf 990888686051000356) (lf 1368199)) (node (lf 3825410069) (lf 3162391) (lf 3825410069) (lf 3825410069)) (node (lf 12550758563) (lf 6789068428839538032652) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 720657308400746516) (lf 4899528773) (lf 4899528773))) (node (node (lf 10403045515) (lf 132506789388457) (lf 8560262128882793775160) (lf 10403045515)) (node (lf 981886983751221386) (lf 3350935) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1071953480082833550) (lf 990882087370522636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912724082829) (lf 122056125661206) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 2214731789) (lf 2056439) (lf 2214731789) (lf 2214731789)) (node (lf 122606352326799) (lf 1474693) (lf 122606352326799) (lf 122606352326799)) (node (lf 828761849185206420) (lf 78069486501902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1513262256791027728) (lf 6789122479731647971354) (lf 1513262256791027728) (lf 1513262256791027728)))) (node (node (node (lf 1597587) (lf 9224371956382669815962) (lf 990883188224344096) (lf 1597587)) (node (lf 83572884127876) (lf 1148555360443678942) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825541159) (lf 138003474399246) (lf 3825541159) (lf 3825541159)) (node (lf 1548465) (lf 990910674807488526) (lf 1548465) (lf 1548465))) (node (node (lf 1384593) (lf 15101206689) (lf 990906278371524646) (lf 1384593)) (node (lf 5973155865) (lf 3195173) (lf 5973155865) (lf 5973155865)) (node (lf 103915460010125) (lf 6125012663782550487052) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 990888684977258516) (lf 5973352521) (lf 5973352521))) (node (node (lf 774698310208405636) (lf 2056395) (lf 120960238354494) (lf 774698310208405636)) (node (lf 18143888187405) (lf 3244369) (lf 18143888187405) (lf 18143888187405)) (node (lf 16174686383) (lf 990893082486964236) (lf 16174686383) (lf 16174686383)) (node (lf 990906280989769868) (lf 120957016735766) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 5436088337) (lf 2056403) (lf 5436088337) (lf 5436088337)) (node (lf 122056529404058) (lf 2031644) (lf 122056529404058) (lf 122056529404058)) (node (lf 16510288050) (lf 6125012664882062114830) (lf 16510288050) (lf 16510288050)) (node (lf 1761367) (lf 990882088310046746) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 524288 in
private def p9773 : Prog := (q (q (ReplayFast.packedGroup 6 0xadc125800b014d008e056809f00450ad61e983f901d20e0205ec0bd01e6039c0788374817b03bc07280e306ed00260a48008817302e405e80bf0769083e1d683f901be0d120fcc0b701760e820b9c0dd01b60eda0a0c03702f504ae01b812b008d0446148828f0221019e0b181728063049c1074009823a07e415a8067000e00240184115822a0502161c11103dd0b060128065002e0b7215ec187034d020e07880b1036e020c16a41f7812a03e4067404783ee011a15dc299052e034a0dbc0b1014d06a60db81a8835b06b422540038166000a159c0ed01d60dea156c1a302f50a3606280968157020c055427d8296052421e426f87260e3c0a3839884cf02cc058845484b7037c06c834083ef0bec0fb82f681df0fe407783da839f0eec0e783fa82f30a440b18178847b08f420b420f83820a7a084c227041e088a054c0c1021100c601880a68097012c054422f845e088a129c0870211091e0a580a8848709a401c803503a20b4a0ecc1d103b206ac0f7421f824a11ba02fc05300bd059e0e88166837707540dd420f83a6028a106c26b02be09d20fdc057019d05e614b817883f30ae4160825a83db07440fc81da83bb0a5c10641bb83f606ea0c8c04f022207720b3c1f903d9056e13481ee82a7099c107406980d2056c137821e818f031c084401d803a033a09bc05b01ad04d602d80ce805300a40bd413382be054a021c13302ce0a240c98187026a0a3c09b8191008605040bd424182c6061c156415d833605fa097c28d05110186097815d00c108a613481f904e90876094811a841f094c13a41fd87320f9c074842c83bb07e40e881dc83e3014c01241cf81ba0d4a018c03105860aea0bec10b023505e60fe828482eb0364203401b8036007c0674165880e109c06d835e8287108c1df80d9080901860a18061043d040601a81008283091c08d40c380a20092021c165008602540bc817d02e9010e0b280c3022e010c0968240826304c40a041bb84d208a40f840038376000a0c2c0b103090266057809882d3090c0b441cb830e09f20c4c1cb041d00ee0c4803a835f073c1d9407580ea0b920c1c08105c502a60398159035e0b12027c04f030500a6014821c801b057416c400581160192001c0330402003400280030151016e02e805b04c90ac613482e884fb058c23d4157808209f20a9c15704ba054a143c28b050d0abe13d817e8513061c1034287831605fa04dc09d013502a615d80a88443085c1104169803a046c0b484788363085c11141a9835206c20e4c1c70365003e009800f039211b20c2c0a7013f0614041c2d105790186027808300c1024604a8090812f025c04f426d85120a1c0d9405380a601541324245839a0ac20c1c0830535047e08f81828133048c0c14091818a027a002c2d7013200140d84023815a0244053400b8016008a120c09f02e907d606080a4835f0acc03341ad848209140d7418f84da08c40d6416b855e07d209bc16b026e063a23dc19502e50a5614a828d05d911e61478284818705940bc81730186027a23bc28b0312081a23ac163055911ce04b8470832f013c041829b00c201ac0e8826f032d11c6060809e88970ba401543b3849e08240d9438784c6077a13ec03d0421096e053800b0061075e12d81de8077058c01d418183ae09920bdc18104fa05ea04dc09b05090bb60b1828485d7025404f42b1849206ba0bec12d022d00ee145817c801b026401d82bb056202a400681b085cb01cc038842085c701fc03a83848387108c2258237089104460e1811085c3021c03242df81060192077c0ef070d0b7601e809e85b7058c0ba42d9825e050a10fc12f02a9065e0978264826b04d410f40c9832e0322099c133043d0b26029829a8283044c0a0421f8326087a157c2c905bd0a7e14f82af02b102360468108823308141084111835606ca011c023022102a601780a8815700bc05540a7805e029a033c02d00cd00c60188118836300cc0d842c385c60b0a16bc2e305b50b0617282c085730b9415c42c985ca0b62158c2d705b90abe17082c880770ac401d429f855e00ea044c1f90765017e044805e848f0904123421f85320bb210ec12905d5046e01b811a836700e40d941ad852a0a7a08bc029022d028e14b821e80c70a5c10e4025804a018a030c02500c1009e01380a2813f009c04f406b806a01aa032c02500c9028601380a0814b009c052402b805606b20d7c02b035d063e14c818e83230a640c84243806e090a1fac21701a50f2e1b383cb01be10b21f9c0d901be0d1a1d9c26903a207c21d8c011002603421a4c3f5076603741a542e787e60d2406e83b083ef009c0148163031605da06ac1f701aa00ea15bc2e7056d11be0ac8185059e0b1a159c2e7056511b6046804685570a5c11140d585560b9416f40d381aa005c069446b84d60552169c1f903dd026604c803a859f0b9416742d185c20b4a126c1d504d20992123c12b02520932121c243048e046a156c29102fd04f60c2803b05a2026617182ac80bf009409e805e812f026404b828485db05940c7420782c605fa101c203040e0a12175c10b022d043e087813885d3074413242d5824a060a106c1d304c9082e106820b05090afe09f829b804a017a125c2e9057d05e60b28178831b090412540c981920a6c0c682ed05d60b5214fc28d053d) (ReplayFast.packedGroup 6 0x714038817f025a01fc0b1817b05120a3c10f8177025205140be408b8362001a037c0a70561001e003805984de0164037808f055101be02c82ab054209bc029819b00bf017c103405980a609bc0c981cf01a608640cd819f00b20a541544059839e09540fc80d304360aec15081c500e2016402b80cf0136017e14881e280b30b2c1e581190296087a029c26f03260a0402c806f009e014c02f809901f5017e029828100de0b2401e825d04c207c4045804f04c6076c05c809680a70a04037805900a606c40e6405384ba0984140806f011607c402f805304de04bc154826303b6039c0cd80bf021a092409f40bf81de09ba04cc25d04c2085c04c406f83360164140826f032601bc0d8820e817709bc14e828880df01bc13780bb02de01640c98281041d01be13780bb00b2064c130825d012a08b409b405b80de016c228809f05860d7a02dc05b043d02ee02c800781c2073c07c819f000e066c12a400782320f2c165814b01d60494003824680b302ec1408059009e048205dc28100b2097413081f10116013c029826304de064c1fa80cf03b6026c131825d017304440f7405984de04bc02c40ab84ba098409a408f849a0a5202cc26f03260a0402c816f03c2023a02dc0bb017d0166137819300b60fd414081730336067c096817f024a023c02c80b9028e02ac0ac82c7059e07e408f40ab83ce01c2047c05b04de064c1fa812080b70984137805b039e05bc0b68165011e08cc0ff8203057e075c0cf80ed04ae02ac16a408f84c6096c031405b84ba098413781930502016c00e80cf0272023c04a81450552057c0cd825503c203ae165812500de03ac0ac82c7057206dc1324281832a09ba127c17903c509361098222817f02c405f83dc83c7093411941c180ba086c068400981d600220a4c1e30389048603d830881b305240908147029603641c1416982d205ea05ac0e7049e056a004c0b500120c1206fc283055d008e07680df004608dc18b4073837e070422b400980e60024140404b88b6113c222839706c6049402542c380960e52004c1c304fa08dc1f784410012115215fc3df067a036c1ea427584ea0f12016c02d02960a7a05cc0b905cd09ce1b1827308110ade20682b5885a036c1b342a5882e0dac06d843280470f3c22a802307dd0a2e0df81b908c90a061c5841f07be109c004842281bf0f7c2138023077502e605c833301b60e9a05cc0df01b20cfa05bc0b9016e02ec1dc42758852037c1b040dd88160f2406e836484e703741e3426f861e0a8c186425b84f6057212bc423080a036c1ad4175884e05d41e142558786109c06f835e83230a9c1528318831f06440c7831883230a9c044418f854a02260c78254810302240c8808084ab0c5c15182a905160a24188412d84b604b2107c1e101f502f606280bc83fb10c41378414839b013c07d418b831605020b9c20f02e60d3c06c8338825b0ed41a680dd07ed03c6139842481c703c4071842e81e704b40bd404784ae0954023404d809a03cc12340f181c603c20c1c28b05d903a60e6812a81c7038c0c183d681cf097413a40e381ce038c1f440ad87360fa4074842e80a3014405640eb81d60b4c0fe4029830e00a4033418188ee0aa2045c08b0302001213ec27d073d0606164818081e30ff407883e084fb0e7411b838a84d704ec0d3424b849610d2030c26b00c1099e230845f046e10b20ebc1d704ce0f7a09ac095026903d61c680f507c109ce1e080df06b9099613e83de823304641c541498292051c0a5837e82930e040a48400824304841de814906dd094e0ef81c584e60992076c253038903ae07680eb01d20e62076c3e701da0de2129c25301d6038c206425387aa039c1f3407d80fa01dc1ae41f783ee108c03c835283ef01f403b835a8097052c025401d803200720f0c05902f5043e02b81f680b3016408741678182094a040c26902cd00c6040803082a30c840f08324806700cc15a410f82a2043a09fc13f057e00fc08b41e181b20c8a0ebc0bb015e0f8a0e8c1d103ae0b0c0f040ad812a035a037c0ad00dd096e14080db01b20cda0bfc25b069102b603e817e80eb01d4056407388920adc039839c801301cc00442cd859a10aa15bc2d1089109be06d8368839f0adc0e7414d882a0f3406c8430816b02d4137814d088d0b4e1ef80f507150b461f68453087e0e74004c0b100110b361b180db08110b2e1658422856b00bc1f5425b856a096c06d8334823304641b842cb86b6037c1df42c5810611120a6c14d08750ade1f983af01b60cea15ac25b07510a061a180df075509f619e80df074907161ef842d01e20fea05ac27d04dd01fe05a807e8233037c19840ef82c605da038c07101dd01fe03f83a101620ed2038c07d00e103be038808100f20d4205ec1c5023101ee03d80bc80eb01f403a40bd81de02f41be80f507a102b605680748307038c075840e816b02d40c140ad81020a0203fc0b7016a02b41ec407b817a0ad407680eb06e501c6038807700fe0d62038c34b00f61082037c071070a01bc1a54183817602bc1d1407580ea060c1c8407180ee01c419741f9816207e2140c0730711092e233823708d105fe0398079065904860a3814b06d9020e0498082814f0a0413b817e813f027c22181210871027e0918125086d026604a81368017048c04c82cb059a)) (q (ReplayFast.packedGroup 6 0x2e0128191001500c601283088027004c13a821f01e100360068030806f00dc0184045810200c200dc01b0061001600280308017002c018403d841a00c2008c011006100ee23580308073014c0184037807a012a019c27f007500c6018830d060e010c097831306360324013403184de00f40978180805f027405381688057068422e8027021209fc13d80490056021c06e402b8446089c0e980c70065003600681ca804f0bf415182fe80430a3c14b8050802f058c0ae400d832a044c0c38023005a00340b3801680070aec001401b84de057c0b0819f0035006623a826e802f065400b400584c60012001c00306460ca418f8019064a039414b826104b20a640cf832b02aa0c9c0a5830101960c0a00cc1a10651000e001804f0502000c02780190206005c13740198006006419183fb009a03dc20c40198006013c00c826f0012061c09d81a701ee1164231844d01060fc200cc3290099005e004818704d5000e01c8003002e03dc0314017807200642028037004e005c201840d028e0f5408e834700f20214054802b082a11c41ea80210162068c2034021803e00bc0108323008a00c40df81b90836105c20981af00a900ae11d81e50056105a022c079005e008414f4019834a009a00bc085018201140ce814f00d6006400b805f0141011604280a9068e08f401083d5010a0304054840500f208fc20a8235005e02cc0df8045025603a40e380610821011620a84050836049c06a40278072000e01b82cd004e05bc203817107fe0d1c1fd832307aa02bc0178003082e0154022841503ce1062022c045036a06e40de8413082208240d5826d008d01160918077004204f2001c123068e0fec03b83d50006104c0f484188057000c2094027806e009c01c80670822018c0f38037003e0c8c0f580a5005601141c381ac80cf00e403181e7082a0fec0338417046e0d1c03b83d503d20186209820100c1019e01c8063059a0c8c01b805504720a4c000406380721062023c0c5031100e601c819b0072068402382b5033e095c0418164807300dc16681f500da00e4033814f00c501b60d182cc80730ab401c4067889e0f94162845a807300dc03682cd02de05940b88067024603b401c804680db01b4166819b02f501b60fa803680cf107406d8356808f0cf406d83de807709ec02840398126061201bc2730342073a01ac12901e50056148805a802701f4212807906a9004602382f90022004c0cc8140802700dc137801500bd004603780670022004c03680350076034201ac071007200d413481d503e501c615380670316002a01dc26f020200ec005406f846a063c036803503760ec2036c067006a01b413780fd007600f4005406d80da062c17a406d806a01ea01bc037006a04ca01dc0370075019e178824305dd019604280a880c306e40b581a880970004025806104de0584098805f830e008a025c04b030e09ba025c05f05c203dc01e80e1034a08b4112804a80c7019c085802280bf00f4012800a800f001c055405d800e060a02dc00705d90166003817880ab001c1464053800e0ac2028c007012d013600381968093001c2394041808609ba01ec235031d00ae01380a5003e0114015403381be028a016c18705b5009623b826e8047081c033817b051e0872005c00104de002c0b0815f0037061c0148067051205ec14781148017000415e826e8013061c03340018002001e13c800880030684000400582b602d40e480e680030014003800080130a24137400784ee09bc0b6815c800300041378053056204bc1544001800209bc002817102de0a040cf8007052e08941928323064e027c195804d01b60c7c16f831c800f089c137812f033e0004137800502e205b40b7805305020aa4003809f00120b04070825702ca0adc15f80b101060fec00583fe801308cc134820b040605240f881d7006603b412b8165056e07dc0fe800905160bcc06a4007845a001a004c2bf03fa0a94041823707f5001e13782a900a60152000c26f025e001c002826f0326043c0b78053050200240cf80a703620aa404a800100a2035c02e825280030aa4070821b045603340ee8253038a022414d827100ea055c13381c30496049c13e81d70296091c10f800108a601cc0164009855209bc110800701c2001404a8193021e05c40b780530502067c004829701ae012404f832b063e091c1934009812a006c06b805d038a0384004401b81c2086c0e28009811208840618091038609f4133814b00b5001e137819301a6086414a826f0326034c0bc82a9033e0aec1378193000a0254029816d01a6086414281c100360fd4087816f038a11ac0ad80bd05d601140d98251001100160028231004500160118005045a088a002c2a9033e0a040298007004600140cd804f04de058c0bb822904d207b40ec8244800b013c0618065004a001400c82a900da00f401f804104de066c2358175028609040b18089042205dc05b8267022e087c0a9811b01b1008e05d819f04de061c029802304460aa41378055852e093a011c2a900a6008c02a81510561015613782a900a60aec02f40238502001c02782a901860094002814302ea01540a6812500b208cc0ad820500450166137806304f60a22003c00700b208bc154819b000e01c4112805300dd01c6045800700a6067c10a826f052e) (q (ReplayFast.packedGroup 3 0x6441378001005a002c060802100b202340328167001a00140e8400b800209bc0c3801a800306840058001002e0a3c02081a1007e09bc02c819f03360a0401280450062064418b81050056030c214802b0062011c1f081fb005e02c404a8012802f005c137400183360064000801f006d004e0a280128003063c11a826f02c60a1c0004037804a0c52006c26f006e0034185401f850209bc144828f0089001613781a5004e0a5c109805b00ba0004016847100ca007c00280388037006c0d3403f81a600fa015c1910055000e1128002805700ac0718030808f02b415980f4807f038c07f8030805f015c035803f005d) (ReplayFast.packedGroup 2 0x13800104de061c01680090016000c083817b006a042c011800500d200a2002c0c10022063401e800f08e1000e137800b000200b40608043025e06440b3808d000a034c01582330066005412f80030446077a002c26f08ee0644137800b000200b40328043000a00ac00e8007034a061c01d8022800b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9773 : (runProg 5 (evenMask 217) (s9773,get4 s9773 0) p9773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h75 h78 h91 h95 h96 h103 h106 h128 h190
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u58 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u62 (R u54 (R u53 Z2755 53) 54) 62)
  have u38 := (R u62 (R u54 (R u53 Z2761 53) 54) 62)
  have u22 := (R u62 (R u54 (R u53 Z2762 53) 54) 62)
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have good : Claims4 f s9773 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z2198,(R Z7323 u95 95),(R u1 Z4 1)⟩,⟨(R u4 Z353 4),(R u121 Z2941 121),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z756 u75 75) u95 95),Z4923,(R (R Z756 u75 75) u95 95),(R (R Z756 u75 75) u95 95)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R Z6923 u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z2396 u78 78) u106 106),Z7428,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z490 u106 106),(R u128 (R u96 Z3299 96) 128),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z982 4),(R Z6156 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z7038 u75 75),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨(R u68 Z170 68),(R u121 (R u117 Z2538 117) 121),(R Z7623 u46 46),(R u68 Z170 68)⟩,⟨(R u68 Z583 68),Z3501,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1124 u118 118),Z6767,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u4 Z1837 4),(R Z7115 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩⟩,⟨⟨(R Z276 u78 78),(R u117 Z2750 117),(R (R Z7787 u46 46) u95 95),(R Z276 u78 78)⟩,⟨Z705,Z3756,Z705,Z705⟩,⟨(R u96 Z1223 96),(R Z6836 u47 47),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z1976 u118 118),(R (R Z7199 u47 47) u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z2223,(R (R Z7358 u30 30) u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z372 68),(R u121 Z3028 121),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z806 u78 78),(R (R (R Z5018 u42 42) u60 60) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u91 Z1424 91),Z6940,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R u103 Z2429 103),(R Z7441 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z517 u27 27),(R u128 (R Z3311 u126 126) 128),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u68 Z999 68),(R (R Z6556 u30 30) u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),Z7056,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨Z175,Z2602,(R Z7674 u46 46),Z175⟩,⟨Z602,Z3550,Z602,Z602⟩,⟨Z1135,Z6780,Z1135,Z1135⟩,⟨(R u68 Z1857 68),(R (R Z7134 u30 30) u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩,⟨⟨(R u103 Z327 103),(R u117 (R u103 Z2835 103) 117),(R Z7844 u46 46),(R u103 Z327 103)⟩,⟨Z710,Z3868,Z710,Z710⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6870 u46 46),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u103 Z2021 103),(R (R (R Z7262 u47 47) u75 75) u95 95),(R u103 Z2021 103),(R u103 Z2021 103)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2293,(R Z7373 u46 46),(R u65 Z24 65)⟩,⟨(R u1 Z389 1),(R u121 (R u91 Z3041 91) 121),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5399 u26 26) u56 56),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1496 u95 95),Z6976,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u103 Z2447 103),(R Z7475 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z554 4),Z3359,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 Z1056 117),(R Z6727 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1787 u39 39),Z7069,(R Z1787 u39 39),(R Z1787 u39 39)⟩⟩,⟨⟨(R u65 Z206 65),Z2659,(R (R Z7701 u46 46) u95 95),(R u65 Z206 65)⟩,⟨(R Z647 u78 78),Z3585,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1167,Z6787,Z1167,Z1167⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7173 u75 75),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R u128 Z2890 128),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z717,(R (R Z4036 u56 56) u78 78),Z717,Z717⟩,⟨Z1331,(R Z6897 u46 46),Z1331,Z1331⟩,⟨(R u103 Z2027 103),(R (R (R Z7287 u46 46) u47 47) u75 75),(R u103 Z2027 103),(R u103 Z2027 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2334,(R (R Z7392 u46 46) u47 47),(R u65 Z29 65)⟩,⟨(R u65 Z422 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z938 u27 27),(R (R (R (R Z5783 u42 42) u56 56) u60 60) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u96 Z1644 96),(R (R Z7005 u46 46) u95 95),(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z2486 128),(R Z7518 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z561 4),Z3425,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1070,(R Z6739 u95 95),Z1070,Z1070⟩,⟨(R u4 Z1825 4),Z7077,(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨(R u65 Z213 65),(R u117 Z2743 117),(R (R Z7727 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z653,Z3645,Z653,Z653⟩,⟨(R (R Z1207 u32 32) u56 56),Z6823,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1963,(R Z7191 u75 75),Z1963,Z1963⟩⟩,⟨⟨(R u4 Z346 4),(R u121 Z2936 121),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z746,(R (R (R Z4576 u42 42) u56 56) u106 106),Z746,Z746⟩,⟨(R Z1339 u122 122),(R (R Z6913 u46 46) u75 75),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u103 Z2059 103),(R Z7298 u95 95),(R u103 Z2059 103),(R u103 Z2059 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2216,(R Z7328 u46 46),(R u1 Z5 1)⟩,⟨(R u68 Z361 68),(R u121 Z2944 121),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z758,Z4929,Z758,Z758⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),Z6933,(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩⟩,⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z7430 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z491 u78 78) u106 106),(R u128 (R u96 Z3308 96) 128),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z984 4),(R Z6280 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z7042 u75 75),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩,⟨⟨(R u68 Z171 68),(R u121 (R u117 Z2544 117) 121),(R Z7639 u46 46),(R u68 Z171 68)⟩,⟨(R u68 Z586 68),Z3503,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1126 u118 118),Z6768,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u68 Z1848 68),(R Z7124 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R Z279 u78 78),(R u117 Z2751 117),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z279 u78 78)⟩,⟨Z706,Z3823,Z706,Z706⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2005 103),(R (R Z7244 u46 46) u75 75),(R u103 Z2005 103),(R u103 Z2005 103)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z2226,(R (R Z7359 u30 30) u47 47),(R u1 Z15 1)⟩,⟨(R u68 Z373 68),(R u121 (R u91 Z3029 91) 121),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z840 65),(R (R (R Z5135 u22 22) u38 38) u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z6942 u46 46),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z2440,(R (R Z7449 u30 30) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z518 u27 27),Z3353,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u68 Z1006 68),(R (R Z6588 u46 46) u95 95),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1689 65),Z7057,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z2607 u118 118) u122 122),(R Z7678 u46 46),(R u1 Z176 1)⟩,⟨Z609,Z3581,Z609,Z609⟩,⟨Z1137,Z6781,Z1137,Z1137⟩,⟨(R u68 Z1859 68),(R (R Z7141 u46 46) u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩⟩,⟨⟨Z328,(R u117 Z2836 117),Z328,Z328⟩,⟨Z711,Z3875,Z711,Z711⟩,⟨(R u121 Z1279 121),(R Z6874 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2023 103),(R (R Z7274 u46 46) u75 75),(R u103 Z2023 103),(R u103 Z2023 103)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2322,(R Z7379 u46 46),(R u65 Z25 65)⟩,⟨(R u1 Z398 1),(R u128 Z3084 128),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z895,(R (R (R Z5547 u42 42) u56 56) u106 106),Z895,Z895⟩,⟨(R u96 Z1527 96),(R Z6978 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z2450,(R Z7479 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z555 4),Z3382,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u117 Z1058 117),Z6735,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z7070,Z1815,Z1815⟩⟩,⟨⟨(R u65 Z207 65),Z2693,(R Z7719 u46 46),(R u65 Z207 65)⟩,⟨(R Z648 u78 78),Z3586,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R Z1176 u95 95),(R Z6789 u46 46),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u117 Z1905 117),(R (R Z7179 u75 75) u95 95),(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨(R u4 Z340 4),(R u128 Z2893 128),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z719,Z4093,Z719,Z719⟩,⟨(R Z1336 u122 122),(R Z6901 u75 75),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u103 Z2029 103),Z7294,(R u103 Z2029 103),(R u103 Z2029 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2336,(R Z7393 u46 46),(R u65 Z30 65)⟩,⟨(R u65 Z430 65),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z966,(R (R (R Z5785 u42 42) u56 56) u106 106),Z966,Z966⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z7006 u47 47) u95 95),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨(R u4 Z158 4),Z2498,(R Z7574 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z563 4),Z3427,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1114,(R Z6744 u46 46),Z1114,Z1114⟩,⟨(R u4 Z1827 4),(R Z7078 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩⟩,⟨⟨(R u65 Z218 65),(R u117 Z2744 117),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u65 Z218 65)⟩,⟨Z654,Z3647,Z654,Z654⟩,⟨(R u96 Z1210 96),(R Z6825 u46 46),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z1971 u118 118),(R (R Z7193 u75 75) u95 95),(R Z1971 u118 118),(R Z1971 u118 118)⟩⟩,⟨⟨(R u4 Z347 4),(R u121 Z2937 121),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z752 u75 75) u95 95),(R (R (R Z4578 u42 42) u60 60) u106 106),(R (R Z752 u75 75) u95 95),(R (R Z752 u75 75) u95 95)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R Z6914 u47 47) u75 75),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R u103 Z2064 103),(R Z7303 u46 46),(R u103 Z2064 103),(R u103 Z2064 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2220,(R Z7339 u46 46),(R u1 Z7 1)⟩,⟨(R u68 Z365 68),(R (R u121 Z2945 121) u122 122),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z762,Z4930,Z762,Z762⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z6934,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z2398 u78 78) u126 126),(R Z7431 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z492 u78 78) u106 106),(R u128 (R u96 Z3309 96) 128),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z987 4),(R Z6336 u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z7049 u46 46) u75 75),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨(R u68 Z172 68),(R u121 (R u117 Z2550 117) 121),(R (R Z7648 u30 30) u46 46),(R u68 Z172 68)⟩,⟨(R u68 Z587 68),Z3545,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1129,(R Z6770 u95 95),Z1129,Z1129⟩,⟨(R u68 Z1853 68),(R Z7125 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩⟩,⟨⟨(R Z280 u78 78),(R (R u117 Z2752 117) u118 118),(R Z7823 u46 46),(R Z280 u78 78)⟩,⟨Z707,Z3854,Z707,Z707⟩,⟨(R u121 Z1268 121),(R (R Z6845 u30 30) u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2010 103),(R (R (R Z7253 u30 30) u46 46) u75 75),(R u103 Z2010 103),(R u103 Z2010 103)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z2232,(R (R Z7366 u46 46) u95 95),(R u1 Z16 1)⟩,⟨(R u68 Z378 68),(R u121 (R u91 Z3038 91) 121),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u65 Z843 65),(R (R (R (R Z5378 u26 26) u42 42) u56 56) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z6943 u47 47),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R u103 Z2442 103),(R (R Z7457 u46 46) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z548 4),Z3355,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1010 68),Z6716,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u106 106),(R Z7059 u95 95),(R Z1760 u106 106),(R Z1760 u106 106)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z2608 u118 118) u122 122),(R (R Z7682 u46 46) u47 47),(R u1 Z186 1)⟩,⟨Z640,Z3582,Z640,Z640⟩,⟨Z1146,Z6782,Z1146,Z1146⟩,⟨(R u68 Z1860 68),(R Z7159 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩⟩,⟨⟨Z334,(R u117 (R u103 Z2846 103) 117),Z334,Z334⟩,⟨Z713,Z3882,Z713,Z713⟩,⟨Z1320,Z6888,Z1320,Z1320⟩,⟨(R u103 Z2024 103),(R (R Z7279 u46 46) u75 75),(R u103 Z2024 103),(R u103 Z2024 103)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2323,(R Z7384 u46 46),(R u65 Z26 65)⟩,⟨(R u65 Z418 65),(R u121 (R u117 Z3142 117) 121),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z899,(R (R (R (R Z5669 u38 38) u42 42) u60 60) u106 106),Z899,Z899⟩,⟨(R u96 Z1537 96),(R Z6988 u46 46),(R u96 Z1537 96),(R u96 Z1537 96)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z2454,(R Z7484 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z557 4),Z3385,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 Z1064 117),Z6736,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z7071,Z1818,Z1818⟩⟩,⟨⟨(R u65 Z208 65),Z2704,(R Z7723 u46 46),(R u65 Z208 65)⟩,⟨(R Z649 u78 78),Z3591,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1179 u95 95),(R Z6790 u47 47),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z7184 u46 46) u75 75),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z2908 u118 118),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z722,(R Z4112 u60 60),Z722,Z722⟩,⟨(R Z1337 u122 122),(R Z6902 u75 75),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2052 u38 38) u39 39),Z7295,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2346,(R Z7407 u46 46),(R u65 Z31 65)⟩,⟨(R u65 Z431 65),(R u128 Z3243 128),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z976 4),(R Z6016 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1646 96),(R Z7023 u46 46),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R u68 Z168 68),(R u128 Z2499 128),(R (R Z7601 u46 46) u95 95),(R u68 Z168 68)⟩,⟨(R u4 Z564 4),Z3428,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1116,(R (R Z6760 u46 46) u75 75),Z1116,Z1116⟩,⟨(R u4 Z1831 4),(R Z7098 u95 95),(R u4 Z1831 4),(R u4 Z1831 4)⟩⟩,⟨⟨(R u65 Z219 65),(R u117 Z2745 117),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u65 Z219 65)⟩,⟨Z657,Z3651,Z657,Z657⟩,⟨Z1212,(R Z6826 u47 47),Z1212,Z1212⟩,⟨(R Z1973 u118 118),(R Z7197 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩⟩,⟨⟨(R u4 Z351 4),(R u121 Z2938 121),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z753 u75 75),(R (R (R (R Z4864 u42 42) u56 56) u78 78) u106 106),(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6917,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u121 Z2121 121),(R Z7304 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2221,(R Z7349 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z371 68),(R u121 Z3027 121),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z792 96),(R (R (R Z5017 u42 42) u56 56) u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6937 u95 95),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z7440 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z514 u27 27),(R u128 (R u96 Z3310 96) 128),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u4 Z989 4),(R Z6480 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z7055,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨(R u68 Z174 68),(R u121 (R u117 Z2551 117) 121),(R (R Z7656 u46 46) u95 95),(R u68 Z174 68)⟩,⟨(R u68 Z589 68),Z3547,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1134,(R Z6775 u46 46),Z1134,Z1134⟩,⟨(R u68 Z1854 68),(R (R Z7133 u30 30) u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩⟩,⟨⟨Z302,(R u117 Z2833 117),(R Z7838 u46 46),Z302⟩,⟨Z708,Z3866,Z708,Z708⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6852 u46 46) u95 95),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u103 Z2012 103),(R (R (R Z7261 u46 46) u75 75) u95 95),(R u103 Z2012 103),(R u103 Z2012 103)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z2292 u106 106),(R (R Z7367 u47 47) u95 95),(R u65 Z21 65)⟩,⟨Z387,(R u121 (R u91 Z3040 91) 121),Z387,Z387⟩,⟨(R u65 Z849 65),(R (R (R (R Z5379 u26 26) u42 42) u60 60) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1495 u95 95),(R Z6967 u46 46),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z2443,(R (R Z7458 u47 47) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z551 4),Z3357,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1053 117),Z6719,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1762 u106 106),(R Z7064 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩⟩,⟨⟨(R u65 Z202 65),Z2647,(R (R Z7693 u30 30) u46 46),(R u65 Z202 65)⟩,⟨(R Z646 u78 78),Z3583,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1161,(R Z6784 u95 95),Z1161,Z1161⟩,⟨(R u68 Z1864 68),(R Z7163 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩,⟨⟨(R u4 Z335 4),(R u117 (R u103 Z2848 103) 117),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z716,(R (R Z4004 u38 38) u78 78),Z716,Z716⟩,⟨Z1326,(R Z6892 u95 95),Z1326,Z1326⟩,⟨(R u103 Z2026 103),(R (R Z7283 u46 46) u75 75),(R u103 Z2026 103),(R u103 Z2026 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2325,(R Z7388 u46 46),(R u65 Z28 65)⟩,⟨(R u65 Z421 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z913,(R (R (R Z5771 u42 42) u60 60) u106 106),Z913,Z913⟩,⟨Z1569,(R (R Z6997 u30 30) u46 46),Z1569,Z1569⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2472,(R Z7508 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z560 4),Z3422,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 Z1067 117),Z6737,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R Z7073 u95 95),(R u4 Z1822 4),(R u4 Z1822 4)⟩⟩,⟨⟨(R u65 Z212 65),Z2705,Z7725,(R u65 Z212 65)⟩,⟨(R Z650 u78 78),Z3613,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1180 u95 95),(R Z6802 u46 46),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1954,(R (R Z7185 u47 47) u75 75),Z1954,Z1954⟩⟩,⟨⟨(R u4 Z345 4),(R u121 Z2935 121),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z740,(R (R (R Z4274 u26 26) u42 42) u106 106),Z740,Z740⟩,⟨(R Z1338 u122 122),(R (R Z6908 u75 75) u95 95),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2055 u39 39) u56 56),Z7296,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2347,(R Z7419 u46 46),(R u65 Z32 65)⟩,⟨(R (R Z488 u78 78) u106 106),(R Z3263 u95 95),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z978 4),(R Z6088 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7027 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩⟩,⟨⟨(R u68 Z169 68),(R u128 Z2500 128),(R Z7619 u46 46),(R u68 Z169 68)⟩,⟨(R u4 Z566 4),Z3489,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1119,Z6766,Z1119,Z1119⟩,⟨(R u4 Z1836 4),(R Z7114 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩⟩,⟨⟨(R Z275 u78 78),(R u117 Z2749 117),(R (R Z7783 u46 46) u95 95),(R Z275 u78 78)⟩,⟨Z663,Z3691,Z663,Z663⟩,⟨(R u96 Z1217 96),(R Z6835 u46 46),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z1974 u118 118),(R (R Z7198 u46 46) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩⟩,⟨⟨(R u4 Z352 4),(R u121 Z2940 121),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z754 u75 75) u95 95),(R (R (R (R Z4865 u42 42) u60 60) u78 78) u106 106),(R (R Z754 u75 75) u95 95),(R (R Z754 u75 75) u95 95)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),Z6919,(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨Z2189,(R Z7316 u46 46),Z2189,Z2189⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9773 ok9773)
