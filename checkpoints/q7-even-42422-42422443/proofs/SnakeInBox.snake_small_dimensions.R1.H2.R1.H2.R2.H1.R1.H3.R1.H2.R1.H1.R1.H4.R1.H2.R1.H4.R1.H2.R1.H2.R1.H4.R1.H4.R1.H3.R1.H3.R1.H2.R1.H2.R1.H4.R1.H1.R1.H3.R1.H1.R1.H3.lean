import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39008 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1153009475469443092) (lf 155653)) (node (lf 87421577519247) (lf 112159112134708) (lf 972874282710007856) (lf 87421577519247)) (node (lf 140200551866543) (lf 7516831788) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491))) (node (node (lf 1646745) (lf 3277113) (lf 7231871356900223533078) (lf 1646745)) (node (lf 8486285992611741450374) (lf 1144026464598868044) (lf 8560262136579375169606) (lf 8486285992611741450374)) (node (lf 729161) (lf 1144009971320356910) (lf 729161) (lf 729161)) (node (lf 9150634525732254580904) (lf 1022420481854636088) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1543675923) (lf 3424615) (lf 1153043560733065242) (lf 1543675923)) (node (lf 96218744414351) (lf 136348502524016) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 981886980865081402) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 720652912367501324) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 963857190602063902) (lf 1153049058693939232) (lf 10671579275)) (node (lf 1107986675349635222) (lf 1116979577060179998) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711885001) (lf 1035945569556414550) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 6125039686479826386958) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335431) (lf 3211535) (lf 828743701471100948) (lf 1335431)) (node (lf 2214846489) (lf 7516618757) (lf 8560145035292481929272) (lf 2214846489)) (node (lf 3825606689) (lf 1135032458745249836) (lf 3825606689) (lf 3825606689)) (node (lf 128108474179749) (lf 1022407285701640218) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624270987) (lf 3195205) (lf 1153022669743390742) (lf 13624270987)) (node (lf 11879653541) (lf 138547391594574) (lf 11879653541) (lf 11879653541)) (node (lf 99739700883462732043010058) (lf 1135019264605519924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941707) (lf 999902478013808700) (lf 1941707) (lf 1941707))) (node (node (lf 1243006692703223812) (lf 3457393) (lf 6789194540624220913696) (lf 1243006692703223812)) (node (lf 3288703017) (lf 963857187447603230) (lf 3288703017) (lf 3288703017)) (node (lf 16443285653) (lf 112157702864972) (lf 16443285653) (lf 16443285653)) (node (lf 1859795) (lf 1153018271025725452) (lf 1859795) (lf 1859795))) (node (node (lf 12684894363) (lf 8925904940) (lf 1153024869706203172) (lf 12684894363)) (node (lf 34638576050203) (lf 9298185920734395400222) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126020317460381850) (lf 1117012562409291866) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2089211) (lf 8191102044336818536462) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3195163) (lf 140747421220884) (lf 1613957)) (node (lf 8338730055520019054755) (lf 1026922978548154426) (lf 855787289467928636) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 837765195719196718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 1022435873407041568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3178833) (lf 140747555438614) (lf 43433863667727)) (node (lf 12550791339) (lf 1035947767908483077) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 1144034160575987764) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 1044959922616074328) (lf 7584194605) (lf 7584194605))) (node (node (lf 10671546515) (lf 3539321) (lf 8191183119025716002848) (lf 10671546515)) (node (lf 1532083) (lf 9297942726354516951070) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215052822) (lf 1035940071998275660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007269) (lf 1153030365653811212) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121435) (lf 7516553223) (lf 8191210143922015158310) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 1035923578652311596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6375989279) (lf 9298276032309361573990) (lf 6375989279) (lf 6375989279)) (node (lf 1139548161054703804) (lf 855762000700489742) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 335897) (lf 3375405) (lf 7010483406417541988374) (lf 335897)) (node (lf 125355399856260) (lf 981896878013235276) (lf 882809986743828542) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 8486466139891008454702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 140752723410980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473615) (lf 3490139) (lf 7231916395095520575514) (lf 3288473615)) (node (lf 1433647) (lf 1135032459349426276) (lf 1433647) (lf 1433647)) (node (lf 5302231113) (lf 9298077849736501100602) (lf 5302231113) (lf 5302231113)) (node (lf 7584210991) (lf 666609716838957068) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 3539327) (lf 7305793446681575456800) (lf 10805780631)) (node (lf 12416606375) (lf 837756399626174494) (lf 12416606375) (lf 12416606375)) (node (lf 9076798002144061571270) (lf 1144034160575987790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023655) (lf 6789077437138304417806) (lf 2023655) (lf 2023655))) (node (node (lf 52231030431767) (lf 981880385204600878) (lf 7969840213335401267248) (lf 52231030431767)) (node (lf 16912982202) (lf 963872580610506796) (lf 16912982202) (lf 16912982202)) (node (lf 139652943790294) (lf 1044959917515800588) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099734106302) (lf 6789077440436839301140) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286731) (lf 3211529) (lf 738671708923527188) (lf 286731)) (node (lf 122608365592731) (lf 9060335668) (lf 1044931877553274928) (lf 122608365592731)) (node (lf 17114325151) (lf 981902372551442476) (lf 17114325151) (lf 17114325151)) (node (lf 1876195) (lf 846758100450377748) (lf 1876195) (lf 1876195))) (node (node (lf 1006739467) (lf 3440955) (lf 6936768487716607623190) (lf 1006739467)) (node (lf 3825541159) (lf 119855693643854) (lf 1153043563685855302) (lf 3825541159)) (node (lf 14564270279) (lf 963872580610506804) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1044959920468590648) (lf 893027) (lf 893027))) (node (node (lf 3422740499) (lf 3211625) (lf 6789140497428692369440) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 139647037456496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 9150611983537613340730) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 6789140486433576091660) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 1026907585385365534) (lf 7231916400593078714404) (lf 14698111123)) (node (lf 3825639465) (lf 8486466131094915432478) (lf 3825639465) (lf 3825639465)) (node (lf 52233044189211) (lf 1117010363386036310) (lf 52233044189211) (lf 52233044189211)) (node (lf 141303956185273) (lf 7010483402019495477262) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597579) (lf 3326223) (lf 846758099980615700) (lf 1597579)) (node (lf 270353) (lf 136347495333895) (lf 8560181064089500958776) (lf 270353)) (node (lf 1441185969377509408) (lf 1144040757645852716) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8707908163813707907236) (lf 1022425977399590938) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1155085) (lf 3162439) (lf 1153024868766679062) (lf 1155085)) (node (lf 15637815465) (lf 981902375437156438) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 125351037091892) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1022424880303865918) (lf 1958091) (lf 1958091))) (node (node (lf 10268876947) (lf 3391859) (lf 7305703374689027883040) (lf 10268876947)) (node (lf 91882494582086001678942224) (lf 1116979577059901470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098997070428668052) (lf 963882477960216652) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007157) (lf 8191183108030599725068) (lf 2007157) (lf 2007157))) (node (node (lf 10805747853) (lf 112159112134700) (lf 1044925280483508260) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 9298194927933650157598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 9372081016405773746266) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 792711605917188110) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 319495) (lf 3408159) (lf 6493947550754970746902) (lf 319495)) (node (lf 55528357404707) (lf 102262098051079) (lf 882808887232200764) (lf 55528357404707)) (node (lf 13758931139) (lf 8043699246124900122670) (lf 13758931139) (lf 13758931139)) (node (lf 9076843046387410583718) (lf 140752723378208) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590043142) (lf 3359063) (lf 6051252716781923729434) (lf 81605370723245044590043142)) (node (lf 837765199679471754) (lf 1117012562409111559) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129756131049612) (lf 1144039658134208564) (lf 129756131049612) (lf 129756131049612)) (node (lf 8389501005) (lf 17181728860) (lf 8389501005) (lf 8389501005))) (node (node (lf 1253401) (lf 3391869) (lf 7231970441589584003104) (lf 1253401)) (node (lf 12550824083) (lf 86866653511710) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 1135019264605814860) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 1153049057351761932) (lf 8121147479) (lf 8121147479))) (node (node (lf 52229017165847) (lf 138547391594540) (lf 1153049059096592422) (lf 52229017165847)) (node (lf 1548349) (lf 1144009971319816236) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 138001326563388) (lf 52232909938719) (lf 52232909938719)) (node (lf 14093884496544902398014) (lf 882783598464761870) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1187975) (lf 3522861) (lf 720658409925640214) (lf 1187975)) (node (lf 56628003266595) (lf 1035940071326973957) (lf 1153040264614051902) (lf 56628003266595)) (node (lf 1035937878814244998) (lf 981880383795314734) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487591464) (lf 124805710577702) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 139277) (lf 3375457) (lf 828747000005984282) (lf 139277)) (node (lf 34637770711055) (lf 126451354222597) (lf 34637770711055) (lf 34637770711055)) (node (lf 925775) (lf 1026922976333381690) (lf 925775) (lf 925775)) (node (lf 8523735087) (lf 6051207673089068548108) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 9060614149) (lf 1153029267484344352) (lf 12416393365)) (node (lf 16577454265) (lf 918821190637289502) (lf 16577454265) (lf 16577454265)) (node (lf 9076798002144061472918) (lf 1135032458745249870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 7305586271203111387150) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86441664369572614550765582) (lf 1026916379263352839) (lf 1153024870511509552) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 1135009369000722476) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757470) (lf 1022401787338113038) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304359002361) (lf 1153006176934510612) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548899) (lf 3326217) (lf 7010555462912068419604) (lf 548899)) (node (lf 122608365592719) (lf 119852807651335) (lf 7010609525898806263864) (lf 122608365592719)) (node (lf 4228358193) (lf 1135024762163740716) (lf 4228358193) (lf 4228358193)) (node (lf 1876069) (lf 124804502618132) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3350935) (lf 8191147084731138834454) (lf 5033287691)) (node (lf 7046766629) (lf 125353386082382) (lf 140751984623704) (lf 7046766629)) (node (lf 15638143177) (lf 1135009369000722484) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 1022424880169648188) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 3391851) (lf 738678305993293856) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1144050653250650119) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1116994970223247418) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 8191093036038052151308) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 1116979577932939294) (lf 7231952429390097743908) (lf 102815008776339)) (node (lf 8120639529) (lf 8486484145493424947230) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357895706) (lf 8486529214475047567450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 720654011879129102) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 1153025968144105492) (lf 7158066364012550996100)) (node (lf 1335331) (lf 918836587491065914) (lf 999900278654992440) (lf 1335331)) (node (lf 5033730115) (lf 1135043453861691436) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 8560145016600784257046) (lf 9887797121270128132100)) (node (lf 3154485291) (lf 117656670568534) (lf 3154485291) (lf 3154485291)) (node (lf 5167996941) (lf 139646433083444) (lf 5167996941) (lf 5167996941)) (node (lf 2056395) (lf 1022439174357893188) (lf 2056395) (lf 2056395))) (node (node (lf 47830836387863) (lf 3539315) (lf 8560081971703559094304) (lf 47830836387863)) (node (lf 11879694480) (lf 7527055295275178770462) (lf 11879694480) (lf 11879694480)) (node (lf 52232775721031) (lf 9150566957436944203852) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 846753701934104588) (lf 8389566565) (lf 8389566565))) (node (node (lf 87971266199692) (lf 119852807585799) (lf 6789194543922755797030) (lf 87971266199692)) (node (lf 105016045559979) (lf 1144001175227334686) (lf 105016045559979) (lf 105016045559979)) (node (lf 6376087639) (lf 9371981942711529554020) (lf 6376087639) (lf 6376087639)) (node (lf 14020088513050138345532) (lf 7010591488410552565774) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1368199) (lf 3309861) (lf 8191048005539336503318) (lf 1368199)) (node (lf 55528894341157) (lf 1144016568860000314) (lf 1153030368875036732) (lf 55528894341157)) (node (lf 125907840344261) (lf 9371864819434403758126) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 1022418281489170468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 6420178585566483398790) (lf 3490135) (lf 7010483408616565243930) (lf 6420178585566483398790)) (node (lf 33538393350157) (lf 1035953265466703877) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214671) (lf 138546787516468) (lf 5302214671) (lf 5302214671)) (node (lf 16980484325) (lf 140753059471464) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 3506557) (lf 8560136014899087638560) (lf 5972893719)) (node (lf 31339638464533) (lf 1035914782559338526) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 981902372551442510) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 7231790287708884205582) (lf 17114800375) (lf 17114800375))) (node (node (lf 17044242358287) (lf 139647037456428) (lf 7969822198936891752496) (lf 17044242358287)) (node (lf 33539064504365) (lf 117653515960364) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 1022405085738827788) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358953183) (lf 8191327224318187470862) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1187973) (lf 3260721) (lf 6493992586751244533782) (lf 1187973)) (node (lf 10847144907794660253702) (lf 112159246647372) (lf 8560289153779092930622) (lf 10847144907794660253702)) (node (lf 1646665) (lf 8486529190285791756334) (lf 1646665) (lf 1646665)) (node (lf 128108608659625) (lf 1022420481317765168) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9731956877) (lf 3375461) (lf 1153024869035114522) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 1117019159478976517) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 925769) (lf 1135009369000886330) (lf 925769) (lf 925769)) (node (lf 17114718383) (lf 7231799293808627335180) (lf 17114718383) (lf 17114718383))) (node (node (lf 14564139161) (lf 86870478716958) (lf 972865486616985632) (lf 14564139161)) (node (lf 12819259543) (lf 9150503881753393463326) (lf 12819259543) (lf 12819259543)) (node (lf 8120901719) (lf 1144040757645852750) (lf 8120901719) (lf 8120901719)) (node (lf 13872496542763149099064) (lf 1153003977508569102) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014166282395) (lf 95665028186119) (lf 8191210149419573297200) (lf 105014166282395)) (node (lf 34638576082975) (lf 112157702848556) (lf 34638576082975) (lf 34638576082975)) (node (lf 778329) (lf 1022421578547707918) (lf 778329) (lf 778329)) (node (lf 17249059064) (lf 6789122476433113088020) (lf 17249059064) (lf 17249059064))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 8560081965106489327636) (lf 1335429)) (node (lf 8191210140627843104910) (lf 125351036878855) (lf 8560136028093227171896) (lf 8191210140627843104910)) (node (lf 4228259873) (lf 1117012562409111596) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076771388835266596) (lf 1022424877619511318) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3473729) (lf 7010591492808599076886) (lf 11476770955)) (node (lf 11342766245) (lf 8926396494) (lf 140752387293276) (lf 11342766245)) (node (lf 6107553867) (lf 1026932871938015284) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1022435875286089788) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 3285391) (lf 6936723457217891975200) (lf 12013756563)) (node (lf 62125695688749) (lf 86864908615710) (lf 62125695688749) (lf 62125695688749)) (node (lf 14161584277) (lf 963882476215320652) (lf 14161584277) (lf 14161584277)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868939) (lf 1144001175831429150) (lf 7010609514903689986084) (lf 120409073868939)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 9371972930014716657754) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 6493992582353198022670) (lf 1040507) (lf 1040507)))) (node (node (node (lf 565253) (lf 3211543) (lf 8560181044298291658772) (lf 565253)) (node (lf 12013838499) (lf 963872583764852794) (lf 1153043562746331192) (lf 12013838499)) (node (lf 14161600707) (lf 95665028235310) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022420480244023328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758505101) (lf 3457357) (lf 8191246163922941165590) (lf 13758505101)) (node (lf 3959808043) (lf 1144031962022789206) (lf 3959808043) (lf 3959808043)) (node (lf 6241755149) (lf 1026940568519524404) (lf 6241755149) (lf 6241755149)) (node (lf 1941613) (lf 124807858061382) (lf 1941613) (lf 1941613))) (node (node (lf 10256777027746147745798) (lf 3424633) (lf 7231952427191074488352) (lf 10256777027746147745798)) (node (lf 3959857203) (lf 8412499010814847860766) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 1026932872743518284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114405) (lf 1153025967607234572) (lf 16712114405) (lf 16712114405))) (node (node (lf 103364831641740) (lf 126450682658821) (lf 8560118003799113007142) (lf 103364831641740)) (node (lf 105015911276715) (lf 918829986595848236) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376054863) (lf 9298276031209849946212) (lf 6376054863) (lf 6376054863)) (node (lf 1153060609606975724) (lf 1153022669206519822) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 204805) (lf 3227943) (lf 6125039690877872898070) (lf 204805)) (node (lf 125905424130211) (lf 112155421147143) (lf 1044938474623041596) (lf 125905424130211)) (node (lf 47834058006599) (lf 95665028448302) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243881) (lf 1022425978070679588) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 783713206178758790) (lf 3359067) (lf 1153009475872096282) (lf 783713206178758790)) (node (lf 90673421184014633310388236) (lf 125351842578439) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6375989263) (lf 8043699252721969889338) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 1152999579327774732) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 3408255) (lf 855771896305139744) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 837756397344473118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1026940568519524430) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 5682272792713718054926) (lf 17114783975) (lf 17114783975))) (node (node (lf 52228882915343) (lf 918829990555516974) (lf 1153022671488221232) (lf 52228882915343)) (node (lf 8389107765) (lf 138546787024940) (lf 8389107765) (lf 8389107765)) (node (lf 140202699612375) (lf 1022424876948422668) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358756543) (lf 1153043559927758862) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253521) (lf 3391797) (lf 738672808435154966) (lf 1253521)) (node (lf 11745419427) (lf 1135019265344110668) (lf 999906875724759108) (lf 11745419427)) (node (lf 7047028807) (lf 1035923579323858990) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 140749300326448) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456909) (lf 3506533) (lf 1153025968546758682) (lf 11879456909)) (node (lf 97318524477583) (lf 1144040757645852677) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 963872582355566650) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 6493974566855176880140) (lf 974965) (lf 974965))) (node (node (lf 50031738707979) (lf 86866653331461) (lf 999887084515459104) (lf 50031738707979)) (node (lf 16577257623) (lf 981871586225799198) (lf 16577257623) (lf 16577257623)) (node (lf 12691900403601495359512) (lf 981902374027870294) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775325369) (lf 693632414114856974) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122606352326807) (lf 1135002772535476270) (lf 8560172052492199690288) (lf 122606352326807)) (node (lf 12819325103) (lf 117653516173356) (lf 12819325103) (lf 12819325103)) (node (lf 6241853473) (lf 1022439170734014478) (lf 6241853473) (lf 6241853473)) (node (lf 3227907) (lf 7305631310497920057364) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 6493992585651732906004) (lf 90119)) (node (lf 122606218076311) (lf 112155286732807) (lf 8191327243009885143088) (lf 122606218076311)) (node (lf 140200551866527) (lf 136347495546924) (lf 140200551866527) (lf 140200551866527)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875))) (node (node (lf 1646761) (lf 3309881) (lf 7305658333195195957270) (lf 1646761)) (node (lf 1384489) (lf 117656670355534) (lf 999907975236386886) (lf 1384489)) (node (lf 860233) (lf 9372080992216517935150) (lf 860233) (lf 860233)) (node (lf 1117020816129196200) (lf 972878681226281016) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1812111379) (lf 3457383) (lf 1153049058291286042) (lf 1812111379)) (node (lf 105015105904783) (lf 138547391594608) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761491) (lf 9150566947541339553850) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 8560009903114404757516) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 963857190736281630) (lf 6789194542823244169252) (lf 12550660251)) (node (lf 1107989974287171734) (lf 1134993975838097438) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16711884953) (lf 9150621006130030886998) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238713) (lf 6493974567954688507918) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597575) (lf 3244303) (lf 8560117993903508357140) (lf 1597575)) (node (lf 2214846481) (lf 8926396468) (lf 1153025970560024632) (lf 2214846481)) (node (lf 1441185969646010416) (lf 126451354222636) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307497435301) (lf 846761398985261082) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476885643) (lf 3227973) (lf 7231970436092025864214) (lf 11476885643)) (node (lf 12416524453) (lf 138547525812302) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 1144026463994478644) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1044938474623098940) (lf 1941675) (lf 1941675))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 6936768493214165762080) (lf 10182836929063844724740)) (node (lf 7583703085) (lf 981871586225520670) (lf 7583703085) (lf 7583703085)) (node (lf 134154915823812) (lf 1117004865827618892) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859763) (lf 7010591487311040937996) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 102258474057733) (lf 7231979450987862016036) (lf 10403094669)) (node (lf 32439015923739) (lf 9371972897029367824414) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 1135026961187209306) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 1153012773601722382) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3244315) (lf 1153043560330412052) (lf 1105927)) (node (lf 1351717) (lf 1026922976333217799) (lf 8191210156016643063868) (lf 1351717)) (node (lf 11953940561512599404548) (lf 9297996778346138517550) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805189808295) (lf 124805307924512) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81604190059559036492267526) (lf 3211601) (lf 8560289131788860375062) (lf 81604190059559036492267526)) (node (lf 11745452171) (lf 1035947770123173978) (lf 11745452171) (lf 11745452171)) (node (lf 129756131049668) (lf 1035953265466703924) (lf 129756131049668) (lf 129756131049668)) (node (lf 8389501029) (lf 140752723837016) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 3187075) (lf 8560118000500578123808) (lf 14429642899)) (node (lf 1466531) (lf 9371729702649489375262) (lf 1466531) (lf 1466531)) (node (lf 103367511432038389123694614) (lf 9150621000632472748108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 999876089399181324) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165851) (lf 9060614188) (lf 1153025969352065062) (lf 52229017165851)) (node (lf 9224227824150619963546) (lf 95665028186156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523603999) (lf 1135043453861691504) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 8191210130727875624974) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598041) (lf 3391789) (lf 7231844335302459260950) (lf 598041)) (node (lf 125355601207428) (lf 1026932874152804428) (lf 1153030369009254462) (lf 125355601207428)) (node (lf 98531217821732469624815622) (lf 963865985285799982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 846767996055027750) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 139279) (lf 3539291) (lf 8560081968405024210970) (lf 139279)) (node (lf 34637904994343) (lf 1135032458745249799) (lf 34637904994343) (lf 34637904994343)) (node (lf 647245) (lf 9371864826031473524794) (lf 647245) (lf 647245)) (node (lf 8523735143) (lf 8191020978444014092300) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 9060122629) (lf 882793494069411872) (lf 12416393367)) (node (lf 12416606359) (lf 9150422816960100646942) (lf 12416606359) (lf 12416606359)) (node (lf 8191327264458147414166) (lf 1035953265466703950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023639) (lf 6936651389728249266190) (lf 2023639) (lf 2023639))) (node (node (lf 52231030431759) (lf 981880385338818606) (lf 846773493143404592) (lf 52231030431759)) (node (lf 1564735) (lf 981886979388424236) (lf 1564735) (lf 1564735)) (node (lf 122610177982622) (lf 140752723214348) (lf 122610177982622) (lf 122610177982622)) (node (lf 9445881521099733975230) (lf 6936651393026784149524) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 8560027921910960783380) (lf 548875)) (node (lf 105014031999119) (lf 117656670355508) (lf 140749300269104) (lf 105014031999119)) (node (lf 140200551768223) (lf 1035945568885194796) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892579) (lf 1022420479438716948) (lf 1892579) (lf 1892579))) (node (node (lf 1812045835) (lf 3473723) (lf 7010555464011580047382) (lf 1812045835)) (node (lf 7046766631) (lf 119852807864327) (lf 1153049061244076102) (lf 7046766631)) (node (lf 15638012103) (lf 981886979388424244) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 855787289937690684) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3309929) (lf 6936714450018637217824) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 1135043454465704056) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 9298185936127558189114) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 7010501415318493364236) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 1035914784774340638) (lf 792723700545093668) (lf 12550627467)) (node (lf 3825639449) (lf 963857189192777758) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 1135024762163953750) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956054201) (lf 7231844330904412749838) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8560136008302017871892) (lf 1335443)) (node (lf 10805829785) (lf 138547391594548) (lf 972878680756518968) (lf 10805829785)) (node (lf 1441184869865881632) (lf 136347495825452) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9003056068993060733092) (lf 124804905271322) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887652990688889487364) (lf 3211591) (lf 7231979443291280621590) (lf 9887652990688889487364)) (node (lf 15637881001) (lf 1026938371710943318) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 7516831796) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 140754334236734) (lf 1958059) (lf 1958059))) (node (node (lf 1220755) (lf 3424627) (lf 7969786161343779700768) (lf 1220755)) (node (lf 97318457376912) (lf 1134993975837818910) (lf 97318457376912) (lf 97318457376912)) (node (lf 134154513055892) (lf 8412697194487219961932) (lf 134154513055892) (lf 134154513055892)) (node (lf 8389599349) (lf 8560117989505461846028) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684894357) (lf 8926117932) (lf 140748494962724) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 9371981904228622581790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369933) (lf 1035953266137808996) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 8191147080333092323342) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 581639) (lf 3490079) (lf 6789095455934860443670) (lf 581639)) (node (lf 29140078370853) (lf 102263641997370) (lf 8560172059089269456956) (lf 29140078370853)) (node (lf 125907840311491) (lf 918829989012013102) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 140754333990944) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044522893318) (lf 3408215) (lf 6493974574551758274586) (lf 81605370723245044522893318)) (node (lf 24741897609229) (lf 1135026961925505114) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 126451354222644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389500973) (lf 1044959923018727518) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910037) (lf 3416479) (lf 7969840204539308245024) (lf 1677910037)) (node (lf 33538661834789) (lf 963857187447668766) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804653084887) (lf 1144026463994773580) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 5903624714399380570126) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 138546786959367) (lf 6936804530807277813808) (lf 34636831121423)) (node (lf 4094124085) (lf 102258474123308) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451407) (lf 1022395190134030348) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544365527102) (lf 1153029266276384782) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1253511) (lf 3408175) (lf 8191075027137100775446) (lf 1253511)) (node (lf 10846892702916925472774) (lf 1035940073407561804) (lf 999903577189875774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 9150566940944269787182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1044959919260631078) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3288604689) (lf 3408225) (lf 8560117997202043240474) (lf 3288604689)) (node (lf 91276186993368266130636814) (lf 126452763590758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 647185) (lf 1035930175722340410) (lf 647185) (lf 647185)) (node (lf 7449731119) (lf 6493929530858903093260) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 86870344433694) (lf 8191246169420499304480) (lf 14563877013)) (node (lf 12416508055) (lf 8043699237328807100446) (lf 12416508055) (lf 12416508055)) (node (lf 9076798001593970114710) (lf 1144039658134208590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7969669057857863204878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86441664369572064459407374) (lf 1035923578652311557) (lf 7305766433879904206896) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1144016568389681196) (lf 4228243487) (lf 4228243487)) (node (lf 6376104025) (lf 1022405085873045518) (lf 6376104025) (lf 6376104025)) (node (lf 141304291885304) (lf 6051252713483388846100) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 7231916391796985692180) (lf 77978150488493595035746308)) (node (lf 7010483411371519295630) (lf 119855827861556) (lf 7969840217733447778360) (lf 7010483411371519295630)) (node (lf 4228358177) (lf 1144031961552699436) (lf 4228358177) (lf 4228358177)) (node (lf 57731139018789) (lf 1022401787874983958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885902347) (lf 3375425) (lf 8560081966206000955414) (lf 2885902347)) (node (lf 3825606697) (lf 126450682937349) (lf 1153043564893814872) (lf 3825606697)) (node (lf 1663051) (lf 1144016568389681204) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 891816086956720188) (lf 909355) (lf 909355))) (node (node (lf 10403111059) (lf 3441003) (lf 8560027928508030550048) (lf 10403111059)) (node (lf 1450033) (lf 1144052852743716988) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1135009369001164858) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 1153011673955860492) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776331) (lf 1116979578067157022) (lf 828752497564123172) (lf 102815008776331)) (node (lf 8120639513) (lf 981871587702292510) (lf 8120639513) (lf 8120639513)) (node (lf 104576584816600607743361050) (lf 1026940569324912730) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854497302812229816) (lf 8191075022739054264334) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 106501) (lf 3293461) (lf 882786896999645204) (lf 106501)) (node (lf 2617548835) (lf 918836587625283642) (lf 1044936275599786040) (lf 2617548835)) (node (lf 13356277955) (lf 1144052852273938476) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 1022413883174158368) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887797121270329483268) (lf 3195211) (lf 1153025968278323222) (lf 9887797121270329483268)) (node (lf 3020251171) (lf 117656804786262) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 1035945568885194804) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 1044959921273897028) (lf 2056363) (lf 2056363))) (node (node (lf 47830836371475) (lf 3252619) (lf 1153018272367902752) (lf 47830836371475)) (node (lf 97318457376912) (lf 783713201815928862) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 9298140910026889052236) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 1153024868095590412) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364831690900) (lf 119855827861548) (lf 8560081975002093977638) (lf 103364831690900)) (node (lf 105016045559963) (lf 9372062969021915398174) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087631) (lf 1117018059967430756) (lf 6376087631) (lf 6376087631)) (node (lf 114852565098911132447113276) (lf 828740402936217614) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1630343) (lf 3326245) (lf 8559982887014198624278) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 1144016568994218042) (lf 972880879779774524) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 963865983540903982) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498665) (lf 846766896543399972) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 711647915559436422) (lf 3178841) (lf 7231844337501482516506) (lf 711647915559436422)) (node (lf 33538124849165) (lf 1035953265466703879) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 139646433361972) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 5460875833932270125068) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 3539325) (lf 1153024869437767712) (lf 2214797333)) (node (lf 33538661720085) (lf 86868935213086) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 117655261069390) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 8191020979543525720078) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636696870935) (lf 95666437521454) (lf 828759094633889840) (lf 34636696870935)) (node (lf 68723570860085) (lf 119852807651372) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 846753702403866636) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304358953151) (lf 1153040261392826382) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1253509) (lf 3309873) (lf 6789140491931134230550) (lf 1253509)) (node (lf 10847144907794593103878) (lf 1117004866700378188) (lf 1153043563148984382) (lf 10847144907794593103878)) (node (lf 4899528773) (lf 1026916380069101614) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 1022424879364341808) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715087) (lf 3391845) (lf 7969849208440028119066) (lf 10805715087)) (node (lf 91277957943849737030778894) (lf 1135033558256893957) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 925713) (lf 1144016568389845050) (lf 925713) (lf 925713)) (node (lf 7584194609) (lf 675616916093714444) (lf 7584194609) (lf 7584194609))) (node (node (lf 1269787) (lf 837756396002066439) (lf 8191327234213792120864) (lf 1269787)) (node (lf 12013854871) (lf 9298077834343338311710) (lf 12013854871) (lf 12013854871)) (node (lf 5973401625) (lf 136347495825486) (lf 5973401625) (lf 5973401625)) (node (lf 141303956300009) (lf 5903651735997144842254) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 122606352326811) (lf 95666572230702) (lf 8560145030894435418160) (lf 122606352326811)) (node (lf 69823216705583) (lf 1117004865827602476) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376071201) (lf 1022424877082640398) (lf 6376071201) (lf 6376071201)) (node (lf 17249042680) (lf 6936696429023057936404) (lf 17249042680) (lf 17249042680))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1153018271562596372) (lf 1597573)) (node (lf 8191210140627843072142) (lf 126450682724357) (lf 1153024871048380472) (lf 8191210140627843072142)) (node (lf 4094107697) (lf 1135026961187029036) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132933) (lf 1022425977131155478) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 3522881) (lf 828744800982728726) (lf 13624254603)) (node (lf 11879653543) (lf 9060614222) (lf 140753058463836) (lf 11879653543)) (node (lf 5302214667) (lf 1035940071326974004) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 103360737542204) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 3375473) (lf 8191102054232423186464) (lf 14161240211)) (node (lf 3288719401) (lf 837756396002181150) (lf 3288719401) (lf 3288719401)) (node (lf 16443449541) (lf 981896874993238092) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 7231916387398939181068) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 95666437472300) (lf 7231970443788607258660) (lf 8043618172539877081226)) (node (lf 136351858360472) (lf 8486529181489698734110) (lf 136351858360472) (lf 136351858360472)) (node (lf 1126021967331868874) (lf 1035947768579670106) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007707) (lf 6789140487533087719438) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1155205) (lf 3227927) (lf 1153030366190682132) (lf 1155205)) (node (lf 11476983971) (lf 963872583899070522) (lf 1153049060304551992) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 7527109347266800336942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022421579755667488) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3490125) (lf 1153030366324899862) (lf 918813498284261508)) (node (lf 3959775267) (lf 1144031962157006934) (lf 3959775267) (lf 3959775267)) (node (lf 51132458639373) (lf 119854284357684) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 1022439174492110918) (lf 7584194661) (lf 7584194661))) (node (node (lf 10256777031044682629126) (lf 3449251) (lf 7305739403486046912544) (lf 10256777031044682629126)) (node (lf 3557187603) (lf 8486285987109820284958) (lf 3557187603) (lf 3557187603)) (node (lf 103366625961301253300994070) (lf 9150611993433217990732) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2040053) (lf 882782498953134092) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 126452763508780) (lf 1153022670817132582) (lf 1302559)) (node (lf 105015911276699) (lf 95662746484780) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604055) (lf 1117019159479058534) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131196) (lf 846754801445732366) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 204817) (lf 3260711) (lf 6493974572352735019030) (lf 204817)) (node (lf 92370051022980) (lf 112159246368844) (lf 140750105575484) (lf 92370051022980)) (node (lf 56630687883331) (lf 1116988373153202222) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642341) (lf 1022435873675477028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 3391835) (lf 6789194537325686030362) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 125353386180708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104534031) (lf 8412634134196832010298) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211047) (lf 5903624713299868942348) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 3441023) (lf 8191210140623480274976) (lf 5972959257)) (node (lf 93091568025196665124454420) (lf 7896044219945569435678) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 119854284357710) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 5903633721598635327502) (lf 17114783959) (lf 17114783959))) (node (node (lf 52231030431771) (lf 95666437734446) (lf 7010609521500759752752) (lf 52231030431771)) (node (lf 8389107757) (lf 139646432870444) (lf 8389107757) (lf 8389107757)) (node (lf 122610245099679) (lf 1022425976460066828) (lf 122610245099679) (lf 122610245099679)) (node (lf 140204310257855) (lf 1153049057485979662) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1384593) (lf 3424565) (lf 8560027923010472411158) (lf 1384593)) (node (lf 127005338427555) (lf 1144026463994478597) (lf 1044942872669552708) (lf 127005338427555)) (node (lf 598085) (lf 9150620984139798331438) (lf 598085) (lf 598085)) (node (lf 1117020816129425608) (lf 140752723509296) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879587985) (lf 3539301) (lf 882790195534528538) (lf 11879587985)) (node (lf 105015240155279) (lf 1144040758115811430) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151171) (lf 9150548933142830039098) (lf 5839151171) (lf 5839151171)) (node (lf 958563) (lf 6789122472035066576908) (lf 958563) (lf 958563))) (node (node (lf 10404224882845061103626) (lf 86870344712222) (lf 1044923081460252704) (lf 10404224882845061103626)) (node (lf 855785096216887446) (lf 1026907583170592798) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384969) (lf 9371927891819419615318) (lf 14564384969) (lf 14564384969)) (node (lf 141303956283625) (lf 8191048001141289992206) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 105014166282383) (lf 1135002772669693998) (lf 1153029268558086192) (lf 105014166282383)) (node (lf 12819325087) (lf 119852807864364) (lf 12819325087) (lf 12819325087)) (node (lf 761889) (lf 1044959917650018318) (lf 761889) (lf 761889)) (node (lf 3260675) (lf 720657310414012436) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 6789140490831622602772) (lf 548871)) (node (lf 105014032031887) (lf 112159246352436) (lf 1153040263674527792) (lf 105014032031887)) (node (lf 12819226783) (lf 138546787237932) (lf 12819226783) (lf 12819226783)) (node (lf 811075) (lf 1022407285298987028) (lf 811075) (lf 811075))) (node (node (lf 7379454317793767374980) (lf 3359035) (lf 747680007689912342) (lf 7379454317793767374980)) (node (lf 2751782949) (lf 117656804573262) (lf 1044943972181180486) (lf 2751782949)) (node (lf 7047159881) (lf 918836583665713204) (lf 7047159881) (lf 7047159881)) (node (lf 1117020815994978472) (lf 124806918537272) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5570207763) (lf 3506535) (lf 6125057710773940551712) (lf 5570207763)) (node (lf 131403384938639) (lf 138547525812336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794259) (lf 9371927876426256826426) (lf 1794259) (lf 1794259)) (node (lf 974899) (lf 1153009474932572172) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 981871589111578654) (lf 6936768495413189017636) (lf 14698143899)) (node (lf 1107989973884518550) (lf 1144001175227056158) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117012018962432152) (lf 9298194958719975735382) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 6789122473134578204686) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1204363) (lf 3260687) (lf 1153022669609173012) (lf 1204363)) (node (lf 270367) (lf 9060614196) (lf 882806688208945208) (lf 270367)) (node (lf 1441185969646010400) (lf 1117019159478976556) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003074085041039229124) (lf 1022420479841370138) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624369291) (lf 3293509) (lf 846759199492243478) (lf 13624369291)) (node (lf 15637749925) (lf 139646903238734) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 117653516173364) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 1044959920737026108) (lf 1958115) (lf 1958115))) (node (node (lf 1243022085866012676) (lf 3539313) (lf 7010555469509138186272) (lf 1243022085866012676)) (node (lf 7583703081) (lf 1035914782559272990) (lf 7583703081) (lf 7583703081)) (node (lf 118761350267028) (lf 1135019264605536332) (lf 118761350267028) (lf 118761350267028)) (node (lf 1728691) (lf 7231952416195958210572) (lf 1728691) (lf 1728691))) (node (node (lf 12684845205) (lf 102263507337260) (lf 8191210142822503530532) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 1035914783230836766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869901) (lf 1144034160576168026) (lf 6241869901) (lf 6241869901)) (node (lf 2056379) (lf 6936768483318561112078) (lf 2056379) (lf 2056379)))) (node (node (node (lf 122887) (lf 3277083) (lf 1153049057888632852) (lf 122887)) (node (lf 29139809902627) (lf 102262098051077) (lf 8560145037491505184828) (lf 29139809902627)) (node (lf 11953940561512800755716) (lf 9371783754641110941742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394310) (lf 1022439171941974048) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370651179753903570950) (lf 3244369) (lf 1153043560464629782) (lf 81605370651179753903570950)) (node (lf 12550758563) (lf 119855693824090) (lf 12550758563) (lf 12550758563)) (node (lf 112713499443340) (lf 125351842578484) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693645) (lf 124809468690524) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429708439) (lf 3219847) (lf 1153022670414479392) (lf 14429708439)) (node (lf 1466515) (lf 837756396002246686) (lf 1466515) (lf 1466515)) (node (lf 122610110882003) (lf 9371981929517390020684) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 140746884349964) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022421519) (lf 136348368306220) (lf 1153030367398641702) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 1116988373152940076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 1144050653250650224) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544902529118) (lf 8560145012202737745934) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598057) (lf 3440941) (lf 7305631311597431685142) (lf 598057)) (node (lf 1368103) (lf 1026932871938015239) (lf 972881979291402302) (lf 1368103)) (node (lf 127008023044291) (lf 9371909855430677545006) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807456308923179341512744) (lf 1022424878693253158) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 3342685) (lf 1153018271965249562) (lf 2214731789)) (node (lf 26941189316623) (lf 1144039658604183652) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583948877) (lf 963872580610670650) (lf 7583948877) (lf 7583948877)) (node (lf 7449927759) (lf 8559955859918876213260) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 9060335621) (lf 8191237162221244547104) (lf 14563877015)) (node (lf 12819308711) (lf 9297996769550045495326) (lf 12819308711) (lf 12819308711)) (node (lf 9076798002144061571222) (lf 125351842578510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7010438366023221690382) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550798358) (lf 1026916379263352837) (lf 8191201142220318539824) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 102262098051116) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 1022398488803180558) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099197104318) (lf 8559964871516177481748) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 286739) (lf 3260681) (lf 6789194534027151147028) (lf 286739)) (node (lf 122606218043535) (lf 117656804573236) (lf 1153043562209460272) (lf 122606218043535)) (node (lf 1144019321196232862) (lf 117655261069356) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859779) (lf 1022424877485293588) (lf 1859779) (lf 1859779))) (node (node (lf 5033271307) (lf 3506491) (lf 7231916392896497319958) (lf 5033271307)) (node (lf 3288670245) (lf 119855827861582) (lf 999917870841036888) (lf 3288670245)) (node (lf 14564270277) (lf 1026922976333217844) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1022421581634715708) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 3342697) (lf 7231862355198526914592) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 1135043454599921784) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 9371972912422530613306) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 86870344990750) (lf 8560081973902582349860) (lf 14698111115)) (node (lf 8120639541) (lf 9371909846634584522782) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961290) (lf 1144031961552912470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136904835801273) (lf 7305631307199385174030) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597587) (lf 3195157) (lf 1153024868632461332) (lf 1597587)) (node (lf 10805829777) (lf 138547525812276) (lf 8560262128882793775160) (lf 10805829777)) (node (lf 1597507) (lf 138546787516460) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 140754333941786) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887797105876965343236) (lf 3260743) (lf 855766398747000854) (lf 9887797105876965343236)) (node (lf 8560118009301034123428) (lf 1035945570965700694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 136347495546932) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787))) (node (node (lf 1253525) (lf 3473779) (lf 792721501521838112) (lf 1253525)) (node (lf 11879694504) (lf 1144001175226777630) (lf 11879694504) (lf 11879694504)) (node (lf 134154915709076) (lf 8486484170782192386124) (lf 134154915709076) (lf 134154915709076)) (node (lf 8121131109) (lf 1153022669072302092) (lf 8121131109) (lf 8121131109))) (node (node (lf 12684894349) (lf 9060335660) (lf 1153043561404153892) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 1116979577060458526) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567320846287716428) (lf 9150621013826612281444) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 14020088513050675347516) (lf 8560081961807954444302) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1171591) (lf 3195173) (lf 7010456384819777716246) (lf 1171591)) (node (lf 55528357437477) (lf 1116994971229945914) (lf 1153029269363392572) (lf 55528357437477)) (node (lf 15369543875) (lf 9150503890549486485550) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 3424599) (lf 6789122479731647971354) (lf 96216999387275)) (node (lf 33538393350181) (lf 1144034161046044762) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756131000460) (lf 1135033558256894004) (lf 129756131000460) (lf 129756131000460)) (node (lf 7315497005) (lf 140752723886174) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797335) (lf 3441021) (lf 846764697050382368) (lf 2214797335)) (node (lf 33538930286629) (lf 981871586225586206) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 9372062994310682837068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 6051198666989325418510) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165839) (lf 138547525812268) (lf 7010591507102250238000) (lf 52229017165839)) (node (lf 4094124077) (lf 112155286732844) (lf 4094124077) (lf 4094124077)) (node (lf 52232909873183) (lf 1022399588180606988) (lf 52232909873183) (lf 52232909873183)) (node (lf 115457101795695841518534718) (lf 891790797719519246) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384583) (lf 3457327) (lf 8560009908611962896406) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 1035940073541779532) (lf 1044939574134669374) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 9298140893534214635566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835916005) (lf 1022418282294476848) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 270353) (lf 3490145) (lf 7010609509406131847194) (lf 270353)) (node (lf 91277957943850287122169894) (lf 126451354222599) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583932489) (lf 102262098214970) (lf 7583932489) (lf 7583932489)) (node (lf 17114718439) (lf 6789077436038792790028) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 783713205641134110) (lf 8560181050895361425440) (lf 12416458905)) (node (lf 16577405079) (lf 8412634118803669221406) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 126451354222670) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 675618015605342222) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357615255) (lf 1035923580867362862) (lf 7969849220534656024624) (lf 88521357615255)) (node (lf 8523341871) (lf 112155421147180) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 846754801915494414) (lf 778333) (lf 778333)) (node (lf 141304291885304) (lf 6125039689778361270292) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 792714904452071444) (lf 1138821)) (node (lf 8191075032088930599054) (lf 125351036878853) (lf 846777891189915704) (lf 8191075032088930599054)) (node (lf 4228325425) (lf 1035947767908483116) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 1022405086409916438) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3408193) (lf 1153018271696814102) (lf 9597722763)) (node (lf 7046832169) (lf 126452763508814) (lf 1153049062452035672) (lf 7046832169)) (node (lf 5302231115) (lf 112155421147188) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 1022425979681292348) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 3457387) (lf 6494001599448057430048) (lf 12013723795)) (node (lf 26941189365801) (lf 1144052852877934716) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352197) (lf 1144016568390123578) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 6789194529629104635916) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1134993976442454046) (lf 8191183121224739258404) (lf 120409073901723)) (node (lf 11511308765289616048152) (lf 9150566932148176764958) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 9150612001129799385178) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9187586568371679461560) (lf 8560009904213916385294) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 172037) (lf 3326229) (lf 8560172037099036901396) (lf 172037)) (node (lf 11208532131) (lf 102263507501114) (lf 140749837140024) (lf 11208532131)) (node (lf 13624713411) (lf 981880382318608430) (lf 13624713411) (lf 13624713411)) (node (lf 65427854647335) (lf 1022418281220735008) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 9731940491) (lf 3375437) (lf 882787996511272982) (lf 9731940491)) (node (lf 3959791659) (lf 1135024762768031830) (lf 3959791659) (lf 3959791659)) (node (lf 6241755205) (lf 117655261069364) (lf 6241755205) (lf 6241755205)) (node (lf 1663147) (lf 140752723673156) (lf 1663147) (lf 1663147))) (node (node (lf 10256524826167014998022) (lf 3375481) (lf 6936804522011184791584) (lf 10256524826167014998022)) (node (lf 11879645328) (lf 7895990176750040891422) (lf 11879645328) (lf 11879645328)) (node (lf 48934106488855) (lf 9371927886321861476428) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 855760901188861964) (lf 7852564533) (lf 7852564533))) (node (node (lf 103364831690892) (lf 125351036813317) (lf 1153018272770555942) (lf 103364831690892)) (node (lf 103916399648939) (lf 95661001654316) (lf 103916399648939) (lf 103916399648939)) (node (lf 8523604059) (lf 1135032458745348196) (lf 8523604059) (lf 8523604059)) (node (lf 141304224719037) (lf 8191183109130111352846) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 204807) (lf 3162407) (lf 1153006177068728342) (lf 204807)) (node (lf 88255274378863047984037892) (lf 112155421147141) (lf 1153040264479834172) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 981880382318821422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1022420480512458788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783705509597364358) (lf 3277145) (lf 720660608948895770) (lf 783705509597364358)) (node (lf 90671650296583557193433100) (lf 1035953267681312868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449731143) (lf 1144052852273938484) (lf 7449731143) (lf 7449731143)) (node (lf 16980484301) (lf 5903597691702104670220) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 3359103) (lf 7305766425083811184672) (lf 3825410069)) (node (lf 93089501971846011145191444) (lf 1144001175226843166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 1117010363385823310) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 8559955861018387841038) (lf 16712130775) (lf 16712130775))) (node (node (lf 52228882915351) (lf 837765197262700590) (lf 8191183127821809025072) (lf 52228882915351)) (node (lf 68723570860077) (lf 126450682724396) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 1022420478901846028) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 999877188910809102) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384581) (lf 3326257) (lf 6936714444521079078934) (lf 1384581)) (node (lf 11745435815) (lf 1117004866834595916) (lf 1153049060707205182) (lf 11745435815)) (node (lf 598087) (lf 9150611976940543574062) (lf 598087) (lf 598087)) (node (lf 136904835915945) (lf 124806381666352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456911) (lf 3424613) (lf 855768597770256410) (lf 11879456911)) (node (lf 105015240155307) (lf 1135033558861054054) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396716463577138528272) (lf 8043744288718243676218) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584161841) (lf 6051252709085342334988) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738740763) (lf 837756401169678366) (lf 8560262115688654241824) (lf 50031738740763)) (node (lf 12819161239) (lf 9371864810638310735902) (lf 12819161239) (lf 12819161239)) (node (lf 8120901705) (lf 138546787516494) (lf 8120901705) (lf 8120901705)) (node (lf 141303956299993) (lf 6493947546356924235790) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88521357582479) (lf 1116988373152940039) (lf 1153025970023153712) (lf 88521357582479)) (node (lf 69823216705567) (lf 1135019264605519916) (lf 69823216705567) (lf 69823216705567)) (node (lf 778273) (lf 1022425976594284558) (lf 778273) (lf 778273)) (node (lf 3162371) (lf 7010483405318030360596) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 6936804515414115024916) (lf 1138823)) (node (lf 8191210140077751713934) (lf 126452763508788) (lf 855785090444673080) (lf 8191210140077751713934)) (node (lf 4094107681) (lf 1144034160575987756) (lf 4094107681) (lf 4094107681)) (node (lf 134705812644037) (lf 124804636835862) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10403045515) (lf 3547567) (lf 8191183113528157863958) (lf 10403045515)) (node (lf 12416524455) (lf 136348368306254) (lf 1153049062854688862) (lf 12416524455)) (node (lf 6107521091) (lf 112157702848564) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 124807186972732) (lf 1941731) (lf 1941731))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 8560036935707285307424) (lf 7748434236364146507923)) (node (lf 3288719377) (lf 918821190502809630) (lf 3288719377) (lf 3288719377)) (node (lf 14564237461) (lf 1026932871938031692) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 792710506405560332) (lf 2056419) (lf 2056419))) (node (node (lf 10805797013) (lf 95666571690028) (lf 846766896073637924) (lf 10805797013)) (node (lf 1531963) (lf 1026907583976079390) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 9150621008329054142554) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007675) (lf 8560027918612425900046) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1220741) (lf 3277079) (lf 999880487445692436) (lf 1220741)) (node (lf 12013854883) (lf 981886982408585274) (lf 7231979464182001549372) (lf 12013854883)) (node (lf 1613893) (lf 837765193437495342) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1022424878290599968) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1171471) (lf 3457359) (lf 8560262110191096102934) (lf 1171471)) (node (lf 3959775243) (lf 1026940570734198874) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 1117012562409111604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 1044959921408114758) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671562903) (lf 3473785) (lf 7969822190140798730272) (lf 10671562903)) (node (lf 3959840803) (lf 783713204097630238) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 9298185946023162839116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 8191237151226128269324) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454295) (lf 126452897726508) (lf 1153024869840420902) (lf 18144022454295)) (node (lf 105015911211163) (lf 963865983540641836) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054815) (lf 1135033558256975974) (lf 6376054815) (lf 6376054815)) (node (lf 1153060609606975676) (lf 8191201123528620867598) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 335889) (lf 3309863) (lf 6789122477532624715798) (lf 335889)) (node (lf 1026913085091496068) (lf 963882479369502796) (lf 1153043563014766652) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 1135002771931119662) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 124805576359972) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 3440987) (lf 6936768489915630878746) (lf 1140973581)) (node (lf 90673421238057828838834188) (lf 1117018060839911524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232104501263) (lf 918836586081779770) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 6051198665889813790732) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 3473791) (lf 8560145022098342395936) (lf 5973155865)) (node (lf 93091568025198314593222676) (lf 8043618172535514284062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609976533143) (lf 1117012562409111630) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 6051207674188580175886) (lf 2089207) (lf 2089207))) (node (node (lf 34636696838159) (lf 95666571952174) (lf 7231970450385677025328) (lf 34636696838159)) (node (lf 68723570810925) (lf 918836583665713196) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 124803965747212) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 5903633724897170210836) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1646737) (lf 3473717) (lf 6494001593950499291158) (lf 1646737)) (node (lf 15503515811) (lf 1144026464464650316) (lf 140750642446404) (lf 15503515811)) (node (lf 5973286981) (lf 1116988373153480750) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129425576) (lf 140754334122032) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 792721505079378060) (lf 3359079) (lf 140747823874074) (lf 792721505079378060)) (node (lf 131403519221903) (lf 136348368306288) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 9371909862027747311674) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 7010483400919983849484) (lf 958547) (lf 958547))) (node (node (lf 10404368998033136959498) (lf 86866653331463) (lf 140748226527264) (lf 10404368998033136959498)) (node (lf 1107989974287270054) (lf 1035914782559551518) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16711885015) (lf 8486529212276024311894) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283609) (lf 1153006176531857422) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 122606352326799) (lf 1144009971790233646) (lf 8560181059691454447664) (lf 122606352326799)) (node (lf 17114325179) (lf 125351037091884) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 140752723230734) (lf 729121) (lf 729121)) (node (lf 3293443) (lf 8191075026037589147668) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155659) (lf 3178761) (lf 6936714443421567451156) (lf 155659)) (node (lf 122606218076303) (lf 8926117940) (lf 999895880608481328) (lf 122606218076303)) (node (lf 17114325167) (lf 139646433083436) (lf 17114325167) (lf 17114325167)) (node (lf 811043) (lf 1022418280415428628) (lf 811043) (lf 811043))) (node (node (lf 1138699) (lf 3391803) (lf 6789194535126662774806) (lf 1138699)) (node (lf 3288670247) (lf 119852807864325) (lf 140750776664134) (lf 3288670247)) (node (lf 13490512069) (lf 102259816349748) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 1022439173552586808) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 3178857) (lf 6493992592248802672672) (lf 1812127763)) (node (lf 7010555477762724118670) (lf 139646903238768) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 1026922977138868282) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 6493992581253686394892) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 981871589245796382) (lf 7010555471708161441828) (lf 12550627475)) (node (lf 1515577) (lf 8043744273325080887326) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 9371981935014948159574) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 6936696425724523053070) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1335435) (lf 3293455) (lf 7010609506107596963860) (lf 1335435)) (node (lf 270361) (lf 136348368306228) (lf 8560172056890246201400) (lf 270361)) (node (lf 1441185969645944864) (lf 1135033558256893996) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229092) (lf 1022424877887946778) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 8191201127926667378710) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 139647037456462) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 119852807864372) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 140754334220348) (lf 2056431) (lf 2056431))) (node (node (lf 1243022086067363844) (lf 3359091) (lf 7231916398394055458848) (lf 1243022086067363844)) (node (lf 7583703057) (lf 86868935147550) (lf 7583703057) (lf 7583703057)) (node (lf 134154915823764) (lf 1144026463994495052) (lf 134154915823764) (lf 134154915823764)) (node (lf 9224480056518695862450) (lf 828739303424589836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12684845197) (lf 102263641554988) (lf 1153025969217847332) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 9150620975343705309214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 9372063002007264231514) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 7010555459613533536270) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3359007) (lf 5903651740395191353366) (lf 188423)) (node (lf 29140078338083) (lf 102263507779642) (lf 1153025970828460092) (lf 29140078338083)) (node (lf 13490495683) (lf 918829986730311726) (lf 13490495683) (lf 13490495683)) (node (lf 9076870068535266394278) (lf 1044959918857977888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723237347941498886) (lf 3342673) (lf 1153049058022850582) (lf 81605370723237347941498886)) (node (lf 12550758539) (lf 119855828041818) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 1135032458745249844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 127558583386204) (lf 7315693613) (lf 7315693613))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7010609512704666730528) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 918821190502875166) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1117004865827897420) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1153043559793541132) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121431) (lf 138546786959365) (lf 1153043561538371622) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 1135002771930857516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 1144052852273938544) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529086) (lf 1153025967741452302) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 79791760605869320014184452) (lf 3457325) (lf 7969714098252183502870) (lf 79791760605869320014184452)) (node (lf 56628003282983) (lf 1026932874287022156) (lf 8191327250706466537534) (lf 56628003282983)) (node (lf 963880284776317062) (lf 8412697177994545545262) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751456828358694338600) (lf 1022425978204897318) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473613) (lf 3318163) (lf 7010591495007622332442) (lf 3288473613)) (node (lf 34637904994319) (lf 1144039658738401380) (lf 34637904994319) (lf 34637904994319)) (node (lf 7583948873) (lf 981886979388588090) (lf 7583948873) (lf 7583948873)) (node (lf 8523735119) (lf 5903633720499123699724) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 126452897726469) (lf 8560172043696106668064) (lf 10805780629)) (node (lf 12819308695) (lf 9371783745845017919518) (lf 12819308695) (lf 12819308695)) (node (lf 9076770979996205891734) (lf 1117018059967332430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7231799294908138962958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86441664369572614550798350) (lf 1026916381478387758) (lf 8560136023695180660784) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 1116994970222805036) (lf 4228341791) (lf 4228341791)) (node (lf 139652943790238) (lf 1022399588314824718) (lf 139652943790238) (lf 139652943790238)) (node (lf 9408965512754617893054) (lf 1153003977911222292) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 6936768486617095995412) (lf 548883)) (node (lf 122608365592727) (lf 119855693643828) (lf 1153049059767681072) (lf 122608365592727)) (node (lf 4228358201) (lf 1117010363385823276) (lf 4228358201) (lf 4228358201)) (node (lf 1859747) (lf 1022425976996937748) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3522875) (lf 792716003963699222) (lf 1812062219)) (node (lf 3825541157) (lf 125353251864654) (lf 1044953867785830488) (lf 3825541157)) (node (lf 15638012101) (lf 102262098051124) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 882808887701962812) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3359083) (lf 7305649331493499338784) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 1144050653720461432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1035930176393625658) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 738667310877016076) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 86870479208478) (lf 1153018272636338212) (lf 14698373275)) (node (lf 66524279119897) (lf 8412697169198452523038) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 9372062999808240975958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360920) (lf 7969714093854136991758) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597603) (lf 3227925) (lf 8560145015501272629268) (lf 1597603)) (node (lf 88521290481808) (lf 139646903238708) (lf 1153040264211398712) (lf 88521290481808)) (node (lf 4765294659) (lf 139646433361964) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 8191210135125922136086) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 138546787237940) (lf 5167996997) (lf 5167996997)) (node (lf 1859755) (lf 124807723843652) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 3506547) (lf 8191147090228696973344) (lf 1237015)) (node (lf 97318457376912) (lf 6862972508620426952734) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 981896876469731404) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7010609501709550452748) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684796045) (lf 117656804573228) (lf 1153049058962374692) (lf 12684796045)) (node (lf 105016045559987) (lf 1134993975838375966) (lf 105016045559987) (lf 105016045559987)) (node (lf 1826911) (lf 9298194966416557129828) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1153018271159943182) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1237127) (lf 3260709) (lf 7231817313704694988822) (lf 1237127)) (node (lf 55528894308389) (lf 1135009369605242938) (lf 891816086486958140) (lf 55528894308389)) (node (lf 13758963909) (lf 9298077843139431333934) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243941) (lf 1022413883442593828) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96217938911371) (lf 3473751) (lf 6936696432321592819738) (lf 96217938911371)) (node (lf 26941055082509) (lf 1144034161180262490) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 136347495825460) (lf 6375989323) (lf 6375989323)) (node (lf 110016824881924623227781164) (lf 140754334498910) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3825410071) (lf 3473789) (lf 8191201133424225517600) (lf 3825410071)) (node (lf 33538930286613) (lf 1026907583170379806) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 9372081008709192351820) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 6493920524759159963662) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030448159) (lf 139646903238700) (lf 7231952435987167510576) (lf 52231030448159)) (node (lf 8389107771) (lf 5234917420) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451359) (lf 1022401787203895308) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358953199) (lf 1153030365788028942) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1646727) (lf 3211569) (lf 1153009475603660822) (lf 1646727)) (node (lf 10847144904496058220550) (lf 112159112429644) (lf 140750239793214) (lf 10847144904496058220550)) (node (lf 1035945575395639430) (lf 9371927869829187059758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659657) (lf 846773493613166640) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 401425) (lf 3514795) (lf 846761398515499034) (lf 401425)) (node (lf 91277957943850287122169870) (lf 126452897808486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 925773) (lf 1116994970222968890) (lf 925773) (lf 925773)) (node (lf 16040911023) (lf 7010438364923710062604) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563942553) (lf 86870344499230) (lf 1153030366995988512) (lf 14563942553)) (node (lf 12819259559) (lf 918821192918990878) (lf 12819259559) (lf 12819259559)) (node (lf 5973401673) (lf 1135033558256894030) (lf 5973401673) (lf 5973401673)) (node (lf 13872496543862660726840) (lf 8191029986742780477454) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357615247) (lf 95666438012974) (lf 855780692398161968) (lf 88521357615247)) (node (lf 8523341855) (lf 981896874993221676) (lf 8523341855) (lf 8523341855)) (node (lf 6376103969) (lf 1022420479036063758) (lf 6376103969) (lf 6376103969)) (node (lf 17249059068) (lf 6493974571253223391252) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8191147083631627206676) (lf 1204357)) (node (lf 8191210140627843104918) (lf 125353251864628) (lf 8191201146618365050936) (lf 8191210140627843104918)) (node (lf 4228325409) (lf 119854284357676) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280612) (lf 846759199962005526) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3440961) (lf 6936804516513626652694) (lf 10403029131)) (node (lf 7046897705) (lf 126452897726542) (lf 1044957166320730204) (lf 7046897705)) (node (lf 6107537483) (lf 981896874993221684) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 972880880249536572) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3260781) (lf 6789149504627947126816) (lf 14161207443)) (node (lf 3288719405) (lf 783713199668428830) (lf 3288719405) (lf 3288719405)) (node (lf 14564352149) (lf 9372062984415078187066) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 6936768482219049484300) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 1144001175697211422) (lf 8560118002699601379364) (lf 120409073868947)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 9298185953719744233562) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 1153009475066789902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 303109) (lf 3162391) (lf 8191246162823429537812) (lf 303109)) (node (lf 11476967587) (lf 102263641718842) (lf 8560289150480558047288) (lf 11476967587)) (node (lf 13624729795) (lf 1026916379263402030) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 846764697520144416) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758472331) (lf 3440973) (lf 8560172038198548529174) (lf 13758472331)) (node (lf 3020251147) (lf 1135024762902249558) (lf 3020251147) (lf 3020251147)) (node (lf 5167947789) (lf 1144031961552699444) (lf 5167947789) (lf 5167947789)) (node (lf 9224444023323630321834) (lf 1022435875957178438) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517438318590189256710) (lf 3408249) (lf 7010591498306157215776) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8043564129339985739806) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8486529206778466173004) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980582645) (lf 8191210129628363997196) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364428988556) (lf 125353251864620) (lf 828753597075750950) (lf 103364428988556)) (node (lf 103916399648923) (lf 837765192095219756) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087583) (lf 1144039658134306916) (lf 6376087583) (lf 6376087583)) (node (lf 141304224653501) (lf 8560117990604973473806) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 335879) (lf 3211559) (lf 6051252714582900473878) (lf 335879)) (node (lf 88255274414891845003001860) (lf 112159112151116) (lf 999902477678247996) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1035923578652573742) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1022424878559035428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 783713206245908614) (lf 3293529) (lf 8191075029336124031002) (lf 783713206245908614)) (node (lf 90673421238059478307651620) (lf 125353251962980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302181903) (lf 918836583800078394) (lf 5302181903) (lf 5302181903)) (node (lf 138554371768524) (lf 6493893502061884063756) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5972893717) (lf 3383707) (lf 7969849211738563002400) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 7527109338470707314718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 1144031961552699470) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 1153002877996924942) (lf 2040055) (lf 2040055))) (node (node (lf 34636696870927) (lf 918829990421299246) (lf 8560118009296671146032) (lf 34636696870927)) (node (lf 4094074925) (lf 7516618796) (lf 4094074925) (lf 4094074925)) (node (lf 69825364353055) (lf 1022421578413490188) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358887615) (lf 140747018567694) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646725) (lf 3375413) (lf 7010501420816051503126) (lf 1646725)) (node (lf 15503532199) (lf 1135019265209892940) (lf 8560181070686570725444) (lf 15503532199)) (node (lf 5973286983) (lf 9298185929530488422446) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 1044959919931719728) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3457381) (lf 8191210137324945391642) (lf 10805715085)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 8412679170193105797178) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 6125039685380314759180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738707987) (lf 918821194462494750) (lf 1153040262600785952) (lf 50031738707987)) (node (lf 16577454231) (lf 963857187447881758) (lf 16577454231) (lf 16577454231)) (node (lf 8120901657) (lf 139646433361998) (lf 8120901657) (lf 8120901657)) (node (lf 141303956299961) (lf 7010456380421731205134) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 105014166282391) (lf 1116988374160179246) (lf 882802290162434096) (lf 105014166282391)) (node (lf 69823216607263) (lf 1144026463994478636) (lf 69823216607263) (lf 69823216607263)) (node (lf 761945) (lf 124804099964942) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 7231844334202947633172) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 7010591491709087449108) (lf 1204359)) (node (lf 1318945) (lf 126452897726516) (lf 8191210153817619808312) (lf 1318945)) (node (lf 4094042145) (lf 125351842578476) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644005) (lf 1022405086678351898) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476787339) (lf 3178821) (lf 8560117995003019984918) (lf 11476787339)) (node (lf 15637749927) (lf 136348502523982) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 1117004865827602484) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 138001326506044) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 3441009) (lf 1153012774809681952) (lf 1220629)) (node (lf 7583703087) (lf 86866653446174) (lf 7583703087) (lf 7583703087)) (node (lf 16443449493) (lf 1035940071326990412) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 8560081960708442816524) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 3490021381) (lf 8560136017098110894116) (lf 10805797005)) (node (lf 34638710399003) (lf 9150611968144450551838) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331803290) (lf 9371981937213971415130) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072827) (lf 1153011674090078222) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1351813) (lf 3162395) (lf 1044916484390486036) (lf 1351813)) (node (lf 12013887651) (lf 1026922976333217797) (lf 7969849227131725791292) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 7896044228741662457902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 1022425977802244128) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 25840603750411) (lf 3490127) (lf 999881586957320214) (lf 25840603750411)) (node (lf 11745452195) (lf 1026940570868416602) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 1135026961187029044) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 124809066020952) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429659287) (lf 3506553) (lf 828750298540867616) (lf 14429659287)) (node (lf 3959840787) (lf 9150368773764572102686) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 9371972922318135263308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2072821) (lf 1153029266142167052) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454287) (lf 8926396460) (lf 7305766428382346068006) (lf 18144022454287)) (node (lf 9224227824150620029098) (lf 981880382318559276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604047) (lf 1144040757645934694) (lf 8523604047) (lf 8523604047)) (node (lf 1153060609606910140) (lf 1153024868229808142) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598033) (lf 3326247) (lf 6936696430122569564182) (lf 598033)) (node (lf 1026913085091496068) (lf 981896877879017548) (lf 1153049060572987452) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 8043744282121173909550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1044959919126413348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 3473755) (lf 7010555466210603302938) (lf 2214731791)) (node (lf 90673421238059478307602444) (lf 1117018059967332359) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 9150503897146556252218) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 6493920523659648335884) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 3506559) (lf 1153025968949411872) (lf 10268893333)) (node (lf 12819308723) (lf 8412553054010376405022) (lf 12819308723) (lf 12819308723)) (node (lf 135804116066455) (lf 1135026961187029070) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6493929531958414721038) (lf 16577781975) (lf 16577781975))) (node (node (lf 52228882882575) (lf 963865986829303854) (lf 7305757426680649449520) (lf 52228882882575)) (node (lf 16980091067) (lf 102259816349740) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579551) (lf 1022439170599796748) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106334) (lf 6493929535256949604372) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384601) (lf 3522869) (lf 6789149499130388987926) (lf 1384601)) (node (lf 15503581351) (lf 1144026463994478599) (lf 8191327255104513048646) (lf 15503581351)) (node (lf 7047028805) (lf 1135002771931398190) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 846777891659677752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 3408231) (lf 8560289133987883630618) (lf 1204243)) (node (lf 105015105904807) (lf 136347495825415) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586627) (lf 8412697184591615311930) (lf 6107586627) (lf 6107586627)) (node (lf 958515) (lf 7231844329804901122060) (lf 958515) (lf 958515))) (node (node (lf 10671579283) (lf 86870478929950) (lf 1153043561135718432) (lf 10671579283)) (node (lf 1107989974287270038) (lf 86868935426078) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564384921) (lf 1026938370301657174) (lf 14564384921) (lf 14564384921)) (node (lf 141303956283577) (lf 6051252710184853962766) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122608365609119) (lf 102263507337268) (lf 1153030368069730352) (lf 122608365609119)) (node (lf 105015911243935) (lf 126450682937388) (lf 105015911243935) (lf 105015911243935)) (node (lf 1585318752055656480) (lf 140754333843470) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3416479) (lf 8560009907512451268628) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p39008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164e3858592a5eb1e7c368873d0f751a2634487b3128e20144428927074a1a5438646898d121a3438683a5125624ec44452e98a161e8c2d184a908d14b9e4ab8884a59b1ffc4ac52a5a54a168a958d23d096e3cba956c6010e6a1b1c97352ab828a1592954c79f0f810ee661192cd1b7a0ee45d292a91b3606143cf8d6d0a0a168425284e31a8118963048624a55336fc61192cd1b7a4aa42da92ad0f3e0ee45d292b11a1e060c95583e325670f041e187150d461f02955c3b9174a060c6df92cd1b7a4aa42da92ad0f3e4aac40288612566495c92d924103fe0ffc0da87f118f202a439b831705621f0435c82daa5670f5c66552b19b7e0ee45d28c23259a36f495492b312b21ffc46d88870b6a4ab43cc8aed056a4ac41e683e324ae0e941d481ff0422083c385833f02f245347dd90a50b1a037c0a681350932031496ac83b1266208a958cdbf18460fa46df92cd1b7a4aa42da92ad24de4ac43f852c58ec61c9a959cc230b6a4ab43cf879925664ac46dd87450f920f8c96283cd1a1d4b161a092fea56716d4956879f0f324acc63c92fd11c2200444692c51a1e0d040c183ff07814b1615a83e925d14ab63cc83c907be343c66582b507d20ce41d28887111a1ffc400895911c21f243e5870325a94aa69668dbd0f3e4aac402893507722e946df87992552366c2da85a51a821b5439f87c107920f7c6878ccb056a0fa419c83a5110e1ffc4ac92aca5531e7c3cc818526064bd44ac87ff110e4aa43cf86a10d521cfc3e083c907be343c66582b5258a4b7a981c5050b394c0628292d38f4612942d052cd9b7e1e649558805128e4bdc66552ab9b7e23644aa92ab25a64b3297fc18307814b366df83b9174a36f497f87991ada1b9c3e587c507c61c0c98087ef07d20fb47678d0f18f20d04966530182e606146cd85a70b1d4bfe2d792f51b36169c97ecd6d25f31e6437384990f8a1c0c2c652f58b5e1e642ed8d811ada1d3497a52e98f320e9438287c925a716fc6b652ab910a36fc3cc92ab07920f7c6878ccb056a0fa496f52ab9b7e1e7c4aa890f07722e949698d9b030a4ba43e08713255616bc2ce52e9a5d23504366879f0f321a8435186d1255e36ac68786011ada0ad437384950d314aae3cc87371b761d1495552f58dce1f12974c79f0daa12943e087130b414b4e3cf8dbf25a63504972c6d525694b56348858ca5a716d44aa88d90f32169424b858d0e064aae95587c4877336fc96a8dbb25a60ee244dc961084e200e401889a87730ee49588dbca5c705d41d652e1a57223a2958c7370f3e1f0436a92b11a810ee62e187990772343c1fa92e1100a251c97289590ffe221c97486ff079e4b8a974c3cf25e94b861fa879912aa4ab21dcc5c30f324b8497c83b9128e20144aa87cb0dd20fe463c43b9a5f21e641dc92e8a5f71824229862ca5d31e6497e92e902e64bec37c86fd0f9225640c787ff1b36236c2c752fd8f4a0f1435a8c23256e169c9548d9aa5f71e640b992e90f561a1c34587cb12b2063c3ff8d9b11b616421dcc3bb0772332c39992fb07b21eba97dc7a50b4e16ac6cd8d41094a4aba97bc7330d964bda97cc79925d60b0463c8c230dd21b2c3e58955100a251c665873325ef0f743d652eb8f4a0d041df52e98b4e4ba2970c7a525d54b4e6df83ef079236fc2e192d30f3e1e8c3d28dbd1b36343c0ba92eca5a736fc3cc92e11a1e4bdc402894707be36f496985a70b56366c6a084a5031e4aa2969c3c925a61ec297bc95511b236fc9708d0f0b861e643e487cb06821c0c34886e918f20b041fc83c702e6165497452e3a5c60e9297ad2d30f594bce3cc92f2a5db1e649768805128e4b5c44387ff12b24bce3e487cb0df21a1c3d652d7874e1bfc96b52f192b24bbe4a58886a5db1e644428955074e1c143e452e18f324b8444387ff12b2170c972c79925594b861e48c2319960ad496fc33907494b5696a8dbd0f3e36fc96f8d0f25c24b94975c3e307ee31e41a082c1077d4b969728ccaa5d3063c6cd52e784a21862972cdbf0b861d143cc87c912aa20144498225071a10941eb8c22a5c34b541ef8dbca5bf36fc3a285c30f320fd43e48955100a224c96f83c9199608941c68424a5bf36fc2e187450f320fd43e489590ffe221c96f92e102e60ea4971c2b518454b8696a8dbd0eca4b843f890f0a5c31e7c0ba8d9b0e7e1f0435092a8a5bf0f2c66552d98f3e4b6296ec79f0eca4b6e39f92d98fe21ef296acdbf0e8a170c3cc872b25aa169c2d58d9b1a821e8c25285050b4205cc0c78d0f07ea1f244aa8959100a1ffc4a3888725ae0f5461152d787521a343d652d59b7e1d142e1879925aa251c402895507de1f2296ac72b1b7e1e643d592d38d96308a968c48f0d054b3e3cc88d911b620143ff894712b21eac34387c4a59b0b041e352cb8f3e1cfc36a87f10f714b2634c89591223252c48852c78e561b243d652c587c61e7c66583e91b7e1d7494f87e10bbe1fa46c08dbb258715c43a492c18e5e0e343b652bf8f3605d41d452bd862e1ba41f684230f8e4aee44992b992ae255295bc6cb07b61ec295ac73f0f814ace37483ed0f954ac62718d6ca55f168439283c4a55b1f2c955c6e71ad94aa628285a0a54f1684952c5110a2600c2951c60b0dde09fc32552a1886e11ba94fc75d0fcd19f603c807f066919ee33d80830cf9) (ReplayFast.packedGroup 6 0x1d449bb537d87de4df2a22c87d10cf248c433544380e601c41175441a5761092a1fc83f02f51ebe3cb87aea5bf0ae496f53258e761e42922c4f90b8e163a4aac7ad264a255291ed23d248922f649188bca47b184c91e543d8b8e1f129cfd39f11094df63cb937d0f5950d61289434a8770ce41ab543992c24deaa1bc35711ef23dc491887ca86b1cd430086c7062e0ac41eb861705ae50ce47a893b10c9509618b9424a86321b4445542f8902502aa16c2511ca950ae3098ed09cd70a14735540ba816019a059c067281602caa14d2e71125509e01e80410a55509615882eca8471414295542186820df2a0fc07100ea0caaa0ec57d0ac1506e49188f6a6f3169c2da9378a8331b8c31b480b9266202c03348c5918a019aa0bc8f512762532a0ac8d3106f250c41b54139206237a9fdc16d27f524a64a589290e194dae2d3936aa823135ca07c535150920364068066905b2514416540d80ce02aca05c815101150260808136a80b3b3c3d09405280f16c42d985b51aad50163d187a11aa335446bd85b91ac135462dd85bf1aa1500e02780510709500639a892b927624ac3864879929621e240fc943103d4cd63a78539266a18da40ac94510294ffe1078380a7fb05bc9fdc0fb01094fe61ec83cf19192afe40a894510712af655f8abd01094fde481887c901b2034090891910612316405893311892b9e5728ae701094fd695d8422a7e705c404253f1856a0f541d453ef829e057429e52b58f3e4ad29f6c3a927ce16529f5c50b0872119a296c38506fa044c0b181468a4b1494389852ca7d310e42198522a6ef1e843789376a7cf223c44e88e2a7cb1e843ac86ed0fc14cb63d1932ca7c71e7c99647cb8f3616d43e553e181f608ba9d5d3ab0fc1233649d88cc917f23bc45f53df913a223a481c92312054f7637580c127b70c5c17747cb87d21f2a4aac955110a1f1e3cc87c70e0a0e929ecd2e7128d4f5e37b831306114f5634f869b08124a7a2c9c79d07ce05d49e583a70d2e164a9e9c69f0d364a7a9e8c4f90b6216329e7c79d02ea16dc2c853cd81060cd29e5c3e7257d4f264a588eaa78f32b42748ccea673180c99c53c58e961b8c3e253c381ea034a9e0c6ad0e4216829dfc45d0c6d4ef632786f6a77719f49dcc2a707354ede1ed93b5862e109a9d9c48f01094d963d292a7078a4abc1a3834926c94ec63e192db87be1e9496d52e587be1e94972483f928620fa98fd31f00cd4a9e3d286b5058a0b1c95353af854a1a0a441c8e711054eb627c853c900b201443048d98dba23629d5c71b077d4ea636e87c4922b245434c53a78a0a166a9d2c75b0fbd4e8e3cb874d0f914d8e3d28725068e0d249b185a2a7431e942ce8725078d1ffe3ff8948a6870d049a1534b8f36125c364934aa73f20144a387aca6af4d8435b48ed88a6130a46cc79b11da23649ab539d83064dfa9cdc893084d236646c87c5100a1be44a387aaa733255c46c53578f3616442c7869126ad4e5e3cc87caa72b0f7c3d293938e7e1ef29c8c6e70f954ace3d292b2a71f1e5c36583db062e1ec49c6c427271725244a58894a71303047e148ed8f2e25544ac88050ffe251c46d93889003200447653898b22163c34586fd0f554e1e2818564a70b0b1c0c99358a707060c9acc3fb0f4a4d629c0c73f0a4d4cc63d2834126614dfe3d2834107f60f029bcc6cb26f21f12198c5070a1200c2196c33100f60cb22b4c763028a0e122b1c5690e32158a9bed34126f71e643a586e30f8d18ee301863aa6f34d043d8537788021f829bac4070fc14dce14f82990c4d4dc6305860f05014dbe96487c4921f2014487869891c3200447047c18f4a1f029b6c6c90b524dae2e5879926d21eac4a3880511b2255497c53698b96126437387990df21bf43e292cd0b194d9e4a588daa6cb12ac9b1c4a900614d8625384a300614b3696688daa6bf1b044aa880512364d7619186f6a6b7193c31c49019202256a9acc341078d4d5e38187c4a6ab18343078030a6a71d342e887c49173248c45c53519292252c48e534fa572246a9a6c5030acd1f061ef87c0a69725643ff88db12aa20144a385a90f561bf42c653498dba4d1e3cc87c6a6530d043d283fb05824ca29a2c6090e7a1b4431353438ec605141bf5341a64a255299fc7250ad5240649d8900a67b0ae4176533b85620c64176491192221a6299cc45d0c754cde0ba90d6a66b240c49188cea66703e4199533187f60efa997c50b0ec6176c0a2856a8f8b1e643e2532d8e7e1ee2995c1710735241e4548906a653060c1e3532791b24c964ab894690db248c436532390da248c4ae532180ce220498fc91910194c761a28727022e0dfa98dc43308d14c66020809b097e02ea12ec03f0532097298bc50b0b390446088810f0e4d4c563b18146a5471d8495145458a8a152c3935313a626448414b9130a6270a4c14a9142a62300f40b4808484bb08d412e43bd80a60ef2987c48308f6459a8b0c47508f645821dec43708cd08ee17f83bd04760b22950d2a108da121c261530d852a0a44883530b80a20a74042455b8346069c7f945558ab6155439353098dea4602983c60b0f421d64393484d928a2132982c16d045d4c0e07b80fb1e2922a64a188a8910f221c4a58848a5ff1e5c442888d100a20044a388e10b1e164437e868b0f654bf61f880c103cd)) (q (ReplayFast.packedGroup 6 0x19aa63c72d0c295316464893488a31b4c22886249167238445954a18da25282a61c09d01a1530639d85810f2552fe3ff8936a97b1cdca3e54bb8e5a19443b5490591ea237245fc49909f223fc4829367117e23442ca84df03a2150aa5cc539119a2372a5bc28b101552d616083bea9670ce41d354b184a24b7aa57c09d01b14fb636993eca95b4c9c3d954ab8a0a52a62298522a94f1fdc41054a5827220dc3fd54a38e821892a50c73d0c4923b636988eca93f02749e1549d813a034aa4dc6a10f71526637894978ea21f7aa4ac4a50b35524e36893e2a923169424b8916a91f1bc49d254798b4a51e2a46c22522f9522e2d594898d921eaa9f8c6d327e1521e36a93e2a90b4c9c3d754838daa1eeaa40c6d50f7d51fe2a48584a8fb1b543dc547b89f216a4a3cc4970b1951367cb81c71ee150e611285fea8331cdc3c85409855219fa9fdc4990b194fc63a093ed88a618929e8c0f301094efe36187b2a75715c43b4537985720eb29bac8cd0a714cee07a80d6a66b0ac448952f9886611aa974c91111fd4b8e09881330fea1fea96fc735289902ce01980b2a5af1e749f646898f2e1a2295ec60326694ade3cb93788a5b500c29652a58f464a92957c79725ad4a863cc92bca48b1d3c9df49578f424eaa4a5c0532541251602992e892871e94957493b8b964be249cc79d25c524ce3d1943892631e849ba492f8f3a4b7a496c0472811249e301941892470a9c9fd49218f32491248cc79d27e1245e3cd93d0922b1e5c95b48fd8dc24cea2adc19f0ab523ce07c833487531e741d446158c02185231bc6030c6d095601b825484af00dc12b4253806e094a221c039088510fe01c843e888300e422040af806602ba058c033016102ae01980aa815b00cc0564139808e04e209bc047026d04ee023813a826b011c09a4123806a048a061c0450185031e02280c6818b011406240cb808a032a064c045019109b6024826c84df0124137426b809209aa139c04904e5049e01a8126888b00e42224271809209c2092c0350249048601a812088c3012c23044638096118a22fc04b08bd1f263cc87c88c73180c31c48639296218a477c94b11e5203e4ab880e9193255c47e48ad92ae2322423c957108d1b3e48c86ce80272464009485b9232216a427c919109d206648c881890e32464438482592322092451c91911591fe649987f8913b24cc45148599266216241dc933107520be499882e90ff227443f4869913a21a2468c8ef11a122ee47788ba909723bc425491392462452486c923124123d649d893890f724ec43d48e5927623d2448c89111c9229e44888a69217224448648c79122231a458c8911161239e473890a90e7239c439485d91ce2172428c8e710a112864a284a08fef25143fb48a1928a2282420c94510811fd64a187f490ab250c42a470d92621c32459c92f0e192046496870c901f249c38646cf922e1b3a34cc9130d31128645984a080cf20440334809901e019a403c80900cd1fee403806680271fec00947fd8ffa004a3fcc7f900251fde3fb8012a8ef25843e6535b8db6180c9ad54758b9e0fd40ba83a70e161e641d486970e0a1a4c3e688db92b2252c46d8594a7231e649c843a58f3a0e921d6c79d07590e9e3ce83a687571e741d547ab8f2e1eaa3d9c7970f651ec63cb87b0a58f1e5c96347cd8f321f322c8c79b0b2116563cd85948b1b1e6c2c6458f8f36163a30bc6010c2d18663008618a8bf0134a2f544f8c1a513a9e1c04d27854fae02993eaa74b1e849d25315809e4c529c9c79f27254dce3049372a637014c98d53538dce4d4a98bc7a3262d08ee051823a85030144140446b80a611aa237c05308dd11a6029846888cf014c233446d80a611b23f1c7a10fc51f863d087e08fcb1e843f247df8f421f7a3f3c7a10fcd4a7e3d0929e8b3f1e8c2cf459d8f4616721e3c7a5078d168e3d185a28b371e8c2cd45a18f4616829d3c7a3274d1ef63cf87bc8483183c120443b8c1a10ea06ac04d01a9036602680d88c97182c3254147809e051a06bc04d01ad034602680d081a7013406940bb807602ea313c6090c4d18ae304862a8c93182c32446478c16191a322c60b0c89096e01f825a84c700fc131425f807e097a130c03f04c111560208454877f1e941df43c18f4a0f021e1c7a507850f163d283c4a5ef1e5c97b46298c1218a2316c6090c591efe3cf87be8f771e7c3dd47b98f3e1ee281bc03f206d4f063d193c0a6e301449b84f1385a20b3478947f58fea004aa39c0a10d6d51c67ed81bf22052f1ea38831f06462f1aa38cc7f062e30b2a37c46b0c1a10e4393546d8e4e0474a32546b8d5e0b1c16287270a1a143c0185469a2a6519e2fe9254a8cb1abc35680a726a94ffe9ff837ca8c7454c90d842123d151860dc81b3012e02eaa2fc0a101a5517602680510615516e363825105ad51661a083fb0ad1515e91c842122fd51567e382e523850e5e1cc8396a8a71d5439d94518afa1e4aa27c489091a10eaa1cc73b0a0a1c9a1cbc397010940de036802104bd3d4e7a984d7206d45568aa84d71f11435686a906903a23e429e4c73b0b021e3a447c88f113a50e29cfc797273d255695c88f092934f244a448858f2e2552402c8051109513630088f110ee185c1ab864d070e1e42a25c7310d861eb63cb87aca8930f6c1e789a4a88f) (q (ReplayFast.packedGroup 6 0x1024af885c12be216e459a56338eba10243f1563180f216123f2cc5f0fc9561603f9584abdf04d4006826a98bf24c419647e5824a44cc2f7920a824b523c3f29499024a036c07d80f701e613a42778c5f2bde17b4b0d95f198a616f459955ef9fb248347a3831f06460224af84c5f8fca1d443f1812501f603cc27784e901ee036c0dd81f118be44049068f4706463f6404795ef2b69317e3f287510fc607c4a479499024a03ec2f68c5f2c370c7c9054c5f89de13a462f9301188d04963f287510fbe1aa43f19499291e58c40b7822f037607c40fb81fb024a167c62f831f2c360ccc15382a92649049688090c51fb213a427984ef2b6a041c0478823104220bc40a8841015a05ec7a381ad0352497482183cb024958c6b1896328fcb1f94b1896348fcb58d4a47816f2c5201f4041822f0fca0cccb0d831f18be58de28281850b3958d6a47963302de58a403e8083092208bc94e87e506664832b19d2930bee4a62b18c5f10bda4a42b17c48b08d91f96378840b0fc958b634d86a9099158ae4538834ac5305bc2c2562782ae57cab12c75d0fc5317e62f85b10b72315262fcc5f0b66314ab10d2e72c3b224c212529d8dea4a72a47d61d06460c7ca479620ac47102458b562189d22eeab0fc78d0d055876a47832d2c374834b0cc5ed2415585e23c880aac2b020c199533f8d7a1ccc1ec87ac8ad31d8c0a2933f0ad1584e3b086ef04fe191ab08c42b0dee243444c4383851e00dc023814f263d0dee1c1871b06f5583e15584910f1a1a12b06c5850e761d4c393560b8a2a146c3935609805202eaae2c0f12b89581e090882f1045581608c8726ac07040409056018c421a12032c06300be019412988511066206c0918007015557de031805f00120034afb55ff80f619faafec36d06c61c9aafdc3730e4d57e6428881aabef02acafad589024157ce0818120abe357a4af7d5eb015d57b64968839105a0482af2c0892bc957ae40a8820abd3022406355b1ab62208aaf2c0c52bca2082af3c10702fa04dc41d8842abcb205405655e382fa578641f8812abbf025407880d28f8f4ae497387c6abbb225444992ef25721f1aaedc7230e2e0e02aecc79d2bae244c445895d0f8d575e38087092bab4d1cae9d2f107495746150825eab9f0a8c12f55cd8eae0df2ae5c0fb26094ece02093b2ab9332441e68bd8ab8f0f5c1e58be8ab8b025405d55c391ea1daaae0c7490ae216c429c55bf901e24d2aded4170c2956ee38283a4ab73041c09a55b782d20e6aadac08f018956ce07680e31f0556c641d8134ab5f08cc137466b9012239c33555ada25a17f490049278e964dec4808926ab570ae417752f9890e4be2ad4c8f512b5569e1198252ab4b0bec07a832aab470f6c1e783d91795221e1f882b925fa221c1d455a188ae150aacfc7a506824b12ac1c3412b054f469e8830cab3b03cc06b559b824620b441c559983a23e22694c4e31a51565e1a88efaab2b0d041bf559385224c7aac8c40105824ddc38d83c6ab1f0d041fe95672ad156361e083c30e361aac3f0558b86820ff41e05589903220c2ac3c33907960e9aac2c0790665560e1fc958185820f1a46ad31f11a95056a0a8578aaff1d143e455258802549246ac8d50af155f63a687c8aaf709fc1c2552d82ea54b2abcc6c90f6155de0898146aaeb1c0c348858ca71f0fac9c7557387d60ac4a9a5571a72e1f2434386f90f5555be0ba83e7255d55b615c93caaa5b0f3c1f3952caad733b42718cdcaad31d741fe87e0aacf1aac1e352af879e4abaab2c3410e4d558e2488684aac3094439a8616875b1a5c1d6552987ee54a2aafc7050f9955761e9892eaa531ba49cb4957aa52255c3dd49318eba1bc4498555b86860a022c8c591075555661288356aa831b24aa055578d861b2c60f55558de210043f35553993a138c655555189321bac26f554f876e1c9aaa6d15f07664362aa5c497279d5526399948aa8d751ac1e255278fc61f9438d9526aa7b1ccc365953caa8f1d443f15545812a00c2aa1c7530c9552b636494acaa831b2c5f8553f89062312a9ec3dd0f65164634b8590a66b1bac99a553b858e0f0aa9cc64d0c8d54de39987aeaa6b030437582eeaa67203c4a355319016208aa97c72b291554b697f83a6aa57193431349578d361a8c4ab55298e1e1c543f095278d560efaa92c6f10582255aa91c07d045d548634b8594aa3f140c293551da64e1642a8dd0bf0a6a4a0aa8cc4490a45545e3ad87e6aa2b175c1f79390aa2720b440355118d161eaa9b2c18f26c9543e0c792d2aa1b0f3415a83a8aa1723d444452e18f924b842ff4949929217fa462c8c509e954261c68358aa0f1b0c39887aaa5670f7c9595505813e0362a81c2c52a030b1c19854ff894a4e9aa7ec66d27d953ee9d386a1265953e63ac86ed0fbd53de36583db0f5953d6967858d0d161a443d593410f8953ce97887c8a9e30fbc3e454ef8ae217faa76d2b90b1a1a443e254eb8a0a148aa74d3410f59539e11c825aa9cb0ce41e994e0a9c710cc23354ab8a0a52ac9f68453092216140b5852aa9c31eb4a6fd3d9074d53760d58524a9b71bb43ac848909221912a6cc6ed0eb2192c322829f0d09535e21e94d58a06148a066c2c3019a0c32a69c4550a4553468b784d71f2d533e0899314a99b227422254cba6ce1632a64c43f114e) (ReplayFast.packedGroup 6 0x2b2b9ac8a111555cce1e583e5125d5cc639587acabf30fa415a87c6ab4f0bdc17e86b685bf040cb2140b1816257e4ad342d585aa1a3416f5601891e5802b97c61f04b95cb60b2854d028d094e119885d10a2094c18b826aae57012423c863110125ca642e826eae4f00dc0a88047090a564a2abc557022e051ab92c16f2a47548cb145723850a08cc12b572185560a8c313571f8a0615f439d8528ae3b052c08081d52bd95c6e04f82f701a9538e24394e2ae33023c0614e6d9cda39c42108e809cdb107420f8e6cae2f02749aa4e51809e0144aed4e079c16394474083531c0d5c5695c87c8ae270d3c0aa8122ae23052c735c1010269397e0a094649a87193c6a14e4d9c9a39ac72f570f86a6569ab86c83102415c2e04580aaae13182430795d0ae0f07f41884e0bae0e382c1a68e04ae0f0d3c1a88e549c9b0a441458e4cae0b201c4168126ae07025406a56e189125b82b80c91311160eaab7fc07b00f20e6ab7ec08101060e6ab7dc0dd263d5be641b8134ab9f182430795ceadef4b9c43b56f58c2638f2b79c04b008e386ab78c7d90fe15bbe72196ed8bee3902b75c5fd0bf63afab74c6090c1e5b9e152825eadcb16c427c858eadc7239c40456e18c1618342a4846aadbf1c5c391840906fd5b7603388a708895b6e4ac92ef074d5b66304860b00de01b433f565383ea0dfa744ce89084239daafdce431d0a108473a54c190aa1feaa0ace351c5e0d447014dff841a0c4256fc73d255128a60c6818900612866a14842693eb1b743a293468c8716ec67a464187361d94a0a81388ab3011c2ac8f708abf1a6c351830c8ab3012c0248fcf1f46156431f86410c8628642af878f2ca61e422afcdfd1bfe01247d1804b1f9e15643218a190c7e27d42af8fd306e609dcb0596d50c55157e0248fa306d63ee42ac83751f8e4f942af49f580923e8c1b58fb91bfa37fc0258fcf0ab2190c50c863f1fb609747cf89f51fa62b7c3b38a2906a23d5c28c95fa93eb01247d1825d1f3e37f46ff804b1f9e15643218a190c7e3f6c1b987272c16145c4fa4a1980963f3c0248fa30ab218fc7ed86431bfe37f438a874106d609747dc8f9f2db23f4cb05851f13eb3f2c4fa8f568ab301247d1804b1f9e013c6ff8dfd06f20dcc1b58fb9143215442ac94531fa61d0412e96db1f3e5b647ed4a199f7201247d1804b1f9e4be47e594c10e761d0412e8f9f2db63f6cb6c86131fa6286428f8b10adb70a7cb6d54c180963f3c97c8fb900923e8c6ff946f0106122424594c11fa65b5456fcfdb1f963e7c3158adeadb7122c34056d98e821cec56f87671f9628a42908b1186a23d5a56fc7670c262b7a4fac3510c2628622afc0491f46012c7e7863f04fe3f6c3b38b1107da27d22acc5590abe1c9ab6bd3152bf55b5611a825aab8313e4ae056d38e661cc461b56d184be09741528646ad9f0d1c16283bead9b18b41528624ad9713bc2748c46acdb1cb4b3644c781f2131ab64c7770efe1c9ab63c0f709915b1607994c2ad87013c026821cad8306549b196bf832a4a941e353638e4a4d8a952c6b5058a0b1c95256bd89f21652b5dc3fd253d523e155816d291d598eb318934ad730a8c13156b7904a2112a7ac74d09f253d2b5ac59511c2257c9a954ada8f616a4a5656b3a9d21f12b56c4f92d5953d62d394f4a48b180c92256b182c2051ab57c7250b2e4a9c1e356ad8b4e4c9e3d5932727f55aaea7b935126b95aa63ae9564ad4f17643f356a58e6e5a8e3f4947c919323244a353638b4612ac9b156a18a161582a1ec74d28795a7e3ff87acad3b1d5cab2569b8cb61da2ab2c7a52ac94bee3a092faace31b1c1c682512ce15a6632786db26b921be14a80e701560ca440a886ead2f59ac3b446378ed2531431b54398b6e50e2b4ad3470d260e92b49c76b2d2323d448f568f86460b5aa1dc38d28754d76360935cad1b244c408568bab524d1a47cc38d067224a449b876a917722ec47c5689854a098ab43c6dd07d25762b42c3e9056a5752b41c66d0f295a062d393fb2cff23844a887b0acfb50a4211567b8646108ab3cc2b50749540639296452a020f12b3bc4a509521152b33d66712b923be477891caceb570c4ad56738cb659c630b966b0ed54fb622993ed0a4a14ac248966f8a061612b36c65b0c2959ae4778936924b21a449256698c9e1852b33c90d0ded599638c8794acc74ae43e256618e660f4c3d6565f831e4c02b2ec4530a55596e28592d2acb310240a3565783a25792b2ac2e904d5594e3c6877906d6191ab28c117022a1c9ab27c00f000e135c062845f105322c4414564d857e09ecb25c6ef0611592606887faac8f05942a88146aa87040409144cd8cfe550c34244c5899a1a842625645868e0b141e2564388e610bc090962b087d590642888a4ac7f18c4136563d804e02eab1dc0030159034641b8855026a09ac0dd82e101a1588e01980e90ff5587e0728033008e040440654998d461ad4264548f8f120e6aa2bc4912c3d1f9637687e6824b04943f2917f044a515c906831f0646106493989312c45515ea2b808300fa24c41995457824a1f948bf948f29f2515c2fe92932c6a161494e807f00f20cd49065457824a1f94a4c917f0bfa4a4ca2b832d241958e621f88a71039515e94e878d28ad58d634195f180fe16123f2d48f0fca0c7c498875d0fc6)))) (q (q (ReplayFast.packedGroup 6 0xcd2c36c323062e3202abdc7612af561ae027804d04354e869d086b50b3d61a618f8bc8b0cf0c249e18310b0b31a0c31356cdae926162312d6cd0d061892c32d8510106123cc325373a6e60a02c32c25b0c4d618e0c183c2b0c34bac355929ea98b1d1c36d86550c7253143b5585f8d820b6ac2ec4c5099201049b0585ba6e6616631392d10c595a46b488768b0af03d419a5855ad761aac9c15853a54a4d8c1e358518c5a5b3412d584f920618ea9d1c3ef0baa4e8ac26c2c107fe0f1ac25c3ef0b9e1f22c24c3ef0b9e4e5aa65d43d09f2171ca658958b08f4d74487891ab08b0aac2458684b087469c1698f38b083506c4868617059a1bdac1fc163028d60f613f87612c260df432683870ed560ee32686f6b0730c7cb3358378216051ac1ac2bf04f209029f5d6132546122c9f583bd0b4160ce36187310c2d5f1637097c4b0631444514859d0b3e144cc17c4ab0061144628884a90b35547624b85a92a3a541ac16c65b305759d44fa57018f3a5c02c14c2ab0d09599e36e86bb13ea196cb33582787960944c0296f7287560961e586bb30422014c02582387ae0c5c158945aaad355a43559800b043094415a968ea7af1bbcb09827f0c9a4f5abfdc9470d265feac0fc5cf02ea4e5c3e486930d221c0c96b581da546584cc0dc48b08cd4ef618f93bcb0330d041e258178dd20c7c44d9396ad275a4c37b581587ba0ac418c92f73027516c4348952a9d353a49a35811acc24f64aae580586720f44b3c52e3808e4b8aa35c7a528d552a63a094a8afff1e64c024253851e094ab06d6e12c195d4e239975281630a14058572b85165caab40c5b32d0159c639a9670a7db1d049f648bf8b9a22faa37c05328dd5f1e1e597feaf8b1af4be3579583a25f12afcc3cd2bf109c61458270af27038cbc9527f8e8a49fab7cc1072df15d760719794acaf0394bae46438b6a190ab27c0dd2cad58d6071964eac3f0534b0f54578556515aaebc4912c691a3e34795d6a9571d04a5557f58eb65fd2bedc1552fb55f4e24897d2af2f038cbcb574781c65d1a057c0e3015d5c3e142970eb01f054c09055e581ba5792b1fc28b2c7d52ee3a394baafef1d64bfb580d81f25fcabefc48b2fbd57de15295f6ac030a94b00566d8d7659b2922c6e5248957a606e95e8ab6703bcad955418d7a5502a7ec73929f9555e35e9556925b052c496580b854e23ca2acc0450ab15c0e07897028fcb1d643f258098daa4ad298dc4872635601e33687f0b00b180c964937ab0070f2c18f97fe9f6b07140e48fb4b0030ff4975543b8e5e50eabffc3e52cfa5ccabfec22d04560212bfdd2e707495fe6252859e8d0f1a1c34695d4afef177c3f257f58dda1f942ae864aa7e70a9c9f95609ac121152bf9c2a106695fc6150825aafdf0aa434257ed8e8218aabe7c3cb2f9d5fae28c85210e4d5fa60838138afcf0804a4e57e58ebe1922bf1c04702a2202a12ac28b0c2608cc12a57e18e72189ab8dc0f501aa5c6ca39430585860c14a3957df8c7e11a2beec207293957de310825e800b00e444e880b000a10fa032d5f700c95f6e1a88126afb3536433d57d7837e5c62beac02308a95f4e3c38684814b029405186b6afa3026c05d57cf86725cccb7b8358af9b1bc420587e0af970f641c6944b297e52eabe4c18b030e4d52be3c31f0ded5f16ba281072b6158c640f8837018a001c09a430f80fa58c2183c30f0d560c1a177c6e105dd5f0e37886ed18ad5f06336961295bf1b4456f57bf92c24e5abdec59f0b42142c2f454b5868252d2b34c6bb2cd15eee28585d90b355ee638a837ead7f1c94b5796bea4ff1cacb594fd19fa2135c93f57b78d361f9a95ec45d0c9e4af2bdac5a103e6166abd9c25123095ec62ee87e29cd70404735576788f610bc2699766af5f052cb0157ad8aba051abd5c8152ef95ea603f807b045d5816b7186668237046cb0257a789725e8e04497a2af4b19ec97dc6d325f509c61748270af47037405657a1868a0472bcfc23304d55e7601c847b263d5e6e2178473087d5e662448084af2f023cba356f9806603b40a681bd008e5be43fd57958972595abc9c1d72e8d5e460fe95de84e318c4138578f8efa1dd4b28578d90460312b06c48902de1524b065639896e58e4bc0578b89225e2ab06d60d08d55e2e0b7973aaf1305c4bb0578789221612bc2c16f2f0957b6080814b0a5e57b2bc2c0f32f0707f4117578181d212dc056577f89725df604580acaef714142d0577982de03cc117577782de08ba735c14b1cd555de0f69576aeeb17b48f2577383e608babb8c08901ba0312bb7c5fb23c55db6b288146aed70dc41bb87269cd7048441588371cd55da62448466aecf14dc22f436986d25d961af8726aebb2054450975caec714142ce49979332265c042576185560e6abafc5170a3e57f2baec4bb087e002c05656178096585abadc015003a0212b9fc2032e7d003e0078007097658e40565759897602b2babc07900fa59babaad6512e5910d621a8454aea7012c21794c8aea30aac340574f82a657ca04dc09901361adab9fc54d2e7d5d3607680e31f095d2e17480c2ae930a64b6a574789ae0312ba2c1d12b69203601a880cae8700d40ab848110195d0610294c2815f022425b80aeae7f0594abb573d8a0615aab9dc03b01ee0212b9cd5e702fa016cb9bc8451032) (q (ReplayFast.packedGroup 6 0x11c29f59b38da263b29c4c5c1271166c640283a4b35f1a8495459ad8fe2524acd5c6012b7e5a6acd4c2b90749537e1e794df0f5d4b6639f92d8b34f4e9ccd2c6a12569668e1e58356b34310cc22a43ada5de4d9c1d6570783fe5c1accfd2350bf64512ccec4e91a91666e2d385ab17dd0eb61d68594b3331b1c662569b8e5a5a6accbc8f50d29665627484ef1a39664e2778c94b3231234295581f887a14aaa3ad47525e2607acc7c5b528f1663629795e6b3171b9c65559898dce172c3e6549b8b3a167c389949ab30f1b743738b7eb30b02dc0c081b4b30702dc25384c8b3031acc186555181825542a74c68729d165fe973892eb2fb0e949ec87b2b2f721ec1ab47ab8d7a1eaa16cc6bf063212c416c41978692065c1e05979809e0134109596d8ca21b1ccb65977853e0c1ac27d84f119d65d61ee94e8ad2f196cb4b966c92af0f7c4ab597387be618a966c7452751248649092cd287965c6305867b1da165be35d83192ac250cea19945ab2db0944ab0996b91ee0d6a1fbc3f7268d65a636a92a8b2cf16bc10c55d587e61ba415c95d4b2cb142cacf5963817a0c42cb0d2e711e15eeeb5386a92f75632e24c98cab2bf1d74caec5e30fc54dd69ba895ab2b709e41be582f8a2260bc2cd5695a5724b9cb4a595984f2619ac56c603315918ee371863ab2af1294bdd5533867254ccb3059558eba6502ca9c6bb122561960d981b9012e066ac2cc25b30ca6162c08c3f1302165463b1850b028a176c2b2594f8bb22d92ca6c2390e4d62ae1a198aab2970614ca252ed87d24bb2c86d7bb0d526432ca4c75b0e4d651eafc8860b28b176c98b5943871a1d14950593d8d9a64f2c6dd2ef31b62442ca0c7f30fc564fea20937a8b47142c2ec85a2b27b1b9c24a95d8b2774aa435097bab2730d0cc2859378bba2d92c9ac38d2cf964ce37896a6b2634b9cc0256a78eb65a9ac1bc15f306d64be1f69928aae70c5cab9592d8d926042386c7990e1964ae1ef939cae2b5c5449a59298dd24d1ac1ec4053079649e0c79582a5430f5c95059258d8e1862c91c715066e4aa41e483a48d2b222434a470d8d1e1c3449593df0d2b256cb4a468f8d2a1a3ac90c6c72d19647e10d8217013a0352286c5650ac61434234591da2fa646e91a842124150cae14d832a833306640cb9354b2330c8cb3e59178bba640ab0ac07d2c2964563ae84092f61644e2ef87e2b223060c2f1590f831e4a9ac86c5d92749642e204875d0fc1620e2ee8403032a620ac84c3e70749641e2ee81852ff164167e090ad038a4562c81c409253d640620485df253d63fe10987d9042962e6080814b317161f6c3e842ab1fb2e743288ba4b1f7307c3288c22b1f30c5cbe358f7884654e444c58f587be52d2908c38d242119163768644b1e70c7cc3d58f187ca0f2c1c696212e6563a63ad86f131d15a4636d86550e8e5a42c77c6d10c59600e1c69802b1d3177cc7458ed808200fc316521187ae48422b0c75b0ac163ae37898e988161f9ac73c3e707ca2d0ac72c4a50991628636594f7062e0ac4c50894e8a1f180c37284991225050e0a1850f0239638e43f8952b1c31c5c1a083fb26b2064ca01819126a9637e97398dab1bb10149eb58db8d2a1c241d2481b872a206c05658d9b166474ac6bc03b007a06c2b32c7132cc96356241880a9037220c40d58d385820f0e1ff83c2b1a3012402282f0b19f1c5438d8794b19b2d9463458cb8dd6244a990d321072962deada8159316d63263269612b18f0144029864a90b709ac42d883cb18b0c7c37098b12b5606fc21358878db6621ac61cb27062e2cf2c60cc39062e2f5ac5fcc17062e31a2c59d8b323dd62f61f5967ba9ee4e2cb3d58bb882a10848ac58b9ab3604d2b5dc6550e8e1daa314c6d30c51559e1a083fd2ace5aeab3dc3db2cf561861fe9860b16f120ca98589b8c06626a3fec85d0ff960d61a19834a7cf4f9cac358b5880a55eac59c417225962c61f282b9075162be2858726b15b1b94487444b805e112cc2858ab868a00c2b48d69126b962a63b08648a8770f2ca1d5845ac26611495158a7883610848a84f25896a3c92c52c08100fe1a12c51c0f930dd628643382daa4231b04128865b2422185c3829436acfb0f34b3e9804b13f0a74183589d87ca476aa9cc6e110da243447e953926b9626e3a7892ab13321b448682ed0dee54e61329538b12f222c973886d11260bb42118265070e0df2c4ac6ed0eb2191a45fc45d117e4912c49c323084d310e3f2867a96cb1bc4203929e9683310c5b283e516816246016819ab11f046c0cd588d96ca0f345954c4387ce0fac621588b896e3c9ac44c0f90175453e89790cb03aa416a853cf8720be077c8a74fbd9f2241a40ef91789ec710747de90a7039a3d8a7dec1c9038a3ef284ecfb5228241740ef8f849f6b3ed484e81cd1ec1621e32a86f6a6c7436c8ea858923a54a969529363078962161eb838d2395370632d8dc0b1070f1c35586b50fce1c642d15881897e130435b558188025602b39c7550ac9484635d9672a26f48448e6841f226d61fe34d86a9098561f64018940b0f71b8437b58798ea6191a7ddcfbb229a071485254b587f252d2c36cbb3071a2d52c34d86d30d230bab02c4832c0961de0298465006161d619197b387ae5ecac39c6a90b4561c635d864f2d3223bcab0586f8552) (ReplayFast.packedGroup 6 0x3e9c7800f1a2243d61ef92b50d466002007d38f0e7e30ac15a83cd001e31f419683e5062e333cb99880531f24b9c6d9838711261b44213875d043e08945d6840931b235cc2d286eb1a8e625c2299938801f4e3c0078db30da22b7c30486f10e7e0e743cf85870eba101ca968bad311e05d411283e721ea43442d281ab1a8e4fb4229816f0a4954b65b2875d0bbe54b42d28d4708964bec229981d2e92614431283432dfa4ffaa96cb651ae6177c6c49a6d11be240c57f8d4708964fc4c0e864d248a36ea57fc4e31ae51a6695193e93039003e615952d199e1b1c30083cd056a1e6c57f83390e6a003c9e59805175a2d942ef8d891ae613e424c9a6b10ca1a64a2d86e5082a36ecc649436b4d71cd4472989b2ac263246dd400f84a21cd419c86c7079a0ad44458889111a506c433887b11c2558430c9a3305ba668c1ad829708fe0e2c40681030a02003c2c74805ae662014c11553d8796333a9c7d38f2a5b16cc6b9538f9856333c6e185a707ba54f44a393990fe669aca969a6f175a4e3c1785a6fb4da100cb12552d9b861fcc2d38d1107c254b492e9a6d175969ae6e29a6b34d20fa468858cb8f365a0438398cab4d73714d33934134d569b62ef8d8927f635ca178c93118f90bae178869305d55ffe37182b50d9a5ffacbac6cb32e952262d49488b4d769ac3d85735ae6a118a7e1c1bf1f8569ae3658c2ab4d369a41f68c7cb4d30fbc9948bacb4cf4e446b95a6590f61a52d31c6ff0f594ce63a79338b2a71d2c3e658dfa7821e8c2ce85a1095212ac2f498ab0eba1c9aa9ac60132a550c615c953528624afa9cfc0b709951c263ce87ad129e251cc6f9a1a8df74e7c1d546898e0e1bec38087090d11698630586090d01697ea0d9560aba70ad41ea83e9110b2214d2f86ff2ba5697e9a386f9110969769f28280b4b71af43d65a5991c2257c47193df344910de3258647086e606ad2bc6d10fe567f63a086090eba1e8435182c306621c9ccfe9850b4ab0d1c16283c6b4a71a8c95a5a51a15207147df5a4f889a14aa99cc6e5267154ae3db952b0ded3c3e1288f0eb49b0a7c1bd5a4b812e00c2c57c7a3315d69261e683a4b48f1c2c38186fd079e5fee1f4868729d25fec3d65a4586462c5a833c5ef084d3e3e7c781dd20cd690e1068306aa5b05d4a965873b0e61f9ad20c4f902ea165248cc3d512324f64a2553b787e217041128848a5fb1c2c2ca484982ea126497e884926ce4bbc2ca870b26f118de3a4845d0dca18da9c5d4f727164edad1fd15922fa1f648bc5a3d928e512a9d5c749275568ee1e494b4b45f1804d175a398d6a130a263d1fb0c26463a1dec07d077a131a195c0f505f20caa6b0c5c11ac168de1e783a8b2a3193422b8644928b65449978489128918de3288636b46b16fc67343f78dd20fdad19c2dd01ce0b5ac19c28f30650b6e07780e905b568c61e78ce6b07b1ca438a983ca9db4e64a765a2f8d8e4cd2d16c2650a594d7e36e935eb4571d1496695a92d3568a693581cb1fa953c63a294f0b44f4ae4d12c3e92b75688e37483ed272d68862e19528b43f4d049cb42cb8d2e0b2ad0ec2b1122156ee9cb87c90d2656ead0dc2b9319554b62c7870b2a596866441839481030204117481b81ca089c40d523da47a4662acdc1010296566ad0bc5cb272168569ef89612721557e3cc86e7092a244c445895d2abe0e92c27d84f0a85684e3278ba6b4234d04a255a0f8dba4e5aad5c31905dd54c63279244917f1d3c45f547b8b9251ea99ec31f0dc21e5c35d8601079e0f9415c944b129e251c4a9886d121a244c9738803267a56acc7998b10846109c14580e309a21974ada81592a616836d0687e6a71f08949c75a0d830a61caab7c9512add682e02580490c7568262e18b8ea5c3170c9705a07ab0a4f8250cd50d079a0c5c50c5a058dce172c3e259e9893267a2b3ac7452cea4b32b71c94f121a5f126dcc6550c9e36e2165c2cb097919a6b718668a5c308941f792e0b407072c7eb5a01891211aacffc7550f2967f622698aab34b5d8c9d381a5334967ee39f86d5301214ac0d784cab3f315f42f1588f814a623aa20c3ef288255facfbc0fb066967d6ac497aeb3e702740cd59f1871a108acf7c5d7272167b67ec81c52189678632699e0b3d70e34397876ab3d31b9ca6559e78ae24b02cf2c5bb33c71d349d4581787da605acf0c38733bf1d5c3ca59dd830a4c02caac40932a9676e3a287c4b3b31d5439b85030afa05142b399d7a636148a687c31f084d33ae68784e919d56756281857d0ac9674e3a887e6abdf20ec42c95eeb3a3022406159cf8e6e1ee2ce6c48d0082013407a93f2b3971e142a38726b393106491148b38f36524427c88b2b21f643c4a159c7802621140bd43c38582060c1e1597baa7a0f74128997b12994fee27c85c527f5505ec1994172a0d671621e811f0a55670e080880cb383125c48959bfa68a5d2432359bda97e512aa3ac3f528e965c63049970b35f653cc0e444b8da6112ac1cc3ed30715e4e0479792a9eb16d4a7a563588ea58d231dc74b0c75644e3ad9912b1c31abcc7055618d8e55824a1c3df031e0f1438a99af1285592602496488c83054432059bb87a250de363956104a250dac03d80727e159ae36386512ac259aca5d59b982a62032cdbc3c9301166d634d93a48c8b1d64322453f8096))) (q (ReplayFast.packedGroup 6 0x6b84706869d0e22395c95481ab35dd395e356869d35e6132c6ec8eb11d5e6bc471385890e42166cd708e0d0c12183c1308e570bde38f40d58e9105a6666c60d5af39d623abcd708e0d03526bbad78dae11c1a3abc758819d35df17bc71e5acb809a6b2a739c2d305a239cad25c60f0c1a00ecd25537185360be49b85aed8a9a1612d75c2cf35cd6ba6304860f04c16b9e04580e701556b9604480aaae830becba05ae386a6048ad70c11f34f56b7e3ec8eb4b5bb07d41175adb81d2201ad6cc201298539ce72b97091ce56b5e024828b100d6b4e027810b35a66a5ad6ac14f2f296b4e0fa93e0b5a306049aa5a97807a6a5ad3ec03d34f96b3e328864f001d6b36d6681bd037e379a9a8c6f726a2696ad66ce1503a237aad65c03d0c1e183404e810d006165f615a997c9ce30c8c7385ac99c7e38c43188e46b58f3b4475a86131cc16b16b7a8e46b5870c441965a998d5e1c8cd4c5ac183f64c12cb0d56132c26012760cec70d3a4ad439087110bf617dc7238ec103566a242959abb891a6aead5fc49105526982d5ec4b91bb16aee35686090d3a18342648454b57338cc1668e38b56b182430582ab35696ade0dd98b89bab375425b8e90b56b123c3405ab39ba238cc1678e2eaf971d1cbe54e139c2637a40e28e1eb5630a7c1405aafaac223944a692f6b55b1244d305aab8342560a9e8c07b00e24f42d54c30b081969ce0b09a72b54f395473882cf1ba96a96cb08614b54709d41565aa18bf63ae2c50c3db31416a7e305860d0aa211aad4ec0fb34e56a6e36485ab0f616a66be483c4adeb5bd47175a9783520674a325a958b4a36a231cc74f0c716a4e2d385ab1a694e7e356869d273d6a4624884ccb503183c3069a80b51f0834b964d718db61b7c6b85a8d81e20212d45c33907a60d5ad44c69d0e2206b49544e7b9cc239ec1678de2b50f182430595ff80fa57fad42c4e91ae16a0e36d96aab50328a49e056538e2e1c8c11781fb2ca53a267448e46b4ff13a46b55a7d834a04ac0d79464b4f71c84388852ab4f30f7c6755a778dea39ea736ce6d1c7238d420d8e32b4eb391c37a8e32b4e707dc11759b1856a0ce421084173362516ad38c3390e6a0ad4128945b288a0d5ad37ce5d0c263abad36c7210e2269ae2468526b4d3001cc07571782265c5a9e8c6a50d5e4f449b85a678f26676e248867eb2df1824d335801856265ba9a1d9db26866002d33c5030e82567aae1d5c3129918ee9e289010c7568de3659730b43b16fc9e25a0da2fa17d494c59dba68663846c45963a2fa17f49485939a4166456937841922f9631e2ef98549b13140c6c454598a061cfcacf534380e600f4020945907f64d0c14e971f0735620e18b832313dd61ce2819380b00351641fd9343053a1d8c1a09403028a060cb7e96ff309a0f1cbfe82c701aa084abccc3cf0f614b16c5592c4a5073f5426b9282ad834a2426b8fd8aa5b140ca9656a78a165252a9ec50b2a5b1d8c2b554898eb6142c6b954718eb6140c6b950f3a1e628da9eed3670ffe51e437e9488a7b7089486a53898dce676a879c4e9149537163768759318d370ea3891809b771b2cd0e4da18246003412b4c7d8b7616d46bc45a385624f6a0cac5a3032a31f26b9c04f00a615aa688ca9b153200c263ecd1118fa16fc5bf4d118b8631f65d885c11aed065668885a30b5e06ec0ca83fb18f9065668881950b5e35ccb6196c10b7e2a626b9c3fb1a21351ea5380c49a23168c68a85bf19d9333e3b183430e4d168e2d184091a220ff42d1cccf1a8e35cc0c785a29b131cecacf4d739ae617042dc8b8a9ae72dfc2de8d529a8f333c688cb610b8233b2667c5af0a0a68342d78ccf0eb633e42dc8cec999f0654c41871b0e4a61ca63ecd1517622c2458396c0985712742ca4bad8eae24ca580c4b915fb1364af2459f883e106492342f180a65e62007c00f1b420bc46888aff2cbe351a178c59f05e237140078da132962eb42e183f515fa699a2cfc59f15fb0bc46e28ccf1855167e1788dc51b124d4c6b942f19b760bc43f98c7d02e6003c6d08b0115fa167c2ee85050e7e637a2cfcc7d02e6167a6ddcc7d02e6003c6d085d9262d168e2d186a92d4d31f66dd8c7d001e36846e185af0bba2eb48798d729b87003c6d08dc31b760bc49ee87d7030a35cc63e8bad295e0fc49c453dd801e36846b98dbb18fa645c5d685c121e70894a9e88869b87167c6dd8c7d05e2003c6d085d90bba1f645d68d7307e203047bb80d701e60c3c86885fd21e536ee6dd8d73001e368427193dc8b3f003c6d08d730b3e1294c00459f801e167c6d04dbb801e3684a9685d91b120bc43ec8d731b862eb42e08c2b07ce0894a8683cd1116223497389031096224c0f28425025e0e1c1bd826504fe4ce46dd552d9ae6003c6d094ff3001370e00781851b410bc66e182f0a7bb4c046a34dc39b86222c436952d175a0fc415c8d7327ba30aac00c4e31a8d370e6b984e31a8e54b45d683f10572003c6d09301290e05ccd1b8dc2aa5b003cc8a8da0a8270994cb14db38932245ca099338801f30ac6d98d11001e37142da952d07d2699aa96cdb31a22003c6e28ccf999e4e3e4ac92ef25930fa4c024db3801e37149c79a6907be2b7c6d986c72a5a31f437482b10e7e4e3c56f8db30c02003c6e285b50f3665a46a384972592699aa96d8f5271d) (q (ReplayFast.packedGroup 6 0x8cc07f809501e2380c39087231c2a04740d380d11c7220acd714aed9c8e19a4717829109062bb4026860d0c1e010404a803101fe20347014aed8e421c4402580471c7e385456cc487353e149a334ce47009a010435686090d3a182c307860d0906573c71a82971d2a380cb848e0b006a05547199a75099203bc0788095006203fc7578e410cd21d944068aed359e2b62334c48d1c6603bcd3a8e47090601043058e910afa160c97c80851c7e0a640259ac90cd13abe71a8e470e2e1c442b687670f2a3a4274ad5cf1c6a391c38b87110a3a39043ca87672e123a46d3a800e8103194c0408e489ccb0aac9884e3b88aa386e356869d2d8d37f6307860d009a025470d4081821a37f40404e29a63615aa6fec51d1c160104356869d1bfa132270dce1b006137f607b860f0c1a37f402680950062034c70dc7210e4607d40f7811c9c03123c4614081821a37f473281fd01e60204461c6ad0e42182434e860d0e22115429381a90991194e08686531186043405e8ebf0e421c44293860b2636136474880410d5a182434e860d091a1154264819f1c01383e26b8ebc9c031c8439186ad0b42380408e869d099203dc307860d330600c4bbb87170e4607fca01417f82fe08ba700c1f91d5d230e305931b09ae38fa329c10d0c16230c329931b1c7d3766356869d099105fe0bf9ad08ca70434305931b021a194c05e86090d5e1c8c3078ebf1bb2383cb73819f035a6a2472c8e95078a38ea329c0bd1d7e1ab439086af0e4618243058ec11d7a383c7008e0b095a067c0d69a890b4238a474a83c51182194c6b78ceb07aa2ffa460cd6917fa0f546744653806a120c07180450c9e194c27a88c51182052c0ab881f1c363adcada81bb03b23abc75d4ec18c164c6a75fc1a91bb13ad60b3822e9d67052cce1482790ba209a72dc16f0a4d3016304860b2811230e4618e43118630140864e259d7e14d470e4e2187aa1eca602c0bd180a3762700c0bd1bb130163578723033e6a240d681a9078a3a7470886090c1e098471d8e5c9187115c05e810d0d5e1c8c304860f118630146ec819f351206b40d483c51c4a38041308e211c770d4c6438caf07aa2f3a706c2911019382e39086090c1a1c44d3584549bb31ab4304869d0c1a132422a806f34da375e0959a96980b387c60286ad0c121a7430684c908aa1234b764c0580821a74307860d0e2238f40d38e15255230145519a4b145205fc5c181df03ba391471d8ec31c913016307860d1c92375c51485a71809375e304860b00de01b40288e0d152e6b243c38680980b069c71c8a8d2f9268c2461c6ad017a0104390869d0c1e18340b9808f0b4217b42fb88c30b56169c68d8a8d0992660c01880ff180a06b47598dd92e8d30165fd86091ab21abc391860f078a339c653826107aa50b2461c5f70e421ab40b985a10c121a743078711118635646af92a917f6329c13082511c5e396c0d69aba918717dc2f687210d5a05cc2d0847501c60104304869d0c16183c30687110b4a230c27a8dd70992660c7608d691ade2a8c602864f006204ac2938ecd035a3ad465782611c160ce439a99ba9d9b18243058e491c4e391a760c7210d5a05cc2d0808f017a182434e860f0e221ee49549a8904c206bc7208e451d6638bc701848d2e8e040c411882f2fb65ebc0908e351c2a05243c59aec9baf1824305860d08aa347c68e8d25091e193c76048c3811e05cc05e80e31182230c40f88152f2e5e4c05681bb02ea3acc75a8dd71bbe378c761c7d90bcd3ad63578723035a6a241e28cf09d6706ecd668e411c8a3abe2a685e29d5b69dc7684ea98dc65aca748c4d71d75399676685f11d85395e0b095769c7b013c0899a4a9c4f1e1c33d4e198e421c442934e0d9c82013c0298b2b1c2a504471f4df3abd602aa6ecd6b702f934ce6998ce102ea2dca086c10d35e12cae38b8721009e014c2b3410d9d5214bc72b860b2dc2153475696f31c322cac02680511be639946ec8e3d029a6a3c06f8e0d1d6611e4318828b12ce262c3fd810d106e389c739c107026d3836595806d00de182430586810f0e3ad26eccb2b00a23994036806f1d52395c75796e11d5a6b8470686ad0e421a743058711033a06ac2d092a9158615f43189a611d652cae7579ae11c1a00f434e871135de04ac9aa939f165638f40d481ab1bb23a449548e73357a576eccd8bf496576b84706803d02564d540438ea91cae153470c9aef1d5e14bc0a69a8f1656389c08395e7026e20e440a95db1bb203942d280acabb73aa472b854d1c3205342979a8f35de6b84706803d02564d545958e27020e04dc41e88252dc23ab404a97971be52cae7579ae11c1a1a7438881a50346060474892a91bb239cc59585a716453aa672b9ae11c1a1c5c3918ea9306e6bcc1c295db35de6b7c2f255db9cae6bc4b708ead35e63994d708e0d1d5260dcaed860b28ae3acc3188e19009a01a44c58df3038a4c1471e4ac39586169c57b5af39d52395c0289aef0bc56bc639087110a456bbed708e0d007a6a02754c10d1d52389a086ce5735c2383401e87170e4604340c0820928064d52754ce5735c2383401e86af0e4605ccd7781a9035607f40ff8e91078a3aa41cf812b21e65192d77daef1c7955160269544b5df17ec7575a8fb5c238340de81c51c4e6b2c6f94eb182166a3a72bceb11d5e) (ReplayFast.packedGroup 6 0x60122ebc3f506720f4ca7445698b5e2d942eb8aa700a616bc5b285d700a238044cb84050ad216e455d4e0580a2013c39287190709260e028804d0d6a1aa418845d78b5e38142eb84052d8616fc54285c7030a2a322ebc5d7130617444bf45d78baa175c5424e0580a6014402785af0ec615ac392850b070a1014701ce030b9e175c5464e0392fe172c4c34e0180a6013c2d785cd0ba62b3ca9e8aba9bfb121ccd04deb83220d24c26409f813e1ada6edc033008a5bea622c3ef07ce31126e7c5170a3e1c9a6e6c3512055017e02f80ed1bd206a40718deb0256372e01d860f0c1a551202fc0e900bd1c76040843d35e1017e0768dd10e3a017c0fe8dca80bf017c6ed87170e42182c3068dcd0c1618342374dcd8aca1224234471d80be376c0298dcd01da374402d8081087a1c84305860d0e221c7401e819d1bba373c291812b2dc212249aa8ddf08d6021c2c481d533191c763908081087a1c4402f8ddb0e3a377cb7085288e3b017c6ed80ed1ba2036c38b87210b5e1c74bbb85648e3b020421e87170e421c8c38e860b0e2251bc244852880bf017c6f4c081087a69ea02fcdcd00be14dc6f48dde9b97038c6e5405f810210bc6e680e31b966b2c6e781071bd2377c26981d500bd37a60718dcb01da37440b380db2f053786119805d2e51017e02d805f1bc204da6f3c42f08bd216e42d81349bc320f4451845e84a7020421e87210e220436095852a810337a408682530a3a382c356869d01021322334c1231d9104a6141829505223782091c6090c16389a040c0810bf604341298de70102048c71e8e012e9e20c46fe8821091a6a7cd50804b02ca013c0a98035008211d4334931f1bee0a0cd464123821a02046f38153006a048c1298e031062381473a8e1d0bea011c7628ec92dc26a8423a931f052a0a4c76381291d0938162fd80809c0702042fd8de72f5e38726fec10d04a6379c040882d2e9e147470584ad11865ebc6fe8e011c7a17ec70e4e01810217ec7154dfd84a602046ee8dcf1b9a17bcb9f8dde9187205441688c29bf30714af24df181ca5d3c6f2d5892ef9048e34e810d04a6147470586ad09920434129851d0102379409181a704a602046f885fb0bea37dc7158ec52e9e5b844159aa1103e19a26f8c08102a6048c0d380f9021a094c246851d00821c84391804d012a4dc49aa80ff023a0594d4f80850ca66a841418de908ea2032091c0f90c1e1824ae8810d04a612340208de702464fcc02980510086013c04080ed354202042fd84751cba387473482851d65048e0408de702a60434129851d0c1e1824ae881231c0e049c4188de90bf617d472e8e851d8a0a3cb708eb9009637be23a931e9bd308a40404de781020434129851d1bcb17ec7084de18c12183c12f8e4e999b4b54b884c2185061824307825f1c99301607a974095db5eac4034ad981ea5f72461da6901591a06081880c84d700241354669837e5e5a329c04b0092399a1e2ce251d71094eb75808082ff22041ca4123806a00dc7024081821a048c040817f0ca6013412983c502ce06ac0d487170e46573c461866901064dc4ad29ad3070919a60209a990cd2568c74e85f71d3119a634e8711255218243058aed0cd23344666864f198d19a6340866915b12bb634e86ad09921c449548ec71d4a39dc6f084b905a22fd256ccc2d1a260f2ca1646698c16193c6758669184d1a063048d0b184236d4334c3d11ce1194e07983c502ce594a1e2ce1904a703cc0b7822f0082147470586ad0d3a37f4264417f8246194c0868ebf04a619a4760817e84a71c843888e5a82ff094c6f2822f037605fc0278e6b1bcd05fe129822f00821c5c39087230e3a1c440bf83c5035a397ca3643c59bd237d46fb8e0b00821c8435787231bde0f140db80b726aa04740fb81f91be237e41cf858909a6339a334c25300821ab4390860f0c1a4f04bda8a2900d608ba129c6090c1a01f471d40818246094c04096d91bad020608686530102048c1298e19091e04a4306860908aa182c28e816f0f0e58a46f28e1b0d0214bc14f822f0cd207dc0f881ff1bce37a4b8e8df88cd31c5c391837c84a7043424786090c1a115409180410d5a1a7407982530cd205bc2648dfd045d19a60868e010245094e247851d1185048e0408653021a37ac334848f180a048c094c7893569048e08680810ca637ac09486090cd2123c305867f1c6a38cc70181550c1a18242478455009a0104356869d0c1e0a7c1528e311c5e50542648095006203fc0918253106504a6304860d0cd2123c22a804d00821ab434e860f0a3a3904264848101e2025401880ff021604a470a93b32dd20544141829f055238bc7188e33006e08cc07796488cd319a428e96ee8cd3391c2418e0315b237440748aed0cd205540ab8e35339a3902334c6691c5e4dc471882330092391c14880370082201c4168e3f2be6387a71fd3711c6203d4026860f0c1a0274b8b80311c2a03fcb244aed95b237440748e031c8e120c3348e2f052201340209a75356627040d897171d66385256cce0315b205240aa814b02ae38d470a8e41091a1e2c72185ed0b0a15347224ad9809a18343078041012a00c407f8e031c8e19a471782910e421c4457680ef1c664dc471882332e060b847488e95024620ac42a963f15b238fa74ad80b28293a4671793711c62))))) (q (q (q (ReplayFast.packedGroup 6 0x1da41e1803d00822974b8f896f156a1d344dd8a0f139228ac03a807300e201dc28683c30f8600fc9c78251149e560c1fc8183031e26542f283ef2349283e4b783c300821da401e971f156a1d344dd895d121a1cec01f8ae116065fb431686dd0c9a1ae437b8323139126ee03a807300e201dc28683c30f8a1b74581496f8ed21cec020803d284601043b4803d2e3e25bc4df86bd137628743d687b10e66169c5074a1d879252d4ad14a0b8eae584c951827f0f1a0e04ae684052c8d26ee03a807300e201dc28683c3128e4ae49e289bb003660724b7c769008200f4b8f807500e601c403b850d0786282c4b793c5155a678c575496f80821da401e971f14160f0c01f895d12b224343ff92f7143a1b8c4b78a172fda19349ae8a2292df1b2c398944b347625ba505c6cb0ed201d4039807100ee14341e197c12c261934505895d12b21ffc97b8a23142e1b7439898412895282e52f9aaf1446678c5054a5f95ae678c5554a5d94d618043b483c3007a0104b8f8aa5130229cc52e8a0114be1cd454499e514dd2a2627c83c30e9a28043cc895b12560ce4c7a8a3094e71da4020803d2e3e29cc2778ab094e72a9453984ef158929ce1e18017002a006400d84970b4a532c36e86e71a2129ae55d8769078601cc038803d008201d403b971f154a26045558abd14c6125c2d294cb0dba2b5a51cc0471d6528d69b3947893ff1cc4a45497b87be27fa4b7d2f70f5a0f544ff47ed942e196c5114769878626044b787ed0e8a25ec51a864d0ed229f452b4a35930225ec4b787ed07861d14039807100ea01dc286961314d619443b493c492f72ae44bd4985808e52924bdc96f0fda25ec328864d1472194432683c32a5e251c95c8a7d1309264653e93412a5d25ee4bd83c30fda1d144b7876914fa2a244d58aa5154216aca0b8251140d1da6396803d0082256c47a89910ed125ee4bd84e315722a824bdc96f078616d4a8e817327ba24dc3f687450e5a16949a593c5259e4db424b8a95146a25ecb09983d0c9a2aa251ad3cf2b0628d23f6c3c30f862ae43f6898115722c2c53985ab007e46ac4b789c504a2289a4b7c98112de29cc573c4ef15fd25be573874112dd2aa63a2803d00821caca97894d128e23d49cc8769275615b429484f70a0a140ccc78aa895cf26041e18a6315722b84a978947257229f45474acd8b6a4b3253ec5bf271128e6b098af4930b584c54a43c3807a00fc03a8077078626145878b07159a28e453e92fb15ca1a143968ae715722c4c51787eb208a46bc1a983512b86512a55cc073007a010403b873f15712b9e1e18985161e1d1cb098afa959b01cc038803f008201d403b864d0cb65fb45734ab98a4a59bc295496f80e600f4020807712de509a552c505007a0104541c73f0a5528e61e184e3154926462b68524930b00f4020873b28460f0c020803d2e3e2ae4039807100ea01dc5668a2f130229f4a4888e112a226145738abb2a922c4a4c2c3c3130229f45668041007a5c7c55c949111be506c5178e0b2ac2273a2c7c60128010f0e1e18073007a010403b858f12df140c74a458fa84e3a645418a39078638f4039803d008201dc39487410b1e26444c2897b12de262470f85a70d864c9c385896b071a65ea74cc3c3007a0104292807300ee653c2c24a83807a010439f94230e7e00f40208a831c76389e281852a95070f0c039803d008201dc2c74a39878638f4039803d008201dc4ca858fb1d23a521e1c7511c4e163cbe698eb0fd20f0c5508b031302139453b49818076010426243c387862a242748ac487871cec54185af008200f4b8f8e9914720f0c4c04a838d721b0c35e98ed15ad260675d87331d5e2a0c4c096809d5f00ec02094ad1d5d3aee5038a0b1d6f13e4b4043c387920f0a51cca35148e28e435e84f928925a0274cc03b00820f3c74c8eaf898a295c52e8a6f09f21af4b404e998d9216a424b9799128e4e642c6898189ee509a2c7cb650b5e389c71e8985008200f4b8f898100e601c4117858f132a24563f489308b1f38f42d3858f122a25aa2c7c5a709f2251c9cc858f02e6635a74ac5850a493a4635e87b09cef07640e8906a9ce33e4c0ea8f5a9ccf12dcbd14e5fa2120d4c89a4e3d9c7a2d9272dc3e103713936392852a9c7b06ec01e80410a4a510c71e8e4d00e601dc2c281bb002e00542ec8e4f8336635a726c6f100e601c401e8017002a010403b82c10802149472695552e5a161428180d30a560c3438a93b906fd393601e80411c831c3c38c852a9c7f1c941bf4e3d808200f4b8f8e27037638ee2f18b649c4f010401e873b28453896868959920c1387e2d985c11309382e32696131c1529065208abb149d386636186cb136d3846365997c932f022406e8df333a115a6300890f10c2516a286c569010a389470f85af0ad2021400d8997080a389c0a28e190a1a4cbc23496131c225d82713ce250ad202142df85bb150538962b480850b5e2d945528e250b722ae2712c569010a16bc5b28aa5132e16ccca58acc9c3f16d42df8a889c3752fc3b84e198ec60dfc1bd872504fe3856234856a9c23584c13f878d06f514363b181450aca143439298b49c172c1c3278afa9c0f55841e894329c030cd418349978ad202142d78b651c02265c2df897a9c0315a404285af16ca170c2e08aa495771cf4cd9488f911e) (q (ReplayFast.packedGroup 6 0x8341c24a47802a4c749ab4a4185a26b9a518c5bf0b662e62517c03315d9228e0de813688bf209445180c50016117a515c28d05c65e7a513c42f08e61102511c47b007203b40ac8806942f00cc06e87fa940f657c2f24a018a061d54a0e49fd88ba57024fcc07d00f61a0a4f7c37b2ab60dfa4edc73b0a4d2726210841723d526fe072977c935711ec2419276933705942a38584932b00d40198eda931b1d242b8969a93130f4415a833904a21cd4363894f129a251ca0d886710f64b9c95682d734666a2c1ad83ab08fe18a614981550d0115a639a83d1056a381ca1b841532c10fde15a83cd32110f0e1e69805071a5882065c0cb22be10548a240cb8842672203bc47d087d01d601b959280e3054409b40418d161ec201fc1a30352433a01dc015010a4fcc1548790803706ac0d2821280330ba4b2a80090195005e01c84b708f6532200ac03b078601c400a801b007e01d403b898901aa01041fb83331336193400b89f916062a8453b8629063e2b844e4864f04a2201457a8f99149e19140608467318e265200bc3f7002e295c2748a6e802f005c4df84e91355005e1e1801713de13a44ed40178f2e266c32686291c3226241ee8017302a13a454740178562266c3268629078601c403a83330082005406a8989002e006400d803f1a222b5c375988304a215a47cc849901822b14c83898c93370fdc4c4803f133627f453789bf286a4bec56b49fd93360fdc4c4803b007e27f453b89c9286a4bec57049fdadc64cfa4cdc3c3131200ec4fc89ef13b61ccc36f96ab1335279e26b928a93af3eb48f982e92365273e7ed927505d247224e2c3f11f890fde27184ef153101061fb8b0700762c4c1e189fd13124cfc4a7890d2f8a193401f8041138a5fb457249c587ee0f0c4fe803b16264cfc4a788673046273a4d0c351220d262651184e9140d1fb63ae83fd284101ce19c97332dee668a01ed80504a24b9c96f403b878601c403a8333078600f4c418073131200ec01f84c7a3d23c84169918e807b26fc4c4803f0786266c039803d063e47a480d918f06a62682039c4c715761e9c1e1807300e201d403b87e90d0a0ccc1cd87ed138a29744cd89a1137e0e3418f865b23ad1fb655d84c70fd2262401f83c300e201d419998830fda2b74bd98a268fdb262403a84c70fd201dc55d8685078601c4199988313ae01cc1cd98850fd9275e01d803f231a3c7c16991e693132ae41ef8988936f0d041c24989898e1d443f48737131210244d4c7e10d361ee24d2c31f226526260398071045e005c00a8aa51c9d260639a955891671d24459497b948e48641a99022898f0fdc55d8ae5139e25ec2638251145d25ee1fb89cf15762b941e189fd07be28bc4028a50898f0fdc1e189fd139e0c5ca0f803f230a0f5c51744b38d8e15a21fbc98107ee0ae4263831f07da1ba425989a12e660f2c9ef95dd084e25844b5c5f5341d12ce4c083f705720e74263831f13ce2aec37486c1079a57e4b4388610926617c25884b313ae298a259c03b0082285a1fbc4b31302131c18f83ed136e0f0c03880750666279c37483f714ba26844d2897b07be1aec01e803f0082476c8c2900f23ba0fec1a8861312d60894b08497b8e6e0f24cb484ef135112ce26389e7136e1cdc25983c907ae65a42778a008967131c360898105620c7c1e1807100ea0ccc4f386e90f3200ec01f804112f6461478b91dd1cde26241288613308e124c2598a01142f1b54265498993ce0f0c038807506662604263831f12f600f4807803f230a0fb48ed8abb0dd20fdc5208a1706a2283c1fd85c3131125ee4f383f712f628ac1ef8a4092f725ec4f34a2b898e260418f83ed078601c403a8333007e608c128886110ce4ae444c918b20ce683a263c3c300e201d419989e7157626043748799007600fc0208ad7144626fc1eb82b10d8e50d41289883098e3c1c8c491850ad21edc2598493099629ba4dbc9b7145626044df9943144526de51589e715762604c1c89b73286285a515c981001e0fb45159a0f0b7e2a72515c9e715762b744c0895d10ce2714c118a26943b1aec1f686e9277a4d3c9bd49e7943a0f0c038803f00ea28ac19989e7231d28ae1fb8b03063e260250ec3f71606260418f83f71456272453989e707ee2c0c4c086e90f320f0c038803b008201d415886c104a20cbc57091fb1e4239e439c8a31143a247453b84b3122129ce1fb8b0b13920fdc4c09943145528c601f804131da18ac35c983a93cf1f0c3f749e1867257524ebc98105621ba45008a3128b60fcc3e3886093a70f2495a4981878627bc1e189d307ee27e455d89e7130209444cd4981878601c403a833307860fdc4fc899b07862a944f0803f064626048c585a513ad291e1a68dcc8c5300fc020862887ef291c27783f6948f26041fb84e914ad0fde5118733078627bc3748a952916251c95c92e714e6291c1fb8ab115131d3454443f7878627bc01e80412e3e4d0c00783f713192ab62b692c087ef1d141fb4aab8e9a16ecb594aa9871a1daa54aca95137d22161ea8884952b0f0c01f89ef14de288c15892fb07b24bdc18b981315ad2a262dd87c494e70fccaae4a6ba7524d043d54a5fa5ce4ae42e183f52b7529764e48abb136d287601f80410da618b2507d3f5272d26ee36e86f692df4ae443b47698c9a143636e935c8787) (ReplayFast.packedGroup 6 0xdc01a86fd0c320d6c56883c915bd4fce36689b891772a4c57983df1372286c5498af3006600e495a980915be1ae45348ad1092e12f445d92ac95274fcc549873314352a4e4dc86cb2802253c4338033006e0b7415889eb056a33ac9fe8ac1128e4ae44a6887b152600d450d835b06ba1c141c39a0515f252d4ac187ed034e0694ba48edca7fb50044a7886713721b2c019803727fa0b7415a82b119d6649c4f5540193724bdc50d53fd8792259c1ea935519d54fce1ed89b8945700dc02494c114554f761ec83cf19094efe36887b90f1252829dec10703a605ea427d70f06a6213c4188e0a802b0054be4538f802a6a629c3c01535014db600a99fca6cb0054bfe42f1802a0bc2962c01525894d8600a9852a6af0054c6f5355802a4d9299bc015321d4a9600a92a4a65f0054c555327802a60ba985c01531c14b9600a9876a5bf0054c1852cf802a4fca953c0152d7d28a600a8a28a4ef0054b575211802a540a8fbc0152a0147ae00a946aa3930054a3051af802a51921cbc015072d46ae00a93fc9247005449151a5802a4a9a8c5c01526c10cc600a8330a19f00549aa50b9802a4c2a018c0150061021600a80849e3b3c7425c84b723ed3c7678e84b51e35419e0a78ae0a0cb3ccc16791a09fa31c84c0f80809f331cc49df4f0f8f426522768da1f34b53b3637886ed05013b064989a5c9d7f51340ee81cb20dd3aee0a781349d6716c4b564eaf8eaa672a56bc04b15ad295e0b68a56918703944614e99879a66c26ddc7971b753a561f8943090930fc442442cb8d1a0b2a31bc72d0c6d28661f28a189cf31e6cd0d4b078d8e2c1a727c3d134e138f63999a8a9c431b2c7104e1f809e69f270cc0f3358110de3548436999f183c66749458bb6251245fc6e5117d2b963968ae49c17052caa14a4f8de2293a703c1032e25379e2398de69c070f6cd1b4def850a5e7a6e6c0df2fad30ae27f8c2a962b0374ce84143868a050a589c1ef2d892c3e2ec948885b31a5c16c4b0d87e26312585c72f32d92c1e1e5982096070ce4cd14aff8e5a5a5a57dc72f24212bd6360968e95db62ecc594aeb8e8a60aa572c74530592b8601c975295bb005424882a927f9005e25b8005102e02b4001800b002d2b6eb97863f28dd2b5e0768dee959f62341e783db16352b16562915f22fe078c7cb4ac5958a49cc0e58fd8958b073c0e68fc6957b454c20b921a95771ffc97783392cc21a341d24ab98e9a5fea55bc75d028a15f42ef9386949f0d0c20482bf04f2293c1884ab5802a1cecc70938503065a74d2a83308d5f1abc1e34117870a0df408b983e833300540cc93c0955306942954a9d834a149a54ac22507851f0639b87c095231cdc9544a33a59a2554b3649ff87be2b7a4d3c5030afa276a4ccc053009e1d542be934c8baf175c553891989d22c222ebc5d7156e269a2ebc9a71332175c27489ff14661294bde8173031e2c1456d8a4b1232270a531c053009a013c7ad84d720c927fe4d384e914e2138c4d3c5d7133201a400e802300de25fc54889a712ba506c4ff8aa31466296c22a80bb1522298c4d68a09096a4ab2531c97f00d601a454a822f14c52a56548802100da097c4d684b71e1e2822531c04d009e458c7e481c5216928ce4cc8a05894a1b54bde98e5034e60224ffc9a712b21ffc4ff8a5b0a0a4c040b9950f146e26b448cc3f51231175e54a85d712fe28244d389590ffe4bdc4d649a78b86014cd1093c5152e4a8c4ee45d7952a266437385bf09c62ad44d38a050e6617ec2eb806b00d217a455445d78a162a9454e8a750e8a175ccb78a32934f2ad427185bf152a266453185e9134e28165528a04934f13a4538850b009a013c36998e525a6063c0d3819f1f760f741e989a6956b138c4cc8aa512ed2ac6035806915612a5655a8a95156f13a44c74a95952a2ad44cc8ab715be2c342df8ab8956f2a5455a8ab7161a16fc4cc8ab980d601a4117822514a617a42858a9c956f0f244cc83df21e62adc2748a24956f16fc034806d07ea0ce49c8895925de24bcc0283a7074a05cc15797bd0d52267419a945c956b25fc55185c315be0f2454d83ef044a683c4b08803084e2a8619189ac952b2664029804f154225fc5518a0915be0f2455b8ab50ae22a545424ab58e8a2ad42e1801f003a008401192b9259a344255bc76500d601bc2b685850e8a65bc51b8a5f156b24d49604a958a162a52550ca7d12b623d42df87451332014c0278aa1145a2ad42858aad15292ad63b2806b00a6013403785e9156e16142b88fd095432a844cc4ab194c617ec554c22f14a52a86368873d14fa256c47a8745004201b45528aa10e5e096c313864d15512a9625288ec9543138c5024a9d80a6013c2be87550acd2a660ad81590ed92a563b18566951f12e47784a6fa9261e1ca5049998bce29bc4cc4a8189ae42e253bc06b00d208ba537ce0300d601a453b822f14de25fc5468aa3044a169c8bc4a779c0601ac034822f14ee2a344c3822514a529de701801f003a01340278a6f12fe08947c991791cee169486b8a5b25ca066a539c3df256929be53185fb14a7014c0268f9309ae45aa4ccc5e700d601a400f801d13322b3c55385b314c616942d38a81162a60241ef822f0336294c112933694c7014c026928294bb0dc43934a57adfe08ba528c1630aae57f2527cb650eba))) (q (ReplayFast.packedGroup 6 0x177cb1955038b4a552aa80c4490061189633d848b26361892a5cc4f929724feaa74c3d5056a1b2cd3183a4a57f05d49cc92e72a424afa442c2b51109530620a945aa97f2d943f84237846e096aa58c7150e4a148aa56c4d72f2620a42304da182aa0d446d054a5890613d2a44c2f92e3551beb2896b0a7cf560c1a082c1080e1d74378838506120c4407a97e6a79f1e5ca9950d587ce4f3c0ba93e695730ce41e5873315711ff61f283cb0ff9432e9f78425029a056c29e4e77837e39da7bacf75219607148244f79825e43540de81c51ef151b62718c00a8d708f43255465a8ca16d42dd8c08a8cb30742d88c12a65b4cb4350977aa8c333f42d88d04a8bb03d4042544d9efe415cbca90c8a8931a6c3254f2981d203b476d46218c425a22788c6dd33153b8e7718f2906a23c42a21c04f00a20deaa1bc8e90bfd50d69789a0ea867014414f808498af08e4130403d86720f4401e46df8dc21b7c36d8c5691ef260447b92aca86355ac66bc4ef09d2335a6bdd0e50dea440a5c3cb870b8616f42db8d7a970f2e1c5cc85b117192e1e2dd85b5170d50b62778d149e1b00e401b80331e19509e36394b09aaf17042de8d56a80f170c2df85bb16ed3546a038d50a84716fc2da85c316f1508682881c51ef51ea6309847f0cd51a2e34586fd0f521632a0fc5c3341d50761a89026a82f216c4ac5415895212ac01854118eca1fc2a00c23f0d6d4ff6b109586a7e706843de4b1196223e7a9b9d0c506ce48e29b0c5dd2c6d307e19c83cb07492ff660f84e917f94b5639b87e9290515a619c85688783193cab04191869206441e052cf985e13bc5fb44b18dba0ad41f483cd14d212c4aec51eb8dde0b041fc827f2b06619c04e8310a0671d449f29a670f213a66008826e9be71b24b3f9490956b0fec55a4d8588fa11025d4c3390b1d2e26cc8852696770fa49a392f12b0d2aee3b1876125f1286e045817a93170374b85490f83ae265a42dc3d31575136e08381d102f90bae0c7936084970c8c18b8c4a802b1d343a580152686092cc958d8484971d2c3a6801526860fec1258df306821d0c37c8c0b29ee253c4a3895310da4ae440184db2b063184374938b062e4e5c10f82eb32cd136e0c1801484970f6c60540158e9a1d2c4c58ba9002a0f6442d40158e96262c5d480152b062cec374874d1be61c0437c8799164a216c36594f705624e2c18b98a1129e251c48780e5011a219c43692b905ae50942d193970496091c13784db10b25e324c5c74b002a1d345c4898b0e8a286c1a087430e6e0f7c8f540158e9a1d2c5c4898b0e8a286c00a8d889be71d343a58df326860fb49948c609be71d143a6874b14360fb459d9583296a1d343a58b8916a306944d3485b90b62d426c1c5b512721f249cb88e12ae92c3608f852690b74d0c6594009852e60ca003c2872bde208c06180070012216a57cd2cf313d2bce2a68af183f260da574c1ff27c124e62da895f0f9216d44af93970e9a16d44af957f341e2ba40078a930f860ee444686930dce2bc449c85a50ea6182c6ba8d531a421e7c39b98f50daa140c67699230e4d24e657886e70d261d3438285b512be55fcd07800f15261f0c1dc888d0b0e354cb09827f15e62dfc2f3893924d60fe46764af3828a10141bd878924dd2bc62da895f341e1b9c3748c5895d3257c4a885b50b4e55c2568cc8f17ca55846834ac18e160e9a549c6e332a529a615a86dd0646651cc2f4a1b974e4d0c6c149eb8dfe696a4e9d37306f526e60a289b58ec667524d1d771011237ca497d2d52ee11ff62139429125d1a2602487fd1bdd0bbe39a82511d32393c5818419326221da176c68905721e5c35e86e1063e1ec44a7894712a621b4486891325ce200c17782ed31e662c458684270846038c268828b316d259e05c949885d702f421182eb070e09941c0820b06f9240618c987a91771e6cce048b58ea21e4a3e2c033006e0c8c16a4619a48a24049a944bd806e00d44cf89b513461cd419c996b0c310d564b384bd15822a4c579933719d600dc1aa8af913722ba415a83cd15ea1b74ca3435592ce12f45608a9315e64cdc6758a1b07960d544e989b886ab2a4c57984bd15821f1456f8ad112ce4cdc6758037007200d419c83cb06aa21f4a0d88b48f8b259c25e8ac115262bcc99b8ceb006e00d41e48a1b13720ce415a87c515f2274c1aa887d10ce22ea4e9ca9315e60e1c1c68af10eae1cdc3f4879115d2524c498864d15a260044f547c5856a0ce40198037006a4b241f4888b1112219c43d82dd06b61be434344bd897a2a4c57987c53012169453447c5943612f45498af313a61be4397873515e22b44a498ae90fd22be42d285b50dba29a43e293f112ba26e4326890d0a19274e1e48a9315e600dc01a89d306b60ce4d3c49d387922a4c579803710fa219c1ef89b919d60ad445dcaf515d122d695689b8897b2a4c5798037007200d445d8ceb14360ce425e8a69116a2b4439a980913720f2445bd96b255922d65498af3097a29a456f8453006600e401a8f3b035e40ca25ec8bb19d6286c19c8a9315e600cc01c849727e612f445b88b511ca21ec9cc93fd0c322b4436889d30e5e2bc49f187e9331e2be24e9ca9315e600dc01a89d306b5186601b80390e6a18629fec0330072125c9f984bd116e21ec47288bb19d6286c19c8a9315e6) (q (ReplayFast.packedGroup 6 0x60beaae955b09e260caaadc283305e556a200c32d11e60f84378829b05821004188586781e60584d6e58539f5e43940e89094b08f44cc7d781c52129610689981bd21293e9e0e28e6a9ebf3d7c7d581c70fb23e9ac1fc4ef09d2296a75fcebf1f8e457c0e290b2a20750c4bc6910324ea0e7c92f583da08639ac862583b891e37f42665839896e5e0400b88170cbe5332c19ca392e0a60c60228f5aa67b5b2ca1884ef09d2665499e8d24ae0b00d4b8251159fde4454898828b2fcd47ce87191e7073e47cabadc2e9132d5ca623d9638aabb05540a9814b20b93bbe0e281cb1dde4262aadd55d2ab53c5e20e8f16adef5ca43ec8f74a8bb11ec2204dad829e005a331c6630cbe19646d64f059f2e3c1404496f6a0270134a2e4ff7aeb602ea76fd0191dbe40347fb9012a0fb00d42418a3935ae41f2c17c051010960b6be29127261e44847f79313305a3be2511c297144560b60aa8016b05713a427795e4b0433c0c14b8efa9fef056414b847f002d3f7e9878ff11fba3b6c7ff8ff7029e3f7a7b2c2e51eca072c0e38f58b03f44cc8f4841d23b15f562958b892faa0212bebc5f724095dc6241847525153eb60749771106220647d68f1f2f4e13b451c908e9f5b3eb4beb8f5eb02b120c14b8a38a6075844ada4fdf852e005a78fc033008a5e8c40b882f2ee23f7c80c900d029e556276bc16f045e3c7c79096112b6a4c0c14b8ed6b0273ebcaf28f20aee35ebc0938155210d13964158831103e2064bb884e52f453b5e76f8ed71e3e3bac07197d6af8b03b40748ef8ae835d047c180dd1df13b560768ed4aa030894be2503b89de13a45b44ed581d2038c76a5011a022403208ec3310a560474a804fe7a0763f9ac05d0d91f2e074483758019ff617b47fe57fd8bf66362bfdd133241617bc90657e7a262416cbebc48314715f2602280351dce41b4834905d2f4e0554ac457c582a6049c4158837103e5f142fd97111ed95f1627480c8af6f5e9c2418047029e0a5ca05503f8bf640fa7d5c1c503923eaabdad1d7082e47ca845d087082e422a808c4172021383608084831c19544e01a8f851eb63e540aa80471c160a5c2419512af573b9c8348b0120d53f860ac814d1fc1086e205821aaf3f5e0cbc9c5fb0bea481a7bace771ee9405680a85ed202d5e3e3d081472cfe1d7498e578daa96196ccca4fa98bf63ea2bc1d12d0bda44babbed0150bf63fbaba9c5fd0bf64802ba3cf8320b6077c897574181ca037c76b572985ca3dd2b8fd01b212a3c8405580891f5d54f603d82a92a7a406cd5b9094ae3b6864419571b882e436ab76cdc50dda5bb40185717a3e217bc89253518d7a1cac9a85713a3b244cc20b91f4ae1f44ccb85c5fb24155bee191831f177d5bde7829001015641bab79c48f086637f43368468addf50cc1c056ed813602940d856eb8d3e1ac426455bda8961cc4ade56e786460c7c5e24bbb86460c7c5dd56e384965b6618f8bb8ad8f13bcb62c4e917d95b065f984e518053cb681290a11e5a57ac7dc56bf8626518cb57c41f08364512b56c323063e13bc5dc5473858651cc185569b8d06371404256978f0e1fcab47c6d72fa15a262788a38acff1e84b2c87d32ca14a3e2fd85fd251d594e10399f2a05f3ffc20c902e984b196c3278c24ac7f0c8c5fe5637859e2ff27b4c0451ed1019678180e700c958ce07080e71da904e60808138a5274a4c2fc917e80cb444c8368f03051a0b3c0328a38ac57538c2338439887214aab10d8eb01a958463c587f2abdf431c0e28fdaabdb0b44d7255eb811202aa858c1c5039642c2aecd0452aee431aae8c323063e2672ae1c47f147156d67e887f30fde1d443ca8583134e1e84bb655a5af1e051aacec41f243156663f987f12f6e4ad2ac9cfff147241b2ac4d559102d55deaf68584aaeb12242a881650b0955c60d5852a9ac316dc6b0527d896a0b7a8dcc7a10f46179287ecf4524fa43f4045842f2c71379e1bb83711b9d20a626b97971052379a359c1f706ea0dc4085815f262a06a4d4e804f045e067407991af1b9e1e9435386b30f426aa27c0c049008a3e028d9d2310fb248d28d8d1b323620a5414391b8a36346cc8d8828b23ad46ce1448297052646ca8ddd1bb050e4762aaec28b052e445aaadd11d0512450a855c0892c713bbe0228eef215642c404482972f0220545114a27ac56289aaacc29731a954eea9d8030aaab475437a9236aa97003c27784e91a4555262268030aa8b4a8cc0e94e3005e614270dc72b07b20e3470d97309ecb413486881c51eed0b9617281d70382074c7ad42e59c4a06fc0de8f64800f0b940034a5d8a8e297273bce711cee06f40e18f6e9ce3551473b8e70aa8b3dcc82381df21ad550e0fd959caa7b4c14117816f0f2554cebbd99f8815767d405553f382aa2032832c1d11cd53cfe8328f45096a3cfa832c4b7097249f2120c7e90ea21cdc3cf906527e605b43dc94930f7a1a6c34e86a10d4606b43f087df1c3208bc053807b00d20d7c131872706ca090419847df8fbe07fc3f0552f9f5e135c8ff5521ad8213642698fcea7e71fa439b875120ca1ee434d86a10fbe1f84bbd945303fe178a832c7e90e6e4fca7a0ced909ae3d0281dcf5709ae40ea7f4c4b909ae593a789c47b002d131e2638f1320c913767ab903b208613747f3d0251eae3fa4d6a8fe6aa3b) (ReplayFast.packedGroup 6 0x37342768ef388f6005c2fd8ef289db3d9c77890b7216a01142764dcd82b203b46e68ee788f63b8600b84170bea17ec79a87d91e853736023815901da37340d28ee11016205c27785fb1e765e8c7e44ee1890610749254dcd8bf6095693d8f3b04aa43ea276d559102e5e9a12ac4832df105fe00887a11bf2068cc3d80f902fe09542fd919284ab41d401b88c301da011c0a684ed106611ecbce88071016211442688230bf63ecc8db92331ef243a46e68255020e023cc7c817a89db05340238037118603b4419847b100e21342fd91b709da48ca769c6db257920ce2fd922482ff10040bf85fb083a46722adc41d233505fe200817f09cb17ec20e90a487071074851417f806e0564076804702fe0d3417b979d107a17ec8778fbb020e3aea17bc5fb249105fe023815901a305fc07684f1263d00463d08df92fda0bdc07a955b1186004426280d12286442489c861333290346bf680d1029e0e2c2ad40d19e1a4c3cbf680d109ca13cc1c18ee7002e418a272cef5221a03a400b4383808e4c3c1a684f31dc22024033880b10ba229c40b84e5229206941c144e5802e12d477b84451e06193cad743839dfe5dfc86940d18ab613cc1c1401181ea4c3c0d78011227e450c8849117227244d430984b5088a2294428803fae460f5c12a4011807e053c008403fa61e41a4836905f1065004604a81a3261e139482f8047007e44448869105219200e425a810709e6592400894c8807f0254987834d007e454488c914d2292041c1198613096a034444f844489cb4c3c279838320da415c82c9063006e08ccd6b8613109a095a1c1c04707064434bce817e87074c3c1c142f78f4237e417b8ed309ca3bb61478297222537e6b8482a1329a096a272cee92fda3b4c6fc838b09c93ba602398309da74c3c89f8efb22865f2488491390972205c30994cc9bf33c3476a930f00ce202c45388171f2a3b847698df9002e3bd2770cf01002e458a6fccdf91da73bfcbd38f8a89cb3c3476a930f0ab613940238ed289cb131489f8efb2286442427291389da7053c990455b898a41a4773906d20ae418c272c4b90c26326217bc1a301f2603420098ff2ab65fb4461989505ee417c27290cd1f0a44d48a191092272074430983d9174113967c0930f029e156c07184e5006e0d340339151229a45244538df98c2612d4222455b9efe0d347c342f7afda156c17b48c380a20a6c042455ba61e6254279855b029e41a48368833a0ae416483182330c2612d412b964108890bde866905d1f0a450c88482f72271156e7c0930f09ca00dc1c1880920da4164831885109db184cb9144e5a89a3dfc26b846d221d0bde0e88613169d049e3f485830f1616042be87870e761d94272901305060a8414d812709da20cc2ad82f7036230141bd455b836630142ad483388f6120c23a903529c640e22adc8330ab63e6c1a68417204d20ce7f080ed1f4e156e80e8413203d13b67ee8ff11ffe3fac7f6814f006e08cc2768f291fbe5caca718ff889db3fc417b81b31fe630142078ff4824f404c14d82a10506557409384ed0ab60bdc0d88c0509e203b451c883306a2105c83b483381da00d484f8eed20fe426cd6b84b91185156e07696891f6a41cc1a9909689db03b4809829b050613c42fd8a392e0a012484241279cbe156c09384ed01d228e482e835120ad13b6acb8ef4824f557401a8127106620b44418df901d213b26fcc3951df5156eaae82f71bf2156a72fd30f090611d4a71916c9bf3397c1a783512215156e01a8127105a13cc276ca392b266b5c82c42f79fa21e840d3832d2b8a0f8437882f72b02620472644e58e763f443f487750f161e1c3d084e51dd2156c0dc81b11eba26547f084ed1bf23d3401b8ee11da6005c7a88f55ac163b961db83e09dc3011440588171dc137e66fc9023052240126fcc28f052e402a276c4ed0906139c7aa8fe51bf23b927a6d0091e9a3b74022803328165e9a770c4ef0bf65e8c77049959dd23fec4ca8f4b1fba3b6c7f897b71ffd156e3b2980d080206cc479828305363d842ad8fe31f360d342fd90288ab7156c7f8834d1fd53d867b09007090640ac20e9022a00f3d847f08ee91f4e3f8e2fd90209f4f3e6c1c1841d1fc50e0e1c1817e9f3710748034f619dd23f747f88fff1fd63e040a7848300ea05fa774c0e301da3d2a272c7e90b061e2c2c087872aba5404a8981b903623b54ba68f5d00af13c477480571ec2139484f829120e51396bd7883109ca3edc03a8f9a89cb07142728f9d8bf63c9a7b0c28f052e41ec7d38f9c9dd300d451c8ee906a2426c7b08eed2f4e0114a054f5d8542096c19683e12e920afc37883b306213ba651c80351dd23d7483c84b9008a230c403574d9daa5d34bd7883110323e54c0a97c9a27e3becbd38f849f2b45ec7ca97a71e055d3676a97c91eb5544e3f480f9301a1004a89974d11e60a0cc17848312f6465c1a7919eb05f28e47da90758bf6426a7dac34f06a241d27b1cf631f695d36aad905f1472120c4bd9112a0bf415c82e834d20bd544e071974d01da0d3c7c355018f16160c2c08787305e3b54a89832d05c25402c10c3b307c1544e76a955d024e20c440c951330ee60cc27797a3304161de27684832f463c0ac17d55d024e20c407c84f3305e13c42fd987730f70a0c4795877806a4c7c51c80451ed9)))) (q (q (ReplayFast.packedGroup 6 0x42422b5d8ff2dee40ea222c43d010212343d096090c361114be84079ab8a14540088f4d01f20c3c03c856b00220c3c3ad807b091a1fccb7f9599256a2b7c2a4855f29b227ba2b5c75b0fb215ac6fe8f5d95be1fca03cc01102fe3d3407c95c5091a14740d396f72f261f6407c80792dfe422cabb90109e9b146c246851d09cb13943f94f358812066a312c7a10fa60ebc39344458f9e1bb43ea95d70c4a15aa0bfc011088a5e2400884450fe610f4040851b091a145428e817f00f601a405a830f0d0a3c3c226932e82ff580421e8081091a1e8405d91c92c1200a401380250f6e5bb404d985b02fd111600887f3088a0c4c28d848d0a2a147427296ff26263cd2272d63d2392582427287b7268a5c8412d4f35887a020403d830f1e1e3c246fe94e726893c260778f018dea3c02272c43d01021e8405d91c92632582404c87b7268a1adcba4817e888b004422284e49b9b0a0cb4d955a888b146c24685150a3a0a0c21e80810f4211146e6868525a2113430d8dc50dda4c1c04d932e9b9b017489891152e924c32272c4e5091a147400884451fde5a2482d444581f2628c22244e589ca5714c5195b289cb123400880db1e9a11163f9980d268a5822002c0051ec2002a008c7870f1600442728dcd1e7611140778f351e113cee14a828d05263cec8cb4f358f161e1c7ae847b1e693d7679a8f5d08423de637a909e9ebb053400b84210dea3caa79ac4211e2f1bd49134f0989ca1e1c98787870f1611142728dcd01de00447848f171e361bd48364f1ba626005c0a78ef2801700e4405881709765d6400594c89e2f1bd47814f098dea459a775c0811e36423439380471ef202cc0d291dd18ae0b4c8c44dcd89ca1114008878b0f0e5f146e68f152242473c84391d723a600cc023814d08fe595c7ae88069b9b004422297c51e1213943c587871dce3c747b381591e6a000c77081a51b9a00e400294c9102e002c0568f1680073cd402380031dd6424cc1c908c9dc3056478e8f7902b23b827bccf1b145e43827b3cef9224e416c9878dac9ebb0a447ae4f61902e58ea784c4e5088a00443c587872f8a3c2480691cf210e475caae97af08fe011c4188a3900ea3d7679d91829e13004422297c509ca1e2c3c38ee71eba056476fcf351dbe28e47848eea9ebb3fbc893905b2b8644c27aac3af07c13b9e79d8ee69e1328e400b908c89cb11143f487750f4210f428e84e49e03564c23a916c8ab703a4bf3444580221dd43c585810afa1e1c39d855b0a2e14740d784451e023c247934f018e761e1c2be85810f161dd4008855b0a2e14740d7844508423c027a8cc5704c2183c3934f018e761e1c2be85810f161dd4008855b0a2e14740d78f0108893d36ae295b29e770a0cb6a91b09e6b11ec24191f89e031074bb74ee7851e0a5c8c64dcd883a4772222d313088a3bca547c2cd17f911166e687a120b638cc8968047029e1c9c898912708fe00e425a84f300ce2b84a648255114e44a42169107088a11ac11c86110dda5b422adc55b00221fa43c585810afa1e1c39d8a8f1de63c04076955d1e4e1bd484f9227008e040423d880d05060a348d896d5232d2a3e4198a8f08425df2547c15901da14ac77387250a0e14140d38a8f2e920f848d884672b023cd437a96fb178e169c277927b15c24a1279acf3521c648248fe927d23f13cd6076848320fa28e4416974f209120ce989930f1e523bfc07788329e533fbc37a8ffe9dff564c37a97e68ab700443ba878b0afa1e1c3d0843d0102582c2ad8efe9e4f17ec8e94eff9c1a08e4779843d01021e84130825b27e2188c03d97d10faa17d4aaa4e0d9e02557477980ed1dfe069c7068f098dea5672706d0872306475c0238e0c9e03403437a90229dff3bccaae86810dea17ec919468181da421c8c191d721b6011c14884830d013bce89086f52285156e54782391dfe156a773cef301da1bd424182971dcd3bfe11c843d01021e84130825b27e2188c03d97d10faa1084bc9455ba6265d241308e5f27e257142ad4ef3b14e10748f34ee7947210748444dcd8dea629a547ca8f01da3b9c6e68ef18dea120c14b9003147241c2773cdf91dce10848494ee79dce108480c4ee7851e03b4b444df981da1bd42418df90bf6423a6fcc28f14725df2547d313151e03bc37a84f12b252a3e7f7883389e65f9a2add5b3222a1bd4ac944e5810206e47aa81b087071e84c0682a1202637e428b81b91eba06c217bc40706f5095601b861308fe5b720bfc7d706f5049e25f84c1065a1bc4068c7a10d6e0bd41bd403f8096012484140118fd2160c3ba878b0b0215f43c3873b0eca1e8409385170a3a37e4008817f01ea404c4618283007e0344419907508f603b40a680171f390346076815901a23bcc0ac80ed216a420477890b7151e0e0c0248483145e069482740d182b203b477385fb04aa301420b9260807f03d44619013050606bc068907501da011c0a68833007211ec2fd8809232648cc8db921510a2184c01f40d189ca0564809828301da011c068803908f617ec2778ae1299210b4233841d249d0346023815905ee156c01b834d01a105fe00887a11bf205fc2768ef50bf63bde8c9829124653bd614782971b9b17ec8d444ed89da41d478680ed008e0534419847b002e019c7848f271e56229c3098f25088913b678680ed02b2) (q (ReplayFast.packedGroup 6 0x252c3e74eff9dea252c37a914e9deb4c3c89891671e0641b40778f1a8f9f17d42fd929684373bdc39f87d30fae25c403c87a103723f440d887b70236029410d8eff0a5614140cd820531d6131476a87cf2d5a3b7e2b58edf1dea3c9a77fc1b11fa21e84052811b0a2a123479a82f5acee166a10dcfd10f42301419682f504361adcc47850529fe2e2421a852a9de36b14d598bfc9ddb4f4c3164edb9dda3b6a4b8c9710fca00447788515016a3bdcaeb93449def00443f94ef18fca1d04bf6862d2bae1a6ca8b427b84f640ea776cee90dea49c42f7926c9dd31bd48ae455ba6263ca42ad8ef89db75c5c8f749718e8200444b88e4db4ae18b24b8c7d30fae182403c80110f421474226960b03621fcc36880a512e201ac99749718fae182403c851d03621e8400887f30da202943e9960b089a123428a89710b092e6e5cd95771db63ff47a58b011ff52e6ebd58f5a9297252c5cf8655173538fe244947e9c1b18243a097ed0a8a5e1a6fcc17128ae5e1c2a4864a935711d44d54b979dee0a3c14b91a885cb3d94172494b8cb6684a419c7151c991a06015819a89cb1424282986485bf16942d58b9684f71bcc66b96cb063213bc5fa98111799049e3519a3881ab19ec7768663228503263ae89ee80f301e400887f30e7e03240d181a70a56602434040c9802203243f9873f0fb201e406a96fd02e2161428185df0a56577c0d7980901e303c47b2903a81e30b9481d40d5802203243f980790e7e20ccae29809035e14ac2818eff009a025419881270daa12b407887d50fb2130c35a80d506125d2413d894b2bae03b416f84e51e4e37e477842df8ad6139416f4833824e004406487d931fe3d9470680c90fb200443f9873f0fa201e40d78e3f0a55049e00880c90fe61cfc3ea87d900f2049c04a80f12b8a602436a81af0a56140c77f804d0a560cc428184c30d6a0354184827b2bae20ca093c01101921f6403c98ff05ca049c706c7f3301240ea093c7f30e7e06bc29585030a0a178a064c07900220324b7e81270fe5264e3ae8e28824f1d740b887a10e7e1614281852b035e4ad4acc869d06d1032600880c9024e069cc0487f286072d941964127824e032403c80110fe61cfccb481af1c8238a216fd1f923fa406416f90e2824f63fc06480790022049ca7f87f30e7e65a40d7852b0a063bfc18184e91c19049e06480790022049c23d8ee90fe61cfccb481af300214acaae85031dfe56cc4c94eff91e619f40418584819357140644e2981e20254b1095de89833c5c8e740c9819201f404188f30176025cc7f8469898211a2712d09d214e106cba347cf8f9e3ca270dc1cd1eb1383658f8b7917022d24191838d26c5373618f9a4493932c745b88b73168e1b0470d499393260c94bc14993901a28e408190468f9f4c3c9898efe819301e400887f30e7e03240d181a70a561a06bab91c8897f1a0c33d82a531dd032625f98ff01921306181903a897f63fc234ce7120750326064809885ff230c1bd409991e60cb4c44829b0de2026418840c98022032201fc047007d049e8b285ed22c503263e988f30cfa6224154829b00526254234973d0b0901e64c987d900f2112405b80b9091a00443e78079016e10f404087a113261f54c40851b0a2a1f44393823f00221fcccb483df0592069c2298c570fb20bfc22484c1097e123428e80c9009a3834180803101fe577c2ef94e32fb246c4272856b2efa00d409088310d022b5c4e440c980f202dc21e80810f42264c3ea98810a3614543e88727047e00443f9996907be0b240d387d905fe63fc7b2851d05c24c0422987a1087a020428d85150e4e315c22480b7091a178c2a497d9024e0c1c028803101fe139427480c8824f123421e80812602178c2bf80b91186049a064d5b30ad65df4090882b103e03247d4499380f2112405b80b90a36123428a8011132605c4714843d01021e843e9976493270bfc03c8449016e114c28d848d0a2a1474008899300fe19f4342826309ca5e4a4c9c43d010212344c9858486073d7c7ba42ff8f4210f4040851b0a2a0bfc3e8872700f21f54c40823f0fb2112426084bf016e02e4229848d00221fcccb483df05920c0c3e7c1711c510b9671282e51ee6077482343038f4210f4040851b0a2a1f44393823f0faa123428e87cf00fe01ac0a4857f0cfa1a1401880ff1e524c4c6e694e3060213cc1814dcdab663ba4278880c8f9f16146e685df0a92577cbec8f612b663c043e74f619186034272fd5a32b9138a61cd90b90eba0e14036932e9c1b569c19642ff80f2112405b843d0102146c28a82ff13271d6c78789719ae64cba17fc07908a6146c24685150a3a00442c2807f02e21a1422482fe8f9f5f9c7f742ff829201ac03f80b70fe619f4cb483df05fe1f9494f87cf0de227ba181cf0122290bfe989843d01021e843eb87d331021c9c11f82c905fe00c41818f8101fe3ca472f95b3101911160de81c7039243da0bfc99312e2600c4b640b58eb61f947144079887a020428d8515002211141878f0f016a01a403d807902fe123428e96ff1c1a1a14226843d0102146c28a932f1e1d3d7e210909c9c1b539c272c31308423832222c51b091a145428e8011088a13922b5c1531fc101e6ae2851b091a14540088079088a01ec07c86850ad6069c7a6cadf2d2d186e7af8fab039a) (ReplayFast.packedGroup 6 0x5b2c99e83e5009601248df4011b3a61aa434d84c3009e2ad472d8cd733a61bc4b6580571c5208640d38010821b005c2be873b00060594b3f96590e42043200bc7e90eea15f43c3873b0006059402787a1087a147428a808126061c9cb3f969d002e396a11ec73334b5005ec758e290432025c9978449034e015cb658cd700230c7cbe383cb07ca50748cc40038022000c00b817105460e6a00bc003002e1f6411e43b7804e1a0200bc003002e08f6ba4837a82ff1cfc131852b010601fcb3740d789224eba032d4a1092212fa00bc01700060044032851f0a2e03563e987a11ea2027e3e987a10c121c9c11c87f3013b1b44c2840658006005c3e988332e920e0200bc003002214542468017016a01942c2807f04c5019600180170eba019203cccd707ca5b2a032c6230fca10f4040851b0f421f9cb0586f10472274a00bc43d0102000c3d087d32c16315c00180112c0201e428e81b9002e06c421e80810a361e843e9811b0a2a1894b05840916ca08e43eb844d0c460294018804d21e605fc4ca909d0842186a00bc43d01021e84bf982a101ea5d2412d832d29ce0afc378960b0fa60c42001c06500f2004400180d70faa1f443d08017098a035404e81b502e2583c9dc87d50fa21f64b7e96ff2c22161485c92b5070a1a8cbee83410612027a078c2251295027e6d6978d19ae5b2c85889c4813b004406b800302e21e843e887d500f2005c26287d92dfa5bfcb08858521721cfc3db85030bbe0e142958723034a03c4a2f809f01a50196008800301ae01e400b8065037206d428f85170256027206ac1712fda38341b08df8813b13140b893b90fb25bf4b7f9789073658442c290b9294269d403685d92b3e3be4b298af880cb13140b893b90faa1f643d096fd2dfe5e241cd96110b0a42e4a509a7500da1edc2ef8ef928e6034c57c401782e21f543e887a1087a147428a848d0a3602040dc81b10e4e16141db85df0bb258443db988e8007000c06b87d50fa21f6403c80110f423b9c28f85170a3a05ac09581b51c7e019477582f501aa1fcc95a869d0d421a8c393843b002e0134103809d00620d1c11e821b06120c3ca6140178c8a005c27640d585ea11a456c87d10fb21e843f992b50d3a1c9c1a084c51b5a5e3466b8eef07ce3f12032c07901ae3b9c28e801102d638fc26291611dd60bd432280d500c93bae00180111eb93b9e001807903713b860258f689dbf55747ee814f1fe136b62ef903a97370a4c51c49ef8bc6517cbbd405789d2664a001c0d70faa1f443ec807900221fcc39f87b707be015c31682f500051306bda83018832108491042f589221a14bec807f1c7d000e03c82f501ae00443ec87d10faa1fcc3db83df00ae3bd439f862d0602145c0b581a51c7e1fcc39f8645002e3bdc5cd87a113563b842108002860301e477a8b9b00223b7c79d8ef717361314bc684c085eb035c00887f30f6e1cfc03c87d90fa21f541ef80570f420bd40d283008a8b19f42344301898a1f64078832b06f503c6c7f80f085eb19f46f488330a561514bab82f480cb13ccbc691671e0641b46d6914280af1cfc3d0843d0a3a1454246808103621c9c08d80a50436161403f806b029219f4a7180570d0a575c226946b2dd9015e39f87a1087a020408d80a50436538c9a2864500ca2e6c21e8081014a046c393830131ca1124b298031047a46c401f89ef2f6a40bc27880572e0927be37a97fc860310f404084352f1a1adc4f7837b060240fc27484ef00ae325210dc5df0bb2066a06bc21b1dd6035c7734ef9af1a5b2c8ae913105c64472773c0111df1035e00880791dce05c4b7e96ff0eba2d9494f90b90d361aa41c2991f01ae132c41981a501e13bae008821b0f423baa77fc51f0a2e0da2775d78902e24ee4b7e96110b0a1cfc28183691e4e69d2773c1710f4210f428a848d0a3602041b480b50b09130621084c0802f19ec00b44c189823c4c7954ee19dee2e6c7708efe802f3cec3318ee723ad000e260847b002e3cac37a8f1d00063bac12a80171e0d3bfe8e780171e293b9e79d8ee69def05340ac8f79210d3b865cd80031dc13b76305867b34e9001625d80049db70f840da4b9b81d65f122adc0ef2f8901962ad86f500c92656ba6899492e300d401b80331db90196889914322623ffc1a88064843725c410d8b9b00221f9433d807915fa3b6c77a8ef7034a3be63ae95989c4b13147124ef7898a39043f386f11c493b6e57e851d0a2a02d43f292f91dee19ec76d84192f252bf633e8afc9def19ec9898f090ab53b560149890973701e40d8816b0a3a085c00887e50cf62bf477f97931e2e19ec7804afd865a1bc43f3875b08d30c3c17ad3cd0b09086e4b8807900221e843e98ef71e52086c24886850cf601ec03f82830552182cbc3850308d20bd428e81a5098a2e6c0dd820531d62bf4712d6ad2f252bf626296ad1e3a3be48978afd1f052e6e262949d17363d8c81d4b9b9c4a40ea17ac7a100f21f4c794873f0fae00440dc852b0f6e0bd4c4781bb040a3b545cd85f50bf613c481e8a39217d11a603c81b10a3a2d9420484c501ae11a2794c73f07be4ad40dc81b50d3a145c181c3bb0e4d086e10d851d00f20c0c77a8f27af261bd43e74ef59dea1bd498997c51ece448278dd89506de4c1a78bc6f51e2e06f40e190c29e2f414c0e490fe9e03))) (q (ReplayFast.packedGroup 6 0x403a56cc0030706027c3ec816f13a6160411682fe95072a0c1f04ab59e3e3d3a541d4431569274e001809f0bbe1f443ec81fd07061fccb148545010612344e989d7a56a157c06449d3835620cc1bf49c591865c1a3e7d22924663edc84f90eb1fd23caa234c5171e350876ad184ef17ea338469e98251941027e0018469138a1dd4c7582410f0e0e0c4e9809f0352067c7149763043a100c3e796fb178e1bd42d395a324b11f3e80a87cf0d56568c1a784e9195d1aaebba91e2813f63ac10f86ab080607c40db851d098a027a355c7e70d56618c3f3962d31d605fa4e9c00308d209040d0956707c127162348775134363ac19647d387960c7c5db44698fe611a43e9850300061fcc1c1873f035614ac20480b493371cd430a997f11e11f4e00183830fa658a24c9d18d23ce0d348eb497b92f6402c51c907a8fa7020ca6d86b396ca10240644383800605bc3d0804f07061acc3ec87d10a9a5cb408a837d0fa61604ad2822f27c24f423e9c00302de1acc2a683832a4513b637a84ec8d670e0c00186b30e761e1c2be8241306e56d2359c00302de0e0c11787a10fe60c3cbab873f0aa61acc5b287d28d671acc1b88de92c1614aa3e9c22f0fe603dc10f87e72b3258b41ef809e8f9f47542f691d28707000c0fc81f70fca07d40f6804f0f420e0c2be85810eea0904ce998eb0d561aa4352846d156a1f3c28b851d0352373c21d80a7265d1f3e35286a90d360cb41f081b702fe02dc261960b08924cba30dc31f0ff911a69ea92b48707000c0fc81f703da087c3ae8b65253e559cacc81ad2c5a027e02b943100235b2cb5687fc8007000c0b280110f16027c2a68301adfa161204fc0110006027c3d083630eba0d9c94f86a51b9e1e2cb7e961113362a0a04fc7a1087a145428d80812bf901960b296fd028a161200bc031066210ea008c00300221f643e8809f2e92005cb96811506f9005e00180110a9a027c015873b02ca0434b9f87d100ca1f64ba480170b021fa41c1820d060e0984a5193f10d464d64156c3e102ff015ca1896cb063e0f2cc4e409f80060594008854d021a027a093c65b0caa13a46b1410d8f0e5e1a04fc00300225cfc3e887d50a9a01943ec8165009e1e84bf6809f02563ac4c1b810d0b021fa455a81270602373c1b9989508da05fc15643019c3e39b2156c1bb0fb20ab4042830101723b6a180c30708d1049e2a6983702ca3ac4b9f804f0f42049c0b2804f06e6230c6e780f9235d049e9ff8723024e021407c8eda824f0c040939ac2860301ecb478eda82ff00e401b91912346105c886410d8022000c2a6809f306e05943e887d91d62147cb9f87d500ca5fb402787a10b0a0c3c3f98083066a04341b98dcf0d3a387c95a410da7fe1c8c1a1810d024e1b54523410d860e5e34b6596ad13ad027e0018011013e1cec3f49303009e2ad4b9f8624813f000c008973f0a9a0194bf687d902ca16141878083066a027c2fd830131b1027e779809f082a3ba204fd1310c46186a032c165009e10f428e848d0a3602040d985852f1e1fa455a83e0805705942c280832e92096c0159659002f08e43ae837c8023004400181650f42043400b809f2e9205fcc4a851f0a2e04ac0329658813f059424887872dd20a9434287412cfe140c04f417f8006043400b80112e9262543e7857d02fd1f3e0088003021a005cba4989502ca5964284817f0e7614aa312c3e10365043600880030f421f94390810d0a3e145c28e80650c4a60da032c57d0aa61fcc0328f508c4b00443f28721021a1474ba4875d27aa1892180c6f506011c863c380d6821b1f94008810d2e9205fc3ba99d30d361896a518c5706f905fe3f9873f00ca05fa086c011000605943d0843d0a2a146c040810d2b6a5e3c3f4855315fa3d445b2845313890436001810d08a61134312843d0102013c3d081810eba4cbcb05410d8022146c28a87a10eba3d42008c00302ca004408687210fa612443e7851f025659642a88e4d2fb11f4e39080030f9e004408697ed0fa6059409596590a3e1e845b28a5d065a3c9c76e47cf80060044390810d02ca264c28187cf0a55264e6f4967f0f9f1cfc3f94721821a00443f287210cf61d047764721821a004400189a11326154c3f3869b0d52130c00187e70de21e8428b851f0d4a1c9c1b997ed15fa3be4bc987210f9d264e00180112aea268409585170a3e04340b2804f0f4216140a3875d16ca4a7c9ea86a90d4a130c21d8727265e0dcc0c0821913265fb4b0a8e251df126860868e410fce1bc4354869b1066004400187f30e7e14ac57e97571336020c1be8ecd0986009c05d8e252d5a60b2086c0110006059428e848d002e1f940868afd0b0a154c3f395990de2268433d92fb00ae5ab4bc9862293430f7c0b2848d0b0a154c3f386f10a3610f404087a12ca25eec57e85150a3a013c9a289a1036238a410c96d7055a021405c89c5ad5a5e7a4d0c1a70d0258b422a4721ac7e0c8c18f865b17891a060a28ed48c4b06c4ae282188c473fbc4d091208c3713a4654865b195913b64bd919e821b00443f940959b7237046d74017887a020428d81650f421f4c52e967e8023000c0b2804f0f421cec3c3857d0b021dd43f480172fda04343f299d30d361aa435286f108da5e3c0dd8ab50986004428b8dcf08760dcc997818104320254786846999ae) (q (ReplayFast.packedGroup 6 0x5fe7758ecd05bd00ae04c8383132606cc0b585852f0e14740da80030056100c205961502fd00ae18080032b1a440cbf695c50056084a4c9c0992c52536c55a830f00060c04bbb81f903fe3bba04cc0990e762b2c9e0899300060e0c78181b51e0f577c5b9903a9e072b2c04c873b0a0a5ddc0349356959702642f14a7994f216945654c4f989e169c62440998b06160439d87510706000cbe6809903fe100c0da8f031e0b03e4999806d00753c0e001817f99ae5b2c02b831f079647a204cc75100060e0cac697cd1e0606d4b81809902fd3c0e2c185810e7608b40bf803b00da0cca780c7370f793be617d933a9def5afcc0f4ecd858a35ec0de8ecd0dea431a77ad0fd250d3ba67798f3f137d10c6ac883e08707000c218932d0bc610c41c1851f00063ba43dc4ef39e421bd47a44eef92620322776c06f00d616125c4ceed203512be20183e08707000c2578b8907062ad447981b087073bbc3788382971312bc00184310e7e524c3dc869b1dde0c3c77987191c822e24b0481b09de710c439f80030f721a6c2578eef29264cb417a85e31dd65f3476e970e9ddf58a4187848d1c821f7cbbb4eed8dea4112218c003086126960df8fc6895f000c62f84af0a2e1cec4d298370006178c81d81ab16e601349ab4eeba4161bd494d4ee98d36642a4d2c4af000606ac3a889a52f9a5b2c2fd961a934b000c3a897cd134a5b2a5b9d80b16e63df40e290549dcf5b2c66b8057332a0c7c72796c69dc3586cb654edf854a539a5b9c1bf037a3dc216fc2df16e6169c5b54eddadf61694b714edb89e246cc8608b9b20813b5e07a803a895f000c25785e3265a1d44a998de90d5224cc7aa87e09dab400421090249d9b6104872499b93365c7a758c397265e5bbc3c849d9863e27ec2d589d8899b1c9c1b4836f265e1e4403684cc93373c142108f2c895f102400187510fc21a6c9f18431ab1e0f82163d6cb19ae0ae416343b58cea0212163d6cb19ae015ccca99a90f3a1aec445899b2a6a11ec257843129910b169849132823b0ed416382c5023937ce2d38df29c9b41a40ee8f909c7f2f1c2d396fa9c53025c05d4e25831e6442706c4a7014d1aae3558a829bf34bec4768dc1ae9210da6dcc69d0d5a130a6d8c415224535c634e86ad099511a67e8846883235b3c0c8953a9adf0dcc1884d69a9465f84a73960a9ac7577c1724d3d89de321269bc1b9036e32b60b797729887011c7704bb78de21f5cc8f4afd8a223b5256cd8d915da106490e499382ca264a55ac0832be1275e154901293a7089c570430182e20c024c9c7a1028e1d74b2847718662274a3b7c65b0caa34da2b5c56b1dbd11b6244846c88d3582c2624383ab0a58542c24259b102390210ec76f0df21dc2086c2b52e01035630086031b61027ea5082592a91004636e8d708007000c008878b2dfa584452b80652c521d74204873f0a06177c05a95712b310046086857b0afa140c008809f0006087428f851d070603543f98adf301205bc117807b0d0a4f8420380572f1a5b2c18f8992870704342be801107063d3455a438380060e0c04f8011021a15f4234816f045e4f843f9807b01e6275a10ec10d0af615f4008809f000605bc10e4ab585ea310a4e9c741349e00c23e7c37f265e112441944698f9e191210ecde90a0608bc3f980f70e7e2b7cc04993b036e14ac22a94591da90436001816f021a08744e98ab50a2e0674376809f045e01a439d846933a64d5c2f14ab5800605bc086821d0c8a274c2c0873b2c5525ee277827b84f62f341ed8ca08d57568c1e58d0b2f662fa2276c6f5178e56f4b1f421d800605bc04f89d304821dd439d810d00220e0c276821c84f70f641eb8bf4843b05bc11780f701e601a403d93e10f4225ec28b819d1bae1c9ca7397ed098a562c9ab85e316ca03241f1827b043a1aaa4bdc16f045e03dc03d852b036e20cc28485050bc609dc1c08b650336009c14044ed813e000c4e9838300221e8439d87750a2a10f4040872704825a741a1816f045e01eca73851d01ee03cc9f0810d15b2101c1b791b109da12b49f8851d02de08bc07b80f301b64f844bd80cd1dae3eb455a497b92f6264c5db8a8295b30dec0648ecd061a5264276c05719ae0f2c2768a83a30a472c1a8900e93a7000c0b7809f2a45259e65085a7192d09de1fe95948023000c0b7809f045e01ec03e93e10356087c13b87872d2e5e1c34283df27da0042066c323063e2ed2008c07d0f0e01ec34297572d2e1cfc295844d0d06335c02b86ed00d237a43d092c50022101c06647cf8a921f9213bc00302de027c117807b04ee140c0d58de90afa1fcc39f8f0f29ce1d6c07993e1034206b41c187cf0dda191478d85490fcd1f3e3f993450a061cfc295875b00f64c6cb9e87d90faa032418689672a965e3402b838d0f9d09de001816f013e08bc03d807d03420e0c187873b04822a0c1f086452b060ff4064409f800605bc04f85df021a274ca6d8dc5312a09dc9b24a83835658aa4e9c00302de027c2ef810d0faa1f443ec81fd03e60e0c4e9873b0b0209045418ad90f425b7c1bd837f28864dfc1a197490e4a4d941419aa315fa4fc40bf4afd995a2bf402b81b70a5602dc1649880995b14740d484c502fd2bf64bd899315fa2edead184e91ad2193c6b7497b864e1bd4278897a95fb3e9484490dd20ca) (ReplayFast.packedGroup 6 0x1e41038003055901e63d08003005603243a8836f04f61b5c03c87dd041203c43c685810a2e147c0b5973f0bc60c0c2cc860b1b8a19d498380a50d6e02140cc819d047608fc07e80d105910dbe0d28f008607032428e802b00f208242f185990a2e11b421d80f104f6160433f806d0fba147c3a887a10dae4e1c51494010e4d06660cc830284f7032428e802b00f2000ca4981a504125cfc0ce8f3f207609ec17ada5122a501e607885810192145c28f851d0ea200ac00187a127ca1f8434d86a50de2673c39381a505ea5024712807885eb19e4a73862c81e3000c62f8d690192000c3a8851f0f221e847568efe8193000c01580c901e213946f4836f1d621bb43d08ab505ea384c36992fb046e1ada272c20927ca575a078c0c900062ad418780f10056067c19a8ee688d31394bc695ef20750dbe064802b061e38a4078c0c9005603c41a3c207061e5272078c0f1019200ac001836f068e1244758962927ca06e41d984688a8b5d2497d44699d621d64376860b0f420bd426286d30c3a6394c47434781e200ac06485450372000ca43982108d2032407884c5091a16140b88449000600ac2a2973f27ca680475f83468a8b58a4260c48d098911a69f880f086df03c4001962d32150d1e185866308d217ec4ca430ba18e39ac82242ad926252ba078c347019200ac001830f0d561b7c9f1873f195a0c042a294930d361a8c35c84c1019237a401587a10fb60f8c001830f195a0bd416281730bc652742cb87270a563c6c19b836f087a03c418582ac8983524c17a82c527ca03c426046df81920c3c1a383e11a6d1aae0648ab500565cfc001820927ca0c0477744e5af1a4602266c0cb058d0d1e015818f068e178a234cf4522fa430482097712c3d037e06f80e51db10eee2d585a518d90e0e191899a858f42540c9ce6b203503263d0802b0ea20e0c3c080c9032625ec0d387dd033e025c3c684912e7e000c6f4939302360eec0cd84e50b3214acaef962b08d26224163446991da112426643bb8ea20e0c3c0802b1bd2000c064897b034e4e4c2c1819f0f1a1244b9f85af288e0eecb818f05126656cc62b981e855b5b2c66b8057332a4de439a9aa48327000c0158383019208243a887e10d4a1a6cbe6878109221e842c18f05034e1eec156846900560e0c3c680c9041207cc2ee875100065f342c1878109223c143f081a70d361eec15687510fc21a6c3dd87a10d4a046c35497cd0eca20cc4768449206601b415281930d5638fcc8a42ad83060ab2234d60b30fd0b1ea318acf2d5e611a064c46912f600ac00189ef0192521c72d40c980560e0c4bd846913de1e34b9f856b0fba0f8c3c084910c9a1d440018de903720f2406489332c560cdc1b7864b007e2a0cd48940912620a0c152855b0dbe25c41634a8392f600ac23489ef0372000ca4983e0819303242f149ef876606e2234c97b01920e0c3c087510f4227bc709846911da00ac3a883830f021f742488cad2bfe0dbcb15864a8d571aac72f8a8298af38fc76d4a83a01e472c5419185051e5f6c0aa971c93df0e0c4f786750cda1d443c0802b12f637a43ee8c570b2e24cc295836f3075315e015838313de19b44bd8de904821f7406487810ea21e841fe86d7311d27be1c1802b0192178c3a887810f4237a408d8933195a01a4aff818d06861dc24bdc3830f1a000c015973f27ca69347774079ad9601e44bd831f23b50d1e0c1802a800f44cc7cb906f000e447a0c9c193068e00c2064c751070600ac001820927ca5f343c6973f019200ac1c182090b06081c0f9878d09225cfc07e943306f5032615480c88707000c3a8873b0f2200ac7728f0913de1e846f48383034e0ff4272836887071d4439d802b1bd2000c2c1838327923b9404b8f0913de65743f08c5712661bc42248f05265e5744b87438380061d4439d802b1e123b940d389ef0f4237a478b83fd09ca0e0a78bc02b1e123b944f7973f0006577c75f903a9dcb000c3a8873b0f223b94784802b0f4237a42f1859706d13b964f781b900061d440158f0932ba1f8435289330d36673c7724f0980061d44be689ef065a3b9e16285fb1dd527be3a8802b0006067c7848ee713dd3c266b48ee78056000c3a881f302de2ba475687a10e760e0c2cb85e29ad3000c01587510fc21bc43d0873b0f220e1c7128ee70e761a9434d97211ad13ac62488683054a5e92709c4a50bc510c60a58155214100ae01593010862178a6e1c51d09892b0ed668e12895f03acb194431881200ac25780031586521c62b848d2c5216140d981b102ca084c218970298af61fc72087e084b31c5c12c44af8056000c2578ac38a3a61fcc8547dfa18e1f4e37a9094895f16040158003095e370c3a897cd0b061cec98094870f4206ccb1581b71bd21f7c0fc81ff016e3c1434d86a90dda563426188ed087a582c2248c5715861e3433f8eb10646033437987d309d93ac6355953c95871e4477590b91d6243ccae88ac323e646d431891fe9e071bd493a4dc3817208b40da44af8ea212bc28e8acb835e1312257d4871bd212bc3d087e10d361aa4b1684c3330606b4b05844932f24cba4f7d62d0fc11a261198688932721040be438386d21e4204cc40f23e900ae1c18993036600acc1b809902d65e1c187851d00064e4c565977b13de1a84a51903b2f1a370a565c0030a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a042ad85fb20de44cc8a2900105265a22162c38d00ad01e62ad856d0362147479f89c900f215243b784f10bf63bd20bfc57d12e21f7c2bd857f12f6001c10489710fbe00fc2978ef30ad605fc2c382c5029a35ec766808b2bcd0826003857d12e200fca4986ab09221a1433d829f0ebe4f8c39f869b0c961524104807920751aae4b88ee68ad706945c497af105620dc09c40078afa25c401f8007035a05bcbbb81ab034201ecb7f93ed2ac61aac77540078afa25c401f86df0922521c2bf86810fba069c0d780b9016e15aca1980d316e664742fd80068fbb140c262851b0a3a114c1f081b10cf61d7c3ee46df8afa25c4a4387df0af615fc36f897b834e06bc766957717111b7e28182c51dd6131436f851b1af617bc331854b0fba0f82480ca3128462e12451c0e91e25212636e8ed0822f1c9408b482f857e4db23edc1731ced143e3cd850e8fa71b0cade47818b86355a37ac5cd2aa11bce39b93be8d7f1b0448044b18d7e12c236bc14d11451ac60228a168d3f17344244139829604e213bc75d04ed1a063c697888c7b510c52346298dc26262276c73d2a55139e39699aa887703945174431a3ea43940ed920c87633d1c16791ac858f392c71681c31d9d0a7688482cf1df501961fa8064842f07240e68f6c841768a48bc4201aeb647d2078ceeb058e0b12064d4231ac102d61f58c4480cb50d41d3403f8afa02d406481af035606940b895b700ca5d8414182a3053a4d0c28188330a3a147c78697ed0ab60b147568d7b098a3ba440a80f106d2085c2a497e5007e26ac79f88070592053486340f18f3e0f8205ac0c9016a15f42bd817103760194bb08b892aee1f4caec40b59bd215f4281897b0fe214ac2ef8f0f06be019405a40c981e206bc07881ad12e264744b8857d0af615fc06486290376032c76a820b2aee41bc21090a0819303244b89945040210c41d88628886315f42bd850312e203c4a4394930e7e14acb04807b2ac63b9a1d7da0d0bda1e02163c5ef0cc503c607881ab058e25c42be954b00ae0e34ccf42c79b8603c2103c1450429081634f86b1099503c610289710af615fc06481bb075e08b407882c7040e07ec0fa983d0bda1b5a103c145019215fc2bd8971040a0ebc11680f1058e06ec10343b187c20ffc71f420789ce17b410342c7837615340ff81fd040e0b1c1d880852d5a65dc35540f192e20ebc2bd857d0afe140c0dd873f292614ac6fe80f1028a5cf43af867b1dd62e24abb85ed087503c64b880c9040a0ebc11694930afe140c39f97d5050614ac6fe857b0a9a07fc0fe8c4306f650cc07843af840a25c42be857b0afe140c064994503760f2425694870c7a5264b1684cd086213b41d7804d03f607d404282c7307a1bd4aec867b053e592c3ed43af879225c410294870a0618f406484ed098a112428d96eb293237a470683af2d864b121d7c0c9079225c410294870a0618f425684ed2c5a1334262851b2dd637a4ca281bb03ee139c2af83e10fb60ebc4cd854f0e4d157e1ff83e089db131421e962d293212b40dd854903fe07f44cd830d0de613b2218c1bb00f6036cab18eeb1af63bcc5c4808b015a040c40b8813105e20fcaf9817d086205542c481f92aa913362ef93a4840f3f5c9058f451dc20b841034205819206c2100c2130a9a0862064c1a5019208040f78971040a06ec26640c9830a069c0d080c88413140c6fe8aa8819306942bd897113b2524ca43873f0a0614ac22a818304121a0406497fa8413060c0dd973f041264e42af82c693b3060c1f0492f9e8a41047eb90c1125e24b24cdd52f30252656065971292f71ed43be87f292e315f4419c0030fe11f763d2954e8fb761a42da96fa800f44cc7cb80e1000d136e04784da8abf0f849f194870abe3b723ddd4bd07c11e062fd917e8edf4514899906f22de45a414990668c5317ec8994383a2de40048a290d908ea18a2064c0c907051b7e2568ef3098a37c428e8b888daf48d4905841524dd1aae5c48d7b1de610c4af9867f897219e60748de48cc74a74906411d823a0f1a273c66320863d1c91c90c5241a139c0748b9a81e32e246bd810301e10ec6028830713b20b1a12ccde90f4a0ec41d782592c1661fc3254675aa42198e8628f4722024a64bae8fd88c7b1d04b2e45978b2e3d0c25b92788c5b0fb41f48c3a85931dbc164461da6924d3c4dd459989723c922cbc4b9096a3cf2272c69b0d460c2226ed74929ce0df2257c31f06462ef221dd0910dea430a12cc63d04b10dbe1ee83d119c10d1ea0a977a86071aec3608bfc80f301e486c906f03aa45fa03cc079037a070c86242c99a8634ea156c1cd03923dc213dc0f72eed034662184dd01a228e40819054847f38fcd06423b81c603bc7d742078646265a0efd06f22fe077c7cb41999f5e48340f191f481fb30945fe40f19de62e24bb880e901a328e49f990a0819312bcba04079a0aa0724880402b8056000c092402b805603240d180791b86032203cc07900560d1c0648079005605acb9f800301a21774bc3819d01e2182423440f18056032403c80d10bba06740b597870a3e1474b9f800301e218ac23440f1819205ac03c80d10b0a145c0158599289e3bb43d0875d0a2e147c3938239145103463ae80c900f200ac0b58003061e2ad4bc385e303e65f341978ee680f300ac06481a30056) (q (ReplayFast.packedGroup 6 0x5d4cad685f722551dce3bd87730e4d1bee28289da8ab7156c37d43dd97ca0f746474a2f84fe0dea50bca2f0bee285a523d28f22f617dc8ba4a39838e072c7b54a31946217cc2f59158946349942f79156945f285c2fd9156942f49942fe91588ed71d14b31876a8fc71cdcb4e47a98f521f8a4f7d42d19c527662d2849729961b744e4c6e719d9271668084ef19b126fe3ce8ba892771b74490475f8ebe24ea4dbcb67079a2cb24d5d15b24ce17e4935499b87d22d823dfc7bf15221fc24c4d5bf33cd24be20e84132e2a1db246cc8d932c51c6e38d892e92f71ceca7549718d96574a4a4d2ef0ffe53a249dd2530bfa45323f1c7e30bea24ea3f1d1710be245e23d4c5ed0fc51d7e2fd875e85230a443d4493b8bfa4a32497d17d252217cc94c492d8a0a17a42ce4915a4d217e48af48dbabfa677a208c8db0822103c89048dba26e106c89248d98bf617dc8bb48338e7654623f1c5fb0bee45ca38dc71b25251f762fe922a8fb71cc4b5947b98932236cd02476f8932236ccc4475f8bee452a38dc5eb0bde45da380c5e125310956040825515c2396237dcd4b0dbf138c6bb46d795da2b6489f46ab896a0202345c3e7152919d6202837a8ad74ab4ce2835a8abf1d141f48339332e4b022a9d80525e255fa2a7c3410a9e0dfa0b8c1712771153e0b896ff2dfa42e44db43bb8776313a2a5c6cb056a1bea25fc4bf038e07147e044bfa15a072c7b64469810211fc2398ebc88030e34b3e9805059e222443d943a875f09d41bd4383a7be5efa195c22507de456a185c4972ffd0bfe1f7822514be4e6a020c5a700810bf6201991285f70fa41f68b2e858b1ec434587ae824f169c0934041b48e0fa42da8d8334b225642c687ff008108461f299a8840f3e643618e79129d049e9b487af128e4e6495c893a807b1b1c01e411d96de138c5bf40d1929e2624d2f401b8dce1b3415a98052abe4f7c3809476800f006c34e800701a20474093883327c5049e48a832c823b006c068869d0afa1fc49f140d180361ab434e8081087a130c304857d0fe65e34cb84079b36a1ee200dc079000e0cb42be88332926006c19582fb290e4eec33e80d10a9a0dea068c0070afa15ecbf783af27c206ac0fa81bb2f1a576200dc0790afa20cc39f87b90d42521c06881ab034a5dec08e854d0036179c5b98dac8037001c19684050035047606881a5035615f441982070aa5034603c857d10661cfc3dc86a30d3615ec00394932fde521c33e832d01a2153408e80fb138a4f8208ec46903765e3418540d1800e01e42be8833290e15eca49873f0a0614acbf78dfd277619f4bb883af27c20684cfb8145050613cc0684095809a3b5a03cc57d0fe6001c08e854b00f202540268ef92786527c17e87e1004e00941a385e6812b001c08e80790d0a152c2a6857d0fe6140c04a81a7065a0f841d9818f26ee3afc2b540958d0a1fcc5b9903b0d0a4b4c2f38401097d01e62a6857d0afe001c9dc857b00f203d410882fe80f32764ca581bb0a92152c2a6857d0afe001c9dc87f30af614bc03c8095035613ccaa582c51fce39ac85040958a9e001a03cc1bb0fe6153c07d81ad0356230c9f680792bb20e0c3248095024e13a42d38d5c8a9f153c109411d823a15f43f98553800e1a141d7411d8afa655408e857d000e0c4c1e4856d0d56087c2ad80572a960b143a2987d2581153e2af832c823b27640dd857f0a0615f42bd80070d5603ec0d681ab118658b426293ed0a361124bf7854f009a07d40fd85530e3604741f045538c8e38522a7c57d0fe614bc36b854f0aa60e0c2f686748daf526470684c50892146cb7585031ae64b12355c57d0fe60eba17ec2fd26751a160b793e08ad7179c4808fd930563d1a2adc4ef09d2349a25fcdc303610e0e7eb928709ae24ba173c6bd11b10b8e3ad87e2842f3ef410b90bf038a3f52163c71506f907660ec8f88855b515417182e71f4509664a487b0847f11d4a564209841208fc0e981d71ee108fe7be81dd20a908267e390b303a243e20efc8a908c507263ed8e712842072470d417f925a117c41e40f1902a26fa065c1070dad001e4b880070c161824756857d0cf500fe01f81de80f358b49f686850cf60a7c325403f855a67b2003c007007e151c2a6807912e215f4aba80f1035a05fc2a981a70b3a1a040d795df2b661564b8783832076646c1638ac514ba1d0433d92a31db901e6078857d000e15340b295750aa6151c4b8803f02fe032c0d08113047e08242bd8971007e0964342867b00f64a8ca4e8ee100f20b7a12cd96f07c108fe3cf94930e7e4f8cb6b94490cf5032e2be80070a9a05fc078857b2aea154c2a38971007e1674065977700f627e4ab194f929264a8ccb7840d1dc238fc21882de81971a04326957502ca15b40d8810b0a3a147c11f8f3f13920b1c6f380cb086108fe3cf93e3097e5b5ca244209831e0f820bfc971000e153433185ed1dd503c62be80070a9a05942bd957512e200fcb53948702fe06b407895df034e06bc05c862527da5c3ca19867b047e096418340f18a9a25c4078417fa90e154c26296eb2c160d041f0407987c20ecc56240078afa25c401f800700f206b4bbc97770356068406d96ff2076614caa58323058a3cb203cc0070afa25c401f820902fe01e40d38f0680f31a043268971007e01e40d2991d12e2) (ReplayFast.packedGroup 6 0x1a4036833484330864b8480950e3a05bc10c8add0ca64f84040843d1b72184c34e8a91271e1a94307860d0e2e37a46eb812b03fa07ec01886ab33a6033c7b1862d1d191c5e040843d0c123a747428ec71cba69bc1a693f9198d194e38e80950ca608669c386130d3a2a4438e87910e2e1e1c9c79ae904311efe0d48de884331a743df8081087a36e430482191ec604a400184b51a711c5e040843d1b721a7454880950e2e37a40d48ec90d56131caed47918e3a1e343c580951bd2573c0d48e608ca716044914613812a0a460d58de8812b1e4472880948253020472a86131d49025604a81290e3a1a74548938f010210f46dc97091c921e1c3c8876500721824305860d0afa68043298f631c723a0472a8ea501da0564309999505211e4638e878b1c911c5e38b86090c161c447b087908433020421e86091d3a39d47638e5d34de2a3a094c71d1bea02543c58e6c812b020421e8de91ae237a4305860d0e3a15f4d0081290ca65c2404081af012a1e2c3c384690432274c56187e91aa217846ef8e871d963914b2b8a2295871c740948de9012a5c24305860d0afa680432981af0f161e1c23482190d563d9210cc1a50102390c7428b971bba38ac0ac84b70875025634e99cf025237a438e816b0afa1c5c35287111d521e440d293c10b02025470f8ac31d920b7c10c990b0bc13aa638e869d339e04a46f4816b0922275c76486ab034a69f49e08a790b4e2982744c47b010139ee3a78ea884ab03b411382549ae306bc6b849d3834a4f02094ce7b1c66020421e860b0c1a1c742be9a010c12183c6fa878b2bf63a2475686ab0252274c1308ef093a702044e99aa09ecb1fbc0158d4914e2169c9c38d2e9d5b06bc6f44df59cf6020421e8db90e2e182438887911d5a3b24ae786ab1bea34e273dc71d0f0e392676485fb1c913986040843d0c1239ea6fac08128563982329cdf526e2194a719c0ed01de38ca7b1d5a32b8e57226fac04b008a37d2762cec50bea390a7b0c2a533b53d7e3188aae9cf76b1c73d8bfc9ebb01bc0369a60841f083cc1b462d8c5a31441f28ce29eb7639431384549eb320f40384e0d9b9a630a622c3310a4d072e70691ba838331140e581c11ef93d562f3965b0bd13d3e7a781d3038e43327a7d05d0382412a7a6cb9d164e59ac5d24f49a90e3d227a5d25b0bee49527a4c73f2926534a7a2c00700553d0e281973d05e2159279ec7452d161db279dd72130b13cd61c680569e5b1d5439b9450932b083c4ca4e799cf2222a156c2ad23ea46d41748fae905347fc7d791fb105243920b8c78b02e13cae2fb85fb2279148e2b38dfd0a453ca631f9ab09e4f478c20a92149e3f3c7ca8f4f25adce003a78fc70f0e26159278dd43107d2156a78bc4d309b23f321dac3b530f119ce5ed85b517a50ed633983b49e270a9412d4c718caa196c63840cd819a6302786c5050a4d015e02b955294570a1c5154f099a5e138c6ad4f0784a21b1c16e4f058e8a0e3419c83e92d2a5872781c06d00d60e6ca214eff87da3b8495d99289a5353b4a1b4d199a5234642778d529a5313a46944ef9856a1e74c564ef5b2a24eaa1c1c3f3070666a2779c4e3333929ae3cc86e905624dba33bc7450e5629aa228c7390cee1142670cce121993bbeb7e90b89dd7092c5f84c67862e303261acbbf18d230d46358afb18cd3ba62578c629dcf0fb4c949323284911ae017846a9cbf0d0472f42d7862e0ac416b4ee58dca117445e890309be504c99c4ee187da4ed276dc73b06625a7276bd4a11a193b46368873d2a89172e2e58ed09dab5a1c054849309913b4624c8ed09cbf4a8c72f957a9da3696497e87229d9f4a8c6754ecd8e8a64a275ec759086d081e300820691f31cbc47c4e5b8da6396a586c4f7161a0d62758c60509f624aa176c3e505d939de47089512af139c628395189cb7114c72d4e5f825e568272dc74130a1379e1fd83412616379c3ab9402930712ac25489829c0b0fec98587e31c0a4a9a4c1c983006139669f484669c9b099499c4e4ba8961eb43658bfc9c7f19549a84e2d8e664f3a714c7530e725a0a70dc5dd2ec5385698085e08e470fa4b6d9396843308641b382148d5f379c39186ae9a87350c8ed4c439e0647d221cda0125f210e2576caed1886456a554cc4f21a207848234a95952a17ac5544e1381ba5e52706c289052646d26f8c0df01ba3e5a61dc08f01c630ec26d84e32e6d379e39d969d1b5b0d046d64db186624e026d6d211078d35ee93b85a09ae70a8c1bd4d6985260a5490c4d618546096a6aecbe70ae22f826abd1ef2482106c90e411da07604726a1d23d233258dc7974d3b9c0a0e5a69bc08b011e3b62670cce108325c6a670d0df0842439a66cc2c31c192bb66218aec95532aa49034cad891e50ca51cca391f1d317e02480451f411efe3df87ee98af315c0e08fc298af43dc0e58f7a9887310c2229051039e4132627c1d503b64182622d0d91f2e075c8af44118822451c6d891348b3f167c8f4841323e9310e0e081bd215d30ee06e8c2589b65adcba24ba98662546401844bf897e3934c824b9b86b62e26c7187ac965f0d4cc5c4aeda1ae074c8354ad98c865182567c4f909325ad2554d2030bf244ba54ad207240217cc8964a838e32148a518d231252e1d9c94649ab946226aa48ac91524dd297636a98e48ef7))) (q (ReplayFast.packedGroup 6 0x4ccc7a832d1dba44bc30e8429033a13c4279829727e6405a49dcd191b1231245398a030d460f7c49d8173303129ce5398a029893280c6d08d191b1235ec4a1874d2692257448683df13fe1f04695869b17de5a6469687532a7252d4624494392861a8c3e04da1a762280a6c4ca031af634643a68a71266e34bc2e387c912ba219c64e89ff1a722fc4c1198f51895280e6c48d7b1a321d346d08c9d269225744868db91b4234646bd8c9d0e9a4d244b0880312b24bbc4ae886714062f3421dc3cd056a0a44191950d15ea108c213828f0906056421d4db98a1a2f326d0cd7b1a3236843a68bf1259216eca794da19a321d349a4895925de6014b624b0d859215b419c83cb0d2a21ec397838d161a1c326c4ccd719b935ee1f683ef16621f0c78d4b3187be4e74c7a8b309ae3169c2c94cc7879a331a6b7c3eb271534a65c385e5065a47924f5c6dd07d20ad4aee85fb31252616a0f92bb198d1bd62da8d288d3f4bbc3ff89eb04210bce201997307be694a050d505014203620f5c5cd09321bac060956d05720fc40ba8e950d3e222c44692d701d621b445e884b0a020bcc37a81eb050e11d40a6898499934f141dc4cc7844a624a233c7550e76070e281860c805300a40528467038615741724c7b8b4e0f3ca42858c98eb1af47594c719e1213bc2748d1a98af5ab477584e318020c5c62c4c4f989e3c642108efc989f3c5479184191df530860da81b90256594a5dbc6cb0f592eb61f192ea96571d34a1e85c709f24dd257ccc990962332255dcb53304e2c9a276caf5048613b2355c48108ea11ec90291ff23f62aec3554aed82ce058478f4adb87b653dc191938c95ab2b54d678c790cb631ea56acc7518e231ca561c6091add117e07184d708bd073e6288ca31a7e608c5fb41cd95da07340e7401b87a2006a1eec3cf07b92aa6b7d98be81430284307424b84965b647754a9598da0c7c6d14a8f9aea0c7c62e4a798a061582005c00b1db51dce005877294eb002cb6447e380161f8a536c00b2ed929a600595a494cf002ca394a61801651ba52dc00b2911294600597d09447002c528463d801618f24e9c00b2bf9268e0058f0e9267002c6e7492380165d7a46dc00b1759230600592c4910b002ca2c4833801662ba3dfc00b1d5d1e46005988e8e4f002ccb240a580160292182c00b06091c7600597ea8137002c04d471780165d5208dc00b02350da600583688e23002cb6b46b780165592356c00b2d391aae005960a8d3b002cacf4689801624ca088c00b022119a6005931c8aab002c2aa460f80161ada306c00b0e4d182e0058d8888d31b2c3648bf6888b002cb5441e38e661cc464c41dbac2633aa0ecc00b11b5073e57684691552111482641cd839e2aa20e1c1c3039a076c0e781e31ee507360e18c5721ae075c7c941c38c16070c0ec90d08387070c0e68f768c17315c8ad460980165daa2afc00b0f0629420e0c3e30381141e1e58f0487071ba41c144b78dd23b9a25ac56d152911fe6bd93a08657170c195409f80da027a12ac08304a911a60e18c4e878b02a46f8438f81ba268a1b7c50710650bb61e792ec80830f3c02042c98796157a04ac14f01290a461e68a68822f1c6408b409f813e4d1212fc3cf05d909560368af884a71d3cc27421989162b6a0efc7d5176d04a639e809c82471714a5c40b18d96221204ac289072902061478da080bf00dc344400b8e221a743568081087a002c04a8de900be06ac0ce81a925524f042658218812b002c34e8711012a0a449544095a70e025402f800b010210f4304860f1b7237a40d581a9271e1aacaed826112ce0dbc094409580161c7402f80811bd206a404a84bb0246378a04ac081087a1ab434e80950e3a002c6f481a9099606ac9c7871125524e1c3df82a5357e017c4b395db06de6a9a02fc71d0cd23b1c0058081087a1ab434e8de90352132c6ee84b70591002e04a8081087a1824305860f001601b402880531eba017cd648e4715aa097cb7a405f801602547ae805300a2010c036860f0162017c2568c2104b6095202fc05f001602c4355879080bf002c04a83c500be14bc77640b1812a002c7ae87171d8d017e04a8f5d00a611a4027805f00a2010c04080391c3a39a475c8ec7029a0a2c217863103be1fea005c081087a002c9cf8253219d002e23f800b0d560b22005c71d1bd205ac23f809501021824305860f0c1a17ec7239abf350e12443df943308f612d4719975105060a947188e351c5e01249c3812b0062021c4608dd13566002c058838f17e5230634e8711035e4aa4d5c95da88ff020438e8de912463b1c23f843d0c121a74307860d0e2204ac01880871d8a5b8475c842f2c7237740d78dcb25523a749c78df704c2135cd3788c092470254304860b357e1244ba895fa8f7f0254d5643c5965602547ae805300a2013c3058ec71cd23ae41e28f5e8f230254304860b14ea29b43288a668e2f01340298081087a36e404a8f5d1bf612d47078a5a859302543058609059234e4d678d408d4b52fc1964613855656da094cdd9012a020421e86090c1637540948ea5059234e204ac69d0c262a4404a421994f2169c2d58a60812b086404a8081087a36e43528de9033a4f0438b8a790b4e1aac53047178432014c744804d01023ae46fb8ddd085e42aa352c7bf0129194e1ea8e108c5b) (q (ReplayFast.packedGroup 6 0x5fcb859133005e020c2f6920d097201c42a481931f5e54bcaf24193ae1644cc017977880e35c2c899817f005e01c49824191a7ca11b2038c4b90bda4834b85913300324254017807d01e60c3c0388faf0e7630ecaf290e52a5e0674b15417fa3b205fc8f4970b2266006484a81912e1644cc04c91d902fe006484a814f005e06a40ce8f2121ca022c0c985890b4a4834038852f026e20e440a80e9015901c62c385e5272600ac0384193ae1644cc0d48f21033a4394045809902fa211428e88192f0247ea0bfd70b2266006484a91d9029e031eb859133005e06ac0d6977920363c8404c80bd9b9e3eba041cf2101ee4c1203fc371126501c62d38bae805f00bcb87405d829a56e2017c1bb00324254b0c920d03e607f40ff90e51f5e47d4047802f1046208441d88412e22406c69581ab23d100be0dd9619241a07f40f990e503fe47d401791b51f5e0ba411d9718805f014403f9365005e0b8400c90952c3248340f990e5020e07f47d781bb00ba48140a8823b2b625c6202ed619241a07f4017893100ba14bc0f990e51f5e023c00c9095020e06ec24491ff2f2e17844108587132500be0289619241a07fc8fa81fd1f5e07cc872807f00e2481401782810c5e02f42468489010500be038920500a201742978019212a586490681f321ca041c0fe8faf008e01fc0dd802f046208d48c7803704fa68048ff9365011e12348fd9797085e529a041d1ff23f610bc11f4071ac3248340f990e50032425408381bb02a201c441e813480e301742978019212a14d48ff8071241e0544b0c920d03e6439408381ff03fa3ebc03f81bb04765c9c8c782351d8204d441c88410bc2161c26d407189163ca431f846a80bb586490681f321ca06ec00c9095020e020c9028071107207f47d7883d104a023c11d80c509c6017205ec07f26c9020e0dd9619241a07cc0fe80c700fe020c02993648107586490681fd0476006484a81f31f5e06ec8ff8829017a11d40bf8082818f1234244882880ff031c84a819921ca06ec03f819d032501fe03f8387033243948998ef7034a36e202ec815105a21040e58f212f463ebc0fe81fb00b9072e0d4962720350666b87807f0376006404c909503323ebc0fe81fb1d7620e4416884100ba3c840d681a923d2381c80d405d813205cc02e920a833301fc00c9095029e026414181bb03323c8475d8e13107220f440a8ddb09c25e8a0ccc019212a06ec0d681a923d2064680d834f3171031e00c913300fe482c1c385ef132a483202ed0e50116017205ed1ff2a5e134c0fe920c80ff476403f970e8107147480d407f80f6020c03f90b9236a0a8c0dd80bd03de067c0f881a11f5e3c842638200817b026400c909500f6020c03f90b9236a06ec87280bd035606b480d8f212416052c04580c7241a16240be8843107656e2063c019212a07f40ff8faf23ea037466640bd80324254151918f037647a405e8b2f203502f68f490e501320a8c8c7803700f6020c03f90b9236a08cc024806d037606a479084c701164e4c7b1839d1436671c422842d103206444c581fb1f5d026600c9095020e04046e890e480bb439490684310b1205f200cc099203600d473e98670ab23ebc00c9a7301b603dc1b38f2123b20554905837506e25e9c0e588170d56202a00cd8671f5e47d404c901b017a031c0dd81ed03f20514872920d0206023c38a91e9073e103c0cc817b23b20174421884506d6216441291b5060e0064174937f0b7230fa38ac1bb035a3c84580920a818f02f48fa80992036058411780db01ee3c8406390e50206075c90584b91602372caf2920d0b0e54bc2ae8a068333075c1cf840f02f64764422836b104a5d2c8da40c7811202f48fa81610226068490591e92f4e103c40991d9103e0dac8da82e92e96031c0cc97ad2a5d026638a91d9121e06ac8f483710131243e38a91d91cfa042c0b0890f03ee4c540d4893306ea3c84902920b236a072c0ae8049006669cc06d80f31f5e50bcbd3490fa3ea1c548ec81ab081e47a238ace7d0e2a3684902920b0bd6483451193050e765bfa38ac1f51f5e0d9c8fa819d21ca0dac8da82e9035206ac79091e926fe243c38a84c69ba3067480d4dcfabea5e9a6e5c0e9011612e4af180ac9b73406c1128e6a9b4360dc1b683630a3e151c3064a81827e1d8c2bf856492032a047b740c981922402314c2b1063218a264fcdb91b4225649778c9f25922fca6dcc5bf1a4536861f493911a450ece9ed83b31f7536260c783469a1f0fac6874d7b8afa67fa3f0c6f10fc134b629b8531217909ae40f885504d6030a695c39f277933360ee8ccd2e9503f619180fc98932c8c2b48b8e95332a641c984249663542ccf54715ad722b7c7b142e38e4a1c543d087e905c60da479649a38a061cfc4d149578806255a560c3d7304651144c0443b896210ea539cf552ff120ce3aa883294074b9c0ba83e715824afa1d1c3a30b29250e22994d48b171b0419184ed90ce2434276410d8dca180c24c879d0d960ad40868ef92d1a251c2c58e2092771b6c71f46b986465b12099c3df0fe24bd2022ca0307be4e7453986d11a32280c3a68d891af64d244ae8867008a2c745b68b4730462cc2022c93b1a3236243a68d7b269229cc3e18a031b42250c2f286b90d4616ec4b0880312be212c1ef8225303205cc0f381e5008a) (ReplayFast.packedGroup 6 0x5e3405040a7865a315c8f994308143003cc7d8ad5062e047402b943107d664d200bc02915be1cfc3de87e90a9215eca6c857f0a9a064c76189a3066e2214281879f199e0d140018f03001e1cfc95486a30d422b7c050811f0a3a005c053812916c22d4c1e5823a814f5de40d480a68253358c0da40a1836606dc04dc0f7045d00a639f89a30eb600a43ec94872926026c2be85490af65364bec857d0e7e3d14a4394930a061e7c4988369065a003c050923b31f62b5418b801881433cd4007409b86e2072a014c73f13461d6c281879f13521edc3f487d5199e0d1478180291e8a5354a8f81ab039a028409483730ace4fa4bef932f01361cfca6a85030ace4c6cc2e99bf039504a639f875b13521fa43cf8f031346140c667837b2fea04a40b89859105e01ec307945f158505c633d894b148d04a61968dcd0ef502863cf873f0a061d6c4d189a90fd200a47a2951f03563c0c1a28ccf0f6e22140d7985d142e0f9c66b40298e7e1d6c4d487e90f3e3c0c4d183450a06333c3ea87b7110a064c00780290a9a1524094817103f602840d6977930ba3cd40cc40a186f6003c78182e52bbe028452d830530ba0b8495180d300ae50c44fc838d189e338491091cd0802022c43741fb96c22e4c5a9838d157648745ce85a51cb62dba0b8c00f0e7e1e7cb7f8a57265605c41b0972104020b945b08abb173904a6014854d0f3e1cfc3ad89a90faa1fa43db89a3110a04a4b7f8a5702e20d84100830705ca07ea100c0a114ce034a094c73f0eb626a43f4879f1e06268c1a28503199e1edc4428129035a61741194129805215341bd857b0a921cfc3ad89a90fd2003c281879f199e1edc1e489a3066e22140948e27087a08045b08b5307ca0e3459e9749164e23dc951985b173904a639f89a90fd2003c1e4811f0a3a04a4a6c820104772e945a98b2716162e72100cf4f07ce0e3464740298e7e1d6c4d487e90f3e3c0c4d183450a06333c3ea87b707920cdc44294d52a3e047c0d581cd142e00a42ae813f0e225fd41008f130cf64bec119c11d07ce50c2100c00f04020f9c6758c8f044a0e3489d91170c62450a100c00f0e7e2d845d28b53164e0f945858b3d173a20bcc2c934505420c22014d4d50a06159c1bd93e92636121c13f932f014200a40fdcb3d07ca2d820e6ca2306c2184c2b386472635072e28185228333439c84c81d11f61064e28185a109521e7c255873f2ec617642eb88c082ff0d8c2b240df8fd2551a065c35f06c60732063c745161902de2be802a81674bc404cc6dd07d210ec9ae4095816e3362041c70f150500160418005037629da002c083000a3efc0278f71035639ac7ab4083800a3efc0298fcf00a23e8c0278f710ab23e5c0a68095045202647ab81af034a3b647be80cb00ba00cc041883d1f3e0a1498f4099809e39ac7b84095844a3e5a01bcbc70031001601b8f97012a06a47ab80511f46013c7b8802100da0014427817e800b00dc7cb809503523d5c1e480051f7201ac034802100da01bc6b08ff71f3e52041a983db1459025601b8f9700a63f3c0288fa3009e3dc4010806d0ab23b640198095033a3df47eb8d37020e02647e58473085e12ec21f889f0fea08cc0bf4099809e3dc401b8f97012a06747be8107000a3ee40298fcf00d601b4065851d1fa614d432040959db20f240298fcf00a23e8c0278f7100423d5c04c8f9f012a40dcafb92f51fb618c4c548a1f07b22bda04aced9009e3dc40288fa301323e7c04a903681330b4c42740959f96013c7b8814b0202014c7e78611144e048201bc02100da00dc0bf408380da008412d4037809e3dc40a680531f9e01447d18037050a02547e580991eae020c56b8830813314747eb85f91fa502560288fa3050a013c7b8814d00a63f3c2ac8473012a3b6406f82d3016612ec7eb409580a23e8c142806b00d201b40378ff7009e014c7e78f71029a12b457080eb0c5a0062002c04f1ee20254063800501323d5a065c47308ee3f2c28e8fd2800b031c04a8051009e3e8c1448f71029e0e1c0298fcf00d601a40368a0d06f61d8c28185671e8614747e58fd708e6032c76c800501ce0f145748018819706a40d780cb1f2d031e010806d018e05fe12d8f9e81e3106c00c40cb883a3efa063c095009e3dc40a78351069a3d5c7df81ab035e06947cb8ed91efa2dcc7eb8d370196579c41c85a501e1025604a804f1ee2014c7e785351fa614bc1c380211dda1d943ab9325018e3f2c28e95f7162102560278f7100a63f3c29a8fd30a5e01ac037858500a63f3c0278051070e0dec7b885371fb23e8c144814f0eca0254440896302fd031e0278051070e0dec7b880531f9e14dc7ec8fa30512053c01c80c7012a22040bfcad71f2e04e60ff8a76818f013c1c3805107020d0487983cb018e3b7c7cf40c79f7e0d447ab81ab1fae17ec7cb40bd8666006204cd59b0271020e1a98e0a80e312040ae8808805f0124a5b4019810600bcb85913301320064038985301e63ad204cd70b22660064038808330a6425487281d5241a0264bc88f208133406cb859133003201c404190e530a603cc01797772416481433f96268107482c041970b2266006484a819d033e406c790814b017a5c2c899802f24165de4beb4083ae1602648994071a4165f5c90580712e1644cc00c90950356031c0a5901a80e3)))) (q (q (ReplayFast.packedGroup 6 0x14029805109ae471210ac04d00a65344002804f038a135c85d40bf842a1e9c05f87ee83bb67742eb41238682500a05fc0bf0fb2048c2c385dd0bb20774015806b00d208bc10b84e912fd085e026804f097e285c026804f0bee28e20eec06b00d208bc6e28053003e00740108023009a2bbc688898f0862089422e915514c607747c64123817e085c09189990bc5048e10b80bf042a1f642ef94430efe1f446e2806900de048c54d8a8d152e2a1435e8d3b0d6e180c3a784f9141238b451b4123842e02fc10a85df04ce37140918aef155e31d43998a1e8247048c2748ab282471d94021c45d0e9e010c2d38db327f6048c46f88e10ae615bc4818951248a541c27484eb051625a4335426789d22b1a10bc217017d085610a87650fe202fc3b282178fb23c0a10ac215042e099c00780bf0b5e2c240118021003a007c68884e314e21b543e08a251496270c96483e93429099e10b84e90fe22a9cc1f86d50f8228dc11d89ac842f1fa400784e9153d085658284e915450726afc891b0a1902fe21d8215009a013c1c08aa3087e25fc53b81c9017e28dc0c78a8d0b4e085a05fc04f009a25fc0e4801f003a0e740cd8b0f150a16f402680531b8a2a5c4b28051009e2d944ee822520d6446c8b58f9304d2099c23a845b01c602fc971443f87020854551843b28e22a142359855146e1154029804f0b4e10fc0b996e511c623849cc93df12a223a4236986b043e546c2ff446d87c64aba235c5b108ab4d84546438188760e0422a84e926c22b1a22ac455130e138ca7f897688ab17045584381842a13a41c085a716090e06029804d070110fe20496c2887708543f743f587ea67ba10ac21500a601ac034804f00da01bc21d8aa7153637143f4969b152e2a7c32a843f0006158c54285711a5a4a0221fca9f1536371454b865500d601a4036806f2d3628241cd838d246d10ee21d87e9123110ee3f88dc500d601a4036843b00a601340278381073617ec52986b3045d10ee2dc85b309d210c65598b0f158d08562188053009e54b421d8053009a0e043e185d703761cfc0278a0d26a617444ac890126ce39ac7a999a514261264b5e85a502e6011410a81ab32d110ee029804d07021b9c3e185d7009e10fc1e5843b0e861d34b9e89af13d62aca21fc7c30bae64ac879443b80a2013402783e907960ce44f08b3b268e5a540b9895911260854977821f259210944ce83870ce910c64d687c30bae06ec034804f00da1fc454d833513320c8cbc98a85141216ec1eb912f212239ac8f281ab202d02f6034806d05c20c7c05e4401831e5d8a0ecc5d929fe142c3d1857d0e7626d450081d92de625ea1e2c4990dfe1c2c2d98c7a873f53ec28299a500064e021c0cf1725050dde196986900310dc66338c6286d3000c1a6c4b52402480c2f7912a866700ac738432b96625cca184c85b126e4b0a172c56f0ff50b8e2e182ec850b51ec2d48e7685030f7c3f9427d91162574add423f82ea16dc97f859311c255ba11dc6c1056a0f3476a829080ff0ddc03f41fb87de0f9c671417182e2140c3cf8017136a1cfc4e98467110a0dc41b98a81140215f40ec848b0c9a115c4cc8765032614bc0fd823b16ba2d341f48927172238a4624423b8656170c1f797a930ce5cec11792672382487c62f8f3701b605741448033090223520fdc1710a061e7c00b89b50e7e119c44282e306e228042be81d90916064c5cc8d0507ce269ca6a89ab27d206ac0da41718ec605c20dbc9ff1a0105c60c9801702e222140fd8171001e1e7c44285030e7e183419b8193036e33045a68c8b0e8a0fbc2e187c912b24bbc1fb8bd2836f22140c9823b036e2e6211dc19302e22e4c1c685c3044a5104119c3c925b107ee0078b931a0232ecc6681cd844a63c20dbcc1d0d1634120dad80915be11520b8c171002e064c06481998a061cfc3cf875b00f2000ca6a85610aca18243f2931a82e3005c0c98171033206d495941998332005c0b88193036e08943ad81cc836f066400b81710eb6064c0db81cd969a2d74c018b370de21f9c0dac3e3036906de0cc801702e2268c0c981b719160e340658a572f522f8ccfb832323a9032e0659140836f005c0b8819307ce06d63ad85030e7e1e7c03c80030aca2d943528609155247c20ccc01702e21d6c0c985030e7e1e7c5ca8125110a340c1f380031832159419186090d4a47c20b8c193036a06640b88017032627fc966896110062564977895b11ea21ec4ae890d10ce140c39f81b71422322c04c8bd2836f1d8c3a2879f071a67ac960864d0ada4d142b2824313a61824a1d921f07de2d720ccc17103262e64660838d13fe34141f39919183905c60c98171033210f40da81b7183a2bec66041b78e7e68ac2b694d4836b369c5ca8ac907de683c4ae895912c2219c48692ef1006306404c88851a0506660cc8da7172a0fbcd07895d283630649568cbc833328ccb3688fb10d222146828cc1160e30720b8c1931b2a36645c783ef13ea25844018bfd19720f5c19199f0827f0a4c14b86f682534bbc1fb410f8e5e0f5ca8440a7a2be269487c40a1968a2d8c6758b1b16be0e34b3540299e4a006200bc1930bce22140c985030e7e1e7c3ad89a300524aa43de980915be1a6c3518ec30fd2005ca8f81cb021e04fc38897f50142139456193e12bbe3082050c67b014e) (q (ReplayFast.packedGroup 6 0x53601295f281a7372430386030a3614544e98e7f052e09bc731837306f2183203fc0591c1200946e4860110ae217c416884d114222c402d8e8f0a3614544e98e7f0102394c3108ea300c2395c031d5f31c45018630286030a5e1544749847908c5016e302860128b901666e486070c0a180c300805900b638dc74d8061035214747318dd31d1e09bc25d88571142110a02cc0591cfe37241448e6300c30dcc1bc893280b7016473f8dc9082e01fc74540599b92248a012cdc9004a38dc0a9815b02b205347048e971cfe248c70b402580b601843038603004a3a5c0ab815102ba382470b8e7f033a0d8c1b5836d1c46398c1378857102a37240d48e9b1ba6022cbac871d1d1d00960128e170296382402d805900aa181c302819d03523a6c7118dd3020e022c3fa88132eb21474747402580b601843038603004a06ec0f681f703ea388c7458ded011e018c731826f104e5d2a031cdc906d60dcc1bc80d2804b016402a80610c0e181430180251bda018c07f81130216388c704808f02aa1fdc73f885706d605261378e6280c7018c03081491b92181c30286032d62591c98a852f1d26118c457885d04de25a2012c06300c205246e486050c0603cc01296b12c8e4c542978e9308c622bc42e896512d3398c1b5837301a739fc49981551c11009601280d292cb181c301826e919323245db47e78fce380a4b1c5b9093213e463d494ba90e114c53787f08bb7535498d934c8acf142cb5085670bb6288a4a2c7e9048217bc7a288d88ddf1bbc13f92a30c260c4423280cf03b9249e1f7898492331b6cb49490faa22245a482c3e9056a0f34c9e49019126175a3d9c7ef06ed1aee35d87b3129e219c58348fb893a127c3fa401380265c322e4c5c93481230657d8da4910314241a4860c90df1cdc1ef9968909f16d4d04484589d233ba420cceb0ca21954683482fa7ca33aa414c7330e564f1a40cc4ad2861202e36a941127c50b162d382c48fcf4d04a7847cf8eca66b23dec3230a6d1dc662084e918791c561f783e916c51ace8f685f923dd1abe38797b88d570f9c212469fac261e2451740658796019233fc3ef13350a6614c8d728cd731f46d285b11b1919060228d4a8c5f0f2c8a3458b8b162572214c22127de10a2094c3e7044a175c56d88950dfe04a2316c1851289072636e81c88c270514c5a460f844a0f9c212885b112917be3f48f0084bf0f3c1f2825f063e17bc44a85fb084d17be1e7869e8baf0f9c66345a987b266f496145a186720fa41e59a651605164e2dd93ab2b524f122bdc6ff0df20f34b4245638e662aaa2b0ca5f347914de19680188a471cbc3a2997489c3090c57a44d38afa059453444c786720f2c1c144b5863e006223fd491120a4b0a002c0051b1111b60028c44876b00141da400b800a002a235c0051b59116e00286ae88ab00146d8443f800a11fa21dc00517510d1e002834688630014c2e4397800a1f3a1c0c0050ee10bae00282ea8663001456e403b800a00ea197c0051cc90c66002882e84cf00149b2423b800a2302113c00526ad086e0029354842f001499b4215800a4a920eec005265d04e60029326824b001496f4123800a5e2a05fc005145102f600291f6817700149d94085800a0e5a037c005235501b600291a480d700148c54069800a0cc2029c005262100c6002803080a30014042404fadca3462026c573044e17fa01fc5bb0f86679466440238daa08ea010c0170bd1007e00b85e4803b1f0c9654005807e02fc00f804f017e00fc00f801d000a1af4034806d066a008c00c832326d626ca002c005017e00fc00f806900da01aa00ec03f03ba001605f803f003e02f4026800500d2014c028801d00da0cd405d80192ba20c8c18389ad2a42008409c8215132d01ae19a80190646521c4e6404f80d201b419a89d106460062011c06900da0cd455080188043014c0268f40803f013c582801f003a00840118d110e7e51f42718a70809f2c2400f801d0042008c688804f00d62b1c27199dd14e101ae09383db1385013e035806904ce263a021c1831bcd00fe05f8123008600fc54d812500de013c10b406f8bbe25fa027c06b00d208bc2ef802b00a6013c09c90b324c6503c934403f80de01ac034801f003a013402781bb045e2a6c01f8b730436085e01588d8824702fc021812300a6013400282152a4204e41344123817e010c029804d000a09a42748409131d01be3ae83fd0245010e1f180431e060f8c3a8812280873714029804d00da01bc1c080430eca1a0c10b89f313da1954002928b09ae277210bc06d1b8a01bc02187650d06013418c843b000a0ba410b431987ca292a021c31907020f8c197843100860f9c4b6404393ee1d444ee8dc513da644cbd889df0086278a218c38106320f94197c3e31b8a27546758a4d2a8e28dc1f589750bba644c51e804314750c661c08319087e10c41978aa2887f0c641c08dc5003e0074010802300da01bc3b2868313ba344421dcdc50876195454b443b87c6014402689ce86330e0418c843193aa02f4525431987020c6419783e513f50cbe1f1832f0ea21cdc4d4432f87ca27da18cc06d1b8a01bc3b28683070201a4197843b086227b44de8319003110ee1f289f28863014c026865513ce00121c0c3e300d20144026806d1c0109a626b926284cf08bc10a4217809a) (ReplayFast.packedGroup 6 0x16240d48dcb1e6501867a58081249a016c92d80710a9249440ce81a921e23ccc04584bb01d20184bac407180b601c492e925b01024934297805b001a42a40d48f330976022c08381d50b125ce2040c51d1e9501fe0ce805a80e3067487840638352016e8a985fb24b500b60d48f32801b496c00685ed24b90036753805b03f205842ab800d24363d2c579972d205a00b407f811502aa5834928804b08ea01c4031827b1e6501c690d8289051e46f4ba491a080c703a4406400d86d646f41b3924700c63efc00690f103ae023c174805b03f2025c061882310b201fc2ac8ea7144601c479981a9205a040c040925f04d620acb13827124aa49443c29574812f0384ae591e8810340b4155812324aa038cba1407f80b607e475381610516497c2af976080e30ba40eb8b15104621646f791a12d72358430f823124be0a2cb2a400d80c63efc2ac805b03f23a9c51181611cae5cfc0ce819f0aba0dac92a902d1e6649448de815708ee0034141828b07361e0c92f400d81ba1ac44068855001a5952031d86700b7454ca33805b2e7e06ca02dc05b1d4e083c92389231579018640b889d2f35016e2a6946880b3055c01a848135b5012633c95f28073180c30084790072241c33240398c0a180c23c8460804b018401c8e8f00b63a5c24680491c2e011c01286070c0a05bc03f8e23020e01646e9803301161fd441580711bda03cc02880632be63822038c0491c2e041c0e8807080c7181430380491c2e01fc711810700b2374c019804701161fdc42b80e900723a3c02d8e97091a009403d8283100e018c2418ea280b301640d48e0880b3016c74b8e9b0092385c03f8e23020e011c01286070c0a00d409080131056023c6f680590bda3a8202cc0592ef101fe03f805b1d2e00e47478e9b0092385c0ce8e09020205bc2468047004a181c30180e91b9e04846f6882b01e62c4c42a805105c20a0c136880d1cc6120c6568ea280ff067c6e9407181c600e474780491c2e011c01286070c0a1fdc038883909ae04dc749852f29c501c630386051a8d016e2fb8e9a807300e402d4067852e581201cc47b0071018e303860302d650cc0a4403980c638dc44f8837114e00e40248e17012e02ec70480670102034a033c039114e01fc74b80491c2e011c0128067050601c47378293052a39fc751878d265501c60248e17008e0094453803900ce0a0c03f8e97017638240b580631c6e025c44f8837115201c46f680f505e23a4cbb38ea12fba034e02e8e2280e301fc74b80bb1c1205ac44e8817113e22a401c80d31d2601c407c8e671ba5034e302860309ae118205dc8a7106a012470b80252c05025e0248e17008e00940de81c5038e388c6f68e8b180a39bc075806705260a1c73f83651cc5020607281a31ba501fe031807e80e3229c45280491c2e011c012860309120bc4141806701de39bc46182a11cc637847294063914e20d40248e1700c65ebc7044063913e00e40248e17008e181c30281a9033a374c711808b020e1fd202cc0491c2e011c303860503e607f47118ded020e023c3fa404980b23a5c0408e6300e2058c0318e8f00920a0c14582871d4639bc05d80fb00ff17f471b404980fe382401a80811cc6012402c8e97004a181c301826f10aa217424096231012374c07680e31c6e37b40fa95de80ff018c747807106da0d8c6e4871c80c701c41b38e8b02c6020473180591d2e181c30286030c0211f40318e090216044c14582871d4639bc22088a5113e2174454827305d237b44eb848b1d26118c298852f1d4208340a3406380b23a5c23e807106ce3a2c0408e63004a181c301807f114a229c42e883504de09cc14382e105d239bc6f680f535b2018a038c0811cc6016474b86070c0639fc144826f10ae228403880971d1d01c673f80811cc60a24303860304de215c42680711c12053472980591d2e217c48580d30c423a8a0a6c6070c020d4412b407180b23a5c73f86070c060204731828904de217c48580d31d46215c40a8dc902be044c747848f0a3214843048e8b082e38dc0ce81a91c46374c019807105520a947379aeb1ca501c630386030102398c144826f10ba012402c8e9700a2036c03841138c0e180c0408e6304de215c45080591d2e025e30286011b09020602c8e971b921814301860106d60dcc1bc8e7f01021c74747847d0882229444f88e71152034c75180972e5e183428182191d363a4c23185311d422bc42fc8e36812f0dac73f837306f23724040871d1d1e0dd47458e53051e025c20b8e36812f00940d488a31ba502061ba8e8b06d639fc1bc837300b23a5c04b890901023a3c0698ea3053e123c20a84171cde38dc0b080fb00a1034e30186010ece0a5c2428666810301641b58e091cfe3a5c302860108fa110445288a710a220d404097491ca5025e7048e7f1b921804416884d0102394c11a825d0e82183403485031c123a5cb138e231cae025c0dc407f8c0a1804220406f853601ba02cc05900c338dc2fd8e9a80b337240308ea3066239bc02c88a700b63a3c28d851513a6182473f84151d1501660308ea300b238246e48601106a214c0a68e231cae151c03f8e8f0a3618844e98e53010239fa03fc11303da591c7498e570a5e1814301805b08e65cd2030c07f00b238240698e8f00b6227c4538835029a22a471180611cad))) (q (ReplayFast.packedGroup 6 0x4ff2050c38d0eca08cc05085c300c65102050c76525b61d9403181630a0e650c3a28771335a1d945af80a1319259c20b1c0630a0e2c6c063c76525b5018e3b2822502c6018c96d8b1a80c7031c03183e9059217cc1454163818e1d140318225071a1d943cf81330e7e4b641ef831516ba16d419d92c3258267ac5ad856d0bf2193428187632a3e18340d2801f02c628c219dc93525722b345b04315818e0e3403181330eca089496c83df0e7e1d140108505034a149c2b692c1126a4ae453e8b5882670fa4b3e40c78eca0894cd680c680c708940318b2d06462ec2063cb2d17460bbc96d8b6680c71064112838d0e5e1d9406385b50be60b2479e86dd02660c1410b8062826704cc5b040c78e8a107c20c8229044a0e34397957f12b621ec47a92c133d615d43268295018e4d14121835728760d7419d99b913fe25ca063c745083255fc4ad88f5258215b4961895d283608943b2873f25b2031c1ef8b5f16362d6ca6b92ac85170e343b2874504660a2a182c375060a4ec487a83151b310dd61b88375100a15a41bc8c6b0c9a584cd678d9c86f30dc41ba85690c9a201457d8651186a584c6cd43759ab213a46c94371982e13a45fd436d8d7200621b1cc9d19ba34e401e8bf086a71ae45f8435187be00b2198c3e907da1dc2190c75714d90c161828d02862b369c4608c1c861b1664c459224860b322c67f8d0115f62f8a17dc32d1552006217ac32d09690ba632a891885bf12c4011804485bb22145f242a187d20a82012c601004a0f5c66241818302033e0678094858f0fa444742c387de2ce2154cc8d00462be2150c3ef16890a7e074954485371b041e484ec852f1cfc7869301034a6022147c7e919810a2e9fa87c884f713a45c0427384e613bc5b842739652521c3f882730d4a0c8c9e398091e8a0d3410f83df16c6186c5b28b3e84e71cfc13d93c716520c8ca4396f10fe21f443ea86d50f3e65a47a283df16c60a3c59f828b04e50a3e1f286b30ff90a2e22581910506077451197212af65b341c2427b8cfa0cb4a4396f10fe21f443ea86d50f3e4ee413d873d0513112c141c17f0cd218f4161803084f72ca49e3832d04e72e7cc3881d3174d09c60b9931684db06ac29341398bba0614a4d41198e4a0d0c08c813884d71b9c2e5426982e62d4cbb18175197509765db8c1684af104489b84130832472a12ac4812fc508d6287895d278908c660182b519dd0866277946c841f1a9ccc041ed87de507a0ebc3ef1b0507560b982ec83a71d643d08407254609fcb09984505ee01c4c5286692f59071e1c6987d258507161e381a7077d070639d8a750eae1dcc3ca41bd81c257b20dcd03106a6469a053c1c1014d03a6074861325460afc161834525c906ce281869c80430084bb141918586299c182830c82ff0d0ccad40b5816a639c5b341638e4a05fa0b0d20724ae106c918415fb5266a546a7415b82b6356c2d88d5282b716e42d98d7882af2f3464e939307be32143de89311946072432686552c26326a0aacd190baa171c5b5414d84d23f1a0a4c6c70fb5051ed1980ad05b904deba481128263179494c4037865a00da091c3e11ec600b208ac6e708ba2caa089c64b3036191a080c7a30acd03fe1e5860e81f312bc1b840f5879e6892047c403011d03a620286ee81bb05bc57640db87de0bea069c07b04a9030e3d2888080bb06f402e40bb87f2397a057c79d11f1025e2c0858300a1023ea9381f32b19022e5a98b61164e393c5ce40818e261c7c39287190a0629841bf407f8a06045a038c70f058d018e2df8b5880b716d4d1a402d9e960036006925d0bda496a006c00d215200b481681010296016c03180711626067c7df8f331b9e496a038c06300b6003403f81bb295e0bd2031c00d215200b481690f100e2018c8a94071a1e2016c03f800d215207440e98fbf2a86491a031c1bd1cd5016e170806300e2016a03fc02d205a003473590a880e301c400690a9005a40b4080814b2f0a3efc03f81bb03e643c4b03971880ff00b4816800d21521a14bbb801901ee0c84af58f3280c701c400690a9005a40b4080814b008e018c406847108ea49442a4962900b501c6076807122a5018e02d8071001a42a4016902d0202052c0238063101901c606d80e32eee07f47df40638afa11d423d925129c64932030c47508bd00b6030805b001a42a403f90f1005a036c07d80f301ee00647df8f3303a2018c92a8151090201c426b925129c649340408839107a20544128ddb015e0c54b8c408180fe43c4016805b01e63efc0319255001a42a40a881d12b7101c600690a902a25e52031c07f21e2016c01680f301ee34dc7998fbf00c20034854851d249a3cfcb2784d72e5249442169768805b01c47df80e300fe43c400690a924b600b492e858909b23092016d25b00e23efc071807f21e2023c7a5800d21521474926802d00c63cccbac95e109b500b602d80711f7e01fc878800d2152161c040975d0059020602d8f4b00e23efc03084d70bc6178492881ff032101c67a5800d215201fc878810700c2016c92d807103fa06a428e8f33249a131404580e908f65e0468c8813102a20fc040817d0b0e4e4c16f408180b606a4799803302ce003485480470262074c403924705062ba470c8051003212446b44071a4b60034854807f21e2041c02d925d03aa) (q (ReplayFast.packedGroup 6 0x650c3b8805b07ae1d14326961319d64f144ad88f5258215b4961873f0042034c67a4021802664ac05787452c2633ac045805b278a256c47a92c3258215b44ac936710f6004cc95838d015e1cbc39f802119ee034e3b180d280431cfc3cf934527e2090c1ab870b066e663c06580208237051407485da81fb193432881da81bb0944472887b0ad502be3b299ad015d034e0a285da81971d8c0e140af871a022c3b2879f060a1cfc96d880b015e1c2c19b833901ba1834671850315b233f4a3c857105162372057c11b0c021d9440592db01160c141c680130e5e02bc6718beb11662b04b3580d2815f046c300880b0eca022c18280130e5e02bc0658bf70d8a22cc60980e91792301c73c9732819702bc08d86010eca4b641e4880b01160c141c6801301fa0bbc2b482510d8e260447b80cb056a193443e88671e0e04b468c80e9039d04b645d84bb0db2191cba49111232608b41158eee815f1d9404583050e7e202c96c83c9023602bc6148afb077102be300838d0e5e1d1c32894bb2cd602bc49e893717ee13e4a0d88790d8a304ca638359087a047c713411b901634fc087c4e31ad503f63a1838d130223dc43f843d12822ab404140dd86721d845f58d0d2cd633aa069c77119d603a467e40cb8f361cbc052c74909f22622045c013030a1d943f8932c80a701146934021808a338a009c053044a004a00fc73f0a06027c00b8a9d3011004e1c6801f00421d940098053014a022c39f819930e6005c0d28adf30120c1419d81b319ad0296009801f013f3d140019392811717641cf4087a962268a010c7650026014c397838d044a022c2b88749258624f44a0941b1006021c04f802107922b7c1818bfd0cb6185c1a58217060a1e6c27c84e68043027c3b2801f00a6004c015838d044a022c2b883df0042452a04fc05300260e34112808b25862504401809d09d2021c5ef409d87961aaa045c08b042e014c112838d0026007c397809d17c20ce41e583e7039a10945de8899112e225448688f525de5aec1d28c0b055e1a34349840727ad027604580530026007c015868b15f633dc39e807f15bd022e0298225071a004c00f872f0116027c34583230d820274040875919d5027e604833b17c10276112872f0d160c8c3608afb010e33d40408cf71132225c44a85b719d6243447a93670dda66fc32699eb0dee087438186910bee1632045d0f5003d021e1eb8323085501fe2828f0d034a089a009c0530eca027c03f808b0b6e007c04e89a3044a0e340438013002e032cbd48a5701ba67dca739217013647548ca83df03563b8c1678be4810f0f5c16e40138e7e007c04e875b0f3e046c0b980530eca027c03f808b0b6e268c19b8503044a11145228be5149233b40cd8499010e004c1f587710de2206405286d519b9004e1c6872f084a225c44a889310f64d9c423810f06ae165461581e50296091c2808012813f027400f89a30bb204640c9409d80a608941c6873f013a141404f83cb02c605cc113409f8a0a085ca188a5d3012069c969409d803e43d4029807f044a007c5f28cf907ae071c18b8e3b0ee1022e0db830480ff08941c6868b0676305a029c053003e0e3403f867d065a4f84498808b1e561f7489f40818e8e0ba203fc01f00c6007c39f8053071a1cbc3b2879f0eba01fc5b284070de205fc3348081011602740e9809f1e99027639f879f0da2027422681910061027e19383230eba101c0bf8b650eca074c33d826101fa2c949169221232e53142bb85751455022e3ae840702fe2d9439f838d0eca1e7c0018717164e0ebc5178ba52cd6027c5ce40818eba101c0bf98f516ca1cfc3cf808100061c5c04583af145e027e3689858810302048e9407f9c1a474c2f691d500fe02062fb91d080ff1f643ae873f0f3e1c5c0404053803e0e343b28a572776018c0298b651c1a0da41a68b3d06025f1c4428b6080a7007c3b293bb00c6295cb7f96fd071a1f6404f98f50286014c3db86d509ca472409690b880a71d94b7e96ff2776018c3ea87d90e7e295c3cf819101a60624029852708aa09e403f41898eca0aacb909613148e03f4c7e40d3adfe1e7c99582750402034a0a1d3bb0e7e295c3bd80032656022c3689720813f4eec03187d90f3e1cfc5118a571c1a1dec040c75d0006153c59e8b6131f22c9a031c9311c1a006200fc0c7003d008652b9212803f02843b28315165a2d9c03189b7067263c41e18b4307c64b7404081430042027c00f81890fe21c6a0c4c76530da1a04995961305462eac9a2966b1745027e3b280a1062a2cb44db8b6706724b740a18021056a61b40b981a5076e0eac6b0888910f623d44c092c317462e349a2868130e5008639f986d0a0a00840c68189034a14ac786843d0d024cac47b809f1745050e050831516ce018cc788b43165a0f0c1f192dd01021d94c3687f1228902063b2879f14ae06ac0d0873f010200842958527003e5c94342977902de1d8c0a183070e225cf413f931a85172fac1eb838d10f623d414592c1043a10f4382864d13023b5a19dc3cb02ea058a18ac063071a02843b292d907920c5419d868b02c605d460e433b8eca0284cd68beb1a1a2bec68a43158eca4b641e4873f00c60e340508505004205cc0d2852b087a058c5f5828b112e10ac1918d1485172fac3b288e5255a66b4686416387ce) (ReplayFast.packedGroup 6 0x19c5a7823d128e560c8f592b9031e005442793a880cf06c41f083ef03620acc15b82b10d2e0f2436086dd036631dcb698c3713ca27a456d85232d5659ec9be82210446019a0d9c6dd07de06cc9a3895d121a1b0419189611006108c09f84270446088430e848310ce1f144ac87ff26ce240cac191eb02e6063c0db9a0b310e201c4048883072a08f46cb85cf0b2a30ac28087f6836f36bc99f8cc283671be43a5958323d6063c6d78d910b9e21220d8c2b501170f7c04541938e961d3467580e919ed008e1e487c307be2ff44938b5f0046052a0c8c18910de34320c4c39d02c505ae1fb94290bad058e0a1813734fe004615a83d725f6601c9f882430022193457a892526b9054e15a83232e661b8414d888a82871cdc0a187bb2905050ea498143026e66546db8d39120a35920a5cb6d09622e8a0a1c143292613bc66d4143a926341a09bc1372d4a050cab587e90271050e3f483d706a104de3f4839d026e1eec96a413992621ef209bc7e92926251469c84e31ac904b63a583c112aa4ea2089c7550e6e1e7c3368113268a15542a482391ac238a2089c66d0c925d249a2410583ba236a043c737036502065a8801680f301e400740358eb253e400798eb065a3c941b440218042004c1798087071a00d401080130eca02045f28ced07ae04142ef98e932961dc41968d0105620c5c375879b0b66126425991d523ca341cb7e96ff0f6a1edcc8081452e42099c0ef41058042004c01a808119da33e4961893d126e24d4a0d9367115a04149b08d00820b5704a4889fd08ae337467586450dda1d64326864b0a8a2b42075c5450225020601a8081014b13a45ef4081806a2bec040808b89d233a2040c013004200d41c683d70e5e0c8c360808119d602943ac86ed337e022c337867104cd02963ac86ed064663a4bfb877107c663da045c021006a0c8c1c68765005613a4672857101d60412043c021002604e401080132a3a00840098035071a255c397808717c233e43de83230d82102c040882e810f00840098035071a255c3b292c30ae224d44569493060a11fcae08457010e48bc015948719b9021e3b296fd060260a4a6c8841252901e604f8086806b008400980790dda640403c8035071a63e405285710ada022c63184e918a5029639f8765002600841c680790eb21bb405296fd060204b4c81990b322e16bc09b8e5929b104de3b293bb06025bfcb7e99bf1bf21934197948f043a4e043bd893709ee2aa451a824a814b1cfc3b28013004200d41c698f900f21d64376879f014a0c3c55a94db00a20cd4b14816b026e102c3f0964d04ae096c3db962b0dae53642fd8df90c46294414e41378042536c3b2830f156a01440b5801300561cfc3ac8c6326c231a4b15847f29b237e462540a58026008401a838d31f20ce43ce872f1d064d8409b832d23a22aa40528ee8826f0084009838d245601e43ac98eb04fe19d40fc8f2a825b3b44c224105a4024eec91540eb9e564eec3bd407980f20e3401a98f90042004c1e882b506721cbc3b280eb06461b0457d8081020a4b0c0e3893d126e087c43392ef10f2617c1d58359015205cc08f81b0820b1cfc6be810518c103ae03c80eb0e8e1d246c040eb80f203ac96199eb1b0219343288d7f27e23462075c73f00f20e3401a98f90042004c1e882b5067206ec3978765126e24d49778879115a0eac1ac89811cd605cc70d815b01d635fc63181058da202ba075c571275a15046cd845d1ab501e61c6803531f2004c01098e90bbe1cfc03c8087013e31e462c966b09c631cc62580d3818e2b7a043c087263629e2063d2fb27e2114c3908acb0a4902be20486f116ca293c18c98592e4209d46ff83ae80e74bec2258136806b008400980350e861d1c3a48073300602bc3768c22815f64046064073815e102403985df00562ef4605808b8e7e1a62039d8eb0fca2f0201ac3cb071a0ce401080130e5e01cc01a80c7015e022c08f80d306b1022e0098021011602ba063c5b10b7204b2039c38d0e5e600c19580732f9e5f1cc78973306360c74326824302a622249a28bfd138219844df8105101900d61e5838d0672008400981bb0e5e1e9c06392c1127a24dc49a893f128221e4456880110060d641ab8143015e03ac383810509f213ec096814b006a39ac2a0403588b200d20a5d4ef08560a3427584e3065216b44488874806b012c01a879d02a608a4c07880d105620c412782450fea126c15e84e309aa1b3c489414387961cbc19c838d018e4b0449b887906b2047c49a88ad0042004c0dd808b01d613e4274812da6c22fea075ce6b0a79022e01084e9013e022a063c38d0042004c3978571015e031c069c87f128267acb5d864d0cb62ff49a29749312a302cc748bc0818f004c0108571015e15b41e5838d06721cbc1ac811f09d2022a057cc0d31d22f0a045d87317f1008639780af0e8a0e3401083390796141c16483e90b422784b4a870d048621dc449893506b2108ccf5810501d60a54326980f268a20c42f988710aa60ca45728bfc804302bc3a2808b0eca1e7c01080c717c616d4119873f01a6256c9c48bde81a70e34397876510f623d4960856d1aba547c065811f066e0d62010c0af32861d14009992b0ee2008407e96708043004c04580af3256016c1c6872f00421dacb3a89c88043004c04580af3256))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8a099d80527be2584040919904a20fd46b240ed8a161cdc3cf84ab095208ea06fc0570042552c39b80ad0026085ca1880a10ab6006c285879f024a1444013823a803760149ef89610f020114d07801b2afa354a05ad431079a028610c8bed09d22fc2009c0a100261d443f48737015a085c4a29493164e2d845a9803d1739028605a80df016a028410b80ad0b7e4e444ac92ef01da2c645a289052a1a2d1c0b98a7281db0084594980516c502865c28b8101422d2205ac2170e6e03b405a8b5916fe2c7c0998b48816b02b410b80b501da0f242df939112b24bbc2748b2716c22d4c19c967881db2e142748bb0816b4b6439b9969023902b60ac813f016a17a4056808101d904fe1f1813f0e6e1fa43a889a8827f050c009c0e5002604fa0a1c15907ce050c0108164832713a4643415987be03b607683e707de05640c987370bde65a42ad419380420f9c10b8165908a003a0acc2170287321c2748c8e81db085c076813f969213a45a940ed81da1cdc2f799691e3503b601080e584e6003a06fcb5500422eca05ad9a70a0a0f8c06f80e507be02d2072d29f0d52166a06fc0df16ca0f7c05640df87c61e7c39b80df07be02d43ab93a70d6a1aa425584a932b207744c185130c19038e0b2832081b72d9461c40c58042003a05ac0db016902ce5499a0f077102b605682a116aa0f9c64940ad80421c545d983ef07ce345a048c8db068a0d0c1a3408b8e6e4f1a02dc02307920f7c04880a90ee2008c1e480a90646016c04540a98646599c36086dd056a0a440e484b12bba5a1cc12808d0cbe108c40d842681170c8cb3383c9124e09ec39b83230d82584c32681c91376187448f891b0e9a239495c8b5b2ac2683c2df808a81230f7c1e4892700460c8c36083e90ee2016c5a296130c9a26ec477956080b71b04b0980e90c9a26ec48f891b11ca4ae4ab099e51911005601187c305c21ef400a87ef07be0f2405682e1124e016c50e83ed0166683c2da80a9312613bc2798899121a024432f850c81531ef43e187ef0fe20cb419180a881672574486813e8153087cd0799e50b5e0d342be80a8815b0ac41f686dd073a57e4aee891b1dc204fc4b54015802a02b2048c2b10dba1e64436953511fa56ac04880c51046208442c8e990941019e27780ec802b008c059850d0cba197c36e82e10f7a1f0c3f8805b056228741f683230f32019c1aa801512ba256c4ac896101ca219c4369535119a4bbc401982311fa56acc6880e30122026467587e309ee050c124826f1966215442c85bb0e9a1fec41184290189050e17087bd0f861fc439b82d901db65a4022401585620fb436e9349341e056400a40e58dba28741f6832312ba25644b0886710da4bbc40198d101322214675406785c21ef43e187f10eae0fb436080e501da0b843de87c30fe21cdc15883ed0dba683c033814302b30f34aee85f51dc1050ecb4943081cb0b843de87c30fe202cc39b802307da039409f93490e9a65a468c413f8dba016c1f6832312ba25644b0886710da4bbc401982331a2026464340e585c21ef43e187f10eae0fb436080e501db2574314869b152103961ce82e10f7a1f0c3f8802300b60fb49a49a0f0e9a02a2059c2e10f7a1f0c3f8802300b60fb436e891d1236218c95c95f930464d24d07874d0e6e022c054401599d607b400a40a98f8635446728e05280d022e3e18c8700cf4d0c39380c880b70ac41f686010d821b743cc805b12ba683c26784d9122221ac2d1405b856221b4d1784d12b55008e017802306461b0436e8067039226ec48e87ff0166016cb55808b0df252d49ce82c30c39019e01787c30c9a02a403340b3805e02b63e180a985c206ca033c02f0f8606cc01780230f86584c033805b07b61fbc016408ba67e3232033c02f0dba25c41f482b52bf20f34aee8ae31b5e4dec430891b0165016e68594b518ed00be01183230d821b743e1802f07d20ad414881c909620f34aee9687084e108c016808d01ca05643f88737006665a40568a652b1100be27780230f8600bc3f8873732d232640228cdb07ae4d0c4938b6c805f1ef4016948131ea0f5c64240238116019c1e483230d821b740e1802305220724afc84b12bba5a1c019864d1236108c213808d2c2604fc0768159015a120c40b95592c2e00bc56985f50c75008e0d88023038610141ef879f0116019c1e483230d821b74646805b0326008467b93491a1216ec4ae87370eae050c50788670f6e0e1c277985f02fe19a466d80a90861070e0d8802307be06ec045806707920c8c36087c30f7a1ed43f882a90eca04cc51f8a430ee2070c67b874d33ca16ec950861d1dfe12dc4ae895b07160e2411484f109d258142fe886d119a1fec31895ab2c6215020e1c02307be1ef43da87c30fe20aa4099877101160f2419186dd329633fc2da9a23141e25741c3890d0ed235ea099c323039204cc16f81b78c9a0e1c6bd41b18f8606cc1f081b107920b049c189271741022e0d883ef07da022c1f08ba1265231da045c3e90115016eca580e919fe016c675823519d106c61e489270f4e1f0c0d881b38fde1ef20d8c3c903621e9c36e83e12b0647ac0c78015256e2e3a0d8c7a707c2060c9c283fb2b0669543de800b0fe5019e0d883e105620abc0db81b32706019c59c41b783620abc9c18067174106ce15793830792) (q (ReplayFast.packedGroup 6 0x5704239842f0096118445588a12f35012e3969691179d0116000804d014100e60008039009a334a01cc001003a334c5eb86c70a5e16c427c86010ae21cb436a879b1956126431b8ccb00724cd461c8759254609fca718437098500e62b88749119e24f477a8538803b004c00e803900960112026c08b2d464f1a025c013060a21bca5e87e91b4a30746cc8d0530e220142b4804d1b3d00e600e8013009600e418287e900e90136326961318dd00e60098039192d012e009807712620bea00ec6d1003a012c026805d27c6004c03b87e915ce34c203bc01300eb34d42778da480bb0e7439e8611002665a4a3e805d183a369c0b18da480bb1cf422583390da2004c3cf87e91832003c0b58153172a31ac20586f10eba293c14f8f3b05050136025801329260a3c9e3404b8042004c022ccbb09d2329a01cc4ef19750096aa280ae803b00744ff80210026322a00ec01d13fe004c4e2401d8e7a004ca3e89ff1a061fa46824001800200742dd852f13fe00940268044804b27fc36893e30f86601c9f88ceb0c9a4f1430c895d17be24342868cec803b007400080250e7a14bc3a685bb07d21f244ac936709f251e4022947d32d21f0c00993f108a6178401c93c70f0e011ea6e87a880731f0c29780130e7a1d342dd83e90f9225649b384f928f20114cb485e125f64fc4152864d28fa601c1e4947525de0e749648c1f0072186427483b880731cf4a3e8231163e11443c382670f510096000874d0b760fa43e4895925de012c9648013182e257429787c312061b449f1802509de0112012c013300e4fc460a864d248a2fea00ec0010f861f3a000c025003a16ec9e38571000268ac0d34001803a00949e385bb0ae21d349d88047012613e401c80010a7251e422b88e100ba24e2023c6ff0e5a2ff464683e9056a1f249789a48800314bc022801d004a4ec49e3874d0b7666dc01c8001044a53c4a3a895b1796323447a8eff275603f43b84039915a234449a8939008e4eaa000c4f90ae21d342dd95c10a7a14fc22b805d0f9225744ad89612836219c47a880327561db454c80390722016c077800080bb0fa419880470b263b3a02dc89b0f91011e1f480b50661000623c8ae1000204d441e931f00ea267cc928a148003000408387b92a7d00e61c9839108f21e64114892f082e10843e4895b008e20f409a805d02121dbc01c892a808f4c7c03a803305aa267a012c01d0e9a16ec2978013008e0f7c4378045024213bc5eb8cbb004a125c53598f51871011e00e804700b66794647405b92b24d9c4ae890d0e6e16ec29780131796322c64684f928f20114cb48c8f002a5a6402d40478e6e00743a685bb0a5e0fa43e4895926ce012c27c9479008a65a41e480771e22011a03bc7c317fa0aa4662404787d21d342dd87c912b24bbc9b384f90d1e1e644ad895d12062434a3a809d125604541d4812131b6127424c8179067a0cfc46689611006432c023947910ce506c0968099097a23ec3fb889f115620e409a93ad0a8615bc03b966908c104b624e84f9008e28845eb88fb0fee0b6c4098839028e04d412682e527590486181999917ad045634b83a2813b0fa43a686ff0af608441d2868717fa2f5c58c8bb5055e63745ea9531179d012e0258093802632ea025c52f00260b7c5e9401d8e9a16ec3cc8013003a0e741e5833907d25a5434a87c90d0e224c4ac92ef074e4b2460f8bfd097a024c15d87350b1e3ac427c84fd13621fdc3fc8843182e05f411282ff013a0c9c192838b09e2201a00ec5bb003a01341ef92b50d46012c27c947911c22eb449c404b87be1f0c297801309de305c1eb98f51552012a026c01313b213bc680401d8a5e011400e852f008a06cc27c86d50e9a16ec3cc886f1522070c39a8601009a17dc0908115119e2574408853d007e64bc3e48337025e1dc41f1957a822b070c5f287c32836219c56898230c9a1dc4b0983b9022a33b2090c4f9079216ec36e8b2b08ae0484675812d25461dc2096c5fb302d04862dd8ed3025a2f7a026c52f008a06cc27c886f0daa2a443a685bb0f8653b4478817b009a1b7437186e915a20ee4c648770809b16ec3a684f929da23a402687c329962484249849f0241070e5fe802f1a0d04862b686d50a5e004c2fe84c9035e06b47fd87a9020604842f2882b037650fa0bdc1c333d213e43a685bb25c21bd429e81c72996248424f810702f6210c41d805c838f1b7467641c3919623349b3895b122e1a4454441b38daa004c182886f15222f8c67f8d01002a61c402dc05b19d506c61ef87c10d46012e0099331296a34a2023c04b008e150a0d3c02317f905960c2809082b3321c0108cee826732240108cfa8027004c0998185265a02443f841439926008468b413f9b1e008465b4133a6c2004a076c0cd00423c9206fcca500423552009c01301be655cb5286d501da4ad425286d5156a1cfc282948733f6114c98084492fa6113c13181a71eb503b614b801281bf281400940b581fa3232056ccdf193e3532050c4e9196100f64988bc280371d443f48737007a04da009c217015a015ca1880a1016a008419c98052a964b9c39b80130fd21d44a138136802702840568057042e50c4c0293df12c20084aa58737016a004c3cf855b0036142c419875501be16bc0599a0f02263d4407697bd031a04cc20681dd08ca) (ReplayFast.packedGroup 6 0x1cdc00e99690afa0204c3981ab0f510076008801b010e007400fcb1d09de2c9a00ec01d17ca13bc5ee401d87de24e4470950328ea0f2c5e6401b80220134617401581d26762008c001002a006c00e8011003e4b64281873f005e001c3f8826d11b100be669801d0022031400fc5030e7e0f34009879f0afa269c23394d5023e0cdc21e801f19a6369401e8db715be52a41368d4b00a6125c2d290d533b22ec200fc0a10f3e119c19b816b0e7e15f4a6a843d134e047c1e6803d0312007c56f873f0afa140c136805333b213bc5ba401f8eaa15f4025814a8023007409f8cb71b1a3464a438011032220142b4987118ca1934b098d86803b007467e92db10de346200ec01d0a061cfc3cf857d134e119ca6a811f066e10f40438c9307ae00f468694a913dd006e000801b003e008c01780470daa60241ef8035002f005c0cc4047910a50c201ac00f0042323a00bc75b0e7e004c3cf85df002e1f543c8402f8036521c9ca943080471fa4120857d11b1007e00f87e9272a251467c401fa1ea04ca00dc001003e006c06f84e9001e008465a401f8002006c011802113460cdc3ad8503079a0ad41ce873f00261e7c0178035002e333c1a281730336028c1d5888d25ce23844498047003e015a023c0130f3e288465d8b53195608941f381eb2a06109461c8c9d070e1bc420386d50c7900d6000801b005e008c010819916a609a41128a1901b500be01180210026177cc74832d01da00bc65d8cab187216cc1f2840923e100be2ef875b0a06027c955402393460cdc3ad8503001e05ac04f80e50bbe01e42b297f703ee00d200dc7e90bde673c34d949700361334040401b8e7e1d443f489a907c6251400d8cb4802b005400080230f864b6c3f8800f290e00840ab8c8f120a32aa011c7c30026008c65a8d790cd60f5c0178cf907be64ac43785e50c82169492b402f87d24b249ef8961342e354a011c73f0f86004c3cf89a708ce15f408f833729aa10f401183c907be06ac017845300a60ee402382c707d232ec1858c9c808f34046478cdd0b6a4f144b7804680a7044c3d440478b4a1b3424b85b50f32180c37193c512ba256445c891326ce0b2ca3c86fd06b500f61288735116d00be4d381af0f3e119c095802f0daa0d0c218402f8e7e15f4a6a8755039637f450081450101008e39f857d29aa1e7c23383370eaa140c3e18adf32d24ad40e58f511bfa1a6c50085af010e008c15a83cd07d20e949ef896101660dcc32540238026340464781c319ba0f5c12885a5233900560118001005e1cfc3e1879f007a011c01080e5002a2d6c28189a70afa333c09584ef16ae1b54cc1843a802b27fc043801531ea2cd2023cb4500722d2a01ec73f0f86249c1e483d732d24b6403380871a7900e604392da80470004c958023005e3224277992b0026322c2da87c3190a521c01e87f0805f00e41e683e9015200ba01cc2b50dba0f34afc81c910c2193401c40238dba0f5c02382b52bf20fa40e4982510c2193401c8022808f64ac01087c30e7e011c96c87f119f6001ca4394930ec6012e0a281ca808f011c2748ce4808f011c01ec57d0f3e119ca5887550a061cfc0a2934d27d2121c2ed8f49036a03a401e8770808f004c2d789b90c8500f636e83c9056200542c59a22807313849a24025879a16dc02e401da5b6050a000c001004a00f4025810f0002012c01284ad00724b3c00e879b292213e446f8867007a0f5cc1184ef008e63d4640404b800200e4012802100964b2c6a6404b800200e4012803d0a5e012c69f8bf70c820f5c19198711a8a014c0d88ce280a720142b498c918a1012e39b80010072009401e801d09f21e6c43799690792011c0298735009621bc2748cf280a706445fe404b80720004012803d003a1e6c27c886f0e6e65a41e48047009601362748c068097000400e8039004a00f439b99690f3613e443783c9008e012c3a983390b6206441918251056a05ac58385691c9e2194430864d070e0e2c472887b119a4b9c3ca92ad06b60eac2b68e6b0206590c29d404b867213e43cd80d5350a1d3c49488ff009661c40c8404b97fa54c46034047985e34546db8339100a0ad42b486010e6a320432696131b7e1d3cc4d880f10ca222443b945b300a10544c0403d8a5e1cf401e99690026252c22985e1008d00f601e852f0c8214bc2748052807b13bc36f4025804a1fa4a498001003a00e401287e9272a012c02680752922237c46e88e3283621ec9ef87510fd201dc3269419070e020c01e8be481071cd41288b03103101deab08ad1007b5ccc01e4075804a13bc026c7370fd251f43a8939313520f7c1f1894506c5009601c852f0042003c012802b009a13a4aa581591ace300c39f8e710daa61c419180210f3e2014c128e4f09d20f8c1c38c5b2f861d74141404d80420f7cc04954a804b0084007852f09de27fc39e86d10042003c015949315be01345f98cdf00ea054c07280251899013656f804d292501d65f98cdf067205aa026c45325f623b406380831b81012e09b8bfc808b0f3415a93ca8073015c01c804500960134a49405d94062402026c7650fe21d64376873d089614bc075404b81a6524a022c04500720004669949315be14bc97d9749018e3af44764039807233142748ca8807312b4000801d007201143a48571131a13a457f8935115a))) (q (ReplayFast.packedGroup 6 0x5e63058178805338340848aa90b4e00a20bcc04304ee05dc01b85e282ef3894ac741718206001a0b5c5a7287223ac9b387ff121d059e498877082c31e5401b878e82bf0764081414fa9d6113405f407b9982307403d8093808e006a03dc09307b201ec4a7890d10ce1b2c399815f18de608c16b8d99048636940a786bf0e721934356862b00861454b328b99070e62f20afd4b51982307403d894f121a03dc6cf816101261b2cac181a105824e0c1fc83410f4a057cba48da50646621c6d387390eae573435683850a5a0e642ab87bf0f51057e07b8d9f1982057c0b0cc1d1b3261c46d2415fb06a52d4ac18187031606941c0414f81260f646d28c1d0646369c081893b0f7a367c07bc2c1270647aa047c25107b20ad4c0294c11c7901ee97b809280cf062c005403b80f60f2401d814f061e05c40af81670a3a03dc262878b01f6019c0b1816080cf04ac1ec83d700cd01ee01d814f061e1dd428b817102be059c28e80f7098a1e1c3c5877d00f608b40d59837011e011c015816a811f3a7c04794e70c1905c601d830f033a08b404885e282cf00ec0a7830f0f16147407d80f71e3a0c3420d841502ce03dc02387d903564ac20b3c03b0a3a03dc2cb815f02c73544015815a82bf0674bb1414f807601f40b385850a2e147c356801a826b46e4a02406f81fa00b201dc51d02be06ac0b3803b156a0e6c0d48dc300de5dda047cb97214a49247989215029e228a037c1031e7e00b403781770bc23544939840f247101be015808f27ba052a01dc1a903565ddc0af851d0a3e160404b803b0eea1e2c3c3817100564d840ad806f02c62bc4262939d06f609d414c814b0c56568c6a18f2702d604d40ac83171e3901be0af977700de0dec57989a082e3011c01dc1670a2e147c0ce81ab02e205e42ce85812eee00ec00c801b31a6055c00080cd01f22aa40bdc73329e900ee3ab803a82f306ac0b8802d0bc205de10d813682e35ddc047801a82d734bc2d3807282bf06acbbb81ff02be011c3eb990282c713142cb8d2f00e6169c0b0415f80365ddc0f8937e82b3305c2d3805682af042429b4153813233b467c8d010e621b0c759414b80e6138c057400180021eca0a3c0011529050e0008a8e827f0004779413780023d8a09ac001077504ce000815e825b0004312412b8002259a091c0012c2104860008d32822b0004caa411380026502087c001168104260008bc6820700043f940fd80021faa076c00118d903ae0008cf081cb00045c140df800232ba06dc001186103560008c9081a7000466840cb80022eba063c00118b903160008c82816b00046c540b3800236d2057c0011ae902a60008c7e814700046e340a1800230ca04fc0011395027600089c6813300046894093800236a2045c0011b45021e0008dbc810700041f040818002335203cc001197d01de0008bd880eb0004692407380023522036c0011941019e0008bf480cb000460d40618002304202fc00117d101760008c2680af000461640538002342a025c0e7281900de01b877f0f163c340d28090807b01b4d2a843f078e12a42558349006100de3c5897b0eee1a2401b844706860d14082818d068d00de3bf878b1e1a000401e80371ec61dfc3c58789009601360ce875e80974c04bbd84350d42189a023c0010fdd00f615194e70eee1a2201bc0010fde063c10a87d9032e00da017c535005d00e692085f7247d00deb228004806b07fc982402f80c258d47ac4029876612fa011c0011abe512c6ac402186820fe41bf401d8dce6844c24401b8002048a00bc2251add00563a080728027004c00a8f19059a3c2a00ac2d305a2461a009d19923b60b3c797401180021fbc01b4007865a00a2000c001000e0044007802117ad001e008801300420054b608001800e008c00040158daa00040039809290e0f7c00b4013802213a45e74001800e00040088013181e1fa4a5e8d18802700040088014800f0044000801b000e007439b8c0d00ce0004003801107be2f8400d83e917a2007460686dd002630243e5895925de307c34682af0792519419c872302ee05e413e890d1206506c68c895b28ea2c842638bbd0f3210149eb8c0b0e9600bc5fe87350b1e193c9ad84ff00be185a017c75708a6396c379817e803b00040088007181e00560108bd0800f004400d8015003a16d40178035278e0f2ca3a8b29098e2f1496c873f0ec6046c003800e806b1e7c01087450e7e4b64065876307920cdca3a95d516322ed408d800717ad00be00a801100722f9c0108bca803b00540088013183200845e94015803600440098015003a1d5439b879f32562f8c2be846717a60cdc1e58bfb0b7e0e0c08d8bbe802b006c00e8011006a1cdccb4857d10de16d43aa879f0a06119c29394d5066e047c21e845317fa00545e58be50e6a0c0c017803d11e24ae4d07811b066100be43e887728364ae4b349a0f19d603a419840158f3e119c19b857d079216d43aa873707d20e0c01783c904fa506c3cf8467066e0e0c5fe87370afa535421e8303341e256c43d803d002a2ed201ec3c90e6a0d640db8614806b16d43aa8737002200d45e6857d010e2f74263811b177100d62da87550e6e0044c9584ef17ae2f942be84c7005f046c5e1401d80360044009879f003a05c45918467010e05cc2e18bd3066e2f8c0328c16803b) (q (ReplayFast.packedGroup 6 0xf4cae400d811202140918035001a1f843a89724801b022401d812302de02149f08035001a08bcbbc972500fa0684107878508b617a40718209014a58aca90400d82460034a5a8136811302142be8a56810b048c042934300350216180877902461a049e4822d0109016e05183ed015100d60c38e19070e06643c587850ef21e34006803506be1a242be80fb00fa00ec11681a10bc658ac0b1805b2a42198c5bf40358332061c3c5800d0afa00ec1b381ad0f1a1de470c816f043e00d411781a103720a9c15180192ec6058c7ec90c520860ec47a3808901c202aa0dcc3e3070e0144178848d098254841b284091e7e1924693993f1a3d0666b7f816f045e10241fd80fd0035061e0cc878b030e5ddc20480fc83330f240cc96ff06be04dc2be9569296a236c066419982de06641174067826e5b3c033845a836f040c00c41b587aa152a0d3c0bd005906360dc802c81cb02fc06540c9817a696a05fc4e900df01bc5bf80a52cbe13bc5b4406f814a002c5bf806f01ca2de42d387ab128e4ae40528b8501920b9c5668d8302e62e041f1845a80df01bc07240a5817e2e1407280bd16b202945bb818d1702069c5998b650bc62d2496185a9126e2dec3ff94ab258e2da20d3cb7701ca2d241f28308831b2d644be897901ca0634599825f16fd063605f8b85014a1cec3a880e5080e2d9449885e316fe14143448037016e633c5a4864d0e6606345be99af25461a7c21998370a5106360729a83163d029605f8b850f42039405e8b590a0606341f183e5166664cc5b28b4916f216bc39983390b4e05ec3d793df129e251c9cc85910742069c39d8ccf16fe1af40d98b7d0c061b6c45d8b691cb6029435d8b7a836724c413f97f50d3d069e5ac818d017e2e141f28b330337040c498418d817e2e145ac8b4901ca1ccc19c819b031a2de20cdc0e50bb253fcbb18b6902e616aca6f418d81ca0ce439985a70ca62c7a082c339071a52cc212974f06b102fe5bf8b5907d2039405e86bd00822de45a4873315720ce407c94e116ee16bc138406f8e662d2202dcfd9220207449b94009817e089405f818b07de01ec08280bd034e016c212800900de0634041950f17e6138c601418d817e062c2e181a7017a01ec08283ef00b61094004806f2afe0e344ac87ff01064b1ca878bcc80b702fc0c583ef017a225444987ff2572170c97940098eca02fc0c583ef017a0e1c02d8bfd2896253c4a3895328364ae44238803001267bc9d184270b86683cd10818d02ba066c2bc88d711a621cc41b832901c2079cbf481e88337121423e87d2831b0634077832910ea231c27a94a508f61f4a02dc19b017e01ec08281b10ada016a0d8c739008e1e4a02dc07b017e062c1f780bd154a15f42e1818d1a321d341a9805a834f141403d419b8eae066c05e80bf00f60414041806e83371c64387807b031e1d8c113418b817e01ec082819b01fa062c0c7801a83175d8c0c585e8833702fc03d8105008e00f20c6c6c90b5609620c5d65b259d045eac183f9296a06940c5811704f211b203dc0a5017e02f403d85a70b6e05f408688eb12b250e42b681d7017a011c0168beb06ee6aac46c407b817e029405e807b031a25643ff8c17047a2f4a0c6c1ed182d05fe4a9896125e5029605f801f017a05f400580a517c905ee4718953058902fe58f84e9164d00f63ab85050e761adc00d401f86e205ec2828105031a00f458d801b03360f8c1f28b17003e4b4c081875d006e2c9c0bf802b06de02fa00fc105003d066e01e810516362c6419c8733031a2c8405e830916522c9c35e94e102e602420c6c03d020a2c6c28585d9329e525458b8b19163a04961f2992c820b0414ca785d90a16089401e87a1017a0764bb181252f7605cc66783e30e521d04725894712a64b9c4018425033652cc0c6419b97960e345f34105807a02f4041810503362f842de94ff24ae16ac5ee419b820a2d943ae87a1017a0f9c282976302e6046430687290e82555c72594e1128e0ce4973818db1622ed2082c03d0036020c11280bd0fb204141f391472f5200f400d80830eba1e8405e92410b56040ccfb80370e7602448ed8a61031a06741cb8352820b2f2c5f0943126022a940c68bfd0b522f9c39d810506662f9201ec18f07fa00f20bdd36106e102f605e8191026e0f641ed83c9278e2f4c2d38199163216dc112819b17b605ec5eb419b9632066c5da81032a49066e17083eb347e681c52b83fd1aad02f609b83d907b606445e985a717ae066c5ed867305ce05cc1e4873b017a1ab2098cb870261066e0058136833304dc1e4939c832f661421d4191826e0f2410d41898cfe34520c3c78b2dfd05ee2e1867681f3216c4ac83d32b764f6497940cd8002055c17d832d003203e40bd80cc82fb169c11f417785720fcc37487c6821b4d9c3ff82c481b30f54086406387e205d47e394af21f100a668083391975002e0148931296a560c9f38281031609e400540298052040c1fe95692b1e58940bb82fd0342062c0c7832d01b2055c17d80630b4e45f4d01926e80530ff401496250c1605da014c02902f2060c0c7860b0bc505e61fe845a805300a41fe832d0f42618417595670342062c0c180d909a60d3470681091552169c2db820a80530ff4196827702f25894c3082eb2ace1e2c1e481a10316060c06c80290699) (ReplayFast.packedGroup 6 0x90c3998339173501160188bd718463004606873306720d6c9fb92448067140c3a086d325f64fc42298943054a12442bf80510172132c10284a7094608ea018c045019601ac04c80330116015c051803101524edc0574031880e00c202bc033011601ac04c80450196015ca3a4045806210240188405002100c60398059037601c4007806b01320114019808b006214bc08180853226028cabf8145015e256c4ac8961216609ac43d92ef1006041c09d883901a620b4397810480b301ac04c80cb07ce01c4081806b006600c403e80a30eb61f8402c407d8066022c0358099019605d4a3a800d21f101c603580990066022c018807100e601f406583e702ea089486890ed0356269a03ec07d006215f428180310bbe0514b39407d80e601ac04c80310146011c1f4802d0afa140c39d826d122901ce035809900af0f3402b4071806201cc0658085010e01c42ef97f700f9021e03980cb010a05cc0358099008a00cc0458031010e177c051826b015d021e92181a10afa26aa042c06b013200c41f483e5014663a4054407380d6026401883e7044a01cc4d3819d0c5e034a039cb51006101ae00580d300e605cc03580cb044a028c02383ef00ae0f5c01681a12a9901ce005809a80d74d0c0184063ab06055a022c033011616cc0574033808a032c03180a3015e00cc0b980d307de54544ac92ef2b0e01aa038c047001901ae0c7809880c702bc01885d90a16138ca4a8072808b652c018c03102e602d40578063014617440228acf01150116022818f0061018e0058045815e00c40b980b501320114031808b0b8a1264b5e88df11ba238c47088f527be257c03580a30eba1024069833907965ccc96183ab0152003c15797cd0de22d9477282030d3e021a035c74d0dce0fa43e64063830a00c2022c099019602bc05a8063011612642e488e327be0112031c063015202bc05580b50196174c04c8031044a01ac2f4804725122bf4c0e846e80d70f9c05a85d3006205cc4988407020600dc069958711162234481884b03ca04bc34f82f71c9a021a031c099019602bc05a85d3006205cc1128137110d00c6018808b006702bc980813e806300cc0518063014e01ac0a580cf012a00cc0518b650206030404c80af0932102405a85b109f21e6c018820d0d3e022404340318066028c3788a4f020602bc2048213025e04f40a08031010e09fc95183b5060e0c44a7186a3077900c608180b50e9e1b94042803104ca1dfc03840958066028c5b28103081207e40fe869f010e052c04a808981121dfc35740898066028c05786e5016a1d3c52780c10132126427c879b0eba1e8401881110a125e82018c0d30672015c15a8031089602cc39a808880d7030404c80a907ca034c1e5973325ce224c035821f0212109a035c1030066028c05380af0152030404c80d32e662234470873b016a524403983cb05720f9424c879b0eba1e84096811100d60d0c066406b815202640699733111602bc03588ed016668bc02b40cd8066028c3ae80af01521bac2048109312d0306019800b0145029e01980a30196029c08180c102ea05e404c40c18196089405a85b109f200cc051800b0132034c1f3833907960eb444a84270182020c87640c1880e0422053c033014624c40ab409bab060042022c04500ad00ce05a80af0ba200cc05380a90136032c20287c3027e011c70a9272814f0b843e1801080671f0c1f480328137029c04d80a90156026437380b50ba21d341f787cd12b24bbc9b3895d117a03042e484df0116034cac381bf0a0e024400740c1892a12640399301011502ae05a845708ba4a8c043409b8dce02d42e8874d07de1f344ae886d0135029e37380b50ba21d341f787cd12ba21b4ac180a9013755cc02b40898c026482042c45d0dca094a03ec503140215f439d99d680cf125c24c8d2680c7002c00d405b89d203aa02cc0e501520264057808b0182018a01ac52f345a18e2019c05b2b060262006c00d033a00ca006c00d0792457c20e9223006605a403393b8806704dc81883c92d9e00cc911841d069e457c0cf800d017a5fc4c21807680670f2400696cf017a0a9c12d818d00ee23ccc21400d810a006401a8f3901ce00cc03e83c90b3e457c006926902da4c1407985591f8e06f440b8813103a205440f88c70112026c0a680a700b2095481890b302165eb2053ceab051a0a5414391a724ea470cb97863f2c5e0d842aa409b8902006407380332bd20c7c18d82ad09ea09541b584b92181022603e83c90b3e457c00692690be249ca042c019006a3ce4168807d0792167c8af800d24d206ec116808524e602240fa81ef216643e4299815114822afc73940899f8e13641c7408583763ce4019800d24d205b400c81f303fa07e487c85591f8e34dc859899702a20c6c156804b08e242e201ac07d0792167c8af800d24d205b404d81bb035249bc2f5927303f200d203ec0f1244500161ff9a551bd6001203ada0f2afe003a01ec4ef09d201d201dcebf2e7e029a01ad0b31cd640c2006c089010a5c943c2812302de08bc03e803d001a00ec3408035070e02acb15877931520d8434480cc81575c94bbc813501c605bc9f080e10156310c3ef80bf0bd2078433140e1807610e2055c3b90032087c2f4952100de050c6bb83ef017a64fa01ec0890246021401a97250ef2)))) (q (q (ReplayFast.packedGroup 6 0x323c0058cd2807f00a400e800f006200fc68a80470b4e011201fc0310e6601244a9880312a2200401480510026003c01f852f00ae0894a1c8425084e0e2c1c4838d01de12040058a451492235202bc0310b4e003a024c05100d500fe00580310e660144009800f148a292467c85a70b6e0434112816b050a54dc44a8425084e15bc2b98947071203bc9cc93fb118900a60288013001e05f4018401d802600a4007803100a251d4a1880151a0e00746764029807e25643ff8031001e004c2e7934b017a012401880bd2896015c02c86e90026003c2e781bb0b0e00a202bc031017a004c00785cf0376161c07b80570dc600a6014807a80b3312c00a8c7280af350400a8daa80931be4035403f8682004c00785cf037600c4a9493c507de612c9d180750e86182c39d86ad0186318c6c08a0b022d00ce021832d30d206da014c0310d965acc0a4873300e5004e0098029006600de2ef8ab7022900ce01480132686024a014c0510062003c03781271762161c5a9800b16c2015c2718b6e802700a40058012805300a46a98cf909c600c400780bd0b0e346400a8033196900a600785870052054ca1880151a0d00a60078031017a37cc0148d21002a003c2c38033195500a6018800f017a258c75b87310d9601645fe4013808e003c2c3866b0062169c380400f802600a4ca5800f02be6432007c03f009200dc0388d150062011c00780fe80e300c4ad183ef008e08942e1817f10061094007c387071a514c00740378062568c6698c8f006e297c2b08947010e01ca024c60b0206003c1ce8195007e00c403e8070807f00c45a980bd007e2ec4024839d0c1665bc0ca800f173a1b0ccc3927e809300c45b0867f01f216fc052403f80622d4c2ec8b65001653fc59e8b61024a2dba01bc5c319a500a600980310ec602f401f8d01005200dc6d28409156e177c08940299726004c01f8d01006202f465d80290e6602244a392e707ee305a01fc0310c1665bc9a1800f0206364c65d97cb1b3647ac17d40378092251c95c817718d203a46cd9a1d1ab5004e0098d79006202f4024894d128e233447a92b919764b0c007873b006e340435684f700163694335874d007e64bc05d8c68806f004c01b8031017a05cc65d87330672152c1b8408984ba00c201bc013006e002c6808031017a32ec6388057895a00540194037806202f46d280470cd601244a392b925ce03d401b8d00809300c4a259a9b1b2600546974037ab060bea009c037009205cc02b8b8b006208940c78cf905c636346a985c10025015e0c28049a602346201bc03726c200c4cee8165001e20a402b92c30062334c64e8991195500de01b8085009234540458db719a600c405e944b128e4b9c5d883e70112561a045cbb107ce00c405e80151a961b24669873306725384044c17312590126018804916c22ae45a94049806202f42ea93a312b21ffca25808700924c0400a817305da341a043c031017a1b2496387ad001e1ccc04881d5191d0126018867f19ba25240244085831e24b203ec7e7009101ce64e8015198901c60c7958306ed00de005803716a604740188b6106721ccc3e18071260100de01880bd0016141401b8c8f0e6650c400a8d07289616a44a6800f11b61cec19b80dd003d00de11285bd0027002c00d83e7006202f4081803711b6024419b817302320e9c3ec888d25ce212c44981e5084e04bc189837b003e020cba49147033e004a038c173036a062a035c0310f5a392c02cc0152a81015e01889370ffe015ca458d4a80af24d495c89370ffe00c49a9948b1a4101560c495831901014605e803080930024018404586ee0fe493740338062555c3998049008a00ca024c7ad006100ce4a392e72732253c018955706721ccc02482b50a9601446c98db71ae22e746b28eb7319600cc6bf4051856a253443d894f10ce0ce4399825101a23c1c1ad9a3300aa3794af94049928e4b9c9cc80312aae2ff460b8159185e35c45938c011d6e081c6068033b1d200ca022c0312aae01240228c1726d63002024c0311b264dac6b2404580621ccc19c854b056a253443d894f10ce09440688f0706b601540244033806227c45e180d118e500569f892fb054a011422980150a4a035c04b80b9098900560198045002a1aa4476401588a6390400a40458066011497d93f1054a5d2402886830ec210dc4764051a5f64fc4152825b08a600c424884c50352068c0d7964507ba1d7a022c033154a056c01880bd008a4bec9f882a5046e2a94a7e80330c9a014460b8c231802303445f9383164d014602292fb27e23b7c55294fd006619340188051196a32ec6658cab093222fc30192450dca2d4c47f8183309a36ec61c405180621b2c02292fb27e25d2476f8aa529fa047c01982430e821ccc028838717120d72028d62f0c9a014402c85e1077200c439986cb25ee471c944894f128e18d4319890325725acc02b8d8c80b31e943ae89331169014601887330d961e94326877300a213dc47f895900b21fb402b40598062354cb408d7880af00c402b8d771cf635b202bd24526a636fa028c7332d3d0116a7e803327e2193401883dd008a33ac6478cf917ca33b492287331191011655294fd023e00cc9f8864d25f6090c0188797008a1b2c15a8051196a32ec6658cab0c061b94922849925d10146365811f25f6) (q (ReplayFast.packedGroup 6 0x4049400780661dc2002c0470061000e02b80018016020c0008323062613a40d381030ea2002c00286bd0f2e005c00f8bcf17be102cc7498eb0e66598419c8bf9129a13e4c4d8bff04fe690c34f400189d2069c08187510016001400098eb000e01aa000c003034e040c3a884ef0bbe13a40d38103000200142d780bd03761cec1b7875f043e08b40fe81f900364fc43ca8387085622543ff810d0045006ec37981b23c23e94844802f23bd005e00396fa8007000c0d34005800a006c0128046800b0614005804700620014019400db1d200ac37887a1149e642c0ee80690382040a003c5a7000e020c09b832d23c613a45dd40078b0e169c00380430016011c2c385a7000e182c0984001800200f40074001804e50c4000818f2b0600740068ca30e6631445fb8017007d000600e800d026600740068d350002010401fc03f0089010600e800d009a251c9cc802728621e9411283eb18a2560ca5a834102e60684027917d08ce03f2000c01d001a01344a9880312a220044a393991a6a009ca188a7b14fe02f401f80452872089421384250526057407784810002328c1c688d480035b940b99583000100fe00e800d004e50c49948000804f00fc0228041003a003401381651a6a04cc02689472732019c48b404d803a003405e84690f61010668c800d003a00fc022994b0266009c3aa80bd0e7615f46519537128e4b9cb99811b18a100fe1ce801d03f60134006803f1a6a06ec4968173001e007400686bd0081013600e8027001a00fc69a801d0eaa02f4006873b0afa53ac0b0843d0c9a5bcc3e98101036234fa020c0751945009e00e800d1a9a009c0228ca3071a03fa013c01d001a353401383e5008234641848ca28083003400e8d27004e0104ca58d348083007405e800d07ca353439584690e11009e00e800d18a200740068d4d080a010468c804d1a6a0614bbd8d27004e4fac65184930d6a1aa46a292c31dca24f2026c01d001a35340208d190e56258c6934041803a00346a6872b01d235143168d270e8e34d41e280d917ed00760078013001650c435e80bd09d20164c7499371a32346c2d384f90b625e640bd894d10d221fc9ef8931020632543cb87330672626c68f97c11a3a023c5f6400d801e01040268045001a00740f183ef001a02f42e18848803b007402883ef0089014600e83e30082060c3a0846b26521ab4b71832d036d007600e8045008201360269329065901363e1804706d900763a08041001a1f0c0dd801d080216bc0c88849009a20a42be8084809b0034d0789590ffe013436e80510e662f3405e86b900de6784507405180e20032026c05100190076006804d341e25643ff801d001a4cfc095405190520322026c1bb008265bc0aa4041a8620fa4006943100a603e402f804d00a234640368041192d01b639c850b0f46333c2be814f0121017e029800d286203e464c80bd02fe512c9ef9a27128d0136006943100a603e49e3804d2afd014e02980511a3250c400685b50b7e170c022805f1a3e1b8c058862d17dd017ea18800d01d2348c6238ecd282e3252029c5af00a234642e189b9008901462dd800d286203e43a687c9009b25644a48bcc801b1f0c00887c3008e00340228039a652006a006c7c3001e011c11283ef03da2584401803928621ae403183f9001a109a01cc00f044a170c0dd87c30dba01b41ce83390796141c39180ad02e602440904029817a02041eb80a0800f002c3f8801105f6000400385b50ced009e68c85bb0b72349a012d36100250056023802c80270054009839d0206006a00ac0450026003c005805b00e6040c00586bd017a00544a98803044a343c0b34013804a004c007804500f604a403d800b0ea21e8402280290ee21bc42038b652862178c013819319d60c8c05e823d30e2254c401822509d210ac67483870e7201f2014c00b03261ccc00b40138026009600780b70e760764005813701221bec03f804c8027003c00580b7004a1bc42038b650026178c01c80d5286200a409b805f01060984028987500a500e6022802507ce002c20380b7026e020c01c402580160114087805b004a031c112861b01bd0096005805b004a089403c40258212002c02d85cd044a009403b83cb14064e6a03ec6d3051101e60a380ed0ffa01e203ac73329c901ce0cd817080e302f442440358dba1d5cac183f901ee0d0401a850d00b900ee00180468033006c19187bd0016006433e83f90682560c994818f034a0684022807127760a9cc2b8ac51d7e00ec2ab89da80e3011433e8071299e0df417c85e7158901c61bd82f91d7d01be9af939680d7339c62a8a871516097a02cd43114aa296412f8c4680af0e740494055820604e2028c67d27c21d7a024d9270021011605f800e80674d0c0058049008a00ca024c00b018a01140058010808b002c05e800f0d7a1b7402387bd176a158c5de403f817a05f2018c2e105e9004e15f801280531d044a14027880e06ca00ec0bd1d21005605e97308027009ccac400f8052014400e80130376003c018803f07c60fac022873300aa34543b8875d2ad62d9402480150b5e25442d382251a0e20042ff856d17ca020c128875f233a5ea4b5c84dc80ab004c0dd83eb005200740058c8100aa52d40d08013001e00c402385a72919011600e8044807f00a400e803f008b) (ReplayFast.packedGroup 3 0x52005c009000e00143e183c9296a0042001c009000e00143e18047002268ec00140098002001400480bd0f86011c0014007800a1f0c04940058002004c04980010016001405e804700060022002c00b008e02840148003803200b2000c001000e011c01c40018002000c0024007800e000c00089310009001e00180370056000401e810306de00140c0800c800b13a40634003800600dc0024003800a0004005802b00b60004005803d0eba1024001805500e6600c03b40038002000c1f282b90e760c7c37083cb2e661ff4c4b821f06860d140418196800b0b840008010800713a406f40018006000400280072652))) (q (ReplayFast.packedGroup 2 0x1d3400080450dba61244ad88cd0b9e4eb409784f912c2200c1f790cb12b24d9c4ae890d12061d5c00383410012000c04e809f058247ac1fc9583006a008402e81c502e6195c1c3878b0cb23ce42ca8a0f011a012a006c00d0012001c0008045000a0fbc3e180470022018c1fc81a112290036002800b0f86) (q (ReplayFast.packedGroup 1 0x141f780770016040c06d8157071a1cbc8f58aeb0caa0172005c009000e00143e180490016000c0048065001a15f403080110076055a008c56d000a) (ReplayFast.packedGroup 0 0xf000600240038001008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39008 : (runProg 6 (evenMask 217) (s39008,get4 s39008 0) p39008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h78 h86 h90 h91 h96 h103 h106 h110 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39008 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7081 u64 64),(R u1 Z5 1)⟩,⟨Z742,(R Z4266 u90 90),(R Z7678 u110 110),Z742⟩,⟨Z1594,(R (R (R Z5144 u86 86) u103 103) u120 120),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3585,Z7219,(R u68 Z172 68)⟩,⟨Z966,Z4512,Z7825,Z966⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5309 u120 120),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2716,Z6494,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z389 1),Z3787,(R Z7396 u64 64),(R u1 Z389 1)⟩,⟨Z1167,(R Z4712 u120 120),Z1167,Z1167⟩,⟨(R u57 Z2102 57),(R Z5562 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),(R Z6789 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4086,(R Z7488 u64 64),(R u78 Z627 78)⟩,⟨(R u91 Z1391 91),(R Z5009 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2282 106),(R Z5807 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3092,Z6933,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3384,(R Z7124 u110 110),(R u65 Z26 65)⟩,⟨(R u32 Z764 32),(R (R Z4297 u90 90) u120 120),Z7703,(R u32 Z764 32)⟩,⟨(R u32 Z1623 32),(R Z5181 u86 86),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2602,Z6238,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z214 65),Z3633,(R Z7247 u64 64),(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),(R Z4546 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1893,(R Z5361 u90 90),Z1893,Z1893⟩,⟨(R u117 Z2740 117),Z6557,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3829,Z7423,(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1193 32),(R Z4912 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2182 106),(R (R Z5659 u103 103) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2942 121),(R Z6828 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4126 u86 86) u90 90),(R Z7530 u64 64),(R u78 Z681 78)⟩,⟨Z1461,Z5045,Z1461,Z1461⟩,⟨(R Z2346 u110 110),(R Z5832 u120 120),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6968,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,(R (R Z7169 u64 64) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z859,Z4398,(R Z7737 u110 110),Z859⟩,⟨(R Z1736 u42 42),(R Z5231 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6330,Z2658,Z2658⟩⟩,⟨⟨Z301,Z3689,(R (R Z7289 u64 64) u110 110),Z301⟩,⟨(R u117 Z1064 117),Z4629,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,(R Z5396 u90 90),Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z6682,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3864,Z7441,(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4935,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2214,(R Z5698 u120 120),Z2214,Z2214⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6868 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z708,(R (R Z4175 u86 86) u120 120),Z7602,Z708⟩,⟨Z1496,(R Z5068 u86 86),Z1496,Z1496⟩,⟨(R u48 Z2410 48),Z5866,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3209 u110 110),(R Z7005 u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7193,(R u4 Z155 4)⟩,⟨(R (R Z915 u86 86) u90 90),Z4484,(R Z7772 u110 110),(R (R Z915 u86 86) u90 90)⟩,⟨Z1788,Z5280,Z1788,Z1788⟩,⟨Z2680,(R Z6398 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z340 4),Z3739,Z7335,(R u4 Z340 4)⟩,⟨Z1129,Z4686,Z1129,Z1129⟩,⟨(R u40 Z2031 40),Z5530,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u53 Z2810 53),(R Z6744 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,Z7461,(R u68 Z577 68)⟩,⟨(R u91 Z1369 91),(R Z4975 u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2236,(R Z5731 u103 103),Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6906,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z724,Z4222,Z7647,Z724⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5106 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6022,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3259,Z7042,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3352,(R Z7091 u110 110),(R u1 Z13 1)⟩,⟨Z747,(R (R Z4272 u90 90) u103 103),(R Z7683 u110 110),Z747⟩,⟨(R u91 Z1598 91),(R Z5157 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6129,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3593,Z7228,(R u1 Z176 1)⟩,⟨(R u4 Z978 4),(R Z4522 u103 103),(R Z7831 u64 64),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5331 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6526,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3794,Z7400,(R u1 Z401 1)⟩,⟨Z1177,(R Z4720 u120 120),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5574,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2927 57),Z6795,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4098,Z7504,(R u78 Z632 78)⟩,⟨(R u32 Z1405 32),Z5024,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2299,(R Z5811 u120 120),Z2299,Z2299⟩,⟨Z3096,Z6937,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,(R Z7133 u110 110),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4303 u90 90),Z7716,(R u48 (R u32 Z778 32) 48)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5186 u86 86),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2609,Z6266,Z2609,Z2609⟩⟩,⟨⟨Z228,Z3642,(R Z7256 u64 64),Z228⟩,⟨(R u68 Z1015 68),Z4590,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),(R (R Z5367 u90 90) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6570,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3835,Z7427,(R u106 Z470 106)⟩,⟨Z1205,(R Z4918 u86 86),Z1205,Z1205⟩,⟨(R u106 Z2186 106),(R Z5676 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2946,Z6836,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z689 78),(R Z4142 u86 86),(R Z7562 u110 110),(R u78 Z689 78)⟩,⟨Z1471,Z5049,Z1471,Z1471⟩,⟨Z2356,Z5837,Z2356,Z2356⟩,⟨Z3175,(R Z6978 u110 110),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3462,Z7176,(R u4 (R u1 Z91 1) 4)⟩,⟨Z871,(R Z4407 u120 120),(R Z7744 u110 110),Z871⟩,⟨(R u106 Z1743 106),Z5250,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2663,(R Z6346 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z306,Z3716,Z7293,Z306⟩,⟨(R Z1070 u86 86),Z4639,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5407 u90 90),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u53 Z2761 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z546,Z3874,Z7445,Z546⟩,⟨(R u121 Z1280 121),(R (R Z4941 u90 90) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,(R Z5703 u120 120),Z2220,Z2220⟩,⟨(R u57 Z3002 57),(R Z6883 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z712,(R Z4182 u86 86),(R Z7632 u64 64),Z712⟩,⟨Z1500,(R Z5072 u86 86),Z1500,Z1500⟩,⟨Z2414,Z5914,Z2414,Z2414⟩,⟨(R Z3234 u64 64),(R Z7012 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R Z7198 u110 110),(R u68 Z160 68)⟩,⟨Z930,Z4493,(R Z7790 u64 64),Z930⟩,⟨(R Z1814 u103 103),(R Z5288 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2691,(R Z6434 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z3758,(R Z7349 u110 110),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1146,(R Z4693 u120 120),Z1146,Z1146⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5536 u103 103),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u53 Z2821 53),Z6750,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3958 u120 120),(R Z7467 u64 64),(R u68 Z586 68)⟩,⟨(R u91 Z1374 91),(R Z4991 u103 103),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2240,(R Z5741 u103 103),Z2240,Z2240⟩,⟨(R Z3073 u64 64),Z6910,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z730,Z4231,(R Z7651 u64 64),Z730⟩,⟨(R u32 Z1557 32),(R Z5113 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6038,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3291,(R Z7067 u64 64),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,Z7109,(R u1 Z17 1)⟩,⟨Z751,(R Z4283 u90 90),Z7688,Z751⟩,⟨(R u32 Z1608 32),(R Z5163 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2560,(R Z6154 u110 110),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z188 1),Z3613,Z7235,(R u1 Z188 1)⟩,⟨(R u4 Z986 4),(R Z4532 u103 103),(R (R Z7845 u64 64) u110 110),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z5338 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),Z6538,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R Z7407 u110 110),(R u65 Z422 65)⟩,⟨Z1181,Z4727,Z1181,Z1181⟩,⟨(R u121 Z2126 121),(R Z5581 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),Z6803,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,Z4110,Z7514,Z637⟩,⟨(R u32 Z1412 32),Z5031,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨Z3100,(R Z6942 u110 110),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,(R Z7144 u64 64),(R u65 Z34 65)⟩,⟨Z811,Z4374,(R Z7727 u110 110),Z811⟩,⟨(R u1 Z1666 1),(R Z5190 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6298,Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3651,Z7263,(R Z253 u14 14)⟩,⟨(R u53 Z1027 53),(R Z4606 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u40 Z1928 40),(R (R Z5372 u90 90) u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2749 117),Z6618,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z500,Z3841,Z7432,Z500⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z4925,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2194,Z5684,Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R Z6844 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4159 u86 86),Z7567,(R (R u78 Z700 78) u110 110)⟩,⟨Z1475,(R Z5053 u120 120),Z1475,Z1475⟩,⟨(R u48 Z2402 48),Z5856,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3182 u64 64),Z6983,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,Z7185,(R u68 (R u65 Z117 65) 68)⟩,⟨Z882,Z4418,(R Z7753 u64 64),Z882⟩,⟨Z1750,Z5257,Z1750,Z1750⟩,⟨Z2668,Z6358,Z2668,Z2668⟩⟩,⟨⟨Z328,Z3722,Z7298,Z328⟩,⟨Z1090,Z4673,Z1090,Z1090⟩,⟨(R u40 Z1981 40),(R (R Z5413 u90 90) u120 120),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2784 117),(R Z6710 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,Z7451,(R u4 Z555 4)⟩,⟨Z1302,(R Z4947 u90 90),Z1302,Z1302⟩,⟨Z2224,(R Z5717 u103 103),Z2224,Z2224⟩,⟨(R u121 Z3026 121),Z6893,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z716,(R Z4188 u86 86),Z7638,Z716⟩,⟨Z1505,(R (R Z5079 u86 86) u90 90),Z1505,Z1505⟩,⟨Z2418,Z5970,Z2418,Z2418⟩,⟨Z3243,Z7028,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,Z7203,(R u68 Z164 68)⟩,⟨(R Z942 u27 27),(R Z4500 u120 120),Z7794,(R Z942 u27 27)⟩,⟨Z1818,Z5298,Z1818,Z1818⟩,⟨Z2696,Z6454,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z361 68),Z3775,(R Z7361 u64 64),(R u68 Z361 68)⟩,⟨Z1154,Z4697,Z1154,Z1154⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5540 u103 103),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u117 Z2847 117),Z6756,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4060 u90 90),(R Z7479 u110 110),(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),Z4999,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u48 Z2248 48),(R Z5746 u103 103),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3078 u64 64),(R Z6916 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z734,(R Z4239 u120 120),Z7657,Z734⟩,⟨Z1567,(R (R Z5134 u86 86) u120 120),Z1567,Z1567⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6066,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7071,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,Z7116,(R u65 Z22 65)⟩,⟨Z755,(R Z4291 u90 90),Z7695,Z755⟩,⟨(R u32 Z1614 32),(R Z5169 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2585,Z6202,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3617,Z7239,(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R (R Z4538 u103 103) u120 120),(R (R Z7850 u64 64) u110 110),(R u68 Z999 68)⟩,⟨(R u53 Z1885 53),(R Z5357 u90 90),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z6550,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3823,Z7413,(R u65 Z430 65)⟩,⟨Z1186,(R (R Z4905 u86 86) u90 90),Z1186,Z1186⟩,⟨(R u106 Z2171 106),(R Z5654 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2937 121),Z6820,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,Z4120,Z7522,Z645⟩,⟨(R u91 Z1430 91),Z5035,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2336,Z5827,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6947,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3424,Z7156,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z845 65),Z4386,(R Z7731 u64 64),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5204 u90 90) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6310,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z269 78),Z3675,Z7275,(R u78 Z269 78)⟩,⟨(R u53 Z1038 53),Z4618,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u40 Z1939 40),(R Z5391 u90 90),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2753,(R Z6638 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R Z517 u27 27),Z3860,Z7436,(R Z517 u27 27)⟩,⟨(R u57 Z1242 57),Z4931,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z5694 u120 120),Z2210,Z2210⟩,⟨(R u121 Z2974 121),(R Z6855 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4169 u86 86),Z7586,(R (R u78 Z704 78) u110 110)⟩,⟨Z1484,(R Z5061 u86 86),Z1484,Z1484⟩,⟨(R u48 Z2406 48),Z5860,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3205 u110 110),(R Z6991 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3501,Z7189,(R u4 Z149 4)⟩,⟨Z894,(R Z4471 u103 103),(R Z7764 u110 110),Z894⟩,⟨Z1770,(R (R Z5264 u103 103) u120 120),Z1770,Z1770⟩,⟨Z2673,Z6374,Z2673,Z2673⟩⟩,⟨⟨(R Z333 u103 103),Z3733,(R Z7306 u64 64),(R Z333 u103 103)⟩,⟨Z1099,(R Z4679 u120 120),Z1099,Z1099⟩,⟨(R u40 Z1986 40),Z5524,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2806,(R Z6730 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z3882,(R Z7457 u110 110),(R u4 Z563 4)⟩,⟨Z1311,(R Z4968 u103 103),Z1311,Z1311⟩,⟨Z2230,(R Z5726 u103 103),Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6901,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z720,Z4208,(R Z7642 u64 64),Z720⟩,⟨(R u32 Z1513 32),(R (R Z5086 u86 86) u90 90),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2439,Z5998,Z2439,Z2439⟩,⟨Z3247,(R Z7035 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3564,(R Z7211 u110 110),(R u68 Z168 68)⟩,⟨(R u91 Z954 91),Z4508,(R Z7812 u110 110),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R Z5303 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R Z6489 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z372 68),Z3782,(R Z7369 u64 64),(R u68 Z372 68)⟩,⟨Z1161,Z4705,Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z5555 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6781,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z619,(R Z4077 u103 103),(R Z7483 u110 110),Z619⟩,⟨(R u91 Z1387 91),(R Z5004 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2266 u42 42),(R Z5792 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3088,(R Z6928 u110 110),Z3088,Z3088⟩⟩,⟨⟨Z738,Z4246,Z7665,Z738⟩,⟨(R u91 Z1590 91),(R (R Z5139 u86 86) u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2467 48),Z6090,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3321,Z7075,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z7083,(R u1 Z8 1)⟩,⟨Z744,(R Z4267 u90 90),Z7679,Z744⟩,⟨Z1595,(R (R Z5145 u86 86) u103 103),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z173 68),Z3586,Z7220,(R u68 Z173 68)⟩,⟨Z970,(R Z4518 u103 103),(R Z7827 u110 110),Z970⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5312,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R Z2717 u120 120),Z6513,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3789,(R Z7397 u64 64),(R u1 Z392 1)⟩,⟨Z1169,(R Z4714 u120 120),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5563,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2921 57),Z6791,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4088,Z7501,(R u78 Z628 78)⟩,⟨(R u91 Z1392 91),(R Z5010 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2284 106),Z5808,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3093,Z6934,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3385,Z7126,(R u65 Z27 65)⟩,⟨(R u32 Z766 32),(R (R Z4298 u90 90) u120 120),(R Z7704 u64 64),(R u32 Z766 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5183 u86 86) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2605,Z6253,Z2605,Z2605⟩⟩,⟨⟨(R u65 Z218 65),Z3635,Z7249,(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),(R Z4548 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),(R Z5362 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6561,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3830,Z7424,(R Z464 u42 42)⟩,⟨(R u32 Z1197 32),(R Z4913 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5660 u103 103),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2943 121),Z6830,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4133 u86 86),Z7531,(R u78 Z683 78)⟩,⟨Z1464,Z5046,Z1464,Z1464⟩,⟨Z2347,(R Z5833 u120 120),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3445,(R Z7171 u64 64),Z88⟩,⟨Z864,Z4399,Z7738,Z864⟩,⟨(R Z1737 u42 42),Z5233,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2659,(R Z6334 u110 110),Z2659,Z2659⟩⟩,⟨⟨Z302,Z3690,Z7290,Z302⟩,⟨(R u117 Z1065 117),Z4632,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5403 u90 90),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2758 53),(R Z6686 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3866,Z7442,(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4936,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2215,Z5699,Z2215,Z2215⟩,⟨Z2999,(R Z6878 u110 110),Z2999,Z2999⟩⟩,⟨⟨Z709,(R (R Z4176 u86 86) u120 120),(R Z7604 u64 64),Z709⟩,⟨Z1497,(R (R Z5069 u86 86) u120 120),Z1497,Z1497⟩,⟨(R u48 Z2411 48),(R Z5869 u120 120),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3211,Z7006,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3528,Z7194,(R u4 Z156 4)⟩,⟨(R (R Z916 u86 86) u90 90),Z4490,(R Z7781 u64 64),(R (R Z916 u86 86) u90 90)⟩,⟨Z1789,(R Z5281 u120 120),Z1789,Z1789⟩,⟨Z2684,Z6409,Z2684,Z2684⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z3741,Z7341,(R u40 (R u4 Z341 4) 40)⟩,⟨Z1134,Z4687,Z1134,Z1134⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5531,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u53 Z2817 53),Z6745,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3910 u90 90),(R Z7464 u110 110),(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),Z4976,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2237,(R Z5738 u103 103),Z2237,Z2237⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6907,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z725,Z4224,(R Z7648 u110 110),Z725⟩,⟨Z1553,(R Z5107 u86 86),Z1553,Z1553⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6026 u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3260,Z7043,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,Z7093,(R u1 Z14 1)⟩,⟨Z748,(R Z4278 u90 90),(R (R Z7684 u64 64) u110 110),Z748⟩,⟨Z1599,(R Z5160 u86 86),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6130,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z180 1),Z3594,Z7229,(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R Z4523 u103 103),(R Z7832 u64 64),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5332 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6533,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3799,Z7401,(R u65 Z415 65)⟩,⟨Z1178,Z4722,Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z5575,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6797,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4104,(R Z7508 u110 110),(R u78 Z633 78)⟩,⟨(R u32 Z1406 32),(R Z5025 u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2302,(R Z5812 u120 120),Z2302,Z2302⟩,⟨Z3097,Z6938,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7135,(R u65 Z31 65)⟩,⟨(R u78 Z785 78),(R Z4306 u90 90),(R Z7723 u110 110),(R u78 Z785 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5187 u86 86) u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2610,(R Z6278 u110 110),Z2610,Z2610⟩⟩,⟨⟨(R Z249 u14 14),Z3644,Z7257,(R Z249 u14 14)⟩,⟨(R u68 Z1016 68),Z4598,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z6600 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3837,Z7429,(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4919 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5681,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2947 57),Z6837,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4146 u86 86) u103 103),(R (R Z7563 u64 64) u110 110),(R u78 Z690 78)⟩,⟨Z1472,Z5050,Z1472,Z1472⟩,⟨(R u48 Z2362 48),(R Z5853 u120 120),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3179 u64 64),Z6979,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3465,Z7177,(R u4 (R u1 Z92 1) 4)⟩,⟨Z875,(R Z4408 u120 120),Z7746,Z875⟩,⟨Z1744,(R Z5254 u120 120),Z1744,Z1744⟩,⟨Z2665,(R Z6348 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z307,Z3718,Z7295,Z307⟩,⟨Z1082,Z4644,Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R (R Z5408 u90 90) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2762 53),Z6702,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,Z7448,(R u4 Z548 4)⟩,⟨Z1293,(R Z4943 u90 90),Z1293,Z1293⟩,⟨Z2221,(R Z5704 u120 120),Z2221,Z2221⟩,⟨(R u57 Z3010 57),Z6886,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,(R Z4183 u86 86),Z7633,Z713⟩,⟨(R u32 Z1501 32),(R (R Z5074 u86 86) u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2415,Z5954,Z2415,Z2415⟩,⟨(R Z3235 u64 64),(R Z7015 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3538,Z7199,(R u68 Z161 68)⟩,⟨(R Z938 u27 27),Z4494,(R Z7791 u110 110),(R Z938 u27 27)⟩,⟨Z1815,Z5289,Z1815,Z1815⟩,⟨Z2692,Z6442,Z2692,Z2692⟩⟩,⟨⟨(R u4 Z351 4),Z3759,Z7351,(R u4 Z351 4)⟩,⟨Z1150,(R Z4694 u120 120),Z1150,Z1150⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5537 u103 103),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u53 Z2822 53),Z6752,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4050 u86 86),Z7471,(R u68 Z587 68)⟩,⟨(R u91 Z1375 91),Z4994,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2241,(R Z5742 u103 103),Z2241,Z2241⟩,⟨(R Z3074 u64 64),Z6912,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z731,Z4233,Z7653,Z731⟩,⟨(R u32 Z1561 32),(R Z5114 u86 86),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 Z2455 48),Z6042,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨(R (R Z3311 u112 112) u120 120),Z7068,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,Z7110,(R u1 Z18 1)⟩,⟨Z752,(R Z4284 u90 90),Z7692,Z752⟩,⟨(R u32 Z1609 32),(R Z5164 u86 86),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2576,Z6170,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z192 1),Z3614,Z7236,(R u1 Z192 1)⟩,⟨(R u4 Z987 4),(R Z4533 u103 103),(R Z7847 u64 64),(R u4 Z987 4)⟩,⟨Z1871,(R Z5339 u90 90),Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6541,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,Z7409,(R u65 Z424 65)⟩,⟨Z1182,Z4730,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5582 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R Z6805 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4112,(R Z7518 u110 110),Z639⟩,⟨(R u32 Z1413 32),(R Z5032 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2320,(R Z5824 u120 120),Z2320,Z2320⟩,⟨Z3101,Z6943,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,(R Z7148 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u1 Z814 1),Z4376,(R Z7728 u110 110),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5192 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6302,Z2632,Z2632⟩⟩,⟨⟨(R Z254 u14 14),Z3663,(R Z7264 u64 64),(R Z254 u14 14)⟩,⟨(R u53 Z1030 53),(R Z4608 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z5385 u90 90),Z1931,Z1931⟩,⟨(R u117 Z2750 117),Z6622,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z506,Z3854,(R Z7433 u64 64),Z506⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4926 u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2196,Z5685,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z6847 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4160 u86 86),Z7576,(R (R u78 Z701 78) u110 110)⟩,⟨Z1476,Z5055,Z1476,Z1476⟩,⟨(R u48 Z2403 48),(R Z5857 u120 120),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3183,(R Z6988 u110 110),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3496,Z7186,(R u68 (R u65 Z118 65) 68)⟩,⟨Z885,Z4420,(R Z7759 u110 110),Z885⟩,⟨(R u106 Z1755 106),(R Z5259 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2670,Z6361,Z2670,Z2670⟩⟩,⟨⟨(R Z329 u103 103),Z3725,Z7299,(R Z329 u103 103)⟩,⟨Z1093,Z4675,Z1093,Z1093⟩,⟨(R u40 Z1982 40),(R (R Z5414 u90 90) u120 120),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2785 117),Z6713,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R Z7452 u64 64),(R u4 Z557 4)⟩,⟨Z1305,(R (R Z4948 u90 90) u120 120),Z1305,Z1305⟩,⟨Z2225,(R (R Z5721 u103 103) u120 120),Z2225,Z2225⟩,⟨(R u121 Z3027 121),Z6898,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z717,(R Z4190 u90 90),(R Z7639 u110 110),Z717⟩,⟨Z1507,(R (R Z5080 u86 86) u90 90),Z1507,Z1507⟩,⟨Z2419,Z5989,Z2419,Z2419⟩,⟨Z3244,(R Z7030 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,Z7204,(R u68 Z165 68)⟩,⟨(R Z943 u27 27),Z4502,(R Z7795 u64 64),(R Z943 u27 27)⟩,⟨(R u4 Z1822 4),(R Z5299 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z6462,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z365 68),Z3776,Z7365,(R u68 Z365 68)⟩,⟨Z1155,Z4701,Z1155,Z1155⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5541 u103 103),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u40 Z2875 40),(R Z6760 u110 110),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z599,Z4067,Z7480,Z599⟩,⟨(R u91 Z1381 91),Z5000,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u48 Z2249 48),(R (R Z5747 u103 103) u120 120),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3083,Z6917,Z3083,Z3083⟩⟩,⟨⟨Z735,(R Z4240 u120 120),Z7658,Z735⟩,⟨Z1568,(R Z5135 u86 86),Z1568,Z1568⟩,⟨(R u48 Z2461 48),Z6070,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7072,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R Z7117 u64 64),(R u65 Z23 65)⟩,⟨Z756,(R Z4293 u90 90),(R Z7696 u64 64),Z756⟩,⟨(R u32 Z1617 32),(R Z5170 u86 86),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2598,Z6206,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),Z3619,(R Z7244 u110 110),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),(R (R Z4540 u103 103) u120 120),(R (R Z7851 u64 64) u110 110),(R u68 Z1002 68)⟩,⟨(R u53 Z1887 53),(R Z5358 u90 90),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),(R Z6553 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3826,Z7420,(R u65 Z431 65)⟩,⟨(R u32 Z1187 32),(R Z4907 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2176 106),(R Z5655 u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z6821,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z651,(R Z4122 u86 86),Z7523,Z651⟩,⟨(R (R Z1446 u90 90) u96 96),Z5042,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2342 u110 110),(R Z5828 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6948,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3425,(R Z7157 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z849 65),Z4388,(R Z7732 u64 64),(R u65 Z849 65)⟩,⟨Z1706,Z5223,Z1706,Z1706⟩,⟨Z2639,Z6314,Z2639,Z2639⟩⟩,⟨⟨(R Z277 u86 86),Z3677,(R Z7277 u64 64),(R Z277 u86 86)⟩,⟨(R u53 Z1041 53),Z4620,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1942,(R (R Z5393 u90 90) u120 120),Z1942,Z1942⟩,⟨(R u53 Z2754 53),Z6642,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3861,Z7437,(R Z519 u27 27)⟩,⟨(R u57 Z1245 57),Z4932,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2211,Z5695,Z2211,Z2211⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6859 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z705,(R Z4170 u86 86),(R Z7587 u64 64),Z705⟩,⟨Z1485,(R (R Z5062 u86 86) u103 103),Z1485,Z1485⟩,⟨(R u48 Z2407 48),(R Z5863 u120 120),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3206,(R Z6997 u110 110),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,Z7190,(R u4 Z152 4)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4472 u103 103),(R (R Z7765 u64 64) u110 110),(R (R Z911 u86 86) u90 90)⟩,⟨Z1779,(R Z5265 u103 103),Z1779,Z1779⟩,⟨Z2677,Z6382,Z2677,Z2677⟩⟩,⟨⟨Z334,Z3735,Z7332,Z334⟩,⟨Z1100,(R Z4680 u120 120),Z1100,Z1100⟩,⟨Z1992,Z5526,Z1992,Z1992⟩,⟨(R u53 Z2807 53),Z6733,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,Z7458,(R u4 Z564 4)⟩,⟨Z1313,Z4970,Z1313,Z1313⟩,⟨Z2232,(R (R Z5728 u103 103) u120 120),Z2232,Z2232⟩,⟨(R u121 Z3037 121),Z6902,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z721,(R Z4210 u103 103),Z7643,Z721⟩,⟨(R u32 Z1515 32),(R (R Z5087 u86 86) u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2440,Z6002,Z2440,Z2440⟩,⟨Z3256,(R Z7036 u64 64),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3566,Z7213,(R u68 Z169 68)⟩,⟨Z956,Z4509,(R Z7813 u110 110),Z956⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5304,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R Z2713 u120 120),(R Z6490 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3783,(R Z7373 u110 110),(R u68 Z377 68)⟩,⟨Z1163,Z4706,Z1163,Z1163⟩,⟨(R u57 Z2097 57),Z5556,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2916 57),Z6782,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4078 u103 103),(R Z7484 u110 110),(R Z620 u14 14)⟩,⟨(R u91 Z1388 91),(R Z5006 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2270 106),Z5795,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3089,Z6929,Z3089,Z3089⟩⟩,⟨⟨Z739,Z4248,(R Z7666 u64 64),Z739⟩,⟨(R u91 Z1591 91),(R (R Z5140 u86 86) u103 103),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6094,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3323,(R Z7078 u110 110),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3341,Z7084,(R u1 Z11 1)⟩,⟨Z745,(R Z4268 u90 90),(R Z7681 u64 64),Z745⟩,⟨(R u91 Z1596 91),(R (R Z5146 u86 86) u103 103),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3589,(R Z7223 u110 110),(R u68 Z174 68)⟩,⟨(R u4 Z973 4),(R Z4520 u103 103),(R Z7828 u110 110),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R Z5328 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u120 120),(R Z6518 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3791,Z7398,(R u1 Z396 1)⟩,⟨Z1174,(R Z4716 u120 120),Z1174,Z1174⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5565,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2922 57),(R Z6792 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4090,Z7502,(R u78 Z629 78)⟩,⟨(R u91 Z1393 91),(R Z5011 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2293 u112 112),Z5809,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3094,Z6935,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3386,(R Z7127 u64 64),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z768 32) 48),(R (R Z4300 u90 90) u120 120),(R Z7708 u110 110),(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5184 u86 86),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2607,Z6254,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z219 65),Z3639,(R Z7253 u110 110),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),(R Z4550 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),(R (R Z5364 u90 90) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6562,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3832,Z7425,(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 Z1200 32),(R Z4916 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5661 u103 103),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2944 121),Z6831,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4134 u86 86),Z7536,(R u78 Z684 78)⟩,⟨Z1469,(R Z5047 u120 120),Z1469,Z1469⟩,⟨(R u48 Z2350 48),(R Z5834 u120 120),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6972,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R Z7172 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z866,(R Z4405 u120 120),Z7739,Z866⟩,⟨(R Z1738 u42 42),Z5234,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2660,Z6338,Z2660,Z2660⟩⟩,⟨⟨Z303,Z3691,(R Z7291 u64 64),Z303⟩,⟨(R u117 Z1067 117),(R Z4634 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5404 u90 90) u120 120),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2759 53),(R Z6690 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3868,(R Z7443 u64 64),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4938 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2216,Z5701,Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R (R Z6880 u64 64) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z710,(R Z4178 u86 86),(R Z7617 u64 64),Z710⟩,⟨Z1498,(R Z5070 u86 86),Z1498,Z1498⟩,⟨Z2412,(R Z5870 u120 120),Z2412,Z2412⟩,⟨(R Z3232 u64 64),Z7007,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3530,Z7195,(R u4 Z157 4)⟩,⟨Z917,Z4491,(R Z7787 u110 110),Z917⟩,⟨Z1805,Z5284,Z1805,Z1805⟩,⟨Z2689,Z6418,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z345 4),Z3749,(R Z7342 u64 64),(R u4 Z345 4)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u40 Z2033 40),(R Z5533 u103 103),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u53 Z2818 53),Z6746,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3930 u103 103),Z7465,(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),Z4977,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2238,(R (R Z5739 u103 103) u120 120),Z2238,Z2238⟩,⟨Z3052,Z6908,Z3052,Z3052⟩⟩,⟨⟨Z728,Z4229,Z7649,Z728⟩,⟨(R u32 Z1555 32),(R (R Z5111 u86 86) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2450 u112 112),Z6030,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3261,Z7051,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3355,Z7107,(R u1 Z15 1)⟩,⟨Z749,(R Z4280 u90 90),(R Z7686 u64 64),Z749⟩,⟨(R Z1603 u96 96),(R (R Z5161 u86 86) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6138,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3595,Z7230,(R u1 Z182 1)⟩,⟨(R u4 Z982 4),(R Z4524 u103 103),(R Z7843 u110 110),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),(R Z5334 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6534,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3800,Z7403,(R u65 Z418 65)⟩,⟨Z1179,Z4724,Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z5576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4106 u120 120),Z7510,(R u78 Z634 78)⟩,⟨(R u32 Z1407 32),Z5028,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2316,(R Z5813 u120 120),Z2316,Z2316⟩,⟨Z3098,Z6939,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R Z7136 u64 64),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),(R Z4308 u90 90),Z7725,(R u78 Z786 78)⟩,⟨Z1659,(R (R Z5188 u86 86) u120 120),Z1659,Z1659⟩,⟨Z2611,(R Z6292 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R Z250 u14 14),Z3647,(R Z7261 u110 110),(R Z250 u14 14)⟩,⟨Z1018,Z4602,Z1018,Z1018⟩,⟨Z1924,(R (R Z5370 u90 90) u103 103),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3839,(R Z7430 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4920 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5682,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2948 57),(R Z6838 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4148 u86 86) u103 103),(R Z7565 u64 64),(R u78 Z692 78)⟩,⟨Z1473,(R Z5051 u120 120),Z1473,Z1473⟩,⟨(R (R Z2373 u14 14) u42 42),Z5854,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R Z3180 u64 64),Z6980,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z7179,(R u68 (R u65 Z115 65) 68)⟩,⟨Z877,Z4412,(R Z7747 u64 64),Z877⟩,⟨(R u106 Z1746 106),Z5255,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z6350,Z2666,Z2666⟩⟩,⟨⟨Z310,Z3719,Z7296,Z310⟩,⟨Z1087,Z4646,Z1087,Z1087⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5410 u90 90),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2763 53),(R Z6706 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R Z7449 u110 110),(R u4 Z551 4)⟩,⟨Z1299,(R Z4944 u90 90),Z1299,Z1299⟩,⟨Z2222,Z5706,Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z6887,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z714,(R Z4184 u86 86),Z7634,Z714⟩,⟨(R u32 Z1502 32),(R (R Z5076 u86 86) u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2416,Z5962,Z2416,Z2416⟩,⟨Z3237,(R Z7018 u110 110),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z7200,(R u68 Z162 68)⟩,⟨Z940,Z4496,(R Z7792 u110 110),Z940⟩,⟨(R Z1816 u103 103),Z5290,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2694,Z6450,Z2694,Z2694⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z3762,Z7353,(R u40 (R u4 Z352 4) 40)⟩,⟨Z1151,(R Z4695 u120 120),Z1151,Z1151⟩,⟨(R u40 Z2042 40),(R (R Z5538 u103 103) u120 120),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u117 Z2843 117),Z6753,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4056,Z7472,(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),Z4996,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,(R (R Z5743 u103 103) u120 120),Z2242,Z2242⟩,⟨(R Z3075 u64 64),(R Z6913 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z732,Z4236,Z7655,Z732⟩,⟨(R u32 Z1562 32),(R (R Z5127 u86 86) u103 103),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 (R u40 Z2456 40) 48),Z6061,(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7069,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R Z7114 u110 110),(R u65 Z20 65)⟩,⟨Z753,(R Z4289 u90 90),(R Z7693 u110 110),Z753⟩,⟨(R u32 Z1611 32),(R Z5167 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,Z6174,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3615,(R Z7237 u64 64),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R Z4534 u103 103),(R Z7848 u64 64),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),(R (R Z5352 u90 90) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6542,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3806,Z7411,(R u65 Z427 65)⟩,⟨Z1183,Z4732,Z1183,Z1183⟩,⟨(R u106 Z2164 106),(R Z5583 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),Z6818,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z641,Z4114,Z7519,Z641⟩,⟨(R Z1418 u27 27),Z5033,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2321,Z5825,Z2321,Z2321⟩,⟨Z3102,Z6944,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3420,Z7150,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z840 65),(R Z4378 u103 103),(R (R Z7729 u64 64) u110 110),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5200 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2633,Z6306,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z256 78),Z3671,(R Z7268 u110 110),(R u78 Z256 78)⟩,⟨(R u53 Z1032 53),Z4614,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u40 Z1935 40),(R (R Z5386 u90 90) u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2751 117),(R Z6626 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3858,Z7434,(R Z514 u27 27)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z4928,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2198,Z5686,Z2198,Z2198⟩,⟨(R u57 Z2955 57),(R Z6852 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4165 u86 86),(R Z7577 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨Z1478,(R (R Z5057 u86 86) u90 90),Z1478,Z1478⟩,⟨(R u48 Z2404 48),(R Z5858 u120 120),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3197,Z6989,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3498,(R Z7187 u64 64),(R u4 Z145 4)⟩,⟨Z887,(R Z4469 u103 103),(R Z7762 u64 64),Z887⟩,⟨Z1761,(R Z5260 u103 103),Z1761,Z1761⟩,⟨Z2671,Z6362,Z2671,Z2671⟩⟩,⟨⟨(R Z330 u103 103),Z3729,(R Z7303 u110 110),(R Z330 u103 103)⟩,⟨Z1097,Z4676,Z1097,Z1097⟩,⟨(R u40 Z1983 40),(R Z5417 u90 90),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u117 Z2787 117),Z6716,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,Z7454,(R u4 Z560 4)⟩,⟨Z1309,(R Z4951 u90 90),Z1309,Z1309⟩,⟨Z2226,(R Z5722 u103 103),Z2226,Z2226⟩,⟨(R u121 Z3028 121),Z6899,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z718,Z4200,Z7640,Z718⟩,⟨Z1509,(R (R Z5083 u86 86) u90 90),Z1509,Z1509⟩,⟨Z2420,Z5990,Z2420,Z2420⟩,⟨Z3245,(R Z7031 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3551,Z7205,(R u68 Z166 68)⟩,⟨(R u91 Z948 91),Z4504,(R Z7796 u64 64),(R u91 Z948 91)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5300,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2701,(R Z6478 u110 110),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z366 68),Z3778,(R Z7366 u110 110),(R u68 Z366 68)⟩,⟨Z1157,Z4702,Z1157,Z1157⟩,⟨(R u40 Z2053 40),Z5551,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2878 40),Z6779,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z615,Z4068,Z7481,Z615⟩,⟨(R u91 Z1384 91),Z5001,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2259 48),(R (R Z5748 u103 103) u120 120),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3084,Z6920,Z3084,Z3084⟩⟩,⟨⟨Z736,Z4243,(R Z7659 u64 64),Z736⟩,⟨Z1569,(R Z5136 u86 86),Z1569,Z1569⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6074,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7118,(R u65 Z24 65)⟩,⟨Z757,(R Z4294 u90 90),(R Z7701 u110 110),Z757⟩,⟨(R u32 Z1618 32),(R Z5171 u86 86),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2600,(R Z6218 u110 110),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z212 65),Z3620,Z7245,(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),(R Z4542 u103 103),(R Z7852 u64 64),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),(R (R Z5359 u90 90) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),(R Z6554 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z436,Z3827,Z7421,Z436⟩,⟨(R u32 Z1190 32),(R Z4909 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u106 Z2177 106),(R Z5657 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),(R Z6825 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4124 u86 86),(R Z7527 u110 110),(R u78 Z679 78)⟩,⟨Z1447,(R Z5043 u120 120),Z1447,Z1447⟩,⟨(R Z2344 u110 110),Z5829,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6957,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3427,(R Z7167 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z851 65),Z4392,Z7733,(R u65 Z851 65)⟩,⟨Z1712,(R Z5224 u103 103),Z1712,Z1712⟩,⟨Z2644,Z6318,Z2644,Z2644⟩⟩,⟨⟨Z281,Z3684,Z7285,Z281⟩,⟨(R u53 Z1043 53),Z4626,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,(R Z5394 u90 90),Z1949,Z1949⟩,⟨(R u53 Z2755 53),Z6646,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3862,Z7439,(R u91 Z525 91)⟩,⟨(R u57 Z1253 57),(R Z4933 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,Z5696,Z2212,Z2212⟩,⟨(R u121 Z2977 121),Z6860,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,(R Z4172 u86 86),(R Z7596 u64 64),Z706⟩,⟨Z1487,(R Z5064 u86 86),Z1487,Z1487⟩,⟨(R u48 Z2408 48),(R Z5864 u120 120),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3207 u110 110),Z6998,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,Z7191,(R u4 Z153 4)⟩,⟨(R Z913 u86 86),Z4478,(R Z7767 u64 64),(R Z913 u86 86)⟩,⟨Z1782,(R Z5266 u103 103),Z1782,Z1782⟩,⟨Z2678,(R Z6386 u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z3737,Z7333,(R u4 Z335 4)⟩,⟨Z1101,Z4682,Z1101,Z1101⟩,⟨Z1995,(R Z5528 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6734,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,Z7459,(R u4 Z566 4)⟩,⟨Z1314,Z4971,Z1314,Z1314⟩,⟨Z2233,(R Z5729 u103 103),Z2233,Z2233⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6903,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z722,(R Z4212 u103 103),Z7644,Z722⟩,⟨Z1518,(R Z5103 u86 86),Z1518,Z1518⟩,⟨Z2443,(R Z6014 u110 110),Z2443,Z2443⟩,⟨Z3257,Z7038,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3568,Z7215,(R u68 Z170 68)⟩,⟨(R u91 Z958 91),Z4510,(R (R Z7814 u64 64) u110 110),(R u91 Z958 91)⟩,⟨(R u4 Z1833 4),(R Z5307 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u120 120),(R Z6492 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z384 u104 104),Z3784,(R (R Z7394 u64 64) u110 110),(R Z384 u104 104)⟩,⟨Z1165,(R Z4710 u120 120),Z1165,Z1165⟩,⟨(R u57 Z2099 57),Z5558,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2917 57),Z6784,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4079 u103 103),(R (R Z7485 u64 64) u110 110),(R Z621 u14 14)⟩,⟨(R u91 Z1389 91),(R Z5007 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2271 106),Z5802,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3090,(R Z6931 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z740,Z4250,Z7671,Z740⟩,⟨(R u91 Z1592 91),(R (R Z5142 u86 86) u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6098 u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3325,Z7079,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7085,(R u1 Z12 1)⟩,⟨Z746,(R (R Z4270 u90 90) u103 103),(R Z7682 u110 110),Z746⟩,⟨(R u91 Z1597 91),(R (R Z5147 u86 86) u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6126,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z175,Z3591,Z7227,Z175⟩,⟨(R u4 Z976 4),(R Z4521 u103 103),(R (R Z7829 u64 64) u110 110),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R Z5329 u90 90) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z6522,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3793,Z7399,(R u1 Z398 1)⟩,⟨Z1176,(R Z4718 u120 120),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5573 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2926 57),Z6794,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4092,Z7503,(R u78 Z631 78)⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨Z2295,Z5810,Z2295,Z2295⟩,⟨Z3095,Z6936,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7128,(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4302 u90 90),Z7710,(R u48 (R u32 Z777 32) 48)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5185 u86 86),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2608,Z6262,Z2608,Z2608⟩⟩,⟨⟨Z225,Z3641,Z7254,Z225⟩,⟨(R u68 Z1013 68),(R Z4552 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R Z5365 u90 90) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z6568 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3833,Z7426,(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 Z1202 32),(R (R Z4917 u86 86) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5662 u103 103),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2945 121),(R Z6835 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4136 u86 86),(R Z7538 u64 64),(R u78 Z686 78)⟩,⟨Z1470,Z5048,Z1470,Z1470⟩,⟨(R u48 Z2351 48),Z5836,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3158,Z6973,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3460,Z7173,(R u4 (R u1 Z90 1) 4)⟩,⟨Z869,(R Z4406 u120 120),(R Z7740 u64 64),Z869⟩,⟨(R u106 Z1740 106),(R Z5247 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2661,Z6342,Z2661,Z2661⟩⟩,⟨⟨Z304,Z3696,(R Z7292 u64 64),Z304⟩,⟨(R u117 Z1069 117),(R Z4636 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1973 u104 104),(R Z5406 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2760 53),(R Z6694 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z541,Z3873,Z7444,Z541⟩,⟨(R u121 Z1279 121),(R Z4940 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5702 u120 120),Z2219,Z2219⟩,⟨(R u57 Z3001 57),(R Z6882 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z711,(R Z4181 u86 86),(R Z7631 u64 64),Z711⟩,⟨Z1499,(R Z5071 u86 86),Z1499,Z1499⟩,⟨Z2413,(R Z5871 u120 120),Z2413,Z2413⟩,⟨(R Z3233 u64 64),(R Z7008 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3531,Z7197,(R u4 Z158 4)⟩,⟨Z924,Z4492,Z7788,Z924⟩,⟨(R Z1813 u103 103),Z5286,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2690,Z6422,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z346 4),Z3756,Z7344,(R u4 Z346 4)⟩,⟨Z1137,Z4692,Z1137,Z1137⟩,⟨(R u40 Z2036 40),(R Z5534 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u53 Z2820 53),Z6749,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3954,Z7466,(R u68 Z583 68)⟩,⟨(R u91 Z1373 91),Z4978,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2239,(R Z5740 u103 103),Z2239,Z2239⟩,⟨Z3072,Z6909,Z3072,Z3072⟩⟩,⟨⟨Z729,Z4230,Z7650,Z729⟩,⟨(R u32 Z1556 32),(R Z5112 u86 86),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6034,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3263,(R Z7052 u64 64),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,Z7108,(R u1 Z16 1)⟩,⟨Z750,(R Z4282 u90 90),(R Z7687 u64 64),Z750⟩,⟨(R u32 Z1607 32),(R Z5162 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3596,(R Z7234 u110 110),(R u1 Z186 1)⟩,⟨(R u4 Z984 4),(R Z4530 u103 103),(R Z7844 u110 110),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),(R (R Z5336 u90 90) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6537,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,Z7404,(R u65 Z421 65)⟩,⟨Z1180,Z4726,Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R Z5577 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z6802 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4108 u120 120),(R Z7511 u64 64),(R u78 Z635 78)⟩,⟨Z1410,Z5030,Z1410,Z1410⟩,⟨Z2318,Z5815,Z2318,Z2318⟩,⟨Z3099,Z6941,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,Z7143,(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4310 u90 90),(R Z7726 u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨(R u1 Z1663 1),(R (R Z5189 u86 86) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6294,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3649,Z7262,Z251⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨(R u40 Z1925 40),(R (R Z5371 u90 90) u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u117 Z2748 117),(R Z6614 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,Z3840,Z7431,Z493⟩,⟨(R (R Z1231 u86 86) u120 120),Z4923,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2189,(R Z5683 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2950 57),Z6839,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4156 u86 86),(R Z7566 u64 64),(R u78 Z695 78)⟩,⟨Z1474,(R Z5052 u120 120),Z1474,Z1474⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨(R Z3181 u64 64),(R Z6981 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,Z7180,(R u68 (R u65 Z116 65) 68)⟩,⟨Z879,Z4414,(R Z7750 u110 110),Z879⟩,⟨(R u106 Z1749 106),Z5256,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,Z6354,Z2667,Z2667⟩⟩,⟨⟨Z321,Z3721,Z7297,Z321⟩,⟨Z1088,Z4648,Z1088,Z1088⟩,⟨(R u40 Z1979 40),(R (R Z5412 u90 90) u120 120),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨Z2779,(R Z6708 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u4 Z554 4),Z3877,Z7450,(R u4 Z554 4)⟩,⟨Z1300,(R Z4946 u90 90),Z1300,Z1300⟩,⟨Z2223,Z5707,Z2223,Z2223⟩,⟨(R u57 Z3013 57),Z6889,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z715,(R Z4186 u86 86),Z7635,Z715⟩,⟨(R u32 Z1504 32),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2417,Z5966,Z2417,Z2417⟩,⟨Z3242,(R Z7021 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,(R Z7201 u64 64),(R u68 Z163 68)⟩,⟨(R Z941 u27 27),(R Z4498 u120 120),(R (R Z7793 u64 64) u110 110),(R Z941 u27 27)⟩,⟨(R Z1817 u103 103),Z5291,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2695,Z6453,Z2695,Z2695⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z3763,(R Z7358 u110 110),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1153,(R Z4696 u120 120),Z1153,Z1153⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5539 u103 103),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u117 Z2845 117),Z6755,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4058 u90 90),(R Z7473 u64 64),(R u68 Z590 68)⟩,⟨(R u91 Z1378 91),(R Z4998 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 Z2247 48),(R Z5745 u103 103),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3077 u64 64),Z6914,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z733,(R Z4238 u120 120),(R Z7656 u110 110),Z733⟩,⟨(R u32 Z1563 32),(R Z5130 u86 86),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u48 Z2458 48),Z6062,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7070,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7115,(R u65 Z21 65)⟩,⟨Z754,(R Z4290 u90 90),Z7694,Z754⟩,⟨(R u32 Z1612 32),(R (R Z5168 u86 86) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2582,Z6193,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3616,Z7238,(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R Z4536 u103 103),(R Z7849 u110 110),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z5355 u90 90),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z6549,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3814,Z7412,(R u65 Z428 65)⟩,⟨(R u32 Z1184 32),(R Z4904 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2166 106),Z5585,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),Z6819,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z644,Z4118,Z7520,Z644⟩,⟨(R u91 Z1429 91),Z5034,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3422,Z7155,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z843 65),(R Z4380 u103 103),Z7730,(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5202 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6309,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z263 78),Z3674,Z7270,(R u78 Z263 78)⟩,⟨(R u53 Z1033 53),Z4616,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u40 Z1937 40),(R Z5389 u90 90),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2752 117),Z6634,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z515,Z3859,Z7435,Z515⟩,⟨Z1235,Z4929,Z1235,Z1235⟩,⟨Z2207,Z5693,Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z6853,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4166 u86 86),(R Z7584 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1479,(R Z5059 u86 86),Z1479,Z1479⟩,⟨(R u48 Z2405 48),(R Z5859 u120 120),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3199,Z6990,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3500,Z7188,(R u4 Z146 4)⟩,⟨Z888,(R Z4470 u103 103),(R Z7763 u110 110),Z888⟩,⟨Z1765,(R Z5263 u103 103),Z1765,Z1765⟩,⟨Z2672,Z6370,Z2672,Z2672⟩⟩,⟨⟨(R Z332 u103 103),Z3730,Z7304,(R Z332 u103 103)⟩,⟨Z1098,(R Z4678 u120 120),Z1098,Z1098⟩,⟨(R u40 Z1984 40),(R Z5521 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6719,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,Z7456,(R u4 Z561 4)⟩,⟨Z1310,Z4967,Z1310,Z1310⟩,⟨Z2228,(R Z5724 u103 103),Z2228,Z2228⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6900 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z719,Z4206,Z7641,Z719⟩,⟨(R u32 Z1511 32),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2421,Z5994,Z2421,Z2421⟩,⟨Z3246,(R (R Z7033 u64 64) u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,Z7206,(R u68 Z167 68)⟩,⟨(R u91 Z952 91),Z4506,Z7801,(R u91 Z952 91)⟩,⟨(R u4 Z1827 4),Z5301,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,Z6486,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z371 68),Z3780,Z7367,(R u68 Z371 68)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨Z2083,Z5553,Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z6780,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z618,Z4076,(R Z7482 u64 64),Z618⟩,⟨(R u91 Z1386 91),(R Z5003 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2261 48),(R (R Z5749 u103 103) u120 120),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3085,Z6923,Z3085,Z3085⟩⟩,⟨⟨Z737,Z4244,(R Z7663 u110 110),Z737⟩,⟨Z1573,(R Z5137 u86 86),Z1573,Z1573⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6086 u110 110),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3319,Z7074,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7119,(R u65 Z25 65)⟩,⟨Z758,(R Z4296 u90 90),Z7702,Z758⟩,⟨(R u32 Z1620 32),(R (R Z5179 u86 86) u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2601,Z6234,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z213 65),Z3632,Z7246,(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),(R Z4544 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),(R Z5360 u90 90),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),(R Z6556 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z440,Z3828,(R Z7422 u64 64),Z440⟩,⟨(R u32 Z1191 32),(R (R Z4910 u86 86) u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2178 106),(R Z5658 u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),Z6827,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4125 u86 86) u90 90),Z7529,(R u78 Z680 78)⟩,⟨Z1450,Z5044,Z1450,Z1450⟩,⟨(R Z2345 u110 110),Z5831,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3441,(R Z7168 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z854 65),Z4397,Z7736,(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),Z5226,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2649,Z6322,Z2649,Z2649⟩⟩,⟨⟨Z295,Z3686,(R Z7287 u110 110),Z295⟩,⟨(R u117 Z1062 117),Z4628,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,(R Z5395 u90 90),Z1957,Z1957⟩,⟨(R u53 Z2756 53),(R Z6674 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3863,(R Z7440 u110 110),(R u91 Z529 91)⟩,⟨(R u57 Z1254 57),Z4934,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z5697,Z2213,Z2213⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6862 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z707,(R (R Z4174 u86 86) u120 120),Z7598,Z707⟩,⟨Z1495,(R Z5065 u86 86),Z1495,Z1495⟩,⟨(R u48 Z2409 48),(R Z5865 u120 120),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3208 u110 110),(R Z7000 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,Z7192,(R u4 Z154 4)⟩,⟨(R Z914 u90 90),Z4482,(R Z7768 u64 64),(R Z914 u90 90)⟩,⟨Z1787,Z5277,Z1787,Z1787⟩,⟨Z2679,Z6394,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z3738,Z7334,(R u4 Z339 4)⟩,⟨Z1102,Z4683,Z1102,Z1102⟩,⟨Z2003,Z5529,Z2003,Z2003⟩,⟨(R u53 Z2809 53),Z6736,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R Z7460 u64 64),(R u68 Z574 68)⟩,⟨(R u91 Z1368 91),Z4973,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2235,(R Z5730 u103 103),Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z6905,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z723,Z4220,Z7645,Z723⟩,⟨(R u78 Z1536 78),(R (R Z5104 u86 86) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2446,Z6018,Z2446,Z2446⟩,⟨Z3258,Z7041,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3570,Z7216,(R u68 Z171 68)⟩,⟨(R u91 Z961 91),Z4511,Z7824,(R u91 Z961 91)⟩,⟨(R u4 Z1834 4),(R Z5308 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u120 120),Z6493,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z387,Z3786,Z7395,Z387⟩,⟨Z1166,(R Z4711 u120 120),Z1166,Z1166⟩,⟨(R u57 Z2100 57),Z5560,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2918 57),Z6785,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4080 u103 103),(R Z7487 u64 64),(R u78 Z626 78)⟩,⟨(R u91 Z1390 91),(R (R Z5008 u103 103) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2272 106),(R Z5803 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3091,Z6932,Z3091,Z3091⟩⟩,⟨⟨Z741,(R Z4258 u90 90),(R Z7672 u64 64),Z741⟩,⟨Z1593,(R (R Z5143 u86 86) u103 103),Z1593,Z1593⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6100 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3331,Z7080,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39008 ok39008)
