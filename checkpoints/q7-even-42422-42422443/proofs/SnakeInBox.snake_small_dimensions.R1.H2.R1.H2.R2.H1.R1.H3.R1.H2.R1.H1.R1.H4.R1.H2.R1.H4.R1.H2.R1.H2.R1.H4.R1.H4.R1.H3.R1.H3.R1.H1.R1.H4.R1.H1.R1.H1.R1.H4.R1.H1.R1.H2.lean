import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s15136 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7010483402019495477262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11215841098488869093392) (lf 123709890961569) (lf 12080021511)) (node (node (lf 113811198697611) (lf 114359276273686) (lf 113811198697611) (lf 113811198697611)) (lf 68723570810909) (lf 16175177933) (lf 927840484519739436)) (node (node (lf 14563877013) (lf 118760007204926) (lf 14563877013) (lf 14563877013)) (lf 15638077641) (lf 16980476124) (lf 12483231802)) (node (lf 88253503491431971867082756) (lf 8265082710607389065360) (lf 3375445) (lf 5682263784414951669772))) (node (node (node (lf 1351813) (lf 990874391325884436) (lf 1351813) (lf 1351813)) (lf 33538930286613) (lf 128108474179749) (lf 15301927012)) (node (node (lf 10805715087) (lf 118757591285786) (lf 10805715087) (lf 10805715087)) (lf 12819308705) (lf 62129856716849) (lf 704556)) (node (lf 18143888236557) (lf 12249124497688531386436) (lf 3326217) (lf 13825114190)) (node (lf 7046832169) (lf 5973401623) (lf 3440993) (lf 5903651734897633214476))) (node (node (node (lf 1253509) (lf 91269397528596) (lf 1253509) (lf 1253509)) (lf 104465954029718) (lf 131957033566376) (lf 1026922976333217820)) (node (node (lf 46732801122323) (lf 114359947362336) (lf 46732801122323) (lf 46732801122323)) (lf 111063963566275) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 270363) (lf 8707854109071898132620) (lf 3195173) (lf 983124)) (node (lf 12550758563) (lf 15034163352) (lf 3408241) (lf 101164465455116))) (node (node (node (lf 10403045515) (lf 990876590483390486) (lf 10403045515) (lf 10403045515)) (lf 103916399583387) (lf 1958091) (lf 704540)) (node (node (lf 83573018345606) (lf 114361021104176) (lf 83573018345606) (lf 83573018345606)) (lf 4899528773) (lf 7852433461) (lf 125356405981236)) (node (lf 516111) (lf 1712209) (lf 3473723) (lf 15033368672)) (node (lf 34637770711055) (lf 138553499295948) (lf 3187075) (lf 7969660050658608447502)))) (node (node (node (node (lf 1335435) (lf 91268994875406) (lf 1335435) (lf 1335435)) (lf 16174686383) (lf 1013430876934635680) (lf 13690830855)) (node (node (lf 927837190347636870) (lf 6936696432321592819738) (lf 927837190347636870) (lf 927837190347636870)) (lf 139100906021045) (lf 1135039063399366860) (lf 12080021548)) (node (node (lf 1269787) (lf 118760409858116) (lf 1269787) (lf 1269787)) (lf 6107537483) (lf 139104060407996) (lf 13690896460)) (node (lf 1026919682362613892) (lf 8855446076609772716176) (lf 3539285) (lf 6936642381429482881036))) (node (node (node (lf 319495) (lf 6936669407425293664276) (lf 319495) (lf 319495)) (lf 93091568025196665124454420) (lf 13208364209916567371846) (lf 1089656)) (node (node (lf 11879456909) (lf 91270202834976) (lf 11879456909) (lf 11879456909)) (lf 12416589985) (lf 13577312605488510795824) (lf 15033172012)) (node (lf 33537051025421) (lf 12249124497688531337228) (lf 3195157) (lf 13825261646)) (node (lf 15637749927) (lf 66526426882133) (lf 3424613) (lf 990876589812301836))) (node (node (node (lf 1384593) (lf 7010609506107596963860) (lf 1384593) (lf 1384593)) (lf 11511308765289616048152) (lf 909421) (lf 1080976068271767580)) (node (node (lf 83417800140907063963435012) (lf 7010591500505180471332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 918844288368394372) (lf 811059) (lf 138550143057966)) (node (lf 4228128783) (lf 7449747535) (lf 3440941) (lf 16107044950)) (node (lf 24741897609229) (lf 121510733373595) (lf 3539313) (lf 7969849200743446724620))) (node (node (node (lf 1155085) (lf 7231844335302459260950) (lf 1155085) (lf 1155085)) (lf 855787295844155546) (lf 7584194661) (lf 125351171489820)) (node (node (lf 5972893719) (lf 103366441533496) (lf 5972893719) (lf 5972893719)) (lf 7047028805) (lf 1693419988130136120) (lf 138550545711156)) (node (lf 6509830173) (lf 101553310987325458780586000) (lf 3547567) (lf 16107044966)) (node (lf 131403519221903) (lf 6510272591) (lf 3416479) (lf 6936651389728249266190)))) (node (node (node (node (lf 1597603) (lf 103363622961166) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 827491) (lf 688135)) (node (node (lf 3288473615) (lf 8560027925209495666714) (lf 3288473615) (lf 3288473615)) (lf 4228341807) (lf 7584210991) (lf 12482723884)) (node (node (lf 6107389979) (lf 14765572166) (lf 6107389979) (lf 6107389979)) (lf 14698520779) (lf 3449251) (lf 123158993305676)) (node (lf 783718705347707014) (lf 48933972254741) (lf 3277145) (lf 5682272791614206427148))) (node (node (node (lf 1368199) (lf 6936696429023057936404) (lf 1368199) (lf 1368199)) (lf 103366442524820) (lf 66527500755045) (lf 131948911886364)) (node (node (lf 14027202705) (lf 7969822190140798730272) (lf 14027202705) (lf 14027202705)) (lf 104466222547104) (lf 132507191877809) (lf 16107044908)) (node (lf 33537050976269) (lf 121510062301381) (lf 3227927) (lf 119854821228628)) (node (lf 15637815465) (lf 53332287332425) (lf 3359079) (lf 7010483400919983849484))) (node (node (node (lf 1646761) (lf 990896381558767636) (lf 1646761) (lf 1646761)) (lf 1515689) (lf 909387) (lf 981897974504865820)) (node (node (lf 810731505810817156) (lf 127554355527716) (lf 810731505810817156) (lf 810731505810817156)) (lf 1026932878649892996) (lf 8121131109) (lf 9298086853637220974644)) (node (lf 4228079639) (lf 114912858267791) (lf 3375413) (lf 1026940569861783642)) (node (lf 90671650296583557193433100) (lf 14698496154) (lf 3506547) (lf 114358605185036))) (node (node (node (lf 42334217805837) (lf 990879889018322966) (lf 42334217805837) (lf 42334217805837)) (lf 33539064504365) (lf 8389501029) (lf 131948912361500)) (node (node (lf 5972959257) (lf 104466221613116) (lf 5972959257) (lf 5972959257)) (lf 13490512069) (lf 1007675) (lf 12482936890)) (node (lf 123156108083344) (lf 123709085573321) (lf 3211591) (lf 16912449656)) (node (lf 7010555477762724118670) (lf 745551) (lf 3539325) (lf 990874390923231246)))) (node (node (node (node (lf 303109) (lf 114358739402766) (lf 303109) (lf 303109)) (lf 31339638579237) (lf 107598678076773038304280644) (lf 14630821978)) (node (node (lf 3288604689) (lf 990895282449776666) (lf 3288604689) (lf 3288604689)) (lf 12819325103) (lf 16175194287) (lf 13825065004)) (node (node (lf 119857170497674) (lf 15571058792) (lf 119857170497674) (lf 119857170497674)) (lf 13893197963) (lf 3211529) (lf 112158239932492)) (node (lf 3288670245) (lf 12544308434414017740820) (lf 3490139) (lf 7010438364923710062604))) (node (node (node (lf 1187975) (lf 6936714443421567451156) (lf 1187975) (lf 1187975)) (lf 12416508055) (lf 66528037642281) (lf 837768490630152220)) (node (node (lf 10134659219) (lf 103364830920736) (lf 10134659219) (lf 10134659219)) (lf 4765294659) (lf 1085498367919587536) (lf 112161863598126)) (node (lf 10478020867438799912972) (lf 121510062301325) (lf 3440925) (lf 15301640276)) (node (lf 3020251171) (lf 103972048106303450790821912) (lf 3441003) (lf 90169349013516))) (node (node (node (lf 9597722763) (lf 118757188632596) (lf 9597722763) (lf 9597722763)) (lf 94905178124558541550665770) (lf 109412288176133264657432618) (lf 123151745450012)) (node (node (lf 98966248267908) (lf 101166881374256) (lf 98966248267908) (lf 98966248267908)) (lf 109964519030918) (lf 8389566549) (lf 981883682867068980)) (node (lf 516123) (lf 8781587041621250719886) (lf 3277113) (lf 138553095848026)) (node (lf 90673421238059478307602444) (lf 139103322218701) (lf 3424633) (lf 5682263785514463297550))) (node (node (node (lf 918813498284261508) (lf 101165136543766) (lf 918813498284261508) (lf 918813498284261508)) (lf 68723570860077) (lf 8389500973) (lf 16107044892)) (node (node (lf 12416393367) (lf 118759872987196) (lf 12416393367) (lf 12416393367)) (lf 14027399365) (lf 1711436586065756220) (lf 123157785346106)) (node (lf 11476967587) (lf 132506252353741) (lf 3211601) (lf 7010402336126691033100)) (node (lf 8781505959233624260750) (lf 6510288929) (lf 229383) (lf 7010456380421731205134))))) (node (node (node (node (node (lf 1204357) (lf 7969714093854136991758) (lf 1204357) (lf 1204357)) (lf 11216124826914795094032) (lf 123709890896033) (lf 12483338298)) (node (node (lf 783705509597364358) (lf 118757322850326) (lf 783705509597364358) (lf 783705509597364358)) (lf 68723570745373) (lf 16980484325) (lf 98961818288172)) (node (node (lf 12416458905) (lf 14765506622) (lf 12416458905) (lf 12416458905)) (lf 15638143177) (lf 16980476092) (lf 138550948364346)) (node (lf 810740302977712260) (lf 8855378520966094717072) (lf 3424597) (lf 5903624713299868942348))) (node (node (node (lf 1613957) (lf 82473304375316) (lf 1613957) (lf 1613957)) (lf 31339638464533) (lf 129757943210180) (lf 835591)) (node (node (lf 11879456911) (lf 1044956070164627482) (lf 11879456911) (lf 11879456911)) (lf 12819243169) (lf 62129454063665) (lf 119854821228588)) (node (lf 33537319477275) (lf 12248998395249496195084) (lf 3195149) (lf 13825130574)) (node (lf 7046897705) (lf 48934106488855) (lf 3514795) (lf 6789095450437302304780))) (node (node (node (lf 1384581) (lf 96766955749396) (lf 1384581) (lf 1384581)) (lf 1515577) (lf 128108407095464) (lf 1080966172666970140)) (node (node (lf 46731190542357) (lf 118757993938976) (lf 46731190542357) (lf 46731190542357)) (lf 1613893) (lf 958563) (lf 125356003328046)) (node (lf 2214780943) (lf 8707854109071898083468) (lf 3227941) (lf 16912449620)) (node (lf 12550758539) (lf 14564262040) (lf 3441009) (lf 7010609501709550452748))) (node (node (node (lf 11476787339) (lf 84672461881366) (lf 11476787339) (lf 11476787339)) (lf 105015911211163) (lf 1958059) (lf 14630469660)) (node (node (lf 1677910037) (lf 118759067680816) (lf 1677910037) (lf 1677910037)) (lf 5436416071) (lf 66527500640313) (lf 9298239976024551850036)) (node (lf 1318945) (lf 62127843434573) (lf 3506491) (lf 138553498501216)) (node (lf 97318524510351) (lf 6510305367) (lf 3219847) (lf 990873291411587086)))) (node (node (node (node (lf 1597579) (lf 7010555459613533536270) (lf 1597579) (lf 1597579)) (lf 16174686377) (lf 123709823844512) (lf 13825531982)) (node (node (lf 1187857) (lf 7010483408616565243930) (lf 1187857) (lf 1187857)) (lf 16980091061) (lf 1957999) (lf 981886979388424236)) (node (node (lf 3959660571) (lf 14765555780) (lf 3959660571) (lf 3959660571)) (lf 6107553867) (lf 3162371) (lf 13690912844)) (node (lf 10846892702916925472774) (lf 5839167571) (lf 3178841) (lf 7010429357724455305228))) (node (node (node (lf 581639) (lf 990876590349172756) (lf 581639) (lf 581639)) (lf 93091568025198314593222676) (lf 13208364209916567371814) (lf 16912523388)) (node (node (lf 14026940557) (lf 6789194540624220913696) (lf 14026940557) (lf 14026940557)) (lf 855787295642878112) (lf 13577312605488242360368) (lf 15301640236)) (node (lf 18143888187405) (lf 114912724082885) (lf 3293461) (lf 131955220676686)) (node (lf 11879653541) (lf 66526963769431) (lf 3457381) (lf 8559982881516640485388))) (node (node (node (lf 1646737) (lf 7969840197942238478356) (lf 1646737) (lf 1646737)) (lf 1515701) (lf 893027) (lf 112158239719452)) (node (node (lf 83418980732527781374738436) (lf 7010609514903689986084) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8412634141899923931268) (lf 679987) (lf 8855274923874838855732)) (node (lf 270351) (lf 5436465167) (lf 3457325) (lf 983126)) (node (lf 26941055082509) (lf 14765744330) (lf 3359091) (lf 990896381021896716))) (node (node (node (lf 24740957921293) (lf 7305631311597431685142) (lf 24740957921293) (lf 24740957921293)) (lf 103366643761306) (lf 8389533805) (lf 1080989262411497500)) (node (node (lf 3825410069) (lf 104465953177656) (lf 3825410069) (lf 3825410069)) (lf 5973352521) (lf 13872496542763149099064) (lf 8855355991966666555450)) (node (lf 10625756950164750401552) (lf 101553901350691461298454544) (lf 3490115) (lf 983142)) (node (lf 96218744414351) (lf 794711) (lf 3441021) (lf 7010438366023221690382)))) (node (node (node (node (lf 7158066364012550996100) (lf 104463134605326) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3557187619) (lf 843875) (lf 1089622)) (node (node (lf 2214731789) (lf 96767358402586) (lf 2214731789) (lf 2214731789)) (lf 1564859) (lf 7449927727) (lf 112158239719468)) (node (node (lf 120409073868947) (lf 118761215164496) (lf 120409073868947) (lf 120409073868947)) (lf 13758980235) (lf 3514795) (lf 1026932872072429644)) (node (lf 1384489) (lf 12544308436063486623812) (lf 3359067) (lf 5903633720499123699724))) (node (node (node (lf 1630343) (lf 7010483405318030360596) (lf 1630343) (lf 1630343)) (lf 101167217803412) (lf 66528037642343) (lf 8053424156)) (node (node (lf 7674638256168252850316) (lf 8560118000500578123808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104465954111648) (lf 132507057856721) (lf 983084)) (node (lf 10478020867438799962132) (lf 130306155323589) (lf 3293463) (lf 14630469716)) (node (lf 15637881001) (lf 66526963769429) (lf 3424615) (lf 7969714092754625363980))) (node (node (node (lf 7379454317793767374980) (lf 104463537258516) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1515673) (lf 811083) (lf 1080977167783411740)) (node (node (lf 83572884127876) (lf 96768163708966) (lf 83572884127876) (lf 83572884127876)) (lf 1630279) (lf 8121131093) (lf 113261777895476)) (node (lf 221207) (lf 131405666967695) (lf 3424565) (lf 125358956118106)) (node (lf 90673421238059478307651620) (lf 123709890977997) (lf 3252619) (lf 118756651761676))) (node (node (node (lf 80999653353768227677749252) (lf 87970996813846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 33539064504349) (lf 7315693645) (lf 8053899292)) (node (node (lf 5973155865) (lf 107764756545596) (lf 5973155865) (lf 5973155865)) (lf 14027399367) (lf 2072701) (lf 12482953274)) (node (lf 2885984291) (lf 132506252353743) (lf 3440973) (lf 972862188551864346)) (node (lf 8781505959783715651750) (lf 712783) (lf 3383707) (lf 82472901722126)))) (node (node (node (node (lf 565253) (lf 118756785979406) (lf 565253) (lf 565253)) (lf 31339638579221) (lf 107598678076773038304280612) (lf 15033171973)) (node (node (lf 5436088337) (lf 103364428267546) (lf 5436088337) (lf 5436088337)) (lf 12819341489) (lf 16040714415) (lf 8053751852)) (node (lf 119859250946194) (lf 14698504387) (lf 3227913) (lf 131955086458956)) (node (lf 3825541157) (lf 12544308436063486509076) (lf 3539291) (lf 7969669056758351577100))) (node (node (node (lf 1253511) (lf 7010501419716539875348) (lf 1253511) (lf 1253511)) (lf 12819161239) (lf 132506789388489) (lf 1008905279020367900)) (node (node (lf 10403094675) (lf 990896382364074016) (lf 10403094675) (lf 10403094675)) (lf 97322144410151951708749891) (lf 1085498367919587504) (lf 11677630510)) (node (lf 2214813719) (lf 8707854109071898132676) (lf 3490077) (lf 835668)) (node (lf 3959791659) (lf 103972048137830297584074776) (lf 3457387) (lf 91268860657676))) (node (node (node (lf 10403029131) (lf 14765162516) (lf 10403029131) (lf 10403029131)) (lf 94905178124558541550600218) (lf 1958125) (lf 8053751836)) (node (node (lf 1237015) (lf 103365904662576) (lf 1237015) (lf 1237015)) (lf 113263121064070) (lf 8389566517) (lf 119858847760436)) (node (lf 4228046863) (lf 1071971074416656526) (lf 3309881) (lf 125359358771296)) (node (lf 1433647) (lf 123160135155916) (lf 3449251) (lf 5903624714399380570126))) (node (node (node (lf 112159649513604) (lf 103364159832086) (lf 112159649513604) (lf 112159649513604)) (lf 68723570860061) (lf 7315497005) (lf 983068)) (node (node (lf 14563877015) (lf 14765490236) (lf 14563877015) (lf 14563877015)) (lf 14564270277) (lf 1711436586065690684) (lf 125356808634426)) (node (lf 11476983971) (lf 132506252353737) (lf 3244369) (lf 7969633027961332547596)) (node (lf 1450033) (lf 6510223393) (lf 1089580) (lf 990876589946519566))))) (node (node (node (node (node (lf 1204359) (lf 990879888481452046) (lf 1204359) (lf 1204359)) (lf 11879702697) (lf 123709622460577) (lf 13690830853)) (node (node (lf 927820697673220230) (lf 14765178902) (lf 927820697673220230) (lf 927820697673220230)) (lf 12685107381) (lf 15906676941) (lf 1008905279020367916)) (node (node (lf 14563942553) (lf 127556100358206) (lf 14563942553) (lf 14563942553)) (lf 1663051) (lf 16980345020) (lf 113263388508236)) (node (lf 1026913085091496068) (lf 8855446076609906966672) (lf 3473749) (lf 6051198665889813790732))) (node (node (node (lf 122887) (lf 5903651739295679725588) (lf 122887) (lf 122887)) (lf 33538661720085) (lf 129757943210148) (lf 16107044869)) (node (node (lf 14026940559) (lf 14765211674) (lf 14026940559) (lf 14026940559)) (lf 12685090977) (lf 13577312605488510992464) (lf 14630469676)) (node (lf 15944730714125) (lf 12249124497688531386380) (lf 3244301) (lf 119860592590926)) (node (lf 11342766245) (lf 5839052823) (lf 3375461) (lf 6936669403027247153164))) (node (node (node (lf 1646725) (lf 6936804515414115024916) (lf 1646725) (lf 1646725)) (lf 66524279119913) (lf 131957033337000) (lf 12482723868)) (node (node (lf 46732801155093) (lf 14765260832) (lf 46732801155093) (lf 46732801155093)) (lf 55531042086981) (lf 958547) (lf 131953073193006)) (node (lf 4228128791) (lf 1695823) (lf 3162407) (lf 14630469718)) (node (lf 837765199679471754) (lf 1794139) (lf 3457393) (lf 990895281510252556))) (node (node (node (lf 13624270987) (lf 6789122477532624715798) (lf 13624270987) (lf 13624270987)) (lf 104466222637226) (lf 1663147) (lf 1135030259721961500)) (node (node (lf 2214797335) (lf 14765391920) (lf 2214797335) (lf 2214797335)) (lf 5973286983) (lf 1693419988130267224) (lf 131953475846196)) (node (lf 2214830105) (lf 62128917192781) (lf 3522875) (lf 131956697071716)) (node (lf 97318524477583) (lf 6510305359) (lf 3375485) (lf 81373390077966)))) (node (node (node (node (lf 1335443) (lf 96766553096206) (lf 1335443) (lf 1335443)) (lf 16174686353) (lf 123709823778976) (lf 688133)) (node (node (lf 1140973581) (lf 990879889286758426) (lf 1140973581) (lf 1140973581)) (lf 138551150198964) (lf 7584211047) (lf 1080966172666970156)) (node (node (lf 6107144219) (lf 114362497499206) (lf 6107144219) (lf 6107144219)) (lf 6107521035) (lf 3260675) (lf 981896877006602316)) (node (lf 11745435815) (lf 6107603027) (lf 3211609) (lf 8559955859918876213260))) (node (node (node (lf 1171591) (lf 8559982885914686996500) (lf 1171591) (lf 1171591)) (lf 103915996881045) (lf 1908841) (lf 102258474057756)) (node (node (lf 11879587985) (lf 8560081971703559094304) (lf 11879587985) (lf 11879587985)) (lf 104466222612656) (lf 13577312604388730732592) (lf 835628)) (node (lf 33537319477269) (lf 121510062301387) (lf 3162391) (lf 138552290541646)) (node (lf 12416524453) (lf 66526426882121) (lf 3506533) (lf 84671790792716))) (node (node (node (lf 1384601) (lf 990895282047123476) (lf 1384601) (lf 1384601)) (lf 12416622761) (lf 893003) (lf 13690830876)) (node (node (lf 83418980840614172431630340) (lf 103365099356196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1026930679425286276) (lf 13651140117477859147826) (lf 102266661453876)) (node (lf 516129) (lf 5302181903) (lf 3522861) (lf 16912449622)) (node (lf 33538393350157) (lf 14765744282) (lf 3424627) (lf 104463000387596))) (node (node (node (lf 42333143965709) (lf 7674566193072293806102) (lf 42333143965709) (lf 42333143965709)) (lf 104466155389082) (lf 7584194637) (lf 125352379449372)) (node (node (lf 5972893717) (lf 14765457464) (lf 5972893717) (lf 5972893717)) (lf 7047094345) (lf 1024123) (lf 112162668904506)) (node (lf 15100813465) (lf 123709085573325) (lf 3195205) (lf 16107110512)) (node (lf 105015105904783) (lf 794703) (lf 3473789) (lf 7305586271203111387150)))) (node (node (node (node (lf 106501) (lf 107761669537806) (lf 106501) (lf 106501)) (lf 3959840787) (lf 811075) (lf 704519)) (node (node (lf 3288473613) (lf 6936804518712649908250) (lf 3288473613) (lf 3288473613)) (lf 12819325103) (lf 7449731119) (lf 13690830892)) (node (node (lf 120409073868939) (lf 14765654096) (lf 120409073868939) (lf 120409073868939)) (lf 13893198019) (lf 3383707) (lf 1026932873280389196)) (node (lf 3288670247) (lf 12544182333624451366932) (lf 3440987) (lf 6493929530858903093260))) (node (node (node (lf 598057) (lf 7969714097152671875092) (lf 598057) (lf 598057)) (lf 103366241058964) (lf 66528037642341) (lf 360476)) (node (node (lf 1543675923) (lf 101165807632416) (lf 1543675923) (lf 1543675923)) (lf 103366442483872) (lf 132507057660081) (lf 16912449580)) (node (lf 10478020867438799962124) (lf 114912724033677) (lf 3375389) (lf 15033172052)) (node (lf 1400875) (lf 66526426865737) (lf 3457383) (lf 87970325725196))) (node (node (node (lf 1812045835) (lf 107762072190996) (lf 1812045835) (lf 1812045835)) (lf 12416622761) (lf 811051) (lf 13825064988)) (node (node (lf 810731505810817156) (lf 101166210285606) (lf 810731505810817156) (lf 810731505810817156)) (lf 98530627489893313900199942) (lf 8121131061) (lf 12080283700)) (node (lf 4228079631) (lf 1071971074416656582) (lf 3473717) (lf 131956025983066)) (node (lf 90673421238059478307651596) (lf 139103322218715) (lf 3375481) (lf 14765096972))) (node (node (node (lf 81000833945388945089052676) (lf 96767089967126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 68723570860085) (lf 7315693613) (lf 835612)) (node (node (lf 10268893333) (lf 108864268189756) (lf 10268893333) (lf 10268893333)) (lf 14564270279) (lf 1711436586065756268) (lf 981886981401952314)) (node (lf 2886000675) (lf 123709085573265) (lf 3457357) (lf 5903597691702104670220)) (node (lf 8781505959783715651726) (lf 1843297) (lf 229381) (lf 5903651735997144842254)))) (node (node (node (node (lf 1155205) (lf 14765113358) (lf 1155205) (lf 1155205)) (lf 29140480991253) (lf 107598678076771388835266596) (lf 15033171975)) (node (node (lf 5436219409) (lf 104463939911706) (lf 5436219409) (lf 5436219409)) (lf 12819341473) (lf 1974385) (lf 688172)) (node (lf 119859250946186) (lf 1679437) (lf 3260681) (lf 13691191372)) (node (lf 7046766629) (lf 48934106587207) (lf 3318163) (lf 990874390789013516))) (node (node (node (lf 1646727) (lf 990882087907393556) (lf 1646727) (lf 1646727)) (lf 1564823) (lf 132506789388457) (lf 1080962874132037660)) (node (node (lf 10403111059) (lf 104464342564896) (lf 10403111059) (lf 10403111059)) (lf 13356277955) (lf 1085498367919390896) (lf 11677646894)) (node (lf 2214813711) (lf 8117504253868195217548) (lf 3522845) (lf 131949449314388)) (node (lf 3959808043) (lf 15034163400) (lf 3539307) (lf 96766418878476))) (node (node (node (lf 11476770955) (lf 127553281785876) (lf 11476770955) (lf 11476770955)) (lf 94905178115550791936065562) (lf 1941707) (lf 688156)) (node (node (lf 10256777027746147745798) (lf 104465416306736) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 113263053914246) (lf 7852564565) (lf 9298167918430513791028)) (node (lf 188431) (lf 1071971074416623758) (lf 3359035) (lf 15033221216)) (node (lf 26941189349415) (lf 138553499295962) (lf 3473785) (lf 6493920524759159963662))) (node (node (node (lf 112159850864772) (lf 104463671476246) (lf 112159850864772) (lf 112159850864772)) (lf 33538661785629) (lf 16175177957) (lf 16912449564)) (node (node (lf 10805780629) (lf 127555966140476) (lf 10805780629) (lf 10805780629)) (lf 15638012101) (lf 14020088513050675347516) (lf 12483084346)) (node (lf 1351717) (lf 132506252353681) (lf 3260753) (lf 990869992742436876)) (node (lf 62125695688749) (lf 1585320401054597152) (lf 12080021509) (lf 84671925010446))))) (node (node (node (node (node (lf 1204363) (lf 87970459942926) (lf 1204363) (lf 1204363)) (lf 11879702673) (lf 123709823844560) (lf 13691297868)) (node (node (lf 927837190414786694) (lf 127553416003606) (lf 927837190414786694) (lf 927837190414786694)) (lf 16980091067) (lf 16980484301) (lf 1080962874132037676)) (node (node (lf 14564139161) (lf 108864805060676) (lf 14564139161) (lf 14564139161)) (lf 5302231115) (lf 139104060407996) (lf 112158239785036)) (node (lf 1026919682161262724) (lf 8855446076609906933904) (lf 3490133) (lf 6789068428839538032652))) (node (node (node (lf 188423) (lf 6789095454835348815892) (lf 188423) (lf 188423)) (lf 93091568025198314593337380) (lf 129757741613220) (lf 16107044871)) (node (node (lf 10805715085) (lf 127553684439066) (lf 10805715085) (lf 10805715085)) (lf 12685025441) (lf 13577312605488510992432) (lf 1135030259721961516)) (node (lf 33537051025429) (lf 12249124496039062568972) (lf 3260685) (lf 123159127523406)) (node (lf 11879653543) (lf 1777753) (lf 3391845) (lf 7969687071156861091852))) (node (node (node (lf 1253521) (lf 7010591491709087449108) (lf 1253521) (lf 1253521)) (lf 1405154423310975000) (lf 1080992018976014504) (lf 927853678659469340)) (node (node (lf 46732801187861) (lf 127554087092256) (lf 46732801187861) (lf 46732801187861)) (lf 97926090784102505085681668) (lf 811091) (lf 11677925422)) (node (lf 270359) (lf 5436465223) (lf 3375405) (lf 15033172054)) (node (lf 26941055131661) (lf 12765696388194831515674) (lf 3482023) (lf 103363488743436))) (node (node (node (lf 13624369291) (lf 7010483406417541988374) (lf 13624369291) (lf 13624369291)) (lf 104466222637210) (lf 130857723052202) (lf 15033171996)) (node (node (lf 3825410071) (lf 7010609525898806263864) (lf 3825410071) (lf 3825410071)) (lf 5973286981) (lf 1693419988130267192) (lf 12080578612)) (node (lf 2214830097) (lf 62127843418129) (lf 3350935) (lf 15301804132)) (node (lf 105015240155279) (lf 794715) (lf 3391869) (lf 5903633721598635327502)))) (node (node (node (node (lf 1597587) (lf 101164599672846) (lf 1597587) (lf 1597587)) (lf 1080961229026295952) (lf 123709555343520) (lf 1089620)) (node (node (lf 2214731791) (lf 87971265249306) (lf 2214731791) (lf 2214731791)) (lf 1564735) (lf 7584211023) (lf 102262634922028)) (node (node (lf 50031738724379) (lf 118760544075846) (lf 50031738724379) (lf 50031738724379)) (lf 13893214411) (lf 3416479) (lf 119860458373196)) (node (lf 11745419427) (lf 6107619411) (lf 3227993) (lf 81373255860236))) (node (node (node (lf 1237127) (lf 84672327663636) (lf 1237127) (lf 1237127)) (lf 103366442524836) (lf 62129454243941) (lf 123151745122332)) (node (node (lf 14027071633) (lf 96767761055776) (lf 14027071633) (lf 14027071633)) (lf 104466222612640) (lf 132507192074449) (lf 1135039055815114796)) (node (lf 33537319477261) (lf 114912724082829) (lf 3211543) (lf 704596)) (node (lf 15637749925) (lf 66526426882073) (lf 3539301) (lf 6936696424625011425292))) (node (node (node (lf 1646745) (lf 103364025614356) (lf 1646745) (lf 1646745)) (lf 12416622745) (lf 892971) (lf 113255469662236)) (node (node (lf 83418980840616371656237060) (lf 104464611000356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1026932878448541828) (lf 8389599349) (lf 112162266251316)) (node (lf 1812127759) (lf 114912858300559) (lf 3309873) (lf 123159932829786)) (node (lf 33538124849165) (lf 120960977551514) (lf 3473779) (lf 107761535320076))) (node (node (node (lf 42334217707533) (lf 7969714098252183502870) (lf 42334217707533) (lf 42334217707533)) (lf 1548349) (lf 7584194605) (lf 15301640220)) (node (node (lf 3825475609) (lf 990896384243122236) (lf 3825475609) (lf 3825475609)) (lf 7047159881) (lf 1007707) (lf 113262180548666)) (node (lf 15100813457) (lf 132505178595533) (lf 3162439) (lf 138554572243056)) (node (lf 105015105872015) (lf 745559) (lf 3506557) (lf 7969669057857863204878)))) (node (node (node (node (lf 172037) (lf 108861181181966) (lf 172037) (lf 172037)) (lf 1482805) (lf 1876069) (lf 1106006)) (node (node (lf 5435957261) (lf 101165404979226) (lf 5435957261) (lf 5435957261)) (lf 1564847) (lf 16175194319) (lf 1135020364117164076)) (node (node (lf 102264984453258) (lf 14765719640) (lf 102264984453258) (lf 102264984453258)) (lf 14698537163) (lf 3178761) (lf 125358016593996)) (node (lf 3825541159) (lf 12544308436063486623764) (lf 3473755) (lf 6789077436038792790028))) (node (node (node (lf 79791760605869320014184452) (lf 87970862596116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12819308695) (lf 66528037642313) (lf 11677319196)) (node (node (lf 1812111379) (lf 7010609512704666730528) (lf 1812111379) (lf 1812111379)) (lf 1597507) (lf 132506789224625) (lf 98967723868206)) (node (lf 10478020865789331144716) (lf 130306960662733) (lf 3391773) (lf 125352379449428)) (node (lf 3154485291) (lf 103971162662587912732344344) (lf 3359083) (lf 6936714439023520940044))) (node (node (node (lf 2885787659) (lf 114359142055956) (lf 2885787659) (lf 2885787659)) (lf 1531963) (lf 614443) (lf 5772050460)) (node (node (lf 98966046916740) (lf 103365233573926) (lf 98966046916740) (lf 98966046916740)) (lf 98531217821735768226848774) (lf 8389566565) (lf 12080300084)) (node (lf 221199) (lf 936862535504150670) (lf 3227961) (lf 14630715482)) (node (lf 90673421238057828838834188) (lf 139103053766861) (lf 3408249) (lf 127552744914956))) (node (node (node (lf 79174300680324) (lf 7969822184643240591382) (lf 79174300680324) (lf 79174300680324)) (lf 33539064438813) (lf 8389501005) (lf 131949449314332)) (node (node (lf 10805780631) (lf 114361826410556) (lf 10805780631) (lf 10805780631)) (lf 15638012103) (lf 14020088513050675347516) (lf 119859250413626)) (node (lf 11208532131) (lf 132505178595473) (lf 3490125) (lf 6493893502061884063756)) (node (lf 8781505959783715618958) (lf 6510288977) (lf 1089564) (lf 6493947546356924235790)))) (node (node (node (node (lf 1220741) (lf 7010438369321756573716) (lf 1220741) (lf 1220741)) (lf 33538930286629) (lf 130307766132901) (lf 15301910628)) (node (node (lf 9731956877) (lf 114359544709146) (lf 9731956877) (lf 9731956877)) (lf 12819308721) (lf 62129856913489) (lf 123151745466412)) (node (lf 18143888236565) (lf 44535388872717) (lf 3293449) (lf 138552156323916)) (node (lf 3825606697) (lf 5973401671) (lf 3408225) (lf 82472767504396))) (node (node (node (lf 1187973) (lf 8560027921910960783380) (lf 1187973) (lf 1187973)) (lf 1368215) (lf 131957033566408) (lf 12080021532)) (node (node (lf 1220629) (lf 107762877497376) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 1085498367650955440) (lf 119858445107246)) (node (lf 4228128795) (lf 8707800064226900869260) (lf 3244321) (lf 16107044948)) (node (lf 12550791339) (lf 123159866572952) (lf 3285391) (lf 6936804511016068513804))) (node (node (node (lf 13624254603) (lf 5903651740395191353366) (lf 13624254603) (lf 13624254603)) (lf 105016045559963) (lf 1941675) (lf 123151745466396)) (node (node (lf 10268893331) (lf 107763951239216) (lf 10268893331) (lf 10268893331)) (lf 1646665) (lf 7852564533) (lf 123157382692916)) (node (lf 516119) (lf 1071970524325265550) (lf 3440955) (lf 131956428636256)) (node (lf 26941189316623) (lf 138553297944780) (lf 3506553) (lf 7010429358823966933006))) (node (node (node (lf 113811198713999) (lf 108861718052886) (lf 113811198713999) (lf 113811198713999)) (lf 68723570810925) (lf 16980517101) (lf 11677319212)) (node (node (lf 12416393365) (lf 114361960628286) (lf 12416393365) (lf 12416393365)) (lf 14564335817) (lf 139104127525053) (lf 131953878499386)) (node (lf 55528894341157) (lf 8855446076609906966728) (lf 3342673) (lf 78074720927756)) (node (lf 62125695672337) (lf 123709890961617) (lf 12080685108) (lf 6936696425724523053070))))))
set_option maxRecDepth 524288 in
private def p15136 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x272e22f89249393031c33c49c782fe137c20d49c589b213e24e1c0ad02e127061458502937f113c12e49bd822209724ddc2c50839004e009846693730a544dc499989b626624dcc1bf13511cf626784d90e791b8e024804d02e11abe371828104fa1aba371c6e305061a1a4dbc047071126d6108825c9367126c23349b188e2135c27a49af80ba01da2e7c3110b9d26b61b683d3081926ae2f7853b026926a61428264934f13842e649a5818e0a041cc84f71347161c2f744898912119a4d0c2c507260c844cfc5750b09261e1ec8986933b04ec43e499b817a03824ccc28109ed265e26c85e8932b120c28049938906108a4c8c0610105143e28785d68a9f153c28c408980c202224c7c8c309c622d2101c5190a9e080a4c6c4310b7f11cc2df48ad915a13da4c5c47909ed262606e852d0a19261e2438500930b0184042495d840e0814029444182d2110249bc4190f4b0e4c2f9c5870b5917a623b84f48bc7121c2ecc3d70a0106f60de85d88bc30a1c49945db862e0f541e545d984f613dc4ae825a8ba7121c28145d1815e05c22e7c3d30795172e40381450fe5171e2c185948b8b134c1d984e48b7f0b1420c45bd8146021a1abc46106ad16ee15e82d889db0ea427242e380560b8a225c4ed0895019601680648b630c2449b451188f614422d3c12d0f49096e278825a8833104420c40c9802e0322214c4130851060600c8180858f006c1634073802a01ca03ac01500e9037601380dc819b005c066418b8052062a067c017019d032e00b80ca85ab00ac16a42d780560b5a215c413085514de2f485368b4717a42d345218be614822bec5f30b6100062df80008a4f16fc29345698b7e15f2298c5d30a6115362b4854c8a7b15a429e42bb8b460aea2c3c5a30b0d15de2d185768a77168c29d45b98b8e16ea2d4c5c70b8916762ed85d88aa7176c2a945838bb6160a2bfc5db0b51159e2b3857e8a9f16742a7456d8bc615b2285c5e10a1515162f08544899b1744266456b8b9e1332290c5cb099911662de84588a3f16e422c42bb8ad60aea01bc521006d146628f80368a2f146401b450d8a2e00da000c50d00010966278825884bb13c412e43c789de0f1a20dc41108351076208841c926b11ec49a4981805a26024adc02d12b525ee1b7897a8abb12042ae41c5834a071249fc01f127d034600f80d085bb016c03b41918062064216cc03305b10b6e01982dc830b00cc16d407b8042061200ec01d00f5035e00f80d681a7007c0694089805a0222497c01f125d038601780e0810f00b40434083805a020a042c02d010901e600e807880fb007403e40d5803e035206cc01f01b1060e0108182831300840c441878042061a165c02305950b2601182c8859f008c16742cd80460b32168c02305a124862768920930700b44c1450b8a160002171c09d05c62592032c08300c601942334983814a0d3c4c0c065010925fe0df829903e925f623a817f03a522ee3e58851025622ea160c2f505f60b024bdc497061e0d6a446c88d10e2053c402455d892e0dbc25e4377892e0ddc25e45158a2a157227ec4d708e213b427e44f789da13da2aac5550a97171c2a54979919a213c11188e889f313b427c4977906e1ed4092888e9113125c1b984bc8f5f1e943d7812511111e9608f812b0f4916ae2d585c70aa925d62d485db0a9125ce23184bc926324c426649718932082425d496f8b8e16aa28dc5d30a3600da4b2c36b12ca00da4b6c5a90bb617aa296c5e10a5914a62f1852892d71a2413a86908a7f14fc0b5437d86fa014a4b4c4df0b9b176c2e684cc8a47178c29149678b020e5a4b2c9650a35163e2c789658ba615ea2a1c5d30a85188630f862100a50476052805282370474003811a92c7083410580528acb15942b4859a92c302c4029493789e2043c49b495f8ad215922dac5c70b6925761c285e492b7028c0424959837e25324abc1bf052a0a1c132495588fe140a4a9c071058a0c9a28ec51d006d155e29f85d30aad156e2ce855a8a2b14542a34951893212f22ddc5bb08b1179e1ea850489f713b427d450f8a1e179a2c9c1bf08cd0f062f98592877b070c08a826a8633012c0278170862b0ef402783c080270c6418a80128b6f06a40d284248b3314542db84588a27144c2cc406780ce044c18d8012929f003c08c494d852609b22bac5c70ae9252e1ec84870a0d25262f385e90b81251e2418424928b22f4429812b0f9916ce2ed85b2928711642cb85c70b7525062318924916711ac27ac4ed09e922b62c985f30bc914762df851c915722cc45581a3115922ce0cf81a1116507160bb818482f705ec0e240d18176034249fc0bb01fe034249ec31108cd24ee01982f700a5231e46384a3118101de00e807692730a8415488dc8a83178c2a0456f8bc215ba27ec5e509f924de12e84cb078d24d60bf827d0a2124ce24185028897112c27e85e50a2a15742e5825908aa1332225c44b089e133412c89318b9a176c2af492f8172035a288c2c509ba01c4208841d0b5214442a48573123e115c193492d808e0efa495c49b06bd0e162f9855c86ff0dfc0258384923f11ec48f491b8822137c23a891a925309f40bf8927818e20e2492c29304c9248e18b83ca9243136c23c827f09ed247e03881d6923b06fc132491b82fe1072220c071026910fe21f80510881) (q (ReplayFast.packedGroup 6 0x2b7e1d484ed08460e4a56eca0506b12b062f283c1156a0e342f585830bda15d456089d695b30e1456c4a5f85de297a55ecabd04b92b6e08783c695b31154264825895af044408586629573031c2ff44a989360d6a211c42d0586108a24ac4950b71096e1c283c1071a043c12d4451891a2ae20c8c47706120c920bbc177032110ae246843308550d9e1b38093095211441924ad5802e006c1cc45f38866139a20ec5f308392ac626e846d156216fa24fc2c509ba1044184846d12de15d42dc85bf093e0c82508ca1113ad13b626984ec84b70f1c22b825a954f134c5534ac7891e2b1a569c45704b92b4624d831708cd28261628a08959f043c55a4acd89360d52565c5c909512b26027804d088d274e55a89d3026d2b1e1b184a4958b123c21a8469058a0d8c50485a38b461292561c54f10992a1e5438ab4958304941cc451f8afe147a55fc3a9072d250e1848942956f0c3c55b400f8016003c08b4341861e0d0255ec4c90b7124f6240893c83ab01c423d81d49287250c55a4abb87521d324fdc86f02ba200a171c34705c51fa60a3814b0fd103fe07f89fa957310cc2534ab786da0d6a135ca2704d5285626e82c5142a2ad61c68ab2941711a45054ab386120f1a526ca4d00f12ac62d184a6955f14842d24a15942a1072556c0a900f90b3e22d846106750afe15f82ce883313742348435071a0b141848419142a0f1a555c491094d2aa614c891c953b2a6454e82c8929f002c4a74aa7875213a216ec0ab05b92a960f981f109362612551c38d078d28b6529842305ee28b24e4c9c90dc9256e0f9895b03f128b6516844508452a861e180fb020e090254eca9900a20bf454e45b78b6e064254fc19104812a760c184249537289c1364a99884e28b40c14a458902125c187897b06aa281451c833e88b30c2422c85b912be165c2d849f180b600722e0c5c1017608d44f882308b83170403d804d035a291254bc06304d52a5632d870700e21a6a26bc47109ae106a549c49706b52a46004800d0231286e038827d0f6d017600e805d14350df613f81b703fa24844be854d0be10dee1bd837c819303ac0644a8f808e27ea1aec30306b92a360d98444882b0bec1e142bb882a0aea518c2fd146128262348a08951706ac03d4a8981fa27ea519c025146528e61788a38838b00840e245638ac6144c1e34a878aca0972542c1ab03052a0e0d8844695030bac04e850c94ff02ac03e4a7d930a29ee24d899094f3108c03d4a7788ba0d6a53ac0a905b929ce051899094e3118c232835e896f02ac19c89f68007040400180d2816302c40d884b7041d29be057838894db12042334a6b88ee0c241904a6989020c3c4bd81e383c6028c03241f783ee1c8c1f8874483ef0fcc1f7872483e307dc23181f094cf104c246859894cb02844c24a63814e0b72530c0770679297e28e8591077529762dd8356800b0b2452982bf06a9000e002800302020bfc0294a5b85ea014a52cc00700ed0b3617e82cc94af0bdc16c4a55814e01e2529c2bd05e20b2204fc1b300a5016602c809f00f129460d7893a93f302ec4fc4a4f857e0b2a526c05d00be119a518c421059515b60d28a30858f03ec4cd41e985c20ae416a82c70ada15c20f1c1e303d2119a197c0ab065e017c03c41d9809a013c22241d183a2113c0ec45198a32156c12349f98202034a496c04b12591e0617c89f88b4f169c3c081230f111c6621787189497027c02c80829493001c0694a4780aa01ca522c0d3046103d607a80b901a5290e07e80d8948304cc51fc53b0ac528f605d80d68cd310cc21a86688ce30e142a8466b8ce210c4335493788e60b1449b467785f20b2a339c66d0cee10bc339454f81fe0362100c54f040128ee17b8a3a9467009c51987f283eb116c22f81f4947706a42214a39857a0b3251bc0fb146b0bd41e14a33805208fc4044a3182ee060a517c1c104c928b621381af084528262688a08945702844c84a29896a12c42334a2788ca0f42509c2c5142513061448502897f130422d84be944b12041bc84b8944703dc0704a2189ea287e28784e48b87170c25242d385a60d841aa457d8afa179229fc51b0a7d287621a84e49437016c1344a19850e249250bc31706a9175e2eb841a9397272c28345c38b3a170a2b5c5b90ad528564b78596942710641908a118aee16b2507c2fd05a1283624389c08b8308d411780ff01a5168e2d185c0941710d420d85d709cd282621a84188baf168c2eb45c98a9a1722503c37f071202941af4a0580b2027c03b4a03822e26e40414a0181f603824ffc0b501990d0e22d8461067d0cf61a1845d06790326064852b848e156c29549fd81fa034a441c00d0012045a259c301071212be25984af08cd0d76222847d08850d5e1ab835c830b0bdc0c2457b88b611841a043a5874a220a298c57b0a6203724fdc0bb01a527e619882c893ef016c03c49f580b2027c04249f3815601e24f8c1ad00f5175629085d493df134c26a86d4934b136c4d245bb85e216ea4f6c10101b10efe08283bf009605c24f5c0a700f927a6050808693cf016c08c49e580c204624f1c28713bd278626784f893bf0a4c13349dd8506276e26c898a937711cc4dd49d9837e09b24ebc309064d2756063839893a70f0429a49d188ee13ea4e7c071026d27360be82c3084d26f610881bb1379) (ReplayFast.packedGroup 6 0x84426f81bb02fe25f42aa8226965f1d7c1f38754823b04743b04ab9957217da4e4c9c90e7d212e0db884a965b19ec37380c70e812cae33d866f086219d2594c6e90cfa031c3a14acb88be118c25d4a778e7e1d0421a87388e6b19d433d84330cf1188624c897e823b01ac39a404585fe0472020c45b14ed00fe020803f003e008402285f70bfe1884494860e95670bf4002490d86da0d5a1a6c819069a2432215c4cf0855296e17a82ff06a929460108a50826f1bfc09b876f0e920fac3af8a27850e179a09bc6ff026e26b6513894c826f1d241f583f309f21b9439f84d90e561d7c08486790502031c3588ab30bde14ec099813702c601c44d6871a91df00cc52d4851838609b23e5c8ef0f9604c442849e5817a279207cc0f9133526fe4df8998956711e414184f6936b0a1c4e547c382561f0a4d3c5e507822aca2a9c46d092207f456581d4884b0844063842504b911361c689a6889709cc08789b48653131c26184c908950c8e194844d064506be23584f680f706bc03d422b89b609f44ee80c70bd6154c11549ab93562482593c47713312c96010801f04652c8e085825c96430fc43964b1d963a16fa58fc3eb0e991c961f68724963b25b44cb4b1b892e0d5258cc1d7012a074a2abc3b300d505ae077816b0aae091a549c3171525101e1ef84069583073c47941c988ae07222e3c2c508e2275c56084f7025204c455a85c7073129ae4d885eb0b0617b42ba838d058a29ac1fb83929443110c25f4399871a0b141cc4a11858a28444dd431186220f422bec28504cd143e2878996885711ac2198a20864f11ac215857d09e907260e48326962f0bd416c4b15800e0382589c10d0236229204fc301013d2c4647188430722237a587c0fd01a12c362df82c5142127361d38391139926ce0df89b289af135c4b689b0960b12045824b0b861216e2581c4d916052a4e1b98a92937713744dd45bf89ba16fa4e3c475138d2a361818a8c961311fc4e04b078092111a2b5c27304ee1a22249c4930ad52c161bc84bc870709c435a4367809e0e0a04cc09906cd267e4cf832695f30a2c28244d38b0616742694adf8b561b6a56cc38d07161d12011c483004528fe0388698943b28fc2204383808e0e0a2e1c48d0866170a2e2c1bb150d170e2e185c4939b0c841b0840e85970af41654013892e004a48fc31707a11a1e4e6891e8c7b134450e435d83660d72318c63d0d0e09cc318463d84e209dc31e4a4586f2291255ec47f111129a60878ab294ab213c41b8123025e20bc4fb878e948b12042754a3982521ed24c6c379097d1d761bc840c89a7134c3ae4975821a2ad219dc30f0675254624b8a68831f134c0c74839820605c234fc3010701130651e826685130a24132845f0981197e269898c8bbb10cc21445d584121572035c06b07de1d1a2c4c0fd02e10dbe1b78a44827309dc0dd846f157901ae035883909f21be2035c06b09e2162409c843508d2104426985dd0dbe031c139821106821a7c26985d48bbb13c4269863b0cbe08442eac38b0ba901ae2c48139086a11a403584d304960a2c117817d083625bc2ee84ed0e8d212e23481fd138e25d44be475d87162b7a3adc05b14a9108e2ce858309a60e6c21184e4827304e43ad875d1073199c18a806b0dbe1be43548747018e09f44f18287075228f442544f9852613e209cc8390eb62544137806b090613c43a784d30cce28e435486df0e221d1c0dd80c704220e2c1d483970272259c2c0828f15b128e62f1806a92a324cc03548398eb61d7603585ab851624ca1a0c17f138e16ac114433b892e0dbc1a08a390675142624385088ce308440dd817f04ba19c411445df830e05fc13e88388b131d743a7806b0ebe105c23f89c10d52178c57c44eb84122542212ca3f026d04e603884d3072e16142c485870a9614f42ef891f03aa04e40be81fb02c61094159842d048613aa3aec06b160a0a2c14386670df21b7c27880c704221d1c4b384130eb92c16582806a92cf134c1c583a90a42259a582c9330eb5086620d821909cd24c60e282408c3709741c285a4892b0c2c24a406b80d61d8a266c38d09a608440878273099a0f1c22b8453126209722e0c0c70b6f17ac2c1839689f30a1412589b9135228bc13385c108be08c42db816781ea0902035c4d300d61be4354866713ba17ac2c1859d0e8e0e2c1d48aa7072e090c05f80c70dbe04d6142823080d7134c3a3866704f613e42f585ef0a76134c1c583a90b060e5c061861d0c36167455384ed03460e4c17480c7048e156428e810b02ce04d403586a88a27068c06444cd8422134c22ac59b0a26257c12e845509992c0e13d84f8960302840424aff834e083a57ec47f0a012bee17c835495f31c443ad8667126a1b7a57bc021003e08d257aca0f05a20be425c4af390b6245c1c8890a95bb229408f885a8a130f5c284434186de2b741a04af183f61572393c74f07e21c9a577c811029622e22c9c4990b252bb647c88f30722213a534ca690ab92bae462885b02561f52574c81102ba21ea130c26108cd0d06240836f06812b9e17c82d095cb044455a47a182621e822eac5d509d9109e241842695c70ecc2698a09086a25bc2ee84e48047008c0108426957f134c16287a51411256e0508064831f0e2c55f406792b6063c0334ae1831e07ca2e6c4130b99))) (q (ReplayFast.packedGroup 6 0x165c2cd85750a96257c19281d5094204e2018c0310352014a168c1690216290459142cb85962bec168459580ba0d022bfc37506e2014a1cec4dd09c21b820dac1b50f6222dc0988832836b0e7409681b48ae70b142cb85950aea160c4eb81310731154e345810d0c591426449889f0946229a22cc27708b10d0636a869d06821bc2260c3eb07ce1d12248c15f10c50fee1fd83f9122508162b68189040a07ca1f6c3ed07d61c8a22cc1bb08f611620f6c1ed1306119a214c2910d6d108e063844e877b232c473822310910e763e1884883a710bc4e341138b6616742e68429073a139202ec4f900ba0a1c36a811312661b82089c05d02261b6c0e986cf142a0a261f386de83a701741438a1908be044c36d868908ea105c55486b713c604244a0831d156a0b143f381d30b2e1b942ba8af51582275a0e9c49108e61044089805d0db61cec0db8688838304b43da41b5906604bc3c5405d850e24cc089828900ba1d4c3318733018e085c1438a190526070426085de826f0e3418482c513760f5c2d683f70aee0c8202ec05d071e0e34397405d877a1ce41de828902fe0174144847502fe10441438a1913c62aa40da810908461aec32e827d026e14242cb854b092a074c57887208a130f1c185836f0e4104de09b873e884726d408983da80bb085c1438a150e12197450c829304fa01c40e0805d030e1eda1ebc2c50f4a26ea1dec2890526278c50c81c1042e061c08483bd07ce04721dec217050e285426083bd0e2e19bc13e80c700e2274a1dec17f0fce24a4326428982261aac35282890d52285434a869d0c6a031c1cc858107822ad408489e28513044c1f386a482270a1c4e58289050e044c32e89330d3a255c35d89550e7e09f439c813794ee212a089c3d707aa044c38883eb0e15044e0898137050e24cc3b34137877a044c143895507aa01ac14481370eca28645548365036a1424361827d0aa504de143895504ae04dc14480c707aa155c24184230b4201ac1b2816907f90ef60898287126619ba089c11307aa0e5633383eb0cc1044e1eb8289072a044c34a4395858a0a2449a80c707aa1acc2ab83950b0a25bc32f86ac8513095c14483bd161204da1dec289050e25543724289851213e451386de86470f5457c4289924e0ef41448365050e24cc27c86890dc201c416283230ae615fc50486e685130a2436a492789f218fa284c69d0d561ac457186b2877b0ef427c86ce877b0a1c2844113882e0a1c28483bd003a085c13e817f142e061c50d826b0226035c4938708942f070450c49b7809e26da28ec211004507e600a80950a39019e0df8959053207e403342038342080a50ac2871295284607985189417125c4eec47f097126ae0d281768d0f01c42ba854b0d0e0c8a1acc5bb06b1267e0fe8aaa931313bc585455589b215544d188b280b7016c08b496d802a006c184846d133e1552054c0a9041d25a6085867085130a4c1444555871a2b52022c2290aaa075a00fc01f008923be00f88ee8027007c009437b803e0dea4aec01f12b9258e00f89629277007c49d4053803e014a4b0c293022d254e00f82ff12c1172e2e5815b029221ca4a1c2811355171e26e85c690631374535409988da0262068c0bb01a11136277844c889f137c41841c9889e0722113c271044d22b607b8170873313741cc483d88e62c323f8c47314210c9e26783268ce309c433847e788e628522a6c0a50a990ae617082b88f83028c5a342f183ca0bc209cc4f102710cee240833a8e7713bc4a1467189be19c2266c4ef099912562778494893f13bc24f462b89a2282a068c0fd01a226e408b46298c5222f40b088068c5305340a58812822b0a0c13f863e80cf007c08a8461062e019a309c885029e2072307c13d0fe117ee4c18087010a0e1c1c08063093229b204fc01f013d16be3e087d709c61f4a2a6c3510109111602580490889131623781b703fa074a1a0c73902fe137c23a8211037609c426289c7068216942d783850a9a09740eb81250cb9131639d87388737213c09587c6872b0e6c26283948bef0a6424c81bf03e5135e26c88ad1545007e592801e867f119419f401f8c1e17ec2fb8629003e18ac55c89dd0bd6160c0c78612803f135c00f85fa88b313bc22c461f88fe12f230cc49706e6285a303c0c7031d180e162892112da246a2ffc47b12a5135e1458af68087009c4c4403f82fe135a011c41112d100860a987e6803f183c55c85f70046187c2ff84e1003e0084021817f007e24d4303883d07ae186441882870c0520c613e810f0ce11e263c48831024220a25a5c1f509d524de26e89368a1f143c2764b49858a246a592c24b164907e6018802d08ca11840fc4aff87e6185a178c0a315fd0b2e17882ca8407128c1768202834f069c1518240942711cc509431187c20c441ee4b4783ce020a15cc2b905a92ce60518b388b1f0bac1b4858f076d2d1607b899a968704140b84b41814e05c219cc33914fd2cfe00389fc967b02840b84b3b876e155c1dd4b3983ce26424b5c431085e1db20d7c4a7129206ba13ac275050209cc38142758cfa09d4322438392d61c0c1c186e8966f09e431a4b3584f21ad431a827b0d2109e613c87030506191213cc27904ee19f2599c3d5023525ae4b5827f04f21b32598c56f05a9188610486208e771cec2188740844f) (q (ReplayFast.packedGroup 6 0x241a3c3c787025204c441347878f0e049c3d1478d8f56049c094878c8f23200c09781230f21200e3c9812910bd1f8606c80d7008e29623e2c12b103d0b3e19e82cf140a2ada3c1c7c5109a2262222c4e314bd076622281d881d303c4074477b8ef6200c09587e0843f1e0c41d821f108d2136092884c90ef05fc23a81d690cb049445047d5862a244a34bc73f11aa1a722d8c6970d4904562d8811505021a223a8ca430fe907ae23481ea80fb1d4449a870c803b007403e8a7f155a002c004804b009212fc54e84428da3035c3a3405f892e28144bd805e8d2f01c438745d7934e2c9a2d8c6e904fa1ad22a3c6d104fa1a5a272c4cf09b71b9c26d877083ab06ec0ea854707820e142d844598612116413b83c6838328f44fb81c0898710d42eb445584e608442708454827309dc09c43c789860f1a090c8b90f8e048444d41c194aa07041cd42cb8faa23ec098885a857f0afc16544c9899e1392263c6870ac10f1e26384c908aa0f1a422c211108908660be8b188047167426a8469086a08640114845818e259a3fdc28d055d1f5e21a89c68f7f23e41d0887a88ab13c422a41af886606ba188c31107991c962678a1f13c11b7603887ac838304c40e0411f909e22e408f889a8d97040452444b98fae22ba096c12d11f5118622e846109711a9e3df8845024a2252342c72511b918be09e87fb0e9d10f61d0839f10d50bde0cb819f11a502363ee808d100d076617b81d9006106b60d68240870f013c023838687f710f41fd862e887b0fec461443b887a10ec029466586aa29ec1ab465785fa00c2048c09501221de2321c20914e518be1fb88c08963223c4038155117902ae25880aa87670ecc31783b305020a0c342463b849624c4117462f8c7609fc31743b38d4e199413e86dc81d303a432143ab87660eac32b464381e62192072c0ef01ca21da2f8c5f10cf90e8e48b888507462442055c4b5015504b6462812d10b518c631886428d1b18c4346827d0d95241633e81150c6909d613a86cd04f61ba2473c04b160d23560fe86ba9197039c43745f18be21972129c25304a2014a464c41109e20844557891a8a3b13c428e48c782f206ac53c48b7918a0fe448b40ab815629321adc45d08c212f202fca05003a29fc02f835a900b133c0de47138e2621c231ec63d1009229e3f281df10810bfe17f8a208bf702942fd42ff86060bfc25f41e9921607a4488488d831a09021a1c4810685221e016803306ad2206539862886870d0c25e4603842216822f8c6350c7e1934301866e8a7b27ac3ea4535842204cc29a853d070a17c44df46c58dfe0a44362486182ae200242bc15f02c21fca0a8c8530f9a049444e414f829e215c0a881550fe5215e3fe815b10c5053e409887d029e2272424c08500411f5e3eb8842904b0c3c4c0481d805e1c8a3fdc1250a111f8e0ae880c8f9f1f3c09588548e471c8c412452d817a279a295c52d0a551966481888502b62072035c65900d61d82237c46f133d1e9607b8b3c834f09440d3417b80c605ea3bec0e313fd14ae071852a840702741014727914a0564481425f84be0aca392c7a511fd16de392872689f713ec26c85b68e33199c32a83e50cc5168e442890302a222920f5c5a3083505ee0f5817a8ce719cc38c457b8fc61df409287fa84d326bc1344359861e15ec1ac833c902f205c447815310e520ce0528990902f050440b482d918a1f5409088a48e331c6438a47238296051c3f9434d8e460d32412c87302ba201a410c80d02c223723d7c095012e23821cdc39b11711d1e4bb87470f5e20ba40cc12f025a1e3a40bc14710c51fd6452885b024a1f523f4c7e911711f7604780930efd1f5e09587bc8f87047c096889a8f6f038c07588788f5720b409887aa8f5f04ac3d644a3910e21d425188808f4b128c48246138c262292307c60f111e21cc0a888bc8e9f1ef43eb84a30fa1183e307889d028a218a307c13f133904f6421885d0946215a09dc91511ca128c48c4021804204ec09e414395ba231209ec7fd0286218a09dc13d02761fca06dc74f01b6183c44647a1918e22ba19fc45f067d1e164c083d08c7b18f43f14025804e0092026c051009900ae015802710d51d9e02580470785013602683c28e9f036c43045a78b4e1d3c3b387a110491c4e3ce812b104101e653080788ce710d421987128cd3127433486728c7b04ac3be418782f2061a2ebc46909a2175c31e44ad89062a62012c02b0049122652784888033005c00c80150f0912ae2e58813117a050c43e409b8136023c40c4449895a112425541af88d6133c0d7478b81ce208a3c4c3351461009601287ec8a5702d406e4389814a0e22067c0eb0a56033a0fac971041207d2392c3e70e4902e605c89fc832b23540ca88d88f07088411288c88b4f1d3c09785a68eef01c44eb4767824e04a43c1474f8f5e1e223a3c121023e1e3a010c74702ae00823a3c7f502ba217a39dc7770fba04943fb4739922a1f5418f890a8e470d2c1a3881687130be41c4472189c2275204fc103015e027a00fc02d003d1b0e0bc81828843001c04141c588420712345c2c50d55197e37c83e70ded177e20b859481b7036c446813b02861fea1f1c3e30d411306260874707de1d3a2e6c111150d16ce0dd85a1818e0b420d4c78f14fe215a09cc07108de06ec1848acf021e) (ReplayFast.packedGroup 6 0xc7452982bf0fde046c2f083de863f0bac1d080b501c614c41b440d185862a240688b1108022392068ca891086038c22488e101a20fd418f87e3140a1ef43d788e5080210dc471431f868a29941a5880c81a30c7418f875b0f7902060ae8153101a224c5158a650102034205ec0bd028e21d205ec14b02820534406889311ba02f411b806102c6097c08b44498806239221cc223142110de1d0858e883305bc0b6805288130a5c51543f3803a102a1c4c28512490d7e1af838906a90f4e49986aa835f12340d743338c4213ac4c18592865700742044325842206ec59142c182fa0cb2148c2910c890796199832b08cd070e56b8645021a1bda07dc0fb146e0f0c58d830308c1038600e83ff01c2070c4d682c707921c8c4d682930ece264419282c104a62a840f2825e8387007407083ff0256070c1638723064b1d9c4c88985162e1fba0e1c01d01c21d9c40b83d1123e260411e813e81c31d9c1ff84f307be03840e182c7129e1c8c41283251309070e149894d12b204fc0e1808281c313cc1ef87670236205c07d8a3701c20f0c1e9890d03ed0f4e00388250842021424d8a5a87230abc59c82b485070a0c40b437589b217045934367917a051c43e4325962e199209cc2c50ae5007604c83d502720d9c00e8663013204e41b3801d07b22c2432281110c9a197431f8635042209c42e2401d87aa0f6400e847f0dee1ccc56b86a50b6209dc0dd842513821b6a00ec37507b200743768b090d9e133438e401d86ea04341ea83d9156a0e3400e80c7064a1154348401d96122ad42cb857506121a24038847b0bfe1ddc00e86e086eb0f64378870908fe1a74584832904ee06ec0ea83410daa122c22581fb0ac212f41b0868686cf017404c401d88fe24cc1b3826f003a1e9c1c889d286cf253c5488a9c864b01c436c413981320f641ea840f00ba0d9c09c831b8e1e0fbc38541398272046c39f87550dfe043455a859b12be0c6c14586e50d6206ec225431b94fe048209cc11b02721d5c39986f702160c6a09cc46d02360d840868309027229fc090828b06ea2ad42cb8575064a01c434884cd0d110dd636e869c82731d0438081390d650db63ee80e886cf193433d86630cf21974322811115ca10642cd866f12be24cc2d5826f0c7e26f431a431b89e21d1456c83a9157e1dcc3a9884515bd026604c867d013219243ac877507a61c7c20783390d6a01c43d98147029a1e6c11e87c88507264439141df8e5a0fcc3a6412b801e0c6a04cc40f013204ac1b981c18cc20fcc32a412b881e02641bc8373025606f427240df80e21ac204cc40f01320f4c1b681f68133037c23b83f5096217b42f585750b52160c2ce85f50c9a17e433086790cba1a0433d83a9154e10e421b818f118603ac04c853e81bf103c06f83670382205c07a80e10e8e001c4f941c1837a266c39141bd814a261206fc40f06e20dd406f812b902e03d453f874681bf0f7c18b8449001e0b2425b81090bd211642f5858301be09d406b81c105061f3c235873d017a045c0308629051e0a5c11d829b09b604ac25c8623037a077c45386f107221dea39ec2530e46264414b87fa81bf0b6406f883309cb18a411e872288930f7c1b0825309f20a4c2728339022a2a6c15985ed0bde0a0c0848a3d03f616a429d894508921eec0a6898e81bf094c14b892b056607943e180df12b9097e12f82b48dd70fc432a4649881e19241b686ea8e0f1d1c07a88168dd70f140fb4649878a0f7a272c4e511661c6c59386e48bd3133c26c8740896313d4258873c88ef11ac23b864888b322cc38385e904f61baa194c10f08b10c6e18d83d0836b0ca40da40df81be09023fcc75507de1d223f7c31715991c1e4f089c513a21c1a288c17d0a211f863a683ef0eb11f6e33083ef0cc5035e07a80d901ae28f40238007123e21222eec48d0bb91f4e4fd814b028e1fba3e1c06114050a0e3b687490dca1cfc14189a30c0d188e35b86bd0c0e1aea014c029064e188a3ddcb2d0e3a273c35947b788be29e2254c31709511e2e4a48ac6865305340b08328896322cc26c84cf0cb50ca625887fe837b13c40de83290d761adc42286bc827f04fc3c5886111151e2e0a0814b0ff11e1e12582308eeb1dc455d87428d0319ec33e86610c9a143e287865c827f0a3c09f42cf86da0b3a2b9c4df1191090e121878a840b061c102413789ba04da2a3c4730ae50f5e26e83d6803f041c00f41d584ee075202dc0bd00b512c63ed81310ee90cb6125822e85ef1f4c432885882ef05dc12042838eda27843b741cb8f9a233c0e588dc825722a4420812b0f7505de0bb823284c30cc41f0419585ee0652093c8f910b2049c4504149935e253209fc4b1029204fc3fe41438fc2050a107c0ad041d060e2a3828105061a0208fc337065a0982074c11f0f86209c41b4011928e264c0c180110591039607480e5119622c2091c2a30536169a090c12302411a3e13e82730d1d1cc605388388d4f1e1c35346d984fa274a03ec6d90e6201f4351478b8f6e1e2a3e7c7cf117d006e00b801b10a9048e0918a39111d048e091812f0f591f7625b87b489b7136c3b886c7037a1c023e1c7c3024e223a3dac39b10321ed40988836811b1f7404687b4904f048c41740e790b6229409388fa8087039c021480388be25ca3d5c497008212f23d1c2e505ce)))) (q (q (ReplayFast.packedGroup 6 0xfc4377830f0936119c0c38701086a10fc08d88908053030403a80290dfe1c0c348803f085e1bf2014c03300520304039895900de0fc434c406f821211c413f892109ae17b4185896f0e56074c3944033964200a624d80c1082e01cc0628959053210fc037843500521ad40bf8205165228f441f4029886a13bc2aa8029007e00cc356406f8d661dc4037803e818b1ac43b7876d007e10c43b440c187de1b5a03ac11100ea18fc31a8679042209c40dd825d0ac225bc3eb867a80eb095c1e2811b022201cc00080750182108c1f380970d51030603a8257078a046c08880010512025e1ec88a480eb15ac12b83c502360444146889a80ab0f041c28ad300a901ce1f7872e80df25ac3b54057871a1c8202ac38d15b500de534856508950006000805709be105c20884ef00e60d041c680370c12181434a86ed08ea05fc1088271037601bc03a897d1632068402a80c5045214842a84075871a01d202ac1bb04e205fc23a838d0a36149402a81d700eb14742a440558846015403a406f871a0bbc174832a80ab09c402a830d085500de20b80730682000402b809707ea030449a806f0bf200da037c1a10346089c3224037969216b42c384df01da11cc18482c50aee0c841c6817f07ae0bbc3f8806f002a00dc2b383f106d610d41f78a5e8183000435984310d59025e04b83e30d51025e239817f026e0472039c41700e601742f840738002015c26f805d022a01cc38486090c0a1a5438f838d018e11d40bf810d07ce266411584d70bda17ac2f783ef0346115c2a585830a762c641cb813301e21112039c47300e60e341628935134a1ad2039c6110c1a1a743a1807102fe043459389430bda05942ba854b032221dc0e881b70405000602b800102e61c22000c3ef09de015c0008181071a16fc2d285ad0b0e0e6403980c1043a025a060c4df0822148204bc21b0c5501ce277838d107a24dc26f83091426025c1b282eb0b7e16941e08ab50b5a161c1cc80ed058a1c84060805506c625b420883bb0b1616342b7852300e61484109819d05ae0aec30a850a833b16fc2d28469091a299c0e38ab08303015c20b81810b2a1d0a0c0c65d021a175c1c7872e8003015c00081810e8600fc34e41818bbe000602b800102e705cc38f864d018e0174376844f0d2905ce01f869480030e3402b84df082213bc18482c508e620f42df8937142616942d682eb07ee0f042c38ab5073203b43908055018205cc30e80010b220fbc59d417380ae16fc2d68587073216941e08ab5058a0e343908577126e0c242398417078a27240b989cd08fe04240ab80b90386125c15f895912b620520b9cb1d1651000604b80150ad2149c1b5807306920d1c2cc82bb0372000202bc6cf0daa015c2df85a5078205ca02bc6cf04721b5402b859702e72ad4086863e80af10b420b86d5073a11cc16283090bfa18044b7857513760c844eb819d012e0bb40c08057039205cc2a085430a2e149407680730b020f044ba41818daa0b14239857513ae0c24190809706c225bc4dd83f5082e0e742fe86010822262424f848b06921b941b5896513ba15e437485230b8e03b42c08583078217ac55184f7039e291a076c38d058a0e64076839282e705cc0e4818084731b5421986cf0dbe0f94369838d082e0e7411c893706c2107421688310dca282c37444338daa155c373442b871a06ec108856304b9107636f83650d9d10664cd824087e70c3c4d943a392a216da1bdc9ed148600721b6c1610c790da608d815086bf127c2c283988657137420e8392835b06940d641678496059a182c803013e2b2a169c2c7123d00b601683f284a700b420c4013805a004a0eec02d0655038601680e0813300b404c401d805a007204fc02d013d062e016843a82eb00b4129412d805a15fa068c02d12a5014e016837a807b00b44ae403b805a258a01cc02d00a500ce267846b09ea17ac2ce85ed0b5216d4209848d08660c9c21584510be600cc06884a501e60c1454085b90a8a07740ba818a8067123421985dd05a61292017c36d025900b630b803306be00e4443803b005e00b420183a2805b00ec019802d005e1f4c21e839f0742052c3f6403b807a00ec1e1435f95fe182a01cc35f007600e40b8435f805a207211cc47304710d2e45e814111390c7e2dd835e84730e3418489a083df0c5c549849703c622220f0c49b12fd065645a8141112d03460cf81a3094d02f60508588802711fc00940b98dd6198a040c0bd115e02e443a831f017a22bc05c887502ba057c40688dd140a02043de884301a204c40f040d1817a22bc05c887502ba20340408843016a057c46e82a111b228ac0f78195053a034406441e1853a236a068c22111b502e605c884301ee03445a087bd115a0284406834b11b208dc11c82a51272234c0f888db03c204c431b434b81ee03445a087bd115a028405c884310420a7446d87870262088431f430185d610e2018c3010061034647280d111c610041a540d181a221d401783a7003a03d40688875168a224c4218369086e1ef21b4c0d110ea2d14449812501a221d45a288931446001c1b480a1010a247c3ed4437940a0da60ab880c81a303441a5c0bd115d0346068831f82a6224a03cc00b00f1034647280d111be11241fa840111c61f8c544884311c228145158a650f7a126c1a287af063e) (q (ReplayFast.packedGroup 6 0x5240348155050e0b2a0aac11b0a0211741e54149863a14f446240498096012405780ad144105065078ae7097d049e3d1890905c2243a043c28d02810196043849700c90156087805481e3045448240dd84e20c92066c453078d00ce1ff803281930ab401182ae806b09cc29a402380460e5405680230b122d0c3718319019a0a9c01a82a90546090411881270292174c4aa80c9155a0bc406e85af01e204c43f2815b1045052601180ad0552033415182a70b1208c4371812704ea00d2093ca2f15522a7a088c4290d99033607b80231385032615389331505008e09380c9004605b415382a90546036406681110c6e0a4431f821f077905061c1802e8223049c088812701920a9c556894b0219049e011816d054e0a8c1338127041e266c0d34127854e0a8c1338a2f004605b4154820b024d044606482a7022200bc09bc9550705049e4cd8a9e82230324153810d0a0a0a9c1548023019204340b680d908020f5408d86a7041e06c401780dd0f1a138c093410d84ea00ba078c7cd0262214a066c0c900460aa415189ab0482288c065c00d1509032601182a705460cb43c389ab02cd00f6086810b0de9008e15380230546247401e80cb04f21a4413d86b4807b0a9c01782a3054e008c48e8b368047008c0b682a7055224cc0644023841205b415382a9019a24cc4a589eb019600f407883d500ba0444011866e8223046c06c86a701ba0bdc271843f0f1900062b586fb00021bda078c2a70a0a0332071c68d0c61008e011866281bb1a3c373403d82da0a9c066803d015a030428385e708b6117452d81f6819b0a9c0658aa90705032e153802e819308c4069800d151608ba04fca05013d01e615e8078813f027c41640c58202105204fc09f0fea028414b80b7967e020a05ac10b0aa5027e3fa80f50b45024e4468252811f028407e857d01aa001c4ec8082808702dc09280c8805f00bc01a808f117100d601a8a05005e1f1c04a88db026e21ec1518180805f00bc01ac13715d100be01783f5012623e41fb88f7006a0b7c17281490bf500d604988f9005e0fdc47b80a511f60fe445c81370f7e0fd443d8155109e038c00b8027006a2bb417c83310f02010c2fd8a53056e14341a28b3111e900d604988f9005e0fdc47b898311f60fe445c81370f7e0fd443d809f068a0d441a988f5006a0b5415c82b711e60cc418f867702a611f40c3889a806b024c09b87bf11f221ec0aa884f016a038c00b80270ae215bc294858b019603341dc803511d20914286409f826e21ec532817280870be40c980f1020600e2017c093026e1efc0174035806a0642017c02f022204dc01a81910fd100d609b887b02be0502017c111005e04dc43d8155109e02d400b88e90086024c47c813710f6055442780e301e22bb41db852b0b1500be04988f9026e21ec0aa884f016a038c01a82eb05ce0bbc06288f711e623f4017809f11d20374299852f0ab614a40cd89790efa0ed4124419b94621e2419882ca82830a8447841118cc2024c09b87be81270504088809283230554502839a812704dc43d8093026e2d0c0508ae8830f04dc43d8a6514560d4c0f6818182be23c20aac13710f605540b9c1531135059620185d082ab2a240a0c13710f6024e0a388b8811f024c04787c6826f04dc45c8aef029a0504478889b046e0e420a4c35111e904de5118b45113605640ab88f11022028414b84208223100447d40f191d2066c07888cc811f023c502881081e323a40cb81a311ae071447e40ed883e01ea062c2e505ce23d415e88f2818310045a140b98172051c0a58799140a1faa05cc8670f62057450288008133207c092879880eb1f2c2bd878302aa1ea4098882a80d713142e4846e807f00fc33e865d0caa127439a846d0f16265a01fc67b007e1954499866f158a197201fc67b00ea0c7424e803f06fe01aa01fc03f07aa02e2035c06b07561f5201fc655091e01d4143828b132a19ec04c862d0c7200fc3204099860e123c23684f10c6a18fc33781bb0822147c3eb407586c61952039c48507e501be33780290cc500fe26a843502fe07aa019c403003900a61e2800100460e8c20b800100460dbc4c3800100460de4019806f005209d41e2810d023600fc146882880df00a4322863f0422008c039838d082e0e7400084ef078a18d41b782710e3201bc4c3867c80df104429084fc807f01cc06383f10da500a602e80230002105c1e2802906f200fc0b7816d00de01d42318803067e289417e803a80eb01d415182a704c901d61bc816f00de12fc1a182cd129e2532037ca63029100fe011800100ba00a45228379082e01cc1c6839d0822103c1d3875d01c21ad43648b2912a211d40db83970e5a12542c2403393da290c20740298046000420b83c507ba0cec2db402380660304039838d082e0e7400080230ede19e44e4847113320a044d285eb0bde0b0c2c1853b021a0f9c1f883970266047439583a702c60264167402380e60304014803300461dc4363837d0d65008e21a80230d9200fc33f4023886a008c33e86b5022a212a011c4ef071a26c42f685eb12de008a019c075006601743224033818201d40398001082e0f14063805d0dfe1c040e1811b086a00cc1ec882b11462b2406c403387ce1be2014c02900ba0f140e180750dfe000401484870182105c1e2869102fe) (ReplayFast.packedGroup 6 0x15e02a870900521c5c241804512662704280864d0d9e0f541bd80c7030e2b5c41740558052011402a83c500ba015c1ec89950cde043c08d809680af011408e83e700ab01542f1866280ab01544c3811d141a178c2b586a50376180c36d40558bc61cca022c05d008900a602e8029008b1bb44c3805d0bc6197a014c04500aa261c01480030aba178c2db4029961200a423f85d90cc5015632680451612042c3678709018e19c434a4045806e0154326871b00ae1b3c08580450d29015e02a871b006e0a2c02b870f06461c24125822f0aae05f426140578516015438d8469006e10d432684d10e121a54125822f04ee03240be828f0836096c2d2405580aa015c14585e312962cba02bc0290bc61d5202ac5e300aa00a4145894b0981015601b8435082e198c352827700aa0a2c3c3824b045e03d40be806b0c760a5c35f40558db62b5c022c2110fae06ec138861a807b09dc2204037806e011401e894b0ec20f9c3ab403d8cf609bc022803700ba2834373803d07b21d8402a8057042206ec1f385a10e65015e1f386f480ab00dc01e83d90ec201141f386a2807b00dc02e8045141a046c01e86e702aa031c415809f125e290c06d40458bc600de02e87010d6619ec02a847b006e09dc038814300ae16ac37380450e660f5408580dd143a1d82022c6e7042209dc0dd8257018e10942708045007a05f44a3842705fa04ac164405780aa050c0388277037600dc02b86e700fa08441ea87610b4209dc081873680af09dc0864055837600dc325870d0e1209dc02a871500ae04343734057818e25a202ac64b0b56265437383d50422031c1688760806f00dc49985ab04de1b9c10886b3037601543258709021e112c066844d0abd01560dd85ab0dce0844499826f00aa173432d40558376120c225832903aa158424581fb0d0e0d84250861f0ed900de08880370c66043c02a828b07a61a4c16087e680ab044407d80370c661b9c10880550b02015c3458692806f19ec0dd8111071a048c3738423006e1c52091c0fb0219044607d865b0e6e2a5434d8103021b0a2c017410382921b9a07dc10301f6196c13b869a820719b413b86aa81f709bc07d81bb04e209dc373864b16121db4080c35f017e1e1a07dc6330d26151c567403183e207d40188b4a81e324c411940d98046020201dc24d049e00e2010c03b049618fc12882a1054a040c010802f010e24cc06c818901e1008601782510496249401086c301e3214c11288ce8077092c1528023020600bc01d805d01e100ee017824b04a20a4431b80fb070600bc125863f04a224cc06c843f00762174112818911a103ee02984990c3e021a02fc10300bd038e3c782230f71035611082310c7d0346011828b00ba290c08d89eb02c2056439d80d10d2d01960b7829d13d6059c032805d023603640a8811b03860d04068c11102c2031c3ec40638046059406c89eb09fe13ac14e805d0236018c0fb843f145a126c1aa8ab308ca2b8454c4077947e1c12031c62f0ff1017e0348a6300be008c18282a100d20a94132811b010e0a9449985e7009220e202fc05f00d20a94031811b0bce021a03ac0c70d11018e031807500d22c3c152805d124a29c40178183059605941a6405f80d22c3c15280231072174402f802f00ee035202fc05f01c5018e03180af00d22c3c152802301a203ec02fc02f00be0e0a07dc0d1054a038e071802e81a30a94068802f01ab017435740d1854a018c0578069161e008c0178077822a017e49988e700bd018e1288069004600e449d82f3161e018c02f86e504fa1ac203ac069054a28ac0508a6502e22aa408d85db010d01a603480a700ea0a941508269021901d60348731054a01a44a589ea80d30a9401782a513be04dc2a782a500d20a8403b816500e901de15289df070624cc071802300ed01a615289df04a2008c050817100c603441c189331296036403480530932187a034c3830046058c071843f0c5e1e340b280690ce50346050817100c60a944ef8023010627a400380d501a22af41c140d184a204b44ef82751266038c03bc43f0c5d018e152802e80bf1d3c098813c807719a4335876c804324fc133401381ea0082001c0130412000c539809e8007000c03180130416083402f8101007623bc068830306ae11841e585b680bf017c009802315d5000e02f80630026082c1068023081a000c575405f841a2ab403b8313002629d401183cf00be1d742db40638026008c20588b70239004e0118209041a004c07a82828027004c011820914ea29cc031829b0f69018e01186288027008c009802101ea008c009813f053603a2009c0fb0412083404185bd0012001c031849700260f8449e83dc81f7008c104820d003a03ec14d81350246008452580830d96169a091c20d01ea280452c8122826b03ec14f829b0046007410482c714e627e43f4818103ee179c08a8135166903ee011801d01c20ffc10480fb14ea29cc4fc81b50302077c0c3c287166506064a88a93023601741ef40fb827e183c07d85bc813b028c5548990812b027404a87d082e70384206416782da05bc011818b097d05560a187090bc60174589873282870c7457c806902c6050c034816315d601a40b1882d15f228f20a1c9f1028505260dd80dd0a2a21da034c149118a05540348af90ea105564628af9161e))) (q (q (ReplayFast.packedGroup 6 0x3742604015802a03d45028007053a023c03a822d004e00ae248889c804f02d40ac81ca802b00bc502826f002a048400a826f004e00ac03080bb022e0aac27c893e8057018405d826f0139009e03080bb12c100560158a05002a2a240a987ac802b028405e801b1512008c0158027002a04a404f840300d2225c44f87af01022284079819f05d6073410081db016d01b654b808280d303f41258068805703d4502802b15121e7c0948862800f2a244fe8007123e2c02015c0f5140a1e4403080bb022e00ac3c9879d13f200743cd83f9029a1e64131838901b500ae50280f50f2203fc09780f5140a1e4443889f910de007403080bb02320f2400a811701ca04440528833037a153407d81bf15a20d14015886b087a21a419b82e50e160ae4259806d0ade043c28641118f2204bc438886d13f2007443783f701762a3c3e180da821f28143c8826f021e22ac0978795033e1e5a087c061013b027408b40eb8142108451140af8142214404140478536011c02cc02300d6190c31440478536008c035811d00b20a6c01182c7133622dc1fd8047136e0e1c314830f066e29f40f140598536008c01e403b877e006e02c8401080a0fd4011803b020a0f0c51a830305f604ec040891511da216c488801b033e02ba073c1610ff902be07582e280770efc200816f05420a94043802104aa00ec01c82fb00b202bc4d48a2f0f6e08d2057c0e705961d6c2e7811a815b02bc05640038006295c25f40ad815a02843d5406780ce164a086c0c9010e0ac2076c20700fe078201ec03d06cd031625f80ed097902ae0558660810b2c5404240c18256295c3f740ab8c6a02ac08680c10cf219ec267898b0bd6031423e84d30cb9031631a80ab021a000433d84cf131617941c285eb0b3a085c32281bb08f2031412c84cb042a197455384ed0752144c27d40c5814e030433c80ab0cf60a4431b8a450c9a2cac28740c18c6a02ac086867b099e262c2f5859d093a17e42fa864509e21cd433a84c909ce12340d78327075e0eb40cb811303fe084428c40a787d6199a03cc8eb101e056c43c405980b2028405380af125a100454483cd03ee29741ac8739063501662c48401080a01640628079067a1ce4326407980b216242008405151201e41e680c113ea0d3432783ef0ca101e617a807905b10306502835680b3030454480f500b100fe1a6803e810f017c01040398606041c01c40018002021a086c001166d040e0008382820300043f040fb8002098206fc00102290376000831081b700041d940d780021222069c001165103460008406819b00043a140c780021d8a055c0010cf902a60008770812f0004364407d80021d3203dc0010edd01d6000828c80e30004374406f80020f82035c34b029a0564447406580020f7a031ca5106a9017611b80f50461016604f8612807f191c01f865280af000458f876280ab019c1e5404984d60a7454d4045814229943c2403d82be05344394037828e1f12014c15f0e25004607a8786801706ac19780a9015628a425a8335118d000602e80290002002c322863f0cba19841c580110c6a120c09c866e8023000400886670cba0174322800b0c7e084401485030a0218d413783d50376198c0e18a868023000432e8037002200a423683650b8619d2008c0010cf2002c0008029006e18fc32e801100de19bc01e85570c6a0b14239817f06560e2c330403d87aa2bf2008c05d0002191401b800b0c7e0844278865d08fe27bc01489950cea18d4209847b0376004401983d509d6198c31b8309071a124a008c037000200a418e805d0cea104c4ca8645001618fc10884f10cba11fc4f7866707b6155c330838b0a4216041f483930caa0b0c24b8317084e12b40bc846680170004584867900020e5414580010052017419189330c6a198c322865d0cde06ec08040018002002c014814307aa0c7402e811b03861c1c447814b00b21ff2000c02900ba050c00583d502360002005c011023900060148143063a01741ea803302da002c584847f09d60194000400b80ba00a40a183d5038610040b68033007a008c01b800b051616ac125878701a60034117807b0a12037c2d7400b80ba00a40a183d5038605b40b78033007a008c18e837b000213fc14e806306d21b1406885090106002c0048a9d087d00064998001005d00f6014831d13d50046014831d07ea050c0088339062a27ac1fd4011805200f41fa8b09000611fc18e805d006e011402a83190dc600440248a210702125c22184ba802300a418e805d02560c6416486e308fe2c2454e8011084e220c361805706b60f4202bc0af095e0c5c34f405582560c7402a8a9d001a220c368405587ea0d042ab831502d2035c3d9883500e201d201ec03d0d6200f4014805d006e0d9402a83f50d221a74344856b0aae031c0b4810b026601f41fe4055805200dc14583d315c61a7201ec05500520d9401b807102860fd418e805d008a015c137828b09fe01ac0dd803d0daa0d0426380dc807b0d941fa855702d2042c1fe803d00fb14dc2cf406b8de21b3406381a91486035a02bc933005e09dc37d8ae30de10156014807100ba1bfc13b81bb0e7e015414585ab049608bc288876480ab1b940858424808b0c741ed81428053015402b87110e1200a438b8483008a270449986cf04de1a5410885b30c99) (ReplayFast.packedGroup 6 0x6c0b78087168a22340178253130a0dc4021805d00e60342009c00900620384002801d12b226e414780410026020c07a85ca802700744f28028800700744ac800b01b602ec0c680d7000600b412f801f02e5000e0b68a65025a000c0724009898200160048959051e0014532803e800b2aa401d89b912b200840238013016e0a3c07681e1115a001400a40138042004c04b8054800b0c6437181bf051e00bc0068a650936009401c8073019e001201cc07b01960794021402581d2030c04680f2802b299424d81bf01422a9400a803909810056532834506320d3c00a80cf014a009418e8af303d100a651e80288087022402c403180620402020c28f140a14b42554031806202a201fcb45005d00e63f780dd01110026010800d051e002407c803c8063007427c80df00e2008400680c7021205a406980cd026614e42c1860700f9007633080a7038200743ed402580de21fc1d0890e804300fc27c8021001a00fc5a28a89003a29940b7816d004a002c1258039006201a201fc021001a2d14000801d14ca0a4c017c8571026057443e4025805e009401cc001001a0084125829d151208c2012c02f0002085c010800d001e2d1400e8a650b9e1d6c125824105b60094544823301b2069403c8253033e090c16f82470ab207e43e6877f02b61e7a017c5cf09f200340108b45003a2994149802f08061962017c021001a2d1400e8a6500460a4c01d8087005e00945318b0f048215b400c816f02da00fc1a6808100f202540cf82430112195c093851900ee038a017c021001a2d1400e818501110086006801d004206f40ee876713090086391800d058e00b200ec01d001a02745448021005e00cc491402f805e007404e816f001a2d140118a2b0b9e0c5c0208665016a0174044401d893600bc0068317003a012c027805106e2296c332893b133612a40ee80230812022200ec923001a00cc254807f052e05d400e8b450125007600e82c7007900be05880bf00b60034077845f011a00bc0ee8a2b015a008c02c8a3b154a0a54060402f817e016c0178a35020a1032017c0b1001a1d9c4c8805b017e03bc046804d01aa079c2008a37007900ae08d806a804f046c006401586a20bcc2fd400d801a054c0ab802b0fe600ac035800d02b2054c5028015009202ac0038001021e026200ac01500d6009c0fb801b00ce016c068402b801a00ac017857d0072070c022806a807300ac04d402f805601ac006815902ae00040318812805703d40358021821e042a00ac06b002a0004010802b01ea043a015c06b00420a7400a800d02a6055c3f9802f140a1e7c09480aa80430054035800d02b2054c013809b140a21f40008217004603d404087cd10a6054401088eb033e010a00ac06b0046009c0b7800d02b2055c149801501fe053c07a826d0fbe06fc4d780390ef207f40928634802b0a4c031806a801b0054015800d002a039c44e400d81ea0054035806300021e1c035801500c60004006872680c72564057400d804e00cc03582a501ea0054011802702de05b45118085046608fc075800d093603140f9850908ca018a022c91f00890056088806b053a0a84011802702de01b40008231002a02aa036c29500d904463fe815d047a218a087c29d0f0d042e149800080d7205c11e806a81af260c06b4009811e002412f40a5823e0292081c08f168a009a05bc93f161e097a04ec02d05a61d9c14140898946057c342805881070db445d406180c2022404e80828137026c05b40ff901605643fb40b78ffa0564409409b82ae058444e406f873e0e9202ac06f00a9019e005809b016d004e03380128007000c00940ad815a004a062c0c5002500fe24e803e81f70c1400940318062004a079c141002500d601a801281df07bc00940e98666004a005c00b0025039658d801281bb12740ec40db8c42004a06bc35b0025035617f8012819f127453740cb893a035a061c5d5002502fe30c8012817717dc00940b7960a004a05ac49d145902c6549801280a7014c00940a5893a281a051c49d151902761bb80128137125c00940978902004a046c47d002501ee24e844680bb127421f405b86e6004a02cc4bf002500e604b80390d8e1afc35e83eb0d821aec31b85cf07520e2c35c837509f21ada01cc3ef0d7900d6005898c802f06cc01c40138e7e004c1f587488027004c27c86790dca1d2403d82810eda181c2c185eb13b61ac2009c6ff0cf2004c37289c900f61d7c085803502c6038413d807515860042009c76d0e9201ec37f86790496085c13d838b0c4a189c26c83a916061c942f685eb0a96160c2ce818f072613a405f80c305d2068c35882330a3211e40dd821880230ad400480c880170164004c29b0146017402d800b0f820024542400b813a008c00580a3053600bc009829f01ea035441b400b82960a5c02d809d014608ec4048013053600bc0088023100e002c0cb8a331036005c07a87e480170234005809a8023280400880ca81470a5c011872301460a0a005c0b10015027e1fd811c802f03bc00b8221019e14641d8816a80b70a6c0178293065a040a009c29b0046016c0748121013e004a02dcb390536008c05a87b5014a0a4c02d40b581ea2ce4052c0230e45027e0f38a4a813b0a7c01188b5032a052c59c880e811f032402382b280d305dc0d68232804f)) (q (ReplayFast.packedGroup 4 0x3400181090002092c047828f052e04741f580570e961af437986a108f22012004c0070042000c015400780120a14003800b8042009a003c009050a0a9414e8319001a046c0078103048200bc5328a2b000e05ec16c8ad101e21fbc24280cf011900260018074800b0004001c00d000a13e41498003003a00240118a63161e017c120856d0076072c43e8853119e23ac480822307421a0a004c005003a13e41498003017228f401b88bc800b13e41498003000a298c58780f7003a017c20c856d0032002c01089e501b2240c04880330011002e27c856d003a017c07b829300061e940b885d10116002601d80d9119e2404519885311d623fc0cc8300800b001400480210a59002607a801d0526000c4a24005852603e4047400380120a3c01e8009051e18a400480050016000c41982c7013d002e035800980060a3c0068a2b005e2d140064005802a00b4147800d0012000c00580a30009002e147862910660b1c53987a1028a128a004c02100060a3c005800d00260a1405b8015056600b400b8059006a0b744198008802f041c00680210366005c1ae805300c212ac29680b2802b0a3c006800302da28ac4cd802e8027002c06482b1021a03ec4d44009803a0194041400591020aca001c00912b200144a7803113720a3c00180130046) (ReplayFast.packedGroup 1 0x1d000a13e40138007000a000c000878701fa174418c80bd09f2047409582d906ae0fb2003c00509f2002a001c00104960042000c009000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15136 : (runProg 6 (evenMask 217) (s15136,get4 s15136 0) p15136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s15136 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z6937,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1203 u32 32),Z2493,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z323,(R (R Z7282 u64 64) u128 128),Z323,Z323⟩,Z1519,(R u117 Z2782 117),(R Z5077 u86 86)⟩,⟨⟨(R u68 Z587 68),(R (R Z7790 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1863 68),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z5585 u63 63) u124 124) u127 127)⟩,⟨Z885,Z2078,Z3707,Z6732⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7049 u46 46),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1300,Z2602,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u68 Z365 68),(R (R Z7391 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u96 Z1638 96),Z2869,(R (R (R (R Z5164 u63 63) u86 86) u107 107) u127 127)⟩,⟨Z654,(R Z1945 u46 46),Z3359,(R (R (R Z5716 u63 63) u106 106) u127 127)⟩,⟨(R u4 Z989 4),(R u47 Z2196 47),Z3760,Z6764⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7106 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u91 (R Z1388 u89 89) 91),(R (R Z2714 u115 115) u124 124),(R Z4820 u78 78)⟩,⟨⟨Z450,(R (R Z7478 u64 64) u128 128),Z450,Z450⟩,(R (R Z1706 u105 105) u113 113),(R Z2911 u128 128),(R (R Z5297 u63 63) u127 127)⟩,⟨(R u47 (R u15 Z709 15) 47),Z1974,Z3489,(R (R (R (R Z5787 u63 63) u106 106) u124 124) u127 127)⟩,⟨(R u117 Z1067 117),(R (R (R Z2291 u106 106) u107 107) u124 124),Z3827,(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7184 u46 46),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1481,(R u117 Z2744 117),(R (R (R (R Z4875 u63 63) u78 78) u107 107) u127 127)⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z7677 u64 64) u128 128),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,(R u4 Z1822 4),(R u57 Z2956 57),(R (R Z5407 u63 63) u127 127)⟩,⟨(R u47 (R u15 Z725 15) 47),Z2030,Z3594,(R (R (R Z5851 u63 63) u124 124) u127 127)⟩,⟨Z1146,(R (R Z2400 u78 78) u106 106),Z3866,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6970 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1217 96),(R Z2502 u111 111),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R Z333 u79 79),Z7297,(R Z333 u79 79),(R Z333 u79 79)⟩,Z1533,(R Z2805 u86 86),(R (R (R Z5087 u63 63) u86 86) u127 127)⟩,⟨⟨Z599,(R (R Z7811 u64 64) u128 128),Z599,Z599⟩,(R u53 Z1879 53),(R (R Z3209 u122 122) u125 125),(R (R (R Z5671 u63 63) u106 106) u127 127)⟩,⟨(R Z916 u86 86),Z2082,Z3715,Z6738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7058,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1313,(R Z2634 u59 59),(R (R (R Z4726 u63 63) u124 124) u127 127)⟩,⟨⟨(R u68 Z372 68),(R (R Z7422 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u96 Z1649 96),(R Z2883 u64 64),(R (R (R Z5177 u63 63) u86 86) u127 127)⟩,⟨Z660,(R Z1950 u46 46),Z3413,(R (R (R Z5746 u63 63) u115 115) u127 127)⟩,⟨(R u68 Z1006 68),Z2245,Z3778,(R Z6775 u46 46)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z7128,(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1418 u27 27),(R u53 Z2721 53),(R Z4845 u78 78)⟩,⟨⟨Z461,Z7513,Z461,Z461⟩,(R Z1760 u106 106),(R u57 Z2927 57),(R (R Z5312 u63 63) u127 127)⟩,⟨(R u15 Z713 15),(R u47 Z1985 47),Z3530,(R (R (R Z5813 u63 63) u107 107) u127 127)⟩,⟨Z1082,Z2330,Z3832,Z6851⟩⟩,⟨⟨⟨Z228,Z7194,Z228,Z228⟩,(R Z1497 u125 125),(R u53 Z2754 53),(R (R Z4889 u78 78) u115 115)⟩,⟨⟨(R u4 Z555 4),(R (R Z7696 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1834 4),(R (R Z3075 u59 59) u64 64),(R (R Z5417 u63 63) u127 127)⟩,⟨(R u15 Z762 15),Z2052,Z3620,(R (R (R Z5865 u63 63) u115 115) u127 127)⟩,⟨Z1165,(R u47 Z2406 47),Z3875,Z6907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7000 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1242 57),(R u57 (R u53 Z2512 53) 57),(R (R (R Z4587 u63 63) u106 106) u127 127)⟩,⟨⟨(R u4 Z340 4),Z7318,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u15 Z1567 15),(R u53 Z2810 53),(R (R (R Z5114 u63 63) u86 86) u127 127)⟩,⟨⟨(R u15 Z615 15),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u117 Z1905 117),Z3333,(R (R Z5692 u63 63) u127 127)⟩,⟨(R Z966 u115 115),Z2151,Z3729,Z6748⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z7072,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1337 u89 89) u122 122),Z2668,(R (R Z4764 u78 78) u86 86)⟩,⟨⟨(R u68 Z379 68),Z7439,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R u96 Z1656 96) u128 128),Z2895,(R (R (R Z5189 u63 63) u86 86) u127 127)⟩,⟨Z669,Z1961,Z3425,(R (R Z5765 u106 106) u124 124)⟩,⟨(R u68 Z1015 68),Z2253,Z3784,Z6784⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7141 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u96 (R u91 Z1425 91) 96),(R u53 Z2728 53),(R Z4851 u78 78)⟩,⟨⟨(R Z487 u78 78),(R (R Z7566 u64 64) u128 128),(R Z487 u78 78),(R Z487 u78 78)⟩,(R Z1764 u106 106),(R u57 Z2948 57),Z5371⟩,⟨(R u15 Z717 15),Z2010,Z3563,(R Z5825 u124 124)⟩,⟨Z1097,(R (R (R Z2347 u105 105) u111 111) u125 125),Z3840,(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨Z248,(R Z7198 u46 46),Z248,Z248⟩,Z1505,(R u53 Z2758 53),(R (R Z4894 u78 78) u115 115)⟩,⟨⟨(R u4 Z564 4),(R (R Z7740 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1848 68),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5550 u63 63) u106 106) u127 127)⟩,⟨(R (R Z806 u78 78) u79 79),Z2061,Z3644,(R (R (R Z5872 u63 63) u124 124) u127 127)⟩,⟨Z1176,(R u47 (R u15 Z2416 15) 47),Z3879,(R Z6913 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7026 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1290,Z2581,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u4 Z351 4),(R Z7358 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u91 Z1590 91),(R u117 Z2836 117),(R (R (R Z5147 u63 63) u86 86) u127 127)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u117 Z1913 117),Z3352,(R (R Z5699 u115 115) u124 124)⟩,⟨(R u4 Z982 4),(R Z2161 u46 46),Z3739,Z6755⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7085,(R u68 Z160 68),(R u68 Z160 68)⟩,(R u91 Z1375 91),Z2684,(R Z4785 u78 78)⟩,⟨⟨(R u65 Z415 65),(R (R Z7452 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u1 Z1663 1),(R Z2906 u128 128),(R (R Z5257 u63 63) u127 127)⟩,⟨(R Z678 u46 46),Z1965,Z3454,(R (R (R Z5778 u63 63) u106 106) u127 127)⟩,⟨(R u53 Z1030 53),Z2266,Z3805,(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7166 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1469,(R u53 Z2736 53),(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z7642 u64 64) u128 128),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R (R Z1815 u107 107) u115 115),(R u57 Z2952 57),(R Z5394 u124 124)⟩,⟨(R u47 (R u15 Z721 15) 47),Z2026,Z3585,(R (R Z5837 u63 63) u127 127)⟩,⟨Z1102,Z2388,Z3860,Z6885⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R Z7247 u64 64) u128 128),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1509,(R u53 Z2762 53),(R (R (R Z4900 u63 63) u78 78) u127 127)⟩,⟨⟨(R u68 Z580 68),(R (R Z7762 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1857 68),(R (R Z3181 u46 46) u64 64),(R (R Z5571 u63 63) u127 127)⟩,⟨(R u65 Z843 65),Z2070,Z3690,Z6722⟩,⟨Z1181,(R u47 Z2461 47),(R (R (R Z4047 u63 63) u78 78) u127 127),Z6923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1207 u32 32),Z2495,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R Z328 u79 79),(R (R Z7286 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1520,(R u117 Z2784 117),(R (R Z5079 u86 86) u107 107)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1864 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z5586 u63 63) u127 127)⟩,⟨(R Z911 u86 86),Z2079,Z3710,Z6733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1302,(R (R Z2607 u113 113) u122 122),(R (R (R Z4707 u63 63) u115 115) u127 127)⟩,⟨⟨(R u68 Z366 68),(R Z7393 u46 46),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u96 Z1640 96),Z2878,(R (R Z5169 u86 86) u124 124)⟩,⟨Z655,(R Z1946 u46 46),Z3373,(R (R (R Z5724 u63 63) u107 107) u127 127)⟩,⟨(R u4 Z990 4),Z2198,Z3763,Z6768⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7117 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1394,(R (R Z2716 u115 115) u124 124),(R Z4822 u78 78)⟩,⟨⟨Z453,(R (R Z7482 u64 64) u128 128),Z453,Z453⟩,Z1712,(R u57 Z2916 57),(R (R Z5302 u63 63) u127 127)⟩,⟨(R u15 Z710 15),Z1976,Z3491,(R (R (R Z5788 u63 63) u106 106) u127 127)⟩,⟨(R u117 Z1069 117),(R (R (R Z2292 u106 106) u107 107) u124 124),Z3828,Z6839⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z7187 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1487,(R u117 Z2745 117),(R (R (R Z4882 u63 63) u78 78) u127 127)⟩,⟨⟨(R u4 Z548 4),(R (R Z7681 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1825 4),Z3072,Z5413⟩,⟨Z758,Z2033,Z3595,(R (R Z5852 u63 63) u127 127)⟩,⟨Z1158,(R u47 Z2402 47),Z3868,(R Z6897 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6973,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u96 Z1226 96),(R (R Z2503 u111 111) u128 128),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z334,Z7298,Z334,Z334⟩,(R u96 Z1539 96),Z2806,(R Z5107 u86 86)⟩,⟨⟨(R u15 Z602 15),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u15 Z602 15),(R u15 Z602 15)⟩,(R u53 Z1885 53),Z3317,(R (R (R Z5679 u63 63) u107 107) u127 127)⟩,⟨(R Z938 u27 27),(R u57 Z2086 57),Z3725,Z6739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7064 u46 46),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1314,(R Z2635 u59 59),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u68 Z373 68),Z7423,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u96 Z1653 96),(R Z2884 u64 64),(R (R (R Z5182 u63 63) u86 86) u127 127)⟩,⟨Z663,Z1951,Z3418,(R (R Z5749 u63 63) u127 127)⟩,⟨(R u68 Z1008 68),Z2248,Z3780,Z6777⟩⟩,⟨⟨⟨(R u68 Z170 68),Z7132,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u96 (R u91 Z1421 91) 96),(R u53 Z2722 53),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z462,Z7522,Z462,Z462⟩,Z1761,(R u57 Z2928 57),Z5336⟩,⟨(R u47 (R u15 Z714 15) 47),(R u47 Z1986 47),Z3531,(R (R (R (R Z5815 u63 63) u107 107) u124 124) u127 127)⟩,⟨Z1088,(R (R (R Z2342 u105 105) u111 111) u125 125),Z3833,(R Z6852 u46 46)⟩⟩,⟨⟨⟨Z242,Z7195,Z242,Z242⟩,(R (R Z1498 u89 89) u125 125),(R u53 Z2755 53),(R Z4890 u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R Z7704 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1836 4),(R Z3076 u59 59),Z5528⟩,⟨(R Z784 u32 32),Z2055,Z3629,(R (R (R (R Z5867 u63 63) u115 115) u124 124) u127 127)⟩,⟨Z1167,(R u47 (R u15 Z2408 15) 47),Z3876,Z6908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7008 u64 64) u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1244 57),(R u57 (R u53 Z2518 53) 57),(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R u4 Z345 4),(R (R Z7342 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 (R u91 Z1580 91) 96),(R u53 Z2819 53),(R (R Z5135 u86 86) u124 124)⟩,⟨⟨Z644,(R (R Z7836 u64 64) u128 128),Z644,Z644⟩,(R u117 Z1907 117),Z3337,(R Z5693 u115 115)⟩,⟨Z970,(R Z2157 u46 46),Z3733,Z6749⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7073,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1338 u89 89) u122 122),Z2671,(R (R (R Z4765 u78 78) u86 86) u124 124)⟩,⟨⟨Z384,Z7442,Z384,Z384⟩,(R (R u96 Z1657 96) u128 128),Z2897,(R (R (R (R Z5191 u63 63) u86 86) u124 124) u127 127)⟩,⟨(R Z675 u46 46),Z1962,Z3428,(R (R (R Z5767 u63 63) u106 106) u127 127)⟩,⟨(R u68 Z1016 68),Z2254,Z3787,Z6788⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7144 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u96 (R u91 Z1426 91) 96),(R u53 Z2731 53),(R Z4855 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z7577 u64 64) u128 128),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1765,(R u57 Z2949 57),(R (R Z5372 u63 63) u127 127)⟩,⟨(R u47 (R u15 Z718 15) 47),Z2013,Z3566,(R (R Z5827 u63 63) u127 127)⟩,⟨Z1098,Z2376,Z3854,(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨Z249,(R (R Z7201 u64 64) u128 128),Z249,Z249⟩,Z1506,(R u53 Z2759 53),(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨⟨(R u4 Z566 4),(R (R Z7747 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1851 68),Z3158,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩,⟨(R u1 Z817 1),Z2064,Z3674,Z6273⟩,⟨Z1177,(R u47 (R u15 Z2419 15) 47),Z3881,(R (R Z6916 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7030 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1291,Z2582,(R (R Z4669 u63 63) u127 127)⟩,⟨⟨(R u4 Z352 4),(R (R Z7361 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u96 Z1634 96),(R u117 Z2848 117),(R (R (R Z5154 u86 86) u106 106) u124 124)⟩,⟨(R (R Z648 u78 78) u79 79),(R u117 Z1914 117),Z3353,(R (R Z5704 u63 63) u127 127)⟩,⟨(R u4 Z984 4),(R Z2162 u46 46),Z3741,Z6759⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7086,(R u68 Z161 68),(R u68 Z161 68)⟩,(R u91 Z1384 91),Z2704,(R Z4792 u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z7457 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1680,(R Z2907 u128 128),(R (R (R Z5276 u63 63) u106 106) u127 127)⟩,⟨(R u15 Z706 15),Z1971,Z3456,(R (R (R (R Z5782 u63 63) u106 106) u115 115) u127 127)⟩,⟨(R u53 Z1032 53),Z2267,Z3806,(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1471,(R u117 Z2737 117),(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨Z493,(R (R Z7651 u64 64) u128 128),Z493,Z493⟩,(R (R Z1816 u107 107) u115 115),(R u57 Z2953 57),(R (R Z5396 u63 63) u127 127)⟩,⟨(R u15 Z722 15),(R Z2027 u111 111),Z3586,(R (R Z5842 u63 63) u127 127)⟩,⟨Z1129,(R (R Z2396 u78 78) u106 106),Z3861,Z6886⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z7256 u64 64) u128 128),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,Z1510,(R u53 Z2763 53),(R (R (R (R Z4902 u63 63) u78 78) u124 124) u127 127)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1859 68),(R (R Z3182 u46 46) u64 64),(R (R Z5576 u63 63) u127 127)⟩,⟨(R u65 Z849 65),Z2073,Z3691,Z6726⟩,⟨Z1182,(R u47 Z2463 47),(R (R (R Z4186 u63 63) u86 86) u127 127),(R Z6928 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6942 u46 46),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1213 96),Z2498,(R (R Z4509 u63 63) u127 127)⟩,⟨⟨(R Z329 u79 79),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z329 u79 79),(R Z329 u79 79)⟩,(R u96 Z1527 96),(R u117 Z2785 117),(R Z5081 u86 86)⟩,⟨⟨(R u68 Z590 68),(R (R Z7796 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1871,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z5662 u63 63) u127 127)⟩,⟨(R Z913 u86 86),Z2080,Z3712,Z6734⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7053,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1305,(R (R Z2608 u113 113) u122 122),(R (R Z4717 u63 63) u127 127)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u96 Z1644 96),(R Z2880 u64 64),(R (R (R Z5171 u63 63) u86 86) u127 127)⟩,⟨Z657,(R Z1948 u46 46),Z3375,(R (R Z5731 u63 63) u127 127)⟩,⟨(R u68 Z999 68),(R u47 Z2207 47),Z3775,Z6769⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7118,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1409,(R (R Z2717 u115 115) u124 124),(R (R (R Z4825 u63 63) u78 78) u127 127)⟩,⟨⟨Z456,(R (R (R Z7485 u46 46) u64 64) u128 128),Z456,Z456⟩,Z1729,(R u57 Z2917 57),(R (R Z5309 u63 63) u127 127)⟩,⟨(R u15 Z711 15),Z1977,Z3498,(R (R (R Z5795 u63 63) u107 107) u127 127)⟩,⟨(R Z1070 u86 86),Z2295,Z3829,(R Z6844 u46 46)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7191,(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z1495 u89 89) u125 125),(R u117 Z2751 117),(R Z4887 u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1827 4),(R (R Z3073 u59 59) u64 64),(R (R Z5414 u63 63) u127 127)⟩,⟨(R u15 Z759 15),Z2044,Z3596,(R (R Z5859 u63 63) u127 127)⟩,⟨Z1161,(R u47 Z2403 47),Z3873,(R (R Z6900 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6981 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1228 96),(R (R Z2504 u111 111) u128 128),(R (R (R Z4585 u63 63) u106 106) u127 127)⟩,⟨⟨(R u4 Z335 4),(R Z7303 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1551 u78 78) u86 86),(R u53 Z2807 53),(R Z5111 u86 86)⟩,⟨⟨(R u15 Z603 15),(R (R Z7822 u64 64) u128 128),(R u15 Z603 15),(R u15 Z603 15)⟩,(R u53 Z1891 53),Z3323,(R Z5684 u124 124)⟩,⟨(R u91 Z948 91),(R u57 Z2089 57),Z3726,Z6746⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z7066,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1331,Z2666,(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u68 Z377 68),Z7432,(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R u96 Z1654 96) u128 128),(R Z2885 u64 64),(R (R (R (R Z5186 u63 63) u86 86) u115 115) u127 127)⟩,⟨Z664,Z1952,Z3422,(R (R Z5752 u63 63) u127 127)⟩,⟨(R u68 Z1010 68),Z2250,Z3782,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7133 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u91 Z1422 91),(R u53 Z2724 53),(R (R (R Z4848 u63 63) u78 78) u127 127)⟩,⟨⟨Z464,(R (R Z7530 u64 64) u128 128),Z464,Z464⟩,(R Z1762 u106 106),(R (R u57 Z2929 57) u59 59),(R (R Z5339 u63 63) u127 127)⟩,⟨(R u47 (R u15 Z715 15) 47),(R u47 Z1995 47),Z3534,(R (R (R Z5816 u63 63) u107 107) u127 127)⟩,⟨Z1090,(R (R (R Z2344 u105 105) u111 111) u125 125),Z3837,(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨Z243,Z7196,Z243,Z243⟩,(R (R Z1499 u89 89) u125 125),(R u53 Z2756 53),(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1837 4),(R u57 (R u53 Z3110 53) 57),(R (R Z5531 u63 63) u127 127)⟩,⟨(R u96 Z803 96),Z2058,Z3633,(R (R (R Z5870 u63 63) u124 124) u127 127)⟩,⟨Z1169,(R u47 (R u15 Z2410 15) 47),Z3877,Z6910⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7015 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u57 Z1254 57),(R u57 (R u53 Z2524 53) 57),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u4 Z346 4),Z7343,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u96 Z1581 96),(R u53 Z2822 53),(R (R (R Z5137 u63 63) u86 86) u127 127)⟩,⟨⟨Z645,(R (R (R Z7839 u46 46) u64 64) u128 128),Z645,Z645⟩,(R u117 Z1909 117),Z3341,(R Z5695 u124 124)⟩,⟨(R u4 Z976 4),(R Z2158 u46 46),Z3737,Z6752⟩⟩,⟨⟨⟨(R u4 Z157 4),Z7077,(R u4 Z157 4),(R u4 Z157 4)⟩,(R (R Z1339 u89 89) u122 122),Z2677,(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z7443 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u96 Z1658 96) u128 128),Z2901,(R (R (R Z5192 u63 63) u86 86) u127 127)⟩,⟨(R Z676 u46 46),Z1963,Z3451,(R (R (R Z5773 u63 63) u106 106) u127 127)⟩,⟨Z1023,Z2256,Z3789,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7151 u64 64) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 Z1431 96),(R u53 Z2732 53),(R (R (R Z4858 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z490 u106 106),(R (R Z7587 u64 64) u128 128),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1787,(R u57 Z2950 57),(R (R (R Z5381 u63 63) u106 106) u127 127)⟩,⟨(R u15 Z719 15),(R Z2024 u111 111),Z3568,(R (R Z5834 u63 63) u127 127)⟩,⟨Z1100,Z2377,Z3858,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩⟩,⟨⟨⟨Z250,(R (R Z7237 u64 64) u128 128),Z250,Z250⟩,Z1507,(R u53 Z2760 53),(R (R (R (R Z4897 u63 63) u78 78) u115 115) u127 127)⟩,⟨⟨(R u68 Z574 68),(R (R Z7753 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1853 68),(R (R Z3179 u46 46) u64 64),(R Z5563 u124 124)⟩,⟨(R u1 Z823 1),Z2065,Z3675,Z6716⟩,⟨Z1179,Z2454,(R (R (R Z4045 u63 63) u78 78) u127 127),Z6917⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1296,Z2585,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u4 Z353 4),(R (R Z7369 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u96 Z1635 96),Z2859,(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127)⟩,⟨(R (R Z649 u78 78) u79 79),Z1924,Z3355,(R (R (R Z5706 u63 63) u124 124) u127 127)⟩,⟨(R u4 Z986 4),Z2191,Z3756,(R Z6760 u46 46)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z7091 u46 46),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u123 (R u91 Z1386 91) 123),Z2705,(R Z4795 u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R Z7460 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1689 65),(R Z2909 u128 128),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨(R u15 Z707 15),Z1972,Z3458,(R (R Z5783 u106 106) u124 124)⟩,⟨(R u53 Z1038 53),(R (R (R Z2289 u106 106) u107 107) u124 124),Z3809,(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z7172 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1472,(R u117 Z2740 117),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127)⟩,⟨⟨(R Z517 u27 27),(R (R Z7659 u64 64) u128 128),(R Z517 u27 27),(R Z517 u27 27)⟩,(R (R Z1817 u107 107) u115 115),(R u57 Z2954 57),Z5401⟩,⟨(R u47 (R u15 Z723 15) 47),(R Z2028 u111 111),Z3589,(R (R (R Z5846 u63 63) u115 115) u127 127)⟩,⟨Z1130,(R (R Z2397 u78 78) u106 106),Z3862,Z6889⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z7264 u64 64) u128 128),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,Z1517,(R u117 Z2780 117),(R (R (R Z4903 u63 63) u78 78) u127 127)⟩,⟨⟨(R u68 Z583 68),(R (R Z7768 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u68 Z1860 68),(R Z3183 u46 46),(R (R (R Z5580 u63 63) u115 115) u127 127)⟩,⟨Z864,Z2076,Z3692,(R Z6727 u46 46)⟩,⟨Z1186,(R (R Z2480 u46 46) u64 64),(R (R Z4309 u63 63) u127 127),(R (R Z6931 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6945 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1216 96),(R (R Z2501 u111 111) u128 128),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z332 u79 79),(R (R Z7292 u64 64) u128 128),(R Z332 u79 79),(R Z332 u79 79)⟩,(R u96 Z1530 96),(R u117 Z2787 117),(R Z5084 u86 86)⟩,⟨⟨(R u68 Z592 68),(R (R Z7802 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u53 Z1874 53),(R (R Z3208 u125 125) u128 128),(R (R Z5669 u106 106) u124 124)⟩,⟨(R Z915 u86 86),Z2081,Z3713,Z6737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7057,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1310,(R (R Z2611 u113 113) u122 122),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨(R u68 Z371 68),(R (R Z7397 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u96 Z1646 96),(R Z2881 u64 64),(R Z5176 u86 86)⟩,⟨Z658,(R Z1949 u46 46),Z3376,(R (R Z5737 u63 63) u127 127)⟩,⟨(R u68 Z1002 68),Z2242,Z3776,Z6774⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7119,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1415 u27 27) u32 32),(R Z2718 u124 124),(R Z4838 u78 78)⟩,⟨⟨Z459,(R (R Z7488 u64 64) u128 128),Z459,Z459⟩,Z1734,(R u57 Z2926 57),(R (R (R Z5311 u63 63) u124 124) u127 127)⟩,⟨(R u47 (R u15 Z712 15) 47),(R u47 Z1982 47),Z3527,(R (R (R Z5801 u63 63) u107 107) u127 127)⟩,⟨Z1079,(R Z2320 u46 46),Z3830,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7193,(R u65 Z219 65),(R u65 Z219 65)⟩,(R (R Z1496 u89 89) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z4888 u63 63) u78 78) u127 127)⟩,⟨⟨(R u4 Z554 4),Z7688,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1833 4),(R (R Z3074 u59 59) u64 64),(R (R (R Z5416 u63 63) u124 124) u127 127)⟩,⟨(R u15 Z760 15),Z2046,Z3613,(R (R (R Z5861 u63 63) u124 124) u127 127)⟩,⟨Z1163,(R u47 (R u15 Z2405 15) 47),Z3874,Z6902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6991 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1231 u86 86),(R (R Z2505 u111 111) u128 128),(R (R (R Z4586 u63 63) u106 106) u127 127)⟩,⟨⟨(R u4 Z339 4),(R (R Z7306 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1553,(R u53 Z2809 53),(R (R Z5112 u86 86) u124 124)⟩,⟨⟨Z609,(R (R Z7826 u64 64) u128 128),Z609,Z609⟩,(R u117 Z1900 117),Z3331,(R (R Z5686 u63 63) u127 127)⟩,⟨(R u91 Z954 91),(R u57 Z2095 57),Z3727,(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7067 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R Z1336 u89 89) u122 122),Z2667,(R (R Z4761 u78 78) u86 86)⟩,⟨⟨(R u68 Z378 68),(R (R Z7433 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R u96 Z1655 96) u128 128),Z2891,(R Z5188 u86 86)⟩,⟨Z666,Z1954,Z3424,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127)⟩,⟨(R u68 Z1012 68),Z2252,Z3783,Z6783⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7136 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u91 Z1423 91),(R u53 Z2725 53),(R (R Z4850 u78 78) u107 107)⟩,⟨⟨Z466,(R (R Z7538 u64 64) u128 128),Z466,Z466⟩,(R Z1763 u106 106),(R u57 Z2947 57),(R (R Z5362 u63 63) u127 127)⟩,⟨(R u15 Z716 15),Z2007,Z3550,(R (R Z5822 u63 63) u127 127)⟩,⟨Z1093,(R (R Z2345 u111 111) u125 125),Z3839,(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨Z244,Z7197,Z244,Z244⟩,Z1500,(R u53 Z2757 53),(R (R (R Z4893 u63 63) u78 78) u127 127)⟩,⟨⟨(R u4 Z563 4),(R Z7737 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1838 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5541 u63 63) u127 127)⟩,⟨(R u96 Z804 96),Z2059,Z3642,(R (R Z5871 u63 63) u127 127)⟩,⟨Z1172,(R u47 (R u15 Z2414 15) 47),Z3878,Z6912⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7021 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1288,Z2560,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R u4 Z347 4),(R (R Z7352 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u96 (R u91 Z1584 91) 96),(R u117 Z2835 117),(R Z5146 u86 86)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u117 Z1911 117),Z3351,(R (R Z5697 u63 63) u127 127)⟩,⟨(R u4 Z978 4),(R Z2159 u46 46),Z3738,Z6753⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7081 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u91 Z1373 91),Z2683,(R (R (R Z4783 u63 63) u78 78) u127 127)⟩,⟨⟨(R u1 Z392 1),Z7444,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1659,Z2904,(R (R Z5207 u63 63) u127 127)⟩,⟨(R Z677 u46 46),Z1964,Z3452,(R (R Z5776 u106 106) u124 124)⟩,⟨(R u53 Z1027 53),Z2264,Z3801,Z6796⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z7162 u64 64) u128 128),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1447,(R u53 Z2735 53),(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z7596 u64 64) u128 128),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1790,(R u57 Z2951 57),(R (R (R Z5389 u63 63) u107 107) u127 127)⟩,⟨(R u47 (R u15 Z720 15) 47),(R Z2025 u111 111),Z3583,(R (R (R Z5836 u63 63) u124 124) u127 127)⟩,⟨Z1101,Z2382,Z3859,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z7243,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1508,(R u53 Z2761 53),(R (R Z4898 u78 78) u124 124)⟩,⟨⟨(R u68 Z577 68),(R (R Z7758 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1854 68),(R Z3180 u64 64),(R (R Z5565 u63 63) u127 127)⟩,⟨(R u65 Z840 65),Z2066,Z3677,Z6719⟩,⟨Z1180,(R u47 Z2459 47),(R (R (R Z4046 u63 63) u78 78) u127 127),Z6920⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7044,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1299,Z2599,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u68 Z361 68),(R (R Z7387 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u96 Z1637 96),Z2865,(R (R Z5158 u86 86) u107 107)⟩,⟨Z653,Z1937,Z3357,(R (R Z5707 u63 63) u127 127)⟩,⟨(R u4 Z987 4),(R u47 Z2194 47),Z3759,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z7093,(R u68 Z164 68),(R u68 Z164 68)⟩,(R u123 (R u91 Z1387 91) 123),(R (R Z2713 u115 115) u124 124),(R (R (R Z4798 u63 63) u78 78) u127 127)⟩,⟨⟨Z440,(R (R Z7467 u64 64) u128 128),Z440,Z440⟩,(R u65 Z1692 65),(R Z2910 u128 128),(R (R Z5291 u63 63) u127 127)⟩,⟨(R u15 Z708 15),Z1973,Z3471,(R (R (R Z5785 u63 63) u106 106) u127 127)⟩,⟨(R u117 Z1064 117),(R (R Z2290 u106 106) u107 107),Z3823,Z6829⟩⟩,⟨⟨⟨(R u65 Z208 65),Z7173,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1476,(R u117 Z2741 117),(R (R Z4869 u78 78) u107 107)⟩,⟨⟨(R u91 Z522 91),(R (R Z7666 u64 64) u128 128),(R u91 Z522 91),(R u91 Z522 91)⟩,Z1818,(R u57 Z2955 57),(R (R Z5402 u63 63) u127 127)⟩,⟨(R u47 (R u15 Z724 15) 47),(R Z2029 u111 111),Z3593,(R (R Z5849 u63 63) u127 127)⟩,⟨Z1135,(R (R Z2399 u78 78) u106 106),Z3863,Z6892⟩⟩,⟨⟨⟨Z317,(R (R Z7277 u64 64) u128 128),Z317,Z317⟩,Z1518,(R u117 Z2781 117),(R (R (R Z5072 u63 63) u86 86) u127 127)⟩,⟨⟨(R u68 Z586 68),(R (R Z7786 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1862 68),Z3204,(R (R Z5583 u63 63) u127 127)⟩,⟨Z882,Z2077,Z3696,(R (R Z6730 u64 64) u128 128)⟩,⟨Z1198,Z2491,(R (R Z4310 u63 63) u127 127),Z6936⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15136 ok15136)
