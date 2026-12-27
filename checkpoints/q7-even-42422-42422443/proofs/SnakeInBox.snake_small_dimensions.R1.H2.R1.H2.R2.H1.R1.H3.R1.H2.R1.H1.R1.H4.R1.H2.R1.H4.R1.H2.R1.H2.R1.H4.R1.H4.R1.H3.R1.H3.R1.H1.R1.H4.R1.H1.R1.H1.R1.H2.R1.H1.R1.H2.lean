import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35794 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3309873) (lf 96768163708966) (lf 286727)) (node (lf 1400995) (lf 1080983766262743130) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 9298167931624653324364) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 6789095450437302304780) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3490145) (lf 999920076843630662) (lf 1812062219)) (node (lf 132503030849705) (lf 13690847308) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192781) (lf 8855446079352376918102) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501005) (lf 990888684574605326) (lf 8389501005) (lf 8389501005))) (node (node (lf 3556974613) (lf 12483338298) (lf 3556974613) (lf 3556974613)) (node (lf 104465551376534) (lf 139654620758136) (lf 104465551376534) (lf 104465551376534)) (node (lf 103972048106303450790821912) (lf 1022401787740766228) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1728691) (lf 990893083023835156) (lf 1728691) (lf 1728691))) (node (node (lf 15100813465) (lf 1035926879268028468) (lf 15100813465) (lf 15100813465)) (node (lf 12819325103) (lf 8855473082258443518004) (lf 12819325103) (lf 12819325103)) (node (lf 139653010940122) (lf 1022418282294476848) (lf 139653010940122) (lf 139653010940122)) (node (lf 9335178535360133824700) (lf 103364428267546) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3277119) (lf 107763951239216) (lf 1335435)) (node (lf 12685025421) (lf 1080990363332509798) (lf 12685025421) (lf 12685025421)) (node (lf 5302214723) (lf 1035945568885194830) (lf 5302214723) (lf 5302214723)) (node (lf 136904835915945) (lf 792710505600253964) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940491) (lf 3457387) (lf 14899970142) (lf 9731940491)) (node (lf 12550840499) (lf 15435874382) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 9371981937213971415130) (lf 14430134419) (lf 14430134419)) (node (lf 8523735143) (lf 108861181181966) (lf 8523735143) (lf 8523735143))) (node (node (lf 963853893275631750) (lf 14362001415) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 9371864819434403758126) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1022405086409916438) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 120956211822612) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773348921001831055364) (lf 981896877879017548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 104466222547104) (lf 1026922976333381690) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709958095064) (lf 16845881406) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 91270202834976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 188423) (lf 3440975) (lf 7969876248729490063420) (lf 188423)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386380) (lf 1135033558256894030) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007725) (lf 1044956069225103372) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3424633) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 125358687682646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 9372026978707803340900) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 6493947549655459119124) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 16107233392) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 9371954891426951331886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466033208) (lf 101165136543766) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15503515811) (lf 125353386082382) (lf 15503515811) (lf 15503515811)) (node (lf 55531042054213) (lf 9371927876426256826426) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 2056272) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293455) (lf 891800692518862880) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1384583) (lf 3178841) (lf 122058542137406) (lf 1384583)) (node (lf 131404458745999) (lf 131953475846196) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523139599) (lf 1117018059967332436) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958115) (lf 8559982882616152113166) (lf 1958115) (lf 1958115))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 136354475212896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176198) (lf 1022435872064864268) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 974931) (lf 8560009907512451268628) (lf 974931) (lf 974931))) (node (node (lf 2214813709) (lf 95666437783598) (lf 2214813709) (lf 2214813709)) (node (lf 16980091067) (lf 981883680853753908) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 15235022880) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089211) (lf 8560009910810986151962) (lf 2089211) (lf 2089211))) (node (node (lf 12416524455) (lf 136348368306260) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 1035940071326990412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 5903597691702104670220) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 96768029491236) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 990896382766727206) (lf 286739)) (node (lf 12550791339) (lf 1035951068658057312) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 9150611993433217990732) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 990876589812301836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3424613) (lf 127556637229126) (lf 11476770955)) (node (lf 1450153) (lf 123158993305676) (lf 1450153) (lf 1450153)) (node (lf 101553310987325458780586000) (lf 9371981935014948159574) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974509) (lf 101164599672846) (lf 1974509) (lf 1974509))) (node (node (lf 810731505810817156) (lf 13691297868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 8264952088618760306734) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 1022413882368851988) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 8191201126827155750932) (lf 8121131109) (lf 8121131109))) (node (node (lf 2617548835) (lf 1135006071070359604) (lf 2617548835) (lf 2617548835)) (node (lf 12819341489) (lf 9298239976024551850036) (lf 12819341489) (lf 12819341489)) (node (lf 53332690018385) (lf 15235153968) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 1044919782925271066) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597603) (lf 3227973) (lf 118759067680816) (lf 1597603)) (node (lf 15906152589) (lf 1135039056419192944) (lf 15906152589) (lf 15906152589)) (node (lf 13758980291) (lf 1080983764853276750) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 990895281510252556) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 17046683726) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 8855464099248444571744) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735087) (lf 9530114062) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1135002771931119662) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844702937114) (lf 124809334931478) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8523817079) (lf 999920073488187412) (lf 8523817079) (lf 8523817079))) (node (node (lf 12148088997) (lf 1035940073407561804) (lf 12148088997) (lf 12148088997)) (node (lf 4765294659) (lf 1144016568389845050) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844512) (lf 15235317828) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178761) (lf 990888685782564896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3260753) (lf 108864268189756) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 136351119769646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1135043453861691470) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 5682263785514463297550) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9298276032309361573990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312604388730732592) (lf 7969687075554907602964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563942553) (lf 16644104312) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 837768492375031860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 15234973722) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641107641) (lf 120956346040342) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 2751782949) (lf 138547391594574) (lf 2751782949) (lf 2751782949)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 14496325720) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 120957017128992) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3391835) (lf 8191246189211708604484) (lf 1384581)) (node (lf 8781505959783715651726) (lf 112162668904506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232104534087) (lf 1117019159478976596) (lf 52232104534087) (lf 52232104534087)) (node (lf 1859787) (lf 720654011073822734) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 131956697071716) (lf 12416606359) (lf 12416606359)) (node (lf 999917328870719638) (lf 15234859020) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 811059) (lf 990882087907393556) (lf 811059) (lf 811059))) (node (node (lf 4093861901) (lf 1080959577006932014) (lf 4093861901) (lf 4093861901)) (node (lf 16980091061) (lf 1144013269855010868) (lf 16980091061) (lf 16980091061)) (node (lf 52232909938767) (lf 1022420480512458788) (lf 52232909938767) (lf 52232909938767)) (node (lf 1711436586065756268) (lf 90170288537626) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15637749925) (lf 139646903238740) (lf 15637749925) (lf 15637749925)) (node (lf 963880284776317062) (lf 1144026463994495052) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1071984270166999238) (lf 5682263784414951669772) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3260709) (lf 103365099356196) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 118758396592166) (lf 1204357)) (node (lf 11879669925) (lf 1080989263820882020) (lf 11879669925) (lf 11879669925)) (node (lf 15638012101) (lf 9371981929517390020684) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 6936696424625011425292) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624270987) (lf 3359079) (lf 1802320) (lf 13624270987)) (node (lf 16174686353) (lf 136353133035596) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 8560145012202737745934) (lf 16980484301) (lf 16980484301))) (node (node (lf 98966248267908) (lf 638983) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 837765193840148526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 81370504888340) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566549) (lf 7969849205141493235732) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 11476967587) (lf 11476967587)) (node (lf 12819243169) (lf 7896125300132025040954) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401457315920) (lf 1022435875017654328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 999920073890840602) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3227975) (lf 103366441533496) (lf 172037)) (node (lf 1062946280492531852) (lf 1144052852743716988) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14698504331) (lf 1117015860944044110) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063176) (lf 104463000387596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593105863934074886) (lf 3359091) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 31339638579221) (lf 15301640276) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544182333624451366932) (lf 9371981940512506298464) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194287) (lf 8560289127390813863950) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 15033491552) (lf 5972893717) (lf 5972893717)) (node (lf 33539064422427) (lf 1144009971320127534) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350219) (lf 1022405086678351898) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800663) (lf 127553281785876) (lf 8523800663) (lf 8523800663))) (node (node (lf 8412526037914533249156) (lf 1135019265344110668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 1116994970223018042) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 1022439174492110918) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 101165807632416) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3391829) (lf 999920076172542012) (lf 204807)) (node (lf 105015240155303) (lf 112162266251316) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062970472097464516) (lf 1080983764853276756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1007659) (lf 7305577264003856629774) (lf 1007659) (lf 1007659))) (node (node (lf 5436219409) (lf 3416479) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 126458467762266) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1022399588180606988) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990128) (lf 84672327663636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6107389979) (lf 16912539772) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 918833285265195060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155916) (lf 1022418281220735008) (lf 123160135155916) (lf 123160135155916)) (node (lf 136905573990584) (lf 122055857782806) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288670245) (lf 117656670355540) (lf 3288670245) (lf 3288670245)) (node (lf 1026930679425286276) (lf 8855464078357723643962) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1802339) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 1044956070567280672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646737) (lf 3539291) (lf 1044942872669454404) (lf 1646737)) (node (lf 62125695688745) (lf 119859250413626) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 1144046255204073556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 90169483231246) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 11678031918) (lf 14161191059) (lf 14161191059)) (node (lf 12819259559) (lf 131956831289446) (lf 12819259559) (lf 12819259559)) (node (lf 48934106603545) (lf 1022413881966198798) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007267) (lf 7010510426915794632724) (lf 2007267) (lf 2007267))) (node (node (lf 4093812749) (lf 837768495663366196) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705583) (lf 9371927873127721943092) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913153249393756520526) (lf 15235055652) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 14020088513050675347516) (lf 96767358402586) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8560118009301034123428) (lf 1035945570965700694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575395639430) (lf 1135019264605585484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071983720075411622) (lf 6936642381429482881036) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227943) (lf 108862657576996) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 101166881374256) (lf 1204359)) (node (lf 12684976269) (lf 1117018059967332359) (lf 12684976269) (lf 12684976269)) (node (lf 5302231115) (lf 138546787287118) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 8191075021639542636556) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3309929) (lf 1044956074325377112) (lf 1155085)) (node (lf 3959857203) (lf 14362001486) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 9150612001129799385178) (lf 5704933395) (lf 5704933395)) (node (lf 7584211047) (lf 8191237152325639897102) (lf 7584211047) (lf 7584211047))) (node (node (lf 1252047977019793414) (lf 688135) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16711622837) (lf 918829986730311726) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570648) (lf 1022439171136667668) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852433461) (lf 990899680093700116) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 1144016568860000314) (lf 1351717) (lf 1351717)) (node (lf 12416589985) (lf 9298077849736501100602) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212121) (lf 1044959920737026108) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204511576254) (lf 127553684439066) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1220741) (lf 3440973) (lf 14765457464) (lf 1220741)) (node (lf 1433647) (lf 11677581358) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1117018059967332430) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 120955674951692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95667176464518) (lf 3506547) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339638464533) (lf 16912449620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 6789077440436839301140) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10268893333) (lf 15436128358) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 9371927869829187059758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1022420479841370138) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440164409) (lf 87970996813846) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 11745435815) (lf 9060384846) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 8412679170193105797178) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 15235514448) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8560136014899087638560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3359063) (lf 108864402407486) (lf 598057)) (node (lf 131403519221903) (lf 119858847760436) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1135030259721961556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 6936804533563976614036) (lf 139652607492186) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022418279878557708) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 720657309608706068) (lf 958563) (lf 958563))) (node (node (lf 119859250946186) (lf 17046757502) (lf 119859250946186) (lf 119859250946186)) (node (lf 8389107771) (lf 9371864822732938641460) (lf 8389107771) (lf 8389107771)) (node (lf 138553499295948) (lf 1022435873407041568) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040507) (lf 720660608143589402) (lf 1040507) (lf 1040507))) (node (node (lf 7046832169) (lf 126452763508820) (lf 7046832169) (lf 7046832169)) (node (lf 47834058006599) (lf 9372026955618059157562) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 15235530846) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 747687703466000420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793767374980) (lf 3375457) (lf 127556503011396) (lf 7379454317793767374980)) (node (lf 1369155862660448272) (lf 131953878499386) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434573) (lf 8855419057754612645974) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533805) (lf 8560036925811680657422) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128038) (lf 136355548954736) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287332377) (lf 1022439170734014478) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056403) (lf 8191147083631627206676) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 963869285229969460) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8486529193584326639668) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 1022425978204897318) (lf 140202833862871) (lf 140202833862871)) (node (lf 1139548161054703836) (lf 846761397710192666) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959775267) (lf 1117010363385823237) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 9150566957436944203852) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 8191020978444014092300) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457327) (lf 6789194543922755797030) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155659) (lf 3375413) (lf 8560118003799113007142) (lf 155659)) (node (lf 1532075) (lf 1144034161046044762) (lf 1532075) (lf 1532075)) (node (lf 5973352521) (lf 9371954907919625748556) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227529) (lf 6936669403027247153164) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885902347) (lf 3514795) (lf 14765572166) (lf 2885902347)) (node (lf 11879702673) (lf 13690896460) (lf 11879702673) (lf 11879702673)) (node (lf 62127843418129) (lf 9371954913417183887446) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 8560081961807954444302) (lf 16175177957) (lf 16175177957))) (node (node (lf 5704458261) (lf 12482723847) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 1022405086275698708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1126034062429536434) (lf 101165002326036) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 15100813457) (lf 1080962875541815348) (lf 15100813457) (lf 15100813457)) (node (lf 17114325179) (lf 9150620987438333214772) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940118) (lf 124806381568048) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089087) (lf 104463939911706) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3350935) (lf 108863462883376) (lf 1597579)) (node (lf 15906349233) (lf 1080990363466727526) (lf 15906349233) (lf 15906349233)) (node (lf 6107553867) (lf 1080981565829988430) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 96766418878476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112709673787531) (lf 3506539) (lf 15571058792) (lf 112709673787531)) (node (lf 1532083) (lf 16107044942) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 9298239996915272777818) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 120955809169422) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 963865983540903982) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 1022418280549646358) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980549813) (lf 9932767252) (lf 16980549813) (lf 16980549813))) (node (node (lf 10773348927599102173188) (lf 1008918475643289676) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 104465954111648) (lf 1080966172667134010) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714764448) (lf 124807723745348) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3416479) (lf 6789194540624220913696) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3457359) (lf 990899682778054716) (lf 319495)) (node (lf 34637904994319) (lf 125356003328046) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124496039062568972) (lf 1144040757645852750) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 14765096972) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3449251) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 126458199326806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 9298276031209849946212) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 6789095454835348815892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 16643981317) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 8855464071760653877294) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 124809334964250) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496542763149099064) (lf 103364159832086) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15503581351) (lf 126452763508814) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 8412724206189379584058) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132901) (lf 124809335472216) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326223) (lf 7969885240535582031904) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646727) (lf 3227993) (lf 127556100358206) (lf 1646727)) (node (lf 7010555477762724118670) (lf 136351522422836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784583) (lf 1135032458745249876) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 84671925010446) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 138553498501216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962176150) (lf 124809334849548) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 974899) (lf 87970862596116) (lf 974899) (lf 974899))) (node (node (lf 4093911067) (lf 981880385204600878) (lf 4093911067) (lf 4093911067)) (node (lf 12685107381) (lf 1026919677798547508) (lf 12685107381) (lf 12685107381)) (node (lf 53332690001999) (lf 1022408385884373028) (lf 53332690001999) (lf 53332690001999)) (node (lf 2056411) (lf 87971265249306) (lf 2056411) (lf 2056411))) (node (node (lf 15637749927) (lf 136347495596039) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 1080976068271784012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 639588118269378572) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 8191183121224739258404) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3211577) (lf 104464745218086) (lf 548899)) (node (lf 11745452171) (lf 1144037459580928096) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 8855473095452583051340) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 8191048000041778364428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 3457381) (lf 120960775290960) (lf 13624254603)) (node (lf 16174686377) (lf 125358016593996) (lf 16174686377) (lf 16174686377)) (node (lf 101553901283135817486237712) (lf 9372026971011221946454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484325) (lf 8560136005003482988558) (lf 16980484325) (lf 16980484325))) (node (node (lf 83572884127876) (lf 13691314252) (lf 83572884127876) (lf 83572884127876)) (node (lf 1405189058262892568) (lf 8412526041208705155118) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 123709622509721) (lf 1022418280415428628) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131093) (lf 8560136008302017871892) (lf 8121131093) (lf 8121131093))) (node (node (lf 2885984291) (lf 1144013270325116980) (lf 2885984291) (lf 2885984291)) (node (lf 12819341473) (lf 9372026952319524274228) (lf 12819341473) (lf 12819341473)) (node (lf 53332690018337) (lf 16845766704) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 10335420442) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 14765391920) (lf 7158066364012550996100)) (node (lf 15906349197) (lf 1144046255673950320) (lf 15906349197) (lf 15906349197)) (node (lf 14698520779) (lf 1117012562409111630) (lf 14698520779) (lf 14698520779)) (node (lf 136904835899561) (lf 8191201122429109239820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863553039) (lf 3441009) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824083) (lf 14362001492) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 9298185957018279116896) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449731119) (lf 118756785979406) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 14630838362) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1026916379263664174) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022439171270885398) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121147495) (lf 1044956069761974292) (lf 8121147495) (lf 8121147495))) (node (node (lf 15369314469) (lf 1080976069681348684) (lf 15369314469) (lf 15369314469)) (node (lf 5033746499) (lf 963872580610719802) (lf 5033746499) (lf 5033746499)) (node (lf 827491) (lf 124807857963078) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 96767761055776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3293521) (lf 12617121852) (lf 1368199)) (node (lf 91277957880799342247591950) (lf 138550143057966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 1144052852273938510) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 5903624714399380570126) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 9372063008604333998182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507124990184) (lf 990876590349172756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14564139161) (lf 16912449541) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 8264979113515059462196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1022407286104293408) (lf 139103053766861) (lf 139103053766861)) (node (lf 136904835801273) (lf 10066984982) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288670247) (lf 139646903238734) (lf 3288670247) (lf 3288670247)) (node (lf 125907840344261) (lf 9298167921729048674362) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 15235481688) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 10738073632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646725) (lf 3440987) (lf 108864805060676) (lf 1646725)) (node (lf 8781505959783715618958) (lf 12482887738) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 1135033558256894036) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 87970459942926) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 1089543) (lf 10134659219) (lf 10134659219)) (node (lf 12819308711) (lf 136354743648356) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1022398488803180558) (lf 1777753) (lf 1777753)) (node (lf 679987) (lf 8191093040436098662420) (lf 679987) (lf 679987))) (node (node (lf 2214764557) (lf 1116988374025961518) (lf 2214764557) (lf 2214764557)) (node (lf 2072765) (lf 8265105214304626065460) (lf 2072765) (lf 2072765)) (node (lf 69825364451415) (lf 90166597910564) (lf 69825364451415) (lf 69825364451415)) (node (lf 14020088513050675347516) (lf 91269800181786) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416589993) (lf 981902375437156438) (lf 12416589993) (lf 12416589993)) (node (lf 1035937878814244998) (lf 981896874993287244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071984270166999206) (lf 5903624713299868942348) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3309861) (lf 990899681167441956) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3326265) (lf 14765309990) (lf 1335429)) (node (lf 12685025451) (lf 1080989262411497479) (lf 12685025451) (lf 12685025451)) (node (lf 15638143177) (lf 9150666036628746534988) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404901) (lf 720652911562194956) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 3408231) (lf 1044957166320730192) (lf 11476885643)) (node (lf 16174686377) (lf 138552156323916) (lf 16174686377) (lf 16174686377)) (node (lf 5839167571) (lf 9371954915616207143002) (lf 5839167571) (lf 5839167571)) (node (lf 2072813) (lf 104463134605326) (lf 2072813) (lf 2072813))) (node (node (lf 1237015) (lf 1105998) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 8412553062806469427246) (lf 1515701) (lf 1515701)) (node (lf 136904298930329) (lf 124804502519828) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389566517) (lf 104463537258516) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013838499) (lf 1080966174076698682) (lf 12013838499) (lf 12013838499)) (node (lf 12685090993) (lf 8043699252721969889338) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401457315872) (lf 1044959920468590648) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 140203773386943) (lf 1044956070164627482) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 303109) (lf 3260743) (lf 107764488110136) (lf 303109)) (node (lf 1062952877965000844) (lf 98967723868206) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1679437) (lf 1144037459110920270) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 8560172032700990390284) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96216999387275) (lf 3391859) (lf 96216999387275) (lf 96216999387275)) (node (lf 29140480991253) (lf 15435874388) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 9298240000213807661152) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114718439) (lf 122055320911886) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 15301910628) (lf 3825475609) (lf 3825475609)) (node (lf 34638576115755) (lf 8265105211006091182126) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350171) (lf 1022407285701640218) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 84672461881366) (lf 7986798679) (lf 7986798679))) (node (node (lf 1368103) (lf 1144026464464650316) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 1135009369000935482) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1044959921408114758) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 846764696245076000) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3424597) (lf 14765490236) (lf 335879)) (node (lf 97318524477583) (lf 12080234548) (lf 97318524477583) (lf 97318524477583)) (node (lf 990904631520952460) (lf 1117012562409111636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 614443) (lf 990873291411587086) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3441021) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 131956025983066) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022401787203895308) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124957360) (lf 6493974571253223391252) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 102264984453258) (lf 17046683653) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 918833285667848244) (lf 1548349) (lf 1548349)) (node (lf 138553499295962) (lf 1022420480244023328) (lf 138553499295962) (lf 138553499295962)) (node (lf 1121530463204868280) (lf 127553416003606) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3825541157) (lf 119855693643860) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878448541828) (lf 9298185936127558189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 1859804) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293463) (lf 14765260832) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384601) (lf 3277151) (lf 13153992772) (lf 1384601)) (node (lf 62125695688721) (lf 123157785346106) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929432590) (lf 1135043453861691476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023323630321834) (lf 6936723447322287325198) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 11677319175) (lf 10403111059) (lf 10403111059)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (node (lf 66526963769431) (lf 78071970005006) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007251) (lf 91269397528596) (lf 2007251) (lf 2007251))) (node (node (lf 1279055281669750804) (lf 918833288956182580) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 174830805049390) (lf 8855446060660679245876) (lf 174830805049390) (lf 174830805049390)) (node (lf 12913288357932669026390) (lf 1022413883576811558) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1711436585663037500) (lf 6936804518712649908250) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1144026463994544204) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 666609716033650700) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 999889283538616356) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 103365904662576) (lf 1335431)) (node (lf 12685025445) (lf 1135032459349426276) (lf 12685025445) (lf 12685025445)) (node (lf 5167996995) (lf 139646433132622) (lf 5167996995) (lf 5167996995)) (node (lf 132506789404873) (lf 8560009903114404757516) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167489035) (lf 3342697) (lf 14765719640) (lf 5167489035)) (node (lf 3959840803) (lf 14630469710) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 8560172033800502018062) (lf 8523751535) (lf 8523751535))) (node (node (lf 118207768879251) (lf 1106004) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515689) (lf 8265060175009817395246) (lf 1515689) (lf 1515689)) (node (lf 1117012018962432152) (lf 1044959918052671508) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16980582645) (lf 8560172037099036901396) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894275619) (lf 112159112151116) (lf 55528894275619) (lf 55528894275619)) (node (lf 855787295642878112) (lf 9371864826031473524794) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025212065) (lf 15235252284) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555359906676926) (lf 6493992592248802672672) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1351813) (lf 3457357) (lf 122058139484216) (lf 1351813)) (node (lf 26941189349415) (lf 11677630510) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124497688531386436) (lf 1144039658134208590) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 9395896332) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95667109314694) (lf 3252619) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538661720085) (lf 17046683732) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721043) (lf 9298194966416557129828) (lf 52232775721043) (lf 52232775721043)) (node (lf 1974385) (lf 7969669061156398088212) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 15435874311) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 8412724199592309817390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 1130506870898262042) (lf 122610245001371) (lf 122610245001371)) (node (lf 66527500640313) (lf 8191093041535610290198) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15503532199) (lf 119855693643854) (lf 15503532199) (lf 15503532199)) (node (lf 55530505150531) (lf 8412697184591615311930) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 124809468690512) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 103364830920736) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 12751339582) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 123157382692916) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 1144037459110920276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056429) (lf 7305586271203111387150) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 125359358771296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 1022420478901846028) (lf 122609976631447) (lf 122609976631447)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 981886983751221386) (lf 810743599364210734) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8389107765) (lf 1008905279020580916) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 124809335013408) (lf 1826911) (lf 1826911)) (node (lf 1007707) (lf 7969714100451206758426) (lf 1007707) (lf 1007707))) (node (node (lf 7046897705) (lf 126452897726548) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 9372062984415078187066) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 16846143582) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522845) (lf 91270471270436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006739467) (lf 3408225) (lf 120959567265862) (lf 1006739467)) (node (lf 1450159) (lf 136351925076026) (lf 1450159) (lf 1450159)) (node (lf 62127843434569) (lf 9150566962934502342742) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194637) (lf 91268994875406) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 104465954128022) (lf 138554572243056) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526426865737) (lf 1044959917650018318) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056371) (lf 96766955749396) (lf 2056371) (lf 2056371))) (node (node (lf 6509830169) (lf 981883683739484212) (lf 6509830169) (lf 6509830169)) (node (lf 1564847) (lf 8855464075059188760628) (lf 1564847) (lf 1564847)) (node (lf 140202699612375) (lf 91266109538342) (lf 140202699612375) (lf 140202699612375)) (node (lf 1139548161054703804) (lf 990895282449776666) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3959775243) (lf 1117010364392734806) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 8412724216084984234060) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 8559955859918876213260) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178801) (lf 6936768496512700645414) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286731) (lf 3424565) (lf 101166210285606) (lf 286731)) (node (lf 1400971) (lf 1144034161180262490) (lf 1400971) (lf 1400971)) (node (lf 7047094345) (lf 8486529206778466173004) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 693631313797922828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9597722763) (lf 3375461) (lf 8560289158177139441734) (lf 9597722763)) (node (lf 16174686383) (lf 117661435084876) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980517101) (lf 96766553096206) (lf 16980517101) (lf 16980517101))) (node (node (lf 5704687637) (lf 12483354682) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 6862999539014284247086) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 1022407285298987028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007157) (lf 846758099175309332) (lf 2007157) (lf 2007157))) (node (node (lf 123156108083344) (lf 1116991672560844852) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551866543) (lf 9298194940028278063156) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943790294) (lf 124809335144496) (lf 139652943790294) (lf 139652943790294)) (node (lf 69826975096895) (lf 8560181047596826542106) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1335443) (lf 3547567) (lf 120958090870832) (lf 1335443)) (node (lf 15906250893) (lf 1117019160351539302) (lf 15906250893) (lf 15906250893)) (node (lf 5302214667) (lf 1135024762163740750) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388489) (lf 6936804511016068513804) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472331) (lf 3285391) (lf 127558247841886) (lf 13758472331)) (node (lf 1466531) (lf 16643981390) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 9372026973210245202010) (lf 14698569875) (lf 14698569875)) (node (lf 7449927727) (lf 999877188910710798) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 14630469637) (lf 1677910037) (lf 1677910037)) (node (lf 16711622837) (lf 1080959575597367342) (lf 16711622837) (lf 16711622837)) (node (lf 12765696389844703002698) (lf 1022425977131155478) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443547829) (lf 8560262109091584475156) (lf 16443547829) (lf 16443547829))) (node (node (lf 15369281699) (lf 1026932874152804428) (lf 15369281699) (lf 15369281699)) (node (lf 103366442483872) (lf 1116994970222968890) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709958095008) (lf 1044959921273897028) (lf 123709958095008) (lf 123709958095008)) (node (lf 3514795) (lf 6936768493214165762080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3178833) (lf 8560172059089269456956) (lf 581639)) (node (lf 25841409253391) (lf 126455514972206) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531337228) (lf 1135039055815114830) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 122055186694156) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3473785) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 131955757547606) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510795824) (lf 6936669407425293664276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877013) (lf 16644087928) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 9298185929530488422446) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 1022439171539320858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 7305793441184017317910) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8486285992611741450374) (lf 131950321729614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 8486511182484352008250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 1022439175700070488) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 108862389141536) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187973) (lf 3277145) (lf 891820483728162884) (lf 1187973)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1144039658134208596) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 6493974567954688507918) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 12819308723) (lf 139653010145376) (lf 12819308723) (lf 12819308723)) (node (lf 972895731106496662) (lf 1022439170599796748) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007667) (lf 6789140490831622602772) (lf 1007667) (lf 1007667))) (node (node (lf 1812111373) (lf 1026916381478387758) (lf 1812111373) (lf 1812111373)) (node (lf 16980091067) (lf 1116991671688134708) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 1022413883442593828) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056379) (lf 6789140494130157486106) (lf 2056379) (lf 2056379))) (node (node (lf 11879653541) (lf 138547391594580) (lf 11879653541) (lf 11879653541)) (node (lf 127008023060679) (lf 1117004865827618892) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 990869992742436876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 8560118002699601379364) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 8560172046994641551398) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 1144037459715145824) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 9150621000632472748108) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 84671790792716) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3506533) (lf 14496235600) (lf 10403045515)) (node (lf 1450129) (lf 126457528238156) (lf 1450129) (lf 1450129)) (node (lf 101553901350691461298454544) (lf 9372081014206750490710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676941) (lf 103363622961166) (lf 15906676941) (lf 15906676941))) (node (node (lf 810731505810817156) (lf 638981) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 9297969756748374245422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1022420479438716948) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131061) (lf 103364025614356) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422855203) (lf 918836587491065914) (lf 3422855203) (lf 3422855203)) (node (lf 12819308721) (lf 9372062981116543303732) (lf 12819308721) (lf 12819308721)) (node (lf 53332689952801) (lf 1022420481854636088) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902398014) (lf 8191327230915257237530) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3162439) (lf 122057602613296) (lf 1089541)) (node (lf 846773498378748044) (lf 1135043454465704056) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 13758980235) (lf 1135026961187029070) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803273) (lf 8560136003903971360780) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 14630469716) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8855473106447699329120) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 999920073085534222) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 15033475168) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399027) (lf 1080959575597416494) (lf 34638710399027) (lf 34638710399027)) (node (lf 104576584825607806998102042) (lf 1044959918186889238) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 14765162516) (lf 8121147479) (lf 8121147479))) (node (node (lf 125906229469349) (lf 1117004866700378188) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1026922976333430842) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 7969822190140798730272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3342673) (lf 990910677894496316) (lf 1630343)) (node (lf 91277957943849737030778894) (lf 139649654702126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1026938369496236116) (lf 130305886822541) (lf 130305886822541)) (node (lf 811083) (lf 6124985643284297842702) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 134702859493557) (lf 123159932829786) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038389123694614) (lf 9372081023002843512934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587504) (lf 8191048004439824875540) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8855274923874838855732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218701) (lf 1022408385615937568) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905574121688) (lf 118757322850326) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3825541159) (lf 139646433083399) (lf 3825541159) (lf 3825541159)) (node (lf 918844288368394372) (lf 9371954898024021098554) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 124809469722718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 118757993938976) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253521) (lf 3473755) (lf 120959433048132) (lf 1253521)) (node (lf 8781505959233624260750) (lf 12482936890) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1144040757645852756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056395) (lf 8191093037137563779086) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 138547391594503) (lf 10403094675) (lf 10403094675)) (node (lf 12819308695) (lf 138553766936676) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348821) (lf 1022405085873045518) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 8560027921910960783380) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093911061) (lf 1135002772535476270) (lf 4093911061) (lf 4093911061)) (node (lf 16980091061) (lf 9150548929844295155764) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 124809335046180) (lf 69825364451407) (lf 69825364451407)) (node (lf 1711436586065756220) (lf 6936768489915630878746) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15637815465) (lf 1008923973335646294) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1080976068271833164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 6051198665889813790732) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 127554489745446) (lf 1597573)) (node (lf 11879669901) (lf 1080989263955099748) (lf 11879669901) (lf 11879669901)) (node (lf 1044953874296258756) (lf 9372026965513663807564) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835916005) (lf 7969714092754625363980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 3424615) (lf 14898937936) (lf 13624369291)) (node (lf 16174686353) (lf 139651667968076) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 1941709) (lf 7305793436785970806798) (lf 1941709) (lf 1941709))) (node (node (lf 1252013892092182534) (lf 688133) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416622761) (lf 8855274920576303972398) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570696) (lf 1022435872601735188) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564565) (lf 7305793440084505690132) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476983971) (lf 1116994971095728186) (lf 11476983971) (lf 11476983971)) (node (lf 12685090977) (lf 8265060181606887161914) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401457250336) (lf 15235219512) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 140204511707358) (lf 14765211674) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 565253) (lf 3342663) (lf 12348686392) (lf 565253)) (node (lf 1062952877562298508) (lf 102266258800686) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535388921869) (lf 1035953265466703950) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 107761535320076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3424627) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 16107044948) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308434414017740820) (lf 9372026976508780085344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040911023) (lf 127552879132686) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 15301927012) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 8412697177994545545262) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 1022413882771505178) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 6789122477532624715798) (lf 2039929) (lf 2039929))) (node (node (lf 56628003282983) (lf 1144026464598868044) (lf 56628003282983) (lf 56628003282983)) (node (lf 14161600707) (lf 1144016568389894202) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 15235334214) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 990895282852429856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3473749) (lf 122058407919676) (lf 598021)) (node (lf 131403519221927) (lf 12080283700) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062962225558880396) (lf 1080987063388209236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 109412288176133264657432618) (lf 8559955861018387841038) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3473789) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 1022405085738827788) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506990739632) (lf 6789122476433113088020) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 119857170497674) (lf 17046741118) (lf 119857170497674) (lf 119857170497674)) (node (lf 4094124085) (lf 8043699249423435006004) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266232520908) (lf 1022425977802244128) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136904768684216) (lf 6493974574551758274586) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 7046766629) (lf 123154362794068) (lf 7046766629) (lf 7046766629)) (node (lf 1026932878649892996) (lf 9371972912422530613306) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 2056412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326231) (lf 122056528871456) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646745) (lf 3293535) (lf 118760409858116) (lf 1646745)) (node (lf 1369121227842846736) (lf 125356808634426) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 100949364644899552838074382) (lf 1144050653250650196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 747675608838094862) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 11678048302) (lf 12013723795) (lf 12013723795)) (node (lf 12013854871) (lf 138553901154406) (lf 12013854871) (lf 12013854871)) (node (lf 53332287332425) (lf 124804099866638) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007219) (lf 6936768486617095995412) (lf 2007219) (lf 2007219))) (node (node (lf 1279055281267048460) (lf 98964972666932) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1564859) (lf 9298167918430513791028) (lf 1564859) (lf 1564859)) (node (lf 123710025195735) (lf 1022418281623388198) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664395965) (lf 990893083426488346) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154468899) (lf 1080981567239487574) (lf 3154468899) (lf 3154468899)) (node (lf 4899528773) (lf 8043744298613848326220) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 7969660049559096819724) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 14765293604) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 990896383437815856) (lf 1597575)) (node (lf 11879620749) (lf 1144039658604183652) (lf 11879620749) (lf 11879620749)) (node (lf 6107537483) (lf 1008923970718318670) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404841) (lf 87970325725196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167521805) (lf 3359083) (lf 122060286967896) (lf 5167521805)) (node (lf 3959840787) (lf 15033172046) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 9150621008329054142554) (lf 14698602707) (lf 14698602707)) (node (lf 7584211023) (lf 107761669537806) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429659287) (lf 14362001413) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 8412634127599762243630) (lf 1515673) (lf 1515673)) (node (lf 9150593986187843141784) (lf 9932922900) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 112159112200268) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466222612656) (lf 963872580610670650) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025179297) (lf 16845865020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 6789140497428692369440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3490125) (lf 990896384243122236) (lf 1613957)) (node (lf 26941189349391) (lf 117659421818926) (lf 26941189349391) (lf 26941189349391)) (node (lf 12248998395249496195084) (lf 1080990361923141710) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909421) (lf 118756651761676) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 119861129461846) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 9371981942711529554020) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129722695761) (lf 82473304375316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416393367) (lf 15436144742) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 8855446057362144362542) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 1022425977399590938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164312) (lf 90170020102166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11745419427) (lf 123154228576334) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021443) (lf 8855419042361449857082) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280644) (lf 127558583386192) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 104464342564896) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187975) (lf 3424599) (lf 118760007204926) (lf 1187975)) (node (lf 131404458746023) (lf 125356405981236) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 1035953265466703956) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941707) (lf 82472901722126) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 126458870415456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 990879888884105236) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 837765197128482862) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 1144013269854961716) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 1022439171941974048) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007675) (lf 990879889286758426) (lf 1007675) (lf 1007675))) (node (node (lf 11342766245) (lf 131950321729620) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 9372080998813587701818) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 15571116136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 6789194542823244169252) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2885787659) (lf 3440993) (lf 1044943972181082182) (lf 2885787659)) (node (lf 16174686383) (lf 138550948364346) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 8412724221582542372950) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501029) (lf 6936768483318561112078) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167016493206) (lf 139654083887216) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426865689) (lf 15234875406) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 6936804515414115024916) (lf 1859795) (lf 1859795))) (node (node (lf 6509830161) (lf 1026919680013271092) (lf 6509830161) (lf 6509830161)) (node (lf 2089151) (lf 9150611980239078457396) (lf 2089151) (lf 2089151)) (node (lf 123160269373654) (lf 1044959919260631078) (lf 123160269373654) (lf 123160269373654)) (node (lf 1139548161054572732) (lf 8191201130125690634266) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10994520702000933650442) (lf 1008926172224684122) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436416069) (lf 8855446073854818779212) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 81373255860236) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244337) (lf 990888686185218086) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 548875) (lf 3522869) (lf 103365233573926) (lf 548875)) (node (lf 11745452195) (lf 1026943869403299936) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 8855464088253328293964) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 7969687071156861091852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403029131) (lf 3391845) (lf 122059079008326) (lf 10403029131)) (node (lf 132503030849681) (lf 119860458373196) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192721) (lf 9298194958719975735382) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 8560117990604973473806) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840614172431630340) (lf 13690830853) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 810743596075876398) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709622509769) (lf 1022408384810631188) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389599349) (lf 990895282047123476) (lf 8389599349) (lf 8389599349))) (node (node (lf 1335331) (lf 1116991671687872519) (lf 1335331) (lf 1335331)) (node (lf 12819341497) (lf 9150666023434607001652) (lf 12819341497) (lf 12819341497)) (node (lf 1843297) (lf 1044959919931719728) (lf 1843297) (lf 1843297)) (node (lf 69826438225983) (lf 120956614475802) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3195205) (lf 11811815472) (lf 1597587)) (node (lf 12684927117) (lf 1144040758115811430) (lf 12684927117) (lf 12684927117)) (node (lf 6107521091) (lf 1035947767908483150) (lf 6107521091) (lf 6107521091)) (node (lf 132506789388457) (lf 101164465455116) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758505101) (lf 3375473) (lf 13758505101) (lf 13758505101)) (node (lf 1466515) (lf 16912449614) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 8486529217773582450784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735119) (lf 1044913185855504398) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 1116988373153202222) (lf 16711622825) (lf 16711622825)) (node (lf 12765696389844703002650) (lf 1022435872735952918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1135043461982748852) (lf 118757188632596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125906229436579) (lf 1026932874287022156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 1135009369000886330) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 1044942873944719428) (lf 123709958062240) (lf 123709958062240)) (node (lf 3383707) (lf 792721500716531744) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3244369) (lf 107764756545596) (lf 1171591)) (node (lf 34637770711055) (lf 131953073193006) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1144046255204073550) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 127552744914956) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3506553) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740181) (lf 136353804124246) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9298240003512342544486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488242360368) (lf 693635711844433940) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416458905) (lf 16643981319) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 9371972905825460846638) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890977997) (lf 1044959918455324698) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238713) (lf 108861718052886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1384489) (lf 131950455947342) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 1044959922616074328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 972865486348484640) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253509) (lf 3359067) (lf 7969885260326791331908) (lf 1253509)) (node (lf 8781442908838841073806) (lf 139650057355316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232238784527) (lf 1080990361923141716) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958059) (lf 7305631307199385174030) (lf 1958059) (lf 1958059))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 12416606375) (lf 126459138850916) (lf 12416606375) (lf 12416606375)) (node (lf 999917878962077846) (lf 1044959917515800588) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 811091) (lf 7231862348601457147924) (lf 811091) (lf 811091))) (node (node (lf 4093861909) (lf 1035923580733145134) (lf 4093861909) (lf 4093861909)) (node (lf 1548469) (lf 1135006070466052148) (lf 1548469) (lf 1548469)) (node (lf 69825498701903) (lf 1022418281489170468) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072701) (lf 8191093043734633545754) (lf 2072701) (lf 2072701))) (node (node (lf 12416524453) (lf 138547525812308) (lf 12416524453) (lf 12416524453)) (node (lf 127008023044291) (lf 1135019264605536332) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 78074720927756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 11140726822) (lf 1138821)) (node (lf 12550758539) (lf 1035953267681312868) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 9298194953222417596492) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 6493974566855176880140) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3539301) (lf 122060555403344) (lf 11476787339)) (node (lf 1974449) (lf 131955086458956) (lf 1974449) (lf 1974449)) (node (lf 101553901350691461164236816) (lf 8855446081551400173658) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941733) (lf 990896381156114446) (lf 1941733) (lf 1941733))) (node (node (lf 98966046916740) (lf 1089614) (lf 98966046916740) (lf 98966046916740)) (node (lf 1405189058262794264) (lf 837765193437495342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043033) (lf 1022425976996937748) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566565) (lf 7231979442191768993812) (lf 8389566565) (lf 8389566565))) (node (node (lf 11208532131) (lf 102263507550266) (lf 11208532131) (lf 11208532131)) (node (lf 12819308705) (lf 9372080995515052818484) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 101161714188344) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544365527102) (lf 118757591285786) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3211591) (lf 127555160834096) (lf 106501)) (node (lf 1062952877965000868) (lf 1144050653720461432) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698504387) (lf 1026943867054456910) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803241) (lf 103363488743436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961593089371192508422) (lf 3482023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579237) (lf 15033172052) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623812) (lf 9150621011627589025888) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114734831) (lf 14765113358) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 15033171975) (lf 3825410069) (lf 3825410069)) (node (lf 33539064487963) (lf 1135002771931168814) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610379350227) (lf 15234940950) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800679) (lf 122055723565076) (lf 8523800679) (lf 8523800679))) (node (node (lf 15369412773) (lf 1135019265209892940) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1080966172667183162) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 124809335324742) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 990893083829141536) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3375445) (lf 118759872987196) (lf 139271)) (node (lf 97318524510351) (lf 102266661453876) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960629901) (lf 1117010363385823316) (lf 130306960629901) (lf 130306960629901)) (node (lf 811051) (lf 7010429358823966933006) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 3391869) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 1022398488668962828) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587504) (lf 8559982885914686996500) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959644171) (lf 16912449543) (lf 3959644171) (lf 3959644171)) (node (lf 9224218816401005428890) (lf 9371783757939645825076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232520908) (lf 1022413883174158368) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905574121656) (lf 14765178902) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 7046766631) (lf 139647037456462) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 8486529196882861523002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 127558584336488) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 999920074293493792) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384593) (lf 3490139) (lf 999906875724660804) (lf 1384593)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 1117024657037197396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056363) (lf 8560027918612425900046) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 11677319173) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 139653278580836) (lf 12416508055) (lf 12416508055)) (node (lf 66526426882133) (lf 1022408384407977998) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056437) (lf 90169885884436) (lf 2056437) (lf 2056437))) (node (node (lf 4093911053) (lf 1144009971790233646) (lf 4093911053) (lf 4093911053)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1044959919126413348) (lf 69825364418639) (lf 69825364418639)) (node (lf 1711436586065690684) (lf 990888685379911706) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15637881001) (lf 1026938371845161046) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575462789254) (lf 1117004865827668044) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1044962122311188646) (lf 6789068428839538032652) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211559) (lf 8191246171619522560036) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 8560118009296671146032) (lf 1138823)) (node (lf 11476967565) (lf 1117018060839911524) (lf 11476967565) (lf 11476967565)) (node (lf 1663051) (lf 117653516222542) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 990879888347234316) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 15570108496) (lf 7453250302387237781643)) (node (lf 1466419) (lf 688206) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 8855464095949909688410) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 882783597659455502) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 1089620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 9297996778346138517550) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 124809334915092) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564533) (lf 7969876226739257507860) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 1135009369605242938) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685025441) (lf 8412634134196832010298) (lf 12685025441) (lf 12685025441)) (node (lf 1585320401054597152) (lf 124809335242812) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204511707326) (lf 122056126218266) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1155205) (lf 3375437) (lf 118759604551736) (lf 1155205)) (node (lf 1062952877964951692) (lf 112161863598126) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 42336231399437) (lf 1080989262411497550) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 108861046964236) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 79174434898054) (lf 3473779) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286613) (lf 16643981396) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486509076) (lf 8855473108646722584676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114718383) (lf 5903633724897170210836) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 15435874309) (lf 5973155865) (lf 5973155865)) (node (lf 32439015923739) (lf 8855419035764380090414) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1022418280818081818) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295513) (lf 7969714098252183502870) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10846892702916925472774) (lf 8926167118) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8338874188302428700867) (lf 8265105217603160948794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 124809065988176) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 8191201133424225517600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3490133) (lf 127555966140476) (lf 335889)) (node (lf 105015240155279) (lf 117659824472116) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097464460) (lf 1117015860944044116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958125) (lf 81373390077966) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3506557) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 138553095848026) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1022407284762116108) (lf 122610110881943) (lf 122610110881943)) (node (lf 974965) (lf 6936696429023057936404) (lf 974965) (lf 974965))) (node (node (lf 119859250946194) (lf 17046683655) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860085) (lf 8265060178308352278580) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944780) (lf 124805307826208) (lf 138553297944780) (lf 138553297944780)) (node (lf 1024123) (lf 6936696432321592819738) (lf 1024123) (lf 1024123))) (node (node (lf 3825606697) (lf 125353386082388) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044959923018727518) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 127554087092256) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646761) (lf 3318163) (lf 14765555780) (lf 1646761)) (node (lf 11216124826914795094032) (lf 126456320278586) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412365) (lf 8412697199984778100822) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194661) (lf 990883187016384526) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 12080021509) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 139653412798566) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769429) (lf 124809334865934) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 990888684977258516) (lf 2056419) (lf 2056419))) (node (node (lf 1279055281669701644) (lf 98961684070407) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12819325103) (lf 9371954894725486215220) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862875) (lf 1022424878693253158) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104127525053) (lf 101165404979226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959808043) (lf 1080981567373705302) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 8486484170782192386124) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 990873291277369356) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162411) (lf 127554355527716) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 104465416306736) (lf 1204363)) (node (lf 15906250917) (lf 1144039658738401380) (lf 15906250917) (lf 15906250917)) (node (lf 5167996939) (lf 1026938369496236110) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915977) (lf 7231862344203410636812) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797105876965343236) (lf 3391851) (lf 127557845188696) (lf 9887797105876965343236)) (node (lf 1482931) (lf 15301640270) (lf 1482931) (lf 1482931)) (node (lf 14430134467) (lf 9298194960918998990938) (lf 14430134467) (lf 14430134467)) (node (lf 7584210991) (lf 990900779202691086) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 14362386518) (lf 14429642899) (lf 14429642899)) (node (lf 2039993) (lf 9298077843139431333934) (lf 2039993) (lf 2039993)) (node (lf 1117015867454455960) (lf 15234924564) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114357) (lf 108861583835156) (lf 16712114357) (lf 16712114357))) (node (node (lf 10773132748219717271556) (lf 963882479369502796) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 104466222612640) (lf 1008908577555464250) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961569) (lf 104460249071678) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195139) (lf 90170691190816) (lf 3195139) (lf 3195139)))) (node (node (node (lf 122887) (lf 3359055) (lf 104466221613116) (lf 122887)) (node (lf 34637904994343) (lf 119858445107246) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 1117019159478976590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 999920072951316492) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3408249) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 9298240002412830916708) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129454063665) (lf 5903651739295679725588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 16107217008) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 9150593962542034059310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 124804905173018) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 96767089967126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127005338427555) (lf 125353251864654) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734412161093) (lf 9298140900131284402234) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1859664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260687) (lf 107762877497376) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253511) (lf 3473751) (lf 14765506622) (lf 1253511)) (node (lf 131403384938639) (lf 126455917625396) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784587) (lf 1080989262411497556) (lf 52232238784587) (lf 52232238784587)) (node (lf 1941675) (lf 990876589946519566) (lf 1941675) (lf 1941675))) (node (node (lf 792721505079378060) (lf 3408255) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 124803965648908) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 8191075026037589147668) (lf 974947) (lf 974947))) (node (node (lf 2214813717) (lf 918829990421299246) (lf 2214813717) (lf 2214813717)) (node (lf 1548475) (lf 963869282075836468) (lf 1548475) (lf 1548475)) (node (lf 53332690034767) (lf 1044959918857977888) (lf 53332690034767) (lf 53332690034767)) (node (lf 2072827) (lf 8191075029336124031002) (lf 2072827) (lf 2072827))) (node (node (lf 11879653543) (lf 131950455947348) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 112155823816780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 16846225512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 8560081973902582349860) (lf 3244321) (lf 3244321)))) (node (node (node (lf 5033271307) (lf 3473761) (lf 13288210502) (lf 5033271307)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (node (lf 62127843434513) (lf 8486511197877514797142) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315693645) (lf 792711605111881742) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 12482723845) (lf 1220629) (lf 1220629)) (node (lf 104465954029718) (lf 138555109113976) (lf 104465954029718) (lf 104465954029718)) (node (lf 103971162662587912732344344) (lf 16845488142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 7969822183543728963604) (lf 1859763) (lf 1859763))) (node (node (lf 1297089471455625232) (lf 1026919677798285319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325167) (lf 9371972909123995729972) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479638) (lf 15235072038) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1139548160517701820) (lf 8560136011600552755226) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1433771) (lf 1035947769988956250) (lf 1433771) (lf 1433771)) (node (lf 5973286981) (lf 9150593979034708475980) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 5903651734897633214476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260721) (lf 8560081975002093977638) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p35794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec14f9200a41f07246be520d807a41e2905c31f06ea0be2904c6af0f2d481e35685eaa40b14243a652038d620a1436648958b62480a420c89511862102901c71d0c461732445c8af1115480618f82de815f00fc05751ff8fc205fa8fec6a10bb51eb645d87ad00b547ee2468a1f943e016a8fcc66323ef0a3c36851cb80b6472c0cf51f585c60bf28f9c70f0cfa16ac16f82dd03320d4c2df876b23e3222446188d284a309440e251efa3b2475c3a8486190c21f2e46487caa3db144c03c51eb912e21b28ebc14723ad22ce46888b30dd947768ee87ce8f8f232c3e351e9826644ca3e0c80110ee1f028f3c0e3022d47962b5856d1839478e40687fca3c301240258300a3bf1c5c45ac8c3116a1bb2431c8bb10c51ee646487b8a3bb22ec3ef51db863e1d428a2c733098e45142ed47b591961ed28ecc14923af037403c51d5863e1d3a8e9c36f074527061ee89c0a3a31d8c2a951cf8aa637528e6c84f0965472e3f287aa8a0b14143d7c05b0f5e219250fca1f0f59472624791c790c6287e45d88468fcf22ec3f34295943a287c03c4159829601e20abc159003e055a149c295052601e28e2c27d23871ac413451c1825204dc2644769a15a1c443218768a37f0c0417c80f3027a04828dec1d1033d46ee15582a922dd0e163b086b7070946e640f882510e1438e3b086b30f2d219e871886690bb230c42e51b7904a207a44bc8af112d236e46d88150f171d643c586e3067146d643d8592a367439c46651b18d8609bc13251af91a221ea8d6c8cd107f237441f51478b5a451a8d5c72f0d421e228d4c0d7016d469e33486fd0a854696104834ca3470f742ed51639102458a8d0c6850ef5467e26f8300a33b104403c519b8f5e016a406c8bb1019204643b8810a333126c26451978bca18da89cc69b227146563d38788a3271a6c3c451918d621b42450c8a10ca9463e35787948edf1d5c3b751738eca1c0415482ab22e615123d1c7a3119d450e23c86c48f4f1d6c46d88df0f4e1e8c46688692286190c3b7518da2de19ca89cc75b1102458c43387890f4e1b5c89c518b91ba219a8b1c75b0a52149c32491628f1f1d643c7518980e201d40c251878d4e1e3a440c75711b6237c3d387a3119a21a48c347a58f4a220285ac765216944c602d91310621461e29485270c861b6c3b4451989da132228ac51500ea14628c2c7590ed245348c1c7590e5e1a843c545df8b5a177a8c0c71116c945fe34087738e221dca1c2c3850f2d45f60f181dd0b9d45ee2d985b7038922763d3889d0ca91dc63b88655119a237444e486f8f4a21ba8bcc56d0eb245dc3b488cd0f4e219c46d90c8a2ef15b421186a70eb21b5c36d878921c214928bac8d110d145ce217802aa2e3080c85fc765054642fa8b7c42d085200aa8b6c78921c34384434516b804e05528b4c693045d459e2fa85dca2cb452c47051638dc21e228b0c5b50b6e00aa1a6c3750eca0d328afc7310ade1e228aec8d5107722bc41d515b8a9a1a443bf51598d86455e46788d11151455685488a6a2a71a5488a51518d36453e3ac878aa29b44d446d514b9186225244fc89f0ca945261b590f6a28f0f742ef5145912e22bc42f50dba1b61e428a1c75b0a4a1b6c3b651418c8a194c362823d08e144fe24984c6a27b19e489dc7570ed11e263ac8788a27323343b4513790ce44d646e88cc8ff322bc3fc4109806e44a40845133861e016c898c80f0f5f22943d7512f854e1c0c07b82faa25b0eb41f542558096178c12a81c485c700ec0ee818f03610b6616c86f505c544ae24e853ea25303c40778702a24f0a841a45125853e0bea891c039053e0a9c084512180721c7c0884fc78e0213827e1cfc11f860fdc7e34fc187f2100c7e0511f8b66179c339511d85ba0b6438f872503d218da88dc04b03fe08040e251198b6216d41e7511783be077411751158eca080c339511381da0422888c1d706110d1e0a98155068e14ec339510f81da050c084510d83fe1a54885c42b0ce54426026840d00f1441e7eb86bf1f9544162d987610e05440e0548695045d44061a181528fcb232c3f2482d919220b287cc76121f143fe3ab90fb0a520cec43386dd21fb1e9c4668770a1f71d5c40a881d0f4e1e94466886f0a4e14a436d86430ee143e635b837f0f2d43de3af868b0e421dea194c327065201e287ac7110eb21cc424990f3a1e61dc446687a7102a22c419c864f0dd943ce31f86450dda0ce4878c8b511862062877c0eb021d43b60368516a1d7124c27684c6a1d312743b18545085e0faa873c8dd102943968608590a1c7237443c50e18f46237a853d0a70a89437e3b28203069b0d7c1a650dd8d260dac11950dba1720cf286cc49521af041425950d58d221542869c2a105c143462768590a19f16c42e650cd8f9e22ec3de50cb8ec610ac2a150c98eb21a9c21187890dc21492863c75f0d2210ac3c086f30a854316207874ca1870a8c38150c1a15221e285fc37506911df63af877ca17b1d941518348a1771d643c6878f0dae18f43b550b991be205e4688816a16f0a6419c50b5854608241a450b388ee1642858c75910ce21a43d387a3119a237c3b4863d0f1142be3dc88c91089227e468889ea15b1d6c24a8524a1570eb4204871d07a142a646e88daa14f128c252802a8c6716cc35a81c30be118c631880770c65) (ReplayFast.packedGroup 6 0x237c8ba9100a53344dc3b54769a2ea1e8c3b452978e3e0b7294ac1170f961e82949c721219d4a46039850f0eaa46f43a8528f8d221de2946c08d23514a2e04680b6a51303cc0a9528786d6456a941c73311c64a0c4705285850609fc03c5283912e217445784c7250317cc275875486ff0dfc35b879aa4ff0a641a0527d8b7a49ee257927990ae223293bc681227549d6348854b0ef149ce38392698d0249a4938d137227549be348877aa4db13cc84e526b89ee1642934c49b24cf107429252658a8e14f23b8c75703ee0d643b8525783ae44ca91bc71b0e9d48ce0f68634a417108c29251fd851a0a2403c51fb895e47ce429886aa3cf1c2c27b873ca3af1eac4008278a37f15d424e853ca37b1c7431a51a3878616f28a2c1f70681450606b80b8a26b1e743d0510389de1cf2880c41d215943ce02291faa1d31d5c8f950c98d564502862c75721e502460238090a16f16c486250a7854e48da701c5ad228923768f091be8ed31d5c3b4410982820422468c763214d232e01b91028b9b16c42e648c98e66468a461c04d21d123062b690c8917716b492b48b982da380a45bc75d216d22c602091e6915f16b48fe48ad8d1248ca128c04b04a122960f591d691470a8c90548a18eb244d2448c0332379221e0439100867b1d7419e45bd8b5616f22edc5ad0bb5068601981a0833f00cc0cf43c7806a0f1a1e2c0350789027e017809e822f010408b41198082046208ac0410229041e0188106815b00fc05640b1807e02c20dbc043036d068e01981a287c301141f043e3808a0f8a1efc04507bd1e363ac878c8bbb16b42ee485191a22142441c8d1110d1ec646e87b090b32374448484991ba21623f9c8a50fe51fa645287e88fff22943ff47bf914a1efa419c8a5109120c64528832905322ec41447f191761fc23e7c8bb0f9d209645d8830900f209440347db904a1f6a42bc88310ad20f6441883c8fb3220c3ec489b915e228244cc8af1159222646188c0900b230c40248539186214a415c8c31111208e411882a90ef208c44d484d9046213241ac8231069209e43b8898900321dc40047f590ee1fd23f5c8770fd51e7e465879e8fef232c41341fd919207f23cec8c90f391fb646487ec8ddb22e437647b3916e1bb23d8c8b10dd91956451865483fb1fdc0fe405b8f66016a3d5c7b100b51ea63d5805a8f431ea402d400d8f4200323cfc79f0019498e1e1867f0e2a110c04c82350332170286dc3710d521d640a881f721b5207e40f882511ce1e428b3c6990b5a459a434c8df11a221a429651878eb2461a19cc75d06710d063ae834086771d7419d433f8eba0cfa3c8c7590f2114a63ad85288a5b1d6c29645258eb61492293c75b0a4d14ae3ad852a8b7f16ac2df45c18b561702929c04724a548fe2da923ea4131d8490451a9808e46a2913c687244d47160ff91c4a3431d7c8d0518f8ec2463a12ac1df04a945f62d8917ca25b0134896515b8ebe456a8afc6a722bd44ae3b1912aa24f1d94893510f8072443a889c0392225071602581c487db01341f643f1809a0fc21f5c04d07d50fa602683e887df01341f747998ec21e623cbc7610f2d1e563b087948f371d843cd45418ec6150229fc7630a7d0d463b283508a8b1d8c2a2453d8ec614f22a1c7630a85431e2a590c6815300dc05441978b6e065a1dbc5b5076d043e01c810e821700e408540bb808e02ea2f8c5b30be143be01c90ee8243012409040b9808e02e205ac047016902de02380b6821b00e40864111807204422e7c5b10b9d174e2d885d28bdf16cc2f745ed8b6617b22f5c5b30bd517a62d985e8836300ec0d843cf807a0f3a1e6c03d07990f4e01e83d287a300f41e843d5807a0f521a4c76506910d2e3b2834a869f1d941a745d18b6217422eac5b10ba91e063af87808eff1d7c3bf477b8ebe1dea3bcc75f0ef12efe3ab8bbe803700ec00d48958d062252909c6892425469e3b191a6a2f7012c8bd5119807a4462855c03d21551e763ce800ca3f703441fb91fa812302d404780910ce549862bb8156a4bf14cc0ab525d87da16d41da8702a4b7127c250802aa4b33eec825858f209d495e35085dca4ab1bc43a65253812202da928c0470096099a903c5b30386481a5dfc75b0eba2efa927caa70ade2b22926c71d0c461d32925c04d09cd43162db866b036208c265dc5ab0b5a32ea643c72f0e62321a805ce930482402a2e6c71d218a1732924cf7102c2388a923cf0302be3dda922c4e324871bcc3a85241a3da16a291fc40b081e0eda8f6c51123d948f60af816b1c1148ee09f813d0ea148e628784e4a46f478401280f3038a0c0200dc061003606c291ac0170032055240ac757102948c60fb8371246146be01b803b051e484411848cfa35e233a919c28f046d48c635490fd8eae43f2917c12f226548b637984d30ea148ae387867d0ed71d5c3b552299fd23c3415c9030a44f00dc01e845aa44b108c856522382ca34c23b6c7570ed942de0fb90b6a40f18649035221842619ca90fcee3243b38740b28f62a437186435686cca26b126c2b58526a1fb1dac46dd13511b5210e45788429eaf15ac3c44e119c0638440b28f569c07057c0b58e02902b43f440a521989a21c0a90bc28506f6485618f83a2a42700dc01d827d03fe08c2900c71f2401484633386d0a1e343c437652018072)) (q (ReplayFast.packedGroup 6 0x453a95cc22f046a0a34054517191c6238444588890b7e1cfc0cc92b8962319e48b8876f22760d643888b10a8af515c47154658aea13828b8c67922e20d4c3b75463864a1d52a30c88311514f669ec88e0a8bf18042df945b0e7d517630085bca8b7220c45f537b91164deaa2cc3590edd515e44c86c2a8ab044c892545386324492a28d0a90f11513e38983570ed551368608788a66b1a3c99a5155a2aa1b02a25c71122755126a23813f0242134c1799444a88f03d407b94458e8a1c0a08dc025003e046c92d5443a2525082a20c0f701ea1c0aa1fc8350f8550f635a8264a87704fc26c8120a873195c332845488b717c431a445388b61974229444f889e11243395437855208341a754218282042a12fc25f284150d63f681b7047202d2a19c14701aa4672a18c0250042054aa17c74b283650b63418636a85710342f283ea8fab20d43ea54298d661e6aa13c58f2139002608a8009036d509620683eea847195c3328456a8431a549a9541f82921472852c6bf214950762fa83c6a8371d2c31c5419a76a042c28f871f22514f8633c93e0a82f0fec3d65415853e0be2a09c6b5038617aaa08c65d0ce208baa07c6930e461e02a06c1d300660104094919aa81707bc209874b0c751ece44b87b2a81303e43815407853e1c0aa02c1930361500e0f4802522520b5ca00c5c703614ffe2e4863aa7fb12e428b53fb81da042a9fcc2e90e054fde17a8702a7eb17241e853f3810e02a29f8c09302a94fbe153802aa78b4f143de53ed810a034c05b478ba152439c3c553eb8dfe0bf29f4c75d27d2226c40d88e30f154fa636f86e927cf453c9f2d0b906714f8e0f281b0a7c3456489d53df824e4f1c07487bd27bb1f3c08b519d807a46729edc49d09c54f66444873ea7af15ac97f53d58e2a1c5c3848b64a7a718f48a753d1a1e222da9e7c7b111794f368f885bca7971b8c19c53c9818603047d353c7810202ba732c0cf018a39929e2c7cf02294f0e018803500663b9a9e0c4031b79209e3f587aa8c2303143d588270c21496e92d84e2a5af1c4c96b53bf8e5e460c8b288aea77b0f4422a53bb911223829dcc189033d4ede24988b2a1871d9486153b5828a04429d9c1490a2e01c40c253b1a29a1dba155c2ab069d4ebe2768105275b124c25953ab81aa02e29d4c08702a94e9e3548790a74b041415f53a385460bea9d0c1d523354e7e1b0834aa70b1c1c3b6434b85460dd41a5538385460e0c9c19384a73b199c3cb539b8cfe17029ccc41d08854e5e08284b4a72b1ca43c653938e361d329c8c69306ca1dea9c7c1c306014e36340876ea71703cc090529786324a5a9c4c78f0f1a18f49c3c6d722754e161c18796a707199c1a853818d261dea9bfc69326fb0dac3bd537b833216fa9bcc4130c754dde3c6864b0dc60d029bac6e30f214dce33e913aa6e30d5c45b5297853e4a5a9b7d18717454db61af9304a6d71c443b653698be616fa98fc37906c24c7c990877aa6cf1cac45a536581ba06129b1c72306d21dea9b0c2a503894d7e322833ea6bb0d64915535b8c8a1daa9acc1ff04d14d5e3928702a6ab09bc0bc839aa6a707fc3395351892a149a2e0c3c30b814d3e0d782e0a69b108c3558474a6970d1438153498e2649da94ec72525394d1e89d914d0f194d16259934390a2237a9a0c509266d4cfe39290cea67b19342925331810a00aa1bbc37726614b2e38992caa67713bc264533989de12ba99bc71f064a1d4299ac1af0b9d4cce2f985eaa6630824893532f86b64cb6389876ca6571ec446653298f5a1ef2993c07700e6147a28cc4930a314c96338823297af036422a4b89969a2e241aa8bd6969b0d6c1ac8b4ca64701bc0398184a643195c3cb531f8dea1e5c3338348a63b01c41e751e3a3c609e298dc34302ad4b1e24992c6a6331f1c3d45317835e4c5634785d4a6270de497b53118d1a0f42987c71124ee44dc880530d8c8644ea985c299067d4c2624984aea60f1cc4276878d2182164a982c20306914c0e1508702a603214c44488b509660ac43a04a1f880a076c245ca1f09154bfe394870721614bf646f92fb8f4644ea97cc67d0e1e44ea05dc08f01754bde1019126a5eb1254970526588564992979c7110e6213b4978c87b0b25449e1ae9126a5df0ec41e652ed8d661e52975c5f30bd142c685885250c86192489d914d0f114ba638c88b4a5c31c443b490b10a4a237c97052e7904a211a43dc87b10f21e8c85492e5a27618f43c452e3a1521494970c6490f114b7e2f983d70bd14b764378526a5b713ac39e52d9a29a1daa96bc10506b612d43b592d590ae235a956c3ad07d142b6383872d255a13bc85683d710d64af42f452d38e12126c27791faa51f153494752d18d66102c20985e8a59f19f48bc52cd9f963f142328e6aa5970d6c3b552c98e2249da411c3c51046016a963c4ef098d4b1634587210ef14b0e46492c18e7a4afe42c88bca57b22242f9873ca5773f347e284c31e71173631485cca5730c0c16d52938d164a4a8fdc3c323f54ade04680b4a56b1c6c91b84130ea14ace3d188bea56310643b852af8e1217dc39f51b58ed246d2956c49b09de42b4955c4c710ba21aa954c8010f554a9e0a1810ca54b0a6419d52a3811a02ea950d129021909de3d5880104ed4a7e2fb91a38cfe468a8fdd1fb22014a760d782daa537) (q (ReplayFast.packedGroup 6 0xec41e9424f849e0964339554d80e601d42f28638a7ff10449ff554b8b360612aa4c5c705c5551e09f84d70241551602195438f5655064088308aa7f01c403783d1005206c2a9ec1d3061154ee0a2810aa1db01c487654cb819a532a956c409255954e601a83ff233537a616994d2917322e46f481631be154de3918721036134e669c816f02c6334aa9ac4c31a5954ce4418892a22f445c12882fa9baf371c2c58dd6aa4702348b053df81824f7aa7ecd410b1e34fa6c6c66b29f935a66b48d671b1a0aec6854cf5818233d29bec6930de24df2a7ec23527c608ca6decd03026235626d2c82d07c131762fd8c5c982704940718114981716cc60594fd0786304c606c5f51819302e30085f718160f0c6334b7b8b6216cc5bccb7916fa17ec5bd4da39b4636941fe8dbca41f548c9078d6eaa6304d40968d14aa1b034ca864d399a72058466d552f807600dc11a55278cd61bfc2d885b70de208cc11790ab2a4d4f8e2d885b727c554b60a2851eaa5703440618cf4aa53103c1e85525aa4a0b72a93c2dd0361549617d8b87827203ac0854b83970e2e0a6b4cd691a1a0ad46824d69856e0ae46b4552383aa073c6b14827904e068a6d1c4050802368aa90c1892395547ea8f816d02c63402a8fcd0d02be34e2a8ec0c7019e337aa8dc44b07a55466a848cdb02d63432a84c16d2a11545e00b805d015130f661e8d18aa2b08bca89c2cf29e95446a78810aaa1f08bc18994f499df010c01f8ceeaa1b021405a550b8de21deaa84c16f199d35ce6b98d87039635f26b9c1d9039e35caa6cc40b29b137166e28d591aba16246ab4dc59b8a36dc2c58dba9b8b163c2c68dc4aa0f34542c78d129a0f1f4408b4c3d8b66346c6898d091a0e1afc68784630bb230f2a82cd5702be34faa81c89b10360cfa8aac67722a954060a08110a9ff1f6440e54fd8b6216cc6378c6998c217d463454fb822e218427f54f981da043a5c3c5f5170d53de05f919aa9eb16c42db8d2aa9e753cc6538601195953ce2fb85fb195153c600f80a8a9df049c08b54ed808a010469254eb9bba372c39d8d94a9d3194c295525d8dfe4972a73c5b10b6e53960f481b0a9c707a411854e1a3e612ca93ec67f078649f2a6fcda9095a372aa6ec2910da1536e2d885b507a153662d985b509aa0fb2a6bcdcb1b7e163c6b054d5851607bc36650ab807242aaa69c143022153462d885b300c6018431a54cd99c605ac68b54cb8f5a533a9fbc13525534aa413a533585c6099292ec11f05f9465e2b78a9c9a57079c0d8441b9b6237142618d2a877719fc1dd841b088542ae076808722c13a762d885b31d1301d4039863494331a6c394914e93c71c9499a404f8082013c72e47af8f5e13fa4c3d2e7091125fe3d588112221172e32b865f04d1137617180518d1e433a027c0431cf60114750804f05de3a24028871f0e4a25dc75585cb081a102475a84dd1d39172e392871f008639ec0228ea105ea3a742e58eb509bb1cec26e89e31ce212b416b8e5692ef04fc26c80538816146a028c0431cf60bbc744804f008a3a848778e5700a63aac09f84d90816146c855871d0e8a3a7417180511d69014e8778e57008639ec1778e89009e01147508977095a3a74204805292ef010c73d8977057239c417185c70e3a3ad439d89e280a743bc72b804f008a3a8485583ad05ea17140298eb48b97078c8cb44dd8e7616ec50c42f5875a0f42029c04f008639ec1778e890e76278c4c384ad05723a7473885cb07a1014673882b90b7625fa027c0431cf601147508cff009e04fc26c840b0a36012417a82ef0e9e179492e404f808639ec17b804f05de3a22027c303009e39ac09d80431cf601147508cff19fa0bd4897812109ba1c0a027c0431cf601147508cff19fa013c26e93f6809f3aaca6680431cf60114750804f00a2014ca6585e51d6a0bbc744873b061e2034a67c7df02fd532e0218e7b008a3a8467f8cfd29960bdc177912f0241532e03a94cb07d953362c78ea8a9970ed49fb4ffb848e3fea585c7130e1e2c2aa64c5d503d2433aa2ec70928b9513627b8729289a164aa63c0d5256d531651c8567148145ce3809172841f19c4106820f11a1530e36983990ea94b8624a856d25c15146a2888bca98310ac29e53918e364e42a5fc6ad0c321b2a9b4c6d303324da28dac4f7236952f645e8740a9774b643c446d585261b4e36a86570da552e634386ca919316b446454b782760482a5ad13b226e482a433c86724d552ce89d94b1a5661cf2a57c5db0e7a0f5c27584e0a95b15ec3cd52c38d3a16b42fd92c290b3216446654ab91aa226436054a986f21e628b9c545086245caa53c49d09c13d5e3988f56a94b180439e52fd8cf24bf2a51c1c1005552861be90e2a93f2384444873ca93b080c1af90bea9371c940d7949986ce0b6aa4bc575225552560e282f8a927516c2df54918aea4992a47d45b0e794afe39e92bf0bb552368a7864b0671522e39f9489911222aaa43c64f066e22caa42c6130d5a1b2aa41c73b095d52069dd914ea8ff14243a852efa5de0f341d684e0a8fb222c436547b87321d42a3cc443107b20f444642b185621ec2a3bc5770f2951d620883d4a8e718543a95471a41621bc46b876ea8df0df43cb546d87ba380aa35c761280d51a63489362a8cf17cc13786c2a2ab1a6c394860122aa) (ReplayFast.packedGroup 6 0x50240ae534f8e4a4d3a885c68722155a3620c8442ad173c1c714816b1f695a260b88fb4a1e7118c879568782864feab42c20305420d8c1a7452d884614b28a1c69d228532fe2fd86c2889b32fc2fb8cc6888f111c2268672ad071254b405263911620ec931545f8cee517a6fdc16d02de37eab40c41d0a5559feaaf80a8acfb52440aa52b9a572021c11a567b8cae199422843af875e0f4ab3cc7150cee180424a83c3083a16f4a3e852aa16b0e0485a516b804645aab3bc05b109a12227d4c72d09de1d027b7cfa91dee057c7b75675809a0f9c015567383c2071284cc4ef213159c609f8120a87b070ca1e566f8bf632f2b36d40902a959ae24a852aacd309948d4826cac8b0aa4b228350a993532431c90cea2fb45f40e256678eb6125445951738e164b0a107c20f22e60d42b32c72326fd4dee30087090cee515c50c826f11c64dec117566383de103431d5661851e597e34486d0acbb04f4090565b8386504c17c85f306061cfaa33c6b504ca519c2f556598af20dfab2bc67d0e1e16fab2ac4310055594e0e08196aa73128c217853ca2a710ac8a9424da8ae2864138827311c654e43fc8043007e0932a9cca1911c6222ca2e88e11112515c30087292c9a1cf409b9539101e4442b28c6892c9f080c1175437ac8a50dab26c60127b34f6450c4c738e121c3c63955038eba540aa2bc69b0cee28643009456ac972ebc0a88c50a3631ad4a0981c30be646c285ec203217959260ff86890ce5591e3199413081a0fa2a48c49d29215916010802502a9590e990877e97db19fc33b8becac831d6435481f706e2226c40d886d06821bac295548ba9161b0ab1fc02104024ae2b1ed3bb14314b6696c914eac77513c8d99370ac730c0c1ce4c5d8c0231729eec12527b90b1e0a182c6aa4f1964a9354718abe51c2983c565260d584e03693faaba3100cb0953098e224c22a43c7292ba108de07482368237019c08d46518ca2521a8fdc71523f54a4603a9290a16f196485b55fd862657f2adcc0c52b7158de064809eaab30314aac55578802555a9abc5b126ad56ae0f195aaaaab0314aaa55db885e576aa6ac68929a950ce0f79432a85f104ca17541b83de506a957c72b255d5856207851aab5307a4ad455cf83d25852a00c1e92801560e21695ceaacb079cab241398272560a9ffc1e927fd556e208955aaacf103cab353b983924ee2a2ec67728b9363632c8d8ca82b0c64a0a48c98d462322a42c68329094f2606293c89ccb034473248bb8e5e22ea458c125116122be39788ae84a3077c128563582824fea027c03f009d0bd620482f4ac67103ca6d53178e4a4c5a8fcc65b23f144b6204912cac6346dc46c876cac5f0544294562dab2e17a2b15d1b9067d58a68708790a9370a7c189949aac4f188cb12c71d23a9588e209851ea33f18cc0e1919e82b307ac0ac562183da18eab0ec1432c39587e20180d10f4156a620895a8ac3b37a4ab9561b808204ac3d645cf8e3a173aa51c04b2945586623380b0ac2f142427356158b9206c2b09c58908ce1222b08c6890d9d583e06b92b6ac1b42bc244560b80420954aaf56098cae199c1175607812a024c33956058866565ab01c4d50af94c0e3b29302ac03106421d55ffa2ae1b12afec29f293157ee38d928ea45b139c91684e0abf32b2c554856915b1533e06094cea78b4f1c07493c484d71ee43e580af00060452131c26b0cce098aafbc5ad0d322272afac579153157ce0ff827b0b9608caaf8c8e70f1d57be1bd82faabdb1c4ca5d45418a82150c24e8582abd71a5422855e986fa1e62af3c37d241157969888456abc70a8c1ba95d4abc3035494555df893a15ec29e55dd86264492aedc023004e128c0a98542abb31bd417d55d786aa0cea961c73309de4b0aaeac31f05f5574e33c944eaba31c1ca5d55cf814a57361028096ab971ab42f44e0387ba17d470155c987ba17dc701558587fa0ea42319584ab8f137c0904865a336219428155c5ab220452a04c0fb2811570e10b86728017002c0d055c187525652adfc189036d56f601a83fd233556ee2058078ab730204aac4237805e033c0938041046d56de41a805aa6534ca49e3553d857254f2adac59f2b67052428f55b1882656b211bd19b0fa20452116c22d0cbe08daad7c02727e956b60a49550ab57178c0e286b10c7156a62e48636ab4f14cc2a951dda3ba05faad2c41107a1568e02881b0ab430364acfc44b015156760a5874b2b37104c28d559981b202a29abc29f26ad565e1d68409079956561fb83deab2704a40ed8115061e564640887d2ab1f01ec05f80aeab1b188c34186ccab17510409042f385e61c0aac4c40b07d1561e04280d30151561626283deab0703ac090558185ca1c0aabfc1e9221155f64ac895500f155ee04388caaaf303b4a9d5417808a505aabbc011003201e2abac00f002e01e2ab4d569021555ce894810a858b0b441628702aae30fdc2318488aadf01b4038851eaadb0ebc1e7556b821a55a68909128aacf112c1e65565858a06c2ab1c1ef0c6d0b1e08682c705a61c0aab0c2cb221d557e044808b0ce5557626b9552a7bb038c9ee555b8b920f3a9fac41127e9556623280aeaaaf0ea42ec83e0aaab01ec21c809ea9bb1a24a6e5553827e4e2aaa8c03701b201e2aa7c3f507520f7c1e287f7105d503e1b6940e8763)))) (q (q (ReplayFast.packedGroup 6 0x49c45398a5b2eca0d64997810505320dc446a88d3119a290444b8853100a222485482c1057e0664b7382a5054e024c2ad87890d4e2a72049c931125a59542ac842b0a8a054c04380932ef31a54bb3c27b04615956a9c96550a795b9e18187290e16596c17c8add03665b1c45d96e315b617cc39d8adf096e1a0cb73576594e6296c1ac932f0532233485490e7291949c624e87630e1649c45395669837a59a2938c729053e0c4c9ab82f915b606cc97c88d511a6233444b888921525b1c56e965b24e15b1e2fb88baabbf069c57254558d1208ca9ded49d27794fbe35085dea77b154c5398157159a05447ca530da2ea1e8c986966aa4e329041b8974c834f52740d34bbfa4e248920d3c37d15c62efc38581a7277a2d2c1ad810524121db45e388d511a6225c429888927de5a6c5db53ef973e1a742bd9429178a1cacb7185fb2dba06cc2ed873d06060be41eb84eb1f8d4ef60d393bd0e160d643b688d310a6296c082969b157d4ef6b998bbe98ff0a6463ec1f7067d069e5df870b277a069c5db84930e5a482463f97792852515446941a78e16579c1ac876d2bba2e1c871829f06260be40d988d31112235444b90f9034e31f4a799102994f180465341a78e4a069c16f497f83ae25fa9dec29f0ec212742bd93ef295a4d5ca1483132bba195c33282f9023e577cbb085592d22054c0108087038a01dc9de473985321c2c435887110de214c40291b709660afc19f87390c9e1bb25dfcae314e62efc904870b2ef223348c596c72852156cbb28accad8f1c2cbbc88cd2ece290456f86792d8e2b32bb3c70b2ef223348c5976715995de689d97770cf22f1abbbc3590ed95dd639684ef0926217444484c725be440ab9fc3572e7d5dce14c932b289d5dc60ff827b28795b1e0fb8a9d2d8e2b72bb7d13726a15db633b889aaed7108c856576981aa02dabb3c37f0ab65d969128a9caec7041452d53ef8af60dfa9a9c2a527dd099e349876303fe1ac413e935324a208bc119976305c64fb41335763a6fa1a4c3b18721034a1c0c1539734ae87413c82b873b206158b633f962cae6b19c421784312a5e00aa63fd735178d31f660e8c7f2e8631f2bb0c49d0af61512baec763093a5d72bafc03b00720b82baec723280d5d6e35b94acac5b0c0c1e1870b1056214c2e091a303321cec16c80ff096d45b694d878ca19f1ab486741ada2da44020d3c1ad034e0712867c6132c5a433abacc29d05361e743f1819ea8f319fc1e186850ebe1ac413e935303fe105ca08823303320264a3c85c0aeaf1abc342918f0ab64404436888b234617cc365539987864e62baacf2d213612b483b57538ada4892ba8cf9502be3cb23c0c54b0f014cf645a917526795d3e2b592f4ae9b1aa48a75197a32e2afaba5c69b0cf24b62ba1c72b0d465d0aba4c7630d624432ba3d0e124155d1640c88e129195d0e2fb85dcae830414796573fac6222dab9ecae5159a15b454e573ba09e411c2568f0c813f01ec05f809eac931ac4b245739881e147ab63c5ad08465b1ab9bd6072da55cd65db8b9f22e62f12b99c57b0f315cc681c94d31e595cbe7e98f2d02d6390ab96c72324e95cae2bd8794a8ab156ca2a57298c261b3aa2ac88910ba13bc7d4830328aa13225e5cbcb25f22f0ab93c1b32dc50576b03815c9bff05c46ff486788fa157c433971eacc7598cb5a56abac46104cb5557258d6617a29e7c72d279e440a9a9c69326fa4d4ab91c40f07a949ee27b870b2d76180493d888b0dc2231439e5721807a00ec2ea527b8e160f0c93d96ba81230354048571f8abe48928fdc49523f55a6e249969aa677124c99d571d83fe4d64b3493ed2e37063c11857198a8e5c5e2158456ae2b16b435184231135128608f84a101f9520e8d183c329054d9e2d69366ae2713bc8819711ae0212bab4fc80711b14e66466918b2d061254469885311aa20ecb4f9398a67f1a0c99f570f8cd21c0ab86c1510a555c2e38887572667124c99954678a124f6a0dfc1bf28cd5c262dd83c6ae0f10143d6570587865802b81c10513155c062f983b9219d5bfe0a69696adfb04bc25956fb8ad24892958c6810d564ac2b7cc6ab11355bde23185daadeb0544b4b56f38e7a12a4a2e56f182be12cab77c5f328255bb6025804d0be15bae3388230add35b844b247f3836e1fcc3e84cbf8d3232fab73c3b90ba15b960c781c4adc71a642fd872b0bb95b8634785d0adbf00c401a84b4adbb17ec395873eadb71a7436153338b5a4ccaa78c06d29e15b66894810eadaf1fd400656d588f25802b69d40902a55b4607f84b2ad9f20f49cc56cda3720cf2b65c49d0e055b262ba94a6ad8f1a8c44e56c5a3165a0a881c70b22055b0e295865306793ea63858fa8ad83124c99c56bf8d3a5a9ab5ec653067d5aee1e1945cad73021c0ad56b787a2114ab5ac1c305f15ace0a89682acc7504cb318632ad63211cab856af88723c82881c72d22055ab603a96ab80e618eab54c6770c021b0293cd27909695a9e23c86c0ad4b1a743008677078611e4a2e9461a8c21b027bac15f1ee95a8e0a88ad8ad430f5c237569f82ca12d2999c733116909263fc889904921b0c0d99332ad3b06cc18182f8ad3713bc2595699881e0f32b4bc495084614aab4ac65d0ce208d2b49c03b006e08b2b48c023004e054a99dc72d26755a3e20883cc82bb) (ReplayFast.packedGroup 6 0xce2599c6ad1665214638583c310a14f3e349877e911f19e43ab870b22764a7c46a88d311162224447535bacea17c299ec70b2d354bee02f810ca53f16ac99592f8a4f3051c0c2512b8a3e13923c0c42b0a961e04870c6f30a79320e5e58a18978b079cb0494d4976f20b4aca4b77a4ee45348af4207893a15145bb912a837f081c0df481f903e0d025cfc8170f464d6c19c4b77885615625b5c57b28512d0697d88be96671a0cb944b0983ee1322448d4e90681223e38586012de52146300948f28b91ce6385929e84cf1ca48c94093a93a024c539424d914243847ab409384ce09343ad809306fa1ce2049c267049a1d6c04987398e721ca40d38a5a812709340a8832b0a421cd4af3809321c616e40ab863115be18047cc473982a22ddc1aa87392d2e30ca049c24d02a2099c24a80930f32156c2938adb21ee0d4c52d873982a212543ad81050e710ace3ad878911c24cf446f429d82820612133d665012509361339279049a0a744478b090d361d6430086770b561c2c24984ef22064dec46288bf117a222c44c885121525aeca2e85bf0d861b048af83c1031a034424488470fce224415984b2961352745db488f9612099c14e8759049a49e4566809316662dac44782af06de2862599c6010b56440c9bd88c50532222cb5d945d16ae0ee4348842b2e89223e93c82670c02093414e8b090e5216e435d80930e6a2dac14c810506aa4f9c599869306d6223a584c267053a1ca493c86010cee024c385829f0e460c4c1b4917114320dbca92429d849a49e4049829d16824c7c5db849309de0df43cc90e30f2e2e7c2ad8b0917890a7614e837d15c92c2634b95c8853b2c243ae824d04ce49e430085b90b561aec0498735279e04141aa829926f6320c1b5829ca6f71c2c9bd53cf8e6a14545b58b7709de427c8718630a6f7124c9e74b09849a099c93c86010cee024c385829f0e460c4c1b482dd05b62e1c0cc85bf11162314aee837d2206320a126c807159a024cb1c976301262b3493c96392e26099c3858b0906de2864157869306d60932584c5b92c721ca430086bb0e6a1a4c1b58b0906aa0a649f3888f14812c26b1c8a5a849b1a6c9bd81f303fe09345845765a1722862baec5b30c623772ba2c54b08a15c4e566940f15c95c0626b82faacc73c34a7c8f80ac734df4bae5279a4f22b6aa07c37d2e6549e68a48092a3e7124cb894cad810e5662640c29905812ff644488530e1612dcb80873c96b70dd497b4b3d86d243da447d77104f607fc318822f1e160b8ca6990ef05fd0a761be90e30c623c2ca699501073d099e8f9829d159a099c403d49d14e5099e39480930e161a4c1b58267100e2dcc082835505321dec37a888f27ce2cf2447c5b90e6a0decb31827b074232b431895010bee3c2a403c36b26fa0a7c3918313281e57f4bae82dd0a96066464080ff17fa4e6c24983c324f1099e049836b0d261d642d5870b051e468440593630de6152c133880706aa2d5c584867f0b8207dc44284c916b5201e385872901261a4c1b5828f26c6202c2a591a10de6099cb1c810515120a6414787290e161704447882b100e0afc181839d06de5d12b1cc7590b562d5c584867f0b820dc435481f7110a42a4873889d0f220cf420b855b28f305342a247818d221e02649c6ad2ee90a768f9809319260a74a3c8cb5263e2f1aa3cd5e7168352745e6429d81261c2c14e95e706d61a149b18b7705320d54082880b0a96300c14794790b822d04442888f03ee439c4038339057e0dbcb1c5191850a4642a7fd4ff02e947ce049836b23e50a7665a837d05395be6af38ae4a1e31cb48784c939926579c64755df85321ca49f3555782be3c9a9f3c3710d5207dc9f3533f893a430a8f9cadb01261c848d08adea1e31c2c24984ef0f624732157c6010cee1ca438588e311c22f2c44588890b7e0abc39f4525916a21ac292505d896647cc2924bcb8c0216ac39487590e16238c470888b11125bcc45a45c18cfe17048d181990be65824366480b8d0a1dfa3cec29f06260be2264c6ab08322272234c4232df1107e2be8798853b2b949048ade834f1254082870b053205441aa87390a56194c32690f1067d024e571809306ea069a14dc6670465069e049836f034e1c2c572837b148229cc35481f706b2236cbbb40938e16024c14d92f7157e124c2778a5b2ec64f4c997429b8e1611a424984ef05360a745a5932f066704149e9429d8e165ddc27784930e16234c429976309650a6e23495df05362f2c15684ef09261ca438588d511a6233444b885310ba222485484af09663ea4881915f0772100409785f303b60c24404882d0f96304c26583a92aae0f84b7196c7178e4cfc5e1429ba0ba11a4aef870b2eee0ab427784930e521d5c38588d511a6233444b885310ba22248548fa92206457c0ed96df095e12cc200812f06122024405882d0f961fdc60984c909961e1c02283a92aae0f84b6385ad2e160f1c199829d05361a043ce841f1135417639a846909de024c82e446981262afa212c6890461108635085ad06e2225c199829d0536226c212842108d21e7c9f788af0fde073c0db41bd837a0be2b73c70126a610bc2a253d391a6214c25953bda7a644ea82ec51520b92f2ea4d8bca8127527404943c987920eda938c70b09fa0c1c3a04093a77a1274aef87290e16)) (q (ReplayFast.packedGroup 6 0x1c948938a42884f31dc3948c6f0bbe1c942138b9717425ddc61a8bba974331bc392870525ee5a141b7814d0d2a44ec31e8679229e237c9868cb7192d2e5e9648a8a884f2d6c3928c6f0bbe31dc89392c9172e5244bbb870517422ee4bb586ad084d2e5e5cb88db16390e061c090b5059a2f42bb5d15f0ade5dd447051278bbe42b6189837b17a131dec0685df25da31dcc069127012615dc39290ad26262eea856cc77224e024cc0685790ab6177c3598c6f0e4a42b49898bb8a15b1c1485697750c8647de469913a98ef449c049980d0aee15e42ad85df0d6631bc3928c77153e5dac5604c77b02a31da893d80323ee449c63785df301a1c9453a8acf0ab61acc2bd8ac1302b5dd44699776b02719e4a25581188561512c01d80d25da177a8fbd80d0bbe4bb424a84f718de1c142ad91b523ee234c46688532c3f462c259815f26a147de3928c6f301a512c33c95e715d1449e989980c996f1ab48fb4c95ad0644dc9644bd18dea5ad24bbd38f12ee18ca5dbc5692969236e35481f706e20d6446d97769683011402193ee884f44ec33c8bd0836b1a9439585ad092a1d5c33c85fb10b258a489d93e11682010c0da84fd11aa234c11d8897113211a444d88531112176c36084272dbe2edcb0f4bcf806200d425b45dfa93a177cc018c6f0e4a32dc65e8bcf0e521aa41b88c95229d32de65b872514e932de3928cb70bbe2bba65bd80318de0dc48c18c9591be1e8cbbb4c35a5c22e822efd46f0cce57a43c991270bbe024c2bb86af18de1c94382879d03662ba433c913b10b2233453b8c35192a462cb7a4c378b26164409980cf2a85177ec09981109ee31bcc018725196e1cac352981506fa1e74af381b32eee235446b88970f4a177c2cb859308c630dac0ac179300608e41be879d2bba0c4c1b3839b051207140c78b8705b132deaf38cb6b02713dc63787250e0a58a4573581189ee31bc392870515ce58a453a872506f2482457452b3a5664b22c07c6af28ed60363928aeeb00b1a2413e86d0b00760141bd9802b017237c8c158098a8e432ac01d803300a31bc39287050f3a0c4c0d9885915d20a141b3839cb00f06cc3ce58058e4a290a589d77716254b0639592c11175600e3928ae6ac531cac33c85fb2965216633c96e310b244ea637c7230e4a2bb2634c6a70ada1e22450c56b2c5222824bfc0d112fd319e62f8c6f0bee319a62ecc5d18d1330e2fd85f51985600618f837d0ea216643cc57ff8c461b4a157c2af04cd5ff6133848121c94bc638884f70e524bc2944c08d25115fee20583ecaff315dcaf457f7851e515220fc37d083d5fd62b297f38e62464abf8c5632fdf11f433c8591119e44eabf6c7290f115fae1e18f1ca9c35c7c082849529c15fa61b591a08147028c06f57e78ac24bd2bf2c78f0ed2237aa90c42b2ec12d0638586791682440a3f8c1c92a4100263e787f100115f8e03d80acafc31c6c3bc57df8e92134c38157dda0523bec2569020afb73efc7e684ad1dc5444e0a09112a63304c407293188f931f2408356cfa3460f0cb6757d9893615a490557d7acae5f568f892f8afa7200413a4bc58d0e1b42145c28b17895d762d8975caeef1c44bbb570988025c22afad5f5153944363b1910cad1305acb445645841a5912885c7632215574606295d0ac330314b0c411b80be046abc3c7312f0d5dc63b196f2aca70decbb8539b8e2a4e6a9f7c72f27dd519e2ba9466a3471c548d14c738e2a31caab2c2a52ca550ce0239432a837104ca0d53638d0a4d8a0c9c1932ac945c63849170a6031c34980554580665512be8c06f0c755f3e86680aca1c315dc2a497cf21c21994a3b57cf8cae51dabe6c2850739508e22b8453284610a4ad294b8af9710ac348854b21c15f264358871116a46dc327833eaf8f15dc93257c58c7e513abe1c0450082132abdad7b525f15c863459720af831804bdc57bf851e0d9c0d79790af7b0f0cbde545b8bee1ce4a2d91e6af6b17dcbda57bd88ee5802bddc8992f71522633b8601294a5224bdcc69d08fa1b02bdbc6990d815ed695991e6ae231a2c39084f70e16214c4449710a5270ee42f99292af672bd42fd8afaae235c448f357b18af2463abd7c1f70671450e33d9142ad531a7423e96a898a331442b08c54af5b32cc2b08ca2af570eb41e757a98d12480abd3c47d0d895e96240867b0d895e8e34d86c0af43156c2ca579f8ec616cc35a910ca77b22fc45e87a321524ef2a7dc12b29f55e7623f846cabaf0544aeb579b8b5619fcbccc75d0d5207dc44d5797a1525e52a52c70929495e562b39186a5374a6c3c85747af1215b4ba3542f83de50babc9c28f2f235824b30578f83fe1ac413e8264a6334c64083578d8bf62322b40c1512d0142ce2b390b2af17159c23e8590af131a9c2b68790af0f1a9c2b7879096531aa459457859e1a3b8c0b1816f1da24fcc6fe578386aa2992bc0c355161917ae35a85ea843f1a1c8c842118422087c339577f82d23872594c6a71651587e36186c12c3e1cf22f6c6ad0bd95df634d977b8d4e2a8abb1c3d708d95d163378268a3e71c2c8f950d58d22152c3bf477d86d21c8c9b190d50ef95ca62f084e8ae2703fc16c56f38b665b2ab4dc151159943868708778ac734a8c75785331d65565635686130bd153a68a692f8857f04141aa82bea5f7006497d54d5902a) (q (ReplayFast.packedGroup 6 0x1aa4587432f8de6519216bc88922960b1421386f52d8e5a74957414f858a2ffc39484270e46053c16b8a4b06f642b43ce8af5036617dc35085dd1126452c44188e10e72099c549821f15f50b5e0a7832f058a109c33e94870d421a9c51c90ad1541053e21382c5065e1ca41b886a90f22237c3d1922b03ee205c19c86eb067a0534470885311c6222c16b8bff01261c8c15687050de6252c4a790db15ae602454983c3234612d4303814e86830c4c1d2432f8e46109c1628bff06b22f2c39482ad0e0a252c4a7832f12fe2bea197c3590e460b142138bff05ae024c5e587290e0a30c452586a90f22238c47088df10a645d41a086eb065e105c5498687154e17042968ad68b83151c215949108a22b241dc9338882f0b1439486a90f22238c4458bff084e1c142e04341902e07dc16287290eb2109c2d587230e0a1bcc45a966709260d0456b8ac9029a52442ba85451526105cbcd4c318d6260125e5c35306de0dc41968a4b17962bec18997cc92ff0e04a2b964d22aa13ec27e897e97972f2c1334bff8e0a109c16287290e3e2d0c1ac867d297648c43508a3b2ca62aca5a1cb5b14d91c7e3918ab887031ca413393bb29490b5e16287290e461c7c5a18789070218f453e82d714d92d0e213872311c2237c47287a30f4a2ffc41e8b4287031c7c16287290e4646ac3c4863d0d520e0461882d785ae512a618ca7d06ee292a5ffd2f915710e06559838114751c7e16287290e3e238446f88e50f461e94213935d1687222416284270e460ab43828ab91296253c27b91e70e82181441fc607186d1c7e16287290e4646ac3c486a90e3e2bd48568a4a8e3f0b1439487890c7a516416bc2c50e521e2435482ad0e0a234c46b88890f4a1c7c85688ef147623cc16b471f91ae1e94469888923561ca4559893712760b5e27b91e716861d02162c427107e0b5c97c88cd2152439c5ff835918620b1416b871f189f159c5524bc982a22f22618d1ab18ee0eea5e4c56122c52cfe8a6878e966b0a3cb08483d8cfa512a409c83d2f790e6e27693ac85af1c7c16b42c58e3e0b1416bd2e716010b461b8878e858b204c9e58b350736109c41f867d0e3e1c1437a86f3051e0d9cb3082c50da64da4bc896930cca1ab40c18181110a0b4416b81a92b524474884918b073a57ac209836f0a8e166c2708aa52f0e313cba98c7a966b20fc38f8bc90e3e0e6c41f84270cfa204c62b87050de230c43b588cd23165d4c6489749167e236c59a4bc986b22cd65ad8bc890272cd4213883f196e204ab7bc15727e6080c11956ef8a8a166c2a142c58de61bc4377828f074a0b14bc84cb7996e1c14213839b2b83222c2e0c689051e0d9c2e0557181b64fca9b4c367051e4da4bc853cb91be1e8c61a883ea6eb15b455243bb8f1e1e3432593ca829f222c9cd883b029e05941dd9758a61b07dc23452f7a532489287fc35921fd4b9eaf3839aa24f18dc36948378eb21a9c20c889b1036238c9ba83388fd31fa4407439b8e3e2adc41b871f15aa1c7c1cd8aa4a1a35704973957098df17d4579439b873631bc2b3883f0ab61c7c57c86f3084e1c7c41c8cb724ca2b8265bc71f152131be637883e995f0c4c1ce4c6f884e4be41cd8c6f0d362334854878f23562ffc63bc71f06e22bcc8568a48907319dc1e18839259130ae398974e97ff1c7c448cb5b14f5148e1b89799229e1e3c371852311212cd638f8ab6906f0e6c213883f0cfa45e463b479b8d361e3a1cdcc77107e20dc59a871f15f22ffc56a871f0de65f1c57084270cfa4be446a88992f7217d457986b308fa1a74362826f11ae1e941b3831306fa0e6c3cd81792f412ffe38f883f166a2ffc87c8a4897ff1c7c55b84270cfa21ec97c81f7119a29ec8c596ff2d09233e23e944b119e434241bc837107d2e862fa9070907f1c8c38f8afe906f1c7c41b8ab690734574b6a483798de2cd421387250e3e20dc97c88d51076222c33e8a91078612048d197bd20e617cc2fa82f52e4a30fa41bcc6f084e19f459a871f17422ffc1e18c312daa1a7423c8419107220dc415883f234617cc2fa9127195d2e8659a8c6f1742109c33e871f196e30ac5fc869d08f210641e19601107220dc415883f234617cc2fa8c9d224f4bb4b92855b2ec532de59a8c6f084e1c7c38286f30aee51dc32b86670cca151463b8a910cfa0f0cb6a8839107620ac46a939b0ed606641a992b898ef1c7c5524c6f8e3e2be261ad2f9084d2e8638f8a91192a05340a8968514f52e5ebb7944a966b1c7c5804b1da34647c43b54b138bea5eda43dc7570b5611a4409c8d525f11836b7b86c0884f1c7c392842715d5177e469888911aa225c39587050dea1774b4e873e884f1c94558872518de31dc21380930bbe19e4a2584f711ae1e94bc58a9e8bbf183463b872918de109c04997e70bbe1c9437888130d5a21ec9649127166a2c748a98b1290f71834392887b14852d0e0ed84f70b22101461b487b98ee1ca4213809311a622248f385f32826177a409c7292fce2d0c64b881311a62224b7791e690274b24bcf8c068c1b31dc3548427012613dc63787290bbe175c1568705172e4bc43c4887b11c2237c2c888890f46479c3a0944b03b6101409986790c1a0c2443b8812972f109c0498c770ace1c9454f4427972e109c46690a918ee1ca439286a9229e0dc45ad8a74972f) (ReplayFast.packedGroup 6 0x16f20c6c4270cfa0b3438288d5111616f41e09657058a234c44488990eae053c156873d0e7e12a4303929f031a30446368c8b27c13286ade880f23e1322e39e84fd12ae1b040688033239530461698c1098db0b4c6088c4b8d3a322a608c14f15f921ee213867d059a1c1446a888b0b7a0f04b2b88d31112226444b83af05a6053c16282ad182a177c608872b0d32459c957873d0d861b040e484fd01a255121a7c72b2f690b4e169834f059a053c21392f911aa222c8d18a94869f053c3918b03058a21ec65083b918f6109c1a786710d0e0b343828c6d1895328616684270e0a0b4c33e93cd289521ee0a7887b15b131b6636845490f7322c391834f029e21ec2134c8d8cfa2efa43dc1f3160619f443d821f1499322e0a78aa8869f053c1a78aa8961f1caca57434f884e0b4c0a78367161e1bd456c92f9084623348c5966b029a0d3cb7a8a7e961f0d9c37882cd058a109c382910b0d2e1ab458782d318972ffc049867d28962354469888b10a62224b2b91e70e86066437083032e2612ca587c2cd029e0b1421387230e0a1bcca48926518f6156c1dc8b0f0cfa5f542de4b0f989633345878c8c98f71a1c638c42b0a8e1142636c66718871a1c11086d0875f45548d142cd858a109c300814f18861c1416983af182a31c463d8ca50cfa4b2446a883b188e5ef416680929887109c1d78705058a053c1698c4318da177c63d8aba98db17dc6088c6d18f719f49cc92c898870ebc21382d30cfa0b142fb814f18f630446368c8b1962512c46a883b2f7a310a645c427058a17dc0a78c7b18860b4c21382c50bee053c1d78c7b182231b41668ca09913053c55d4c7b8d5a48c23c3c67108a11c962b48bbe888740842dd8fe0875f0b14213814f0bee2bdc973814f058a109c3008afc865f1cb496342d38e46053c58142cd8832109c1e184330cfa0b1497c96a5196e2354469888b1076214c8d1873908865c142f9832f084e0b148d183c308661c9438286f30f0e0ebc83a873b20660b34169904702e23c721d7c4eb0b3e12dc0b58fbe865f053c39286f305ea0ebc1e983d5247e0cbc64595cb19111e1e83b82f5075e0f54841854300e211949458eae8bbf053ca508a948a47156c97642d78e524b6a0a7c42718f61e1c16b85df058a5274856934706e2053c53492c922c6235499c8a78829f148c2ef814f0ab60b1437992650126159c535534798f6053c16b85230bbe156c16284270de64d1c51b926529894d1e964916311aa291c99cc88b0d5a468c918c5f3166931ee3c382d70e4652748568b4394fa0dc452547878f0e148c2ef814f058a1ca4213870518f648c433e8b4326722ffca2593bd11aa234c46687411116214c8548a81290658b48a786eb06a60d7432594d514d54ce633e84b90a421ca42c38571150221cc1e192c922c620cc46a88cd111620ec85491a3229e181432484430876032c2464b43884e48c416287290d4e2d0a918cc7b0bbe0b1439484270e461c14549911d0d4e5a948a78afb2b82238a88ec723154d31ee29185df029e156c16287230de649940498567154e053c2ad86f30a461c8c3c39265040e053416285df0126159c39484270cfa512c46690a921ce453c32586a90b820d6419e47878a46177c0a7855b058a1bcc3c38c7b150a49940498567153131ee391878715920b5c2ef82c50e524b2446690a9229e1a9c35490ad14711e1e29185df029e156c16284270e461bcc2b2856f0126499454084ef25c6493a16bc5230bbe053c16284270e461bcc3c382d70ab61ca488e85f72306238c470888b11121ce488191e718f62a1288ec55b15ea2b0c277856525c6024c9328a8c98f7499404947878a46177c0a7855b058a1ca437982d70f0e31ec55086a70ace453c04988df24ca1e8c9648a8c98f7053c2ad82c518f6109a3c3d33905af148c2ef814f0ab60b1421387230de60dbc3c38af524621e745ff81b324ca5b1ca9982d68f0f053c3c3836f058a109c88e814f0a46177c2ad82c5084e1c143798aa10ace024c9328a8d2592458c46a95c115e148c616284270e461c1457a92310f394ce60a7855b058a109c3918af518f717dc39487050de631ea65bc4ef25c5148e0a78cb70ada1c8c5539339196e109c2ef8495029e15b497c88cd21522354873918b0cfa16ac51c86a90a4652745355339829e32dc2b690ad15420dec3ce81b3084e0b14b6388930f46053c2b6872325f22a9a65bc2c5084e4ce49848a3f06f642b456885f70d4232da99cc5df16b64c2446d8a70a6131c8c56b52e78be6220a918c1b324614b8e1e192c925aa4c2296dd63d29494afe2fb92bea46317dc96051f18c0e0c228b1d6bb22ab47c49644b43a9d2453a2efc5df14760b1439486a922aa453c1b88b42a2ab1c7ca7484268bbf1c8c55c837706f642b41628427156629b42fb86a10bbe4d7288ec5f7196f177c97c4c918c025a9a63dd3bf23060f5c47084e111124b6a63bcaad0ad62aaa0bec17d02e5181e30381d32cad315eaa087d2986f462c9714bff89ee024a5e5c88b23450b5e549873915e9053e16b814f0e46527453e4b0f89de124cae4497fa9d246aa441c6ad29711706535837714710b5e0a785c105ae527453b42d7858a109c33e87290e0a0b5c1b7934685af46ac16b88e08b8342b4a4e82c5084e053c39492f9119a42a43c484178d4e))))) (q (q (q (ReplayFast.packedGroup 6 0x18d295fc37b0745316e62d8ae0a55f0e0c5f3526b971a041463a523f8a124e4a918c5fb15ed316e0498c5aa3ef3c4c77d82431cad47c67e990910b1a42828f5cfd32136163c84841c1805207041f551cb99d2347c0b58d60a103420472151bd8e5215843858bff186e52f28dacbff0e8146669a98702a2c7126c9eb508f8c5a18bc03c50819fa605ac0b08f2d27f63e52756d08f1d5a1194840515587ba420a8a3cea9223b11ac83f50fd8e0e58a2843d095210e119475950c5893a5302858c49d193d42b6031805f0a2d413671d8f8b02ca3c8a821c6a72fd9333633e91ab0bea5eec4714cc78d665bb22f4c6190bd132c61ad932f2d3e0b02657c03b2afd328e01383e899431caca2d4c9f809201342744c91a37a1d520cdd49d14f105d6562856f154502761e192d6813704149a488d70fb205d404d809d02e6234c42988d511161c4434083c3163a4e6c96b84b703aa101c0cd8497093204d489a4c0f8786303a645c2a50e05322605486892abd31f602695ba98db5d8433294ac98970a64aeb4c35a3d6181209ec13d271530b68218f07095a4132613c75b28e21b9c23447f18d521fc2608d35f2595303e0828f1897cf15e43cc452d893614b25f1c299020a53fc19f4be186ce32ba302c7330c092f3e3b1970f0a892c8e39787909613125497449cd86aa054498548158b565db236cc815067d111637386d90dbe1ba4862443d888a190c21e485f8b6616c431b483f83b64f823f8d0fd0fe21b749f247f1a29e1b5c87e47d5a1c607123a1c26f22851c8e33c876a8c0f0a64a4642a9829a31f2106c2a9041a0d421aec35d05b5181635191468bbf1cbca5d4523893615ac39890b0884f078c17f43bd8e32041416042ab821e53e4155436386c65a14150934f2d0e4a72169c08700550b163b196ca836b0dec1329285023a0c7417f414f86d64f3a089c0e7007600e416f40e78e0a109c0a782c5036a0b4c396849309de148c3ad81130cfa4be494f88d511a62334445885310ba22248c58605095e12cc3a0873d294a5bec1de80e7025e17dc2ef855b231e2a8a2efc4c723320f843ea81148227044c291c5df058a0b4c0da814f084e1c1437982ad107e181cbe380930e46447429187f08e47053c37986072f8e0b141698093084e1c8c4e64607858a0b4c0da84ef084e181c42f92e30e85217e30382c505a606d4277872d084e1c8c382885e8e872f841a787430125217e6208be70bee523c39c4743858a0b4c0da84ef0e5a053c21387230e0a603c42f885125c61d0a42fc14f301e0b1416981b509de1c8c3828be117ce58a45f1483f907e0b1416981b5029e1acc584885f11a52c2661a930890f70df4aee483f8bbe1c8c6138c2d058a06d4396870505a613bc21385f70e7a22fc3d193728c0f52840a745df884e0b1416981b509de177c1568705107e024c97186070cfa053c379887b2f8e2b448fb86b310bf5dd42ad8794907f158c3f845df829e579c3828427058a0b4c0da84ef0c0e053c39186f3107e024c42f96a50bbe5f1ca508c9e90bf13bc65187430aee4bb241fc427058a0b4c0da84ef0e5a1c8ca448afa8bbf1c8c2ef8c0e8227053c16981b509260b1439684ef084e1c8caf3837d0f3a5774a5087990f2e06cc089855b0d2e466442f8897107e572457a483f988a5b8c620483d8aee1e623f8c4930e5a13bc33e883d11aa234c46b888b10a6217444487a50c0a2f3cbe19103107e3ea23a1ccc70c0e3112000c1d104ea1ff43f387ad0002067a27ec0430fe106d60a7837d029e0b1416984fd01261e642bc8577157a109c3a1814f058a0b4c27e80930f3215e42ad90e321f248243828c8d1646308c0da8c208e87053c16282d309fa024c3cc85790e462b2227ec4fd0e860b1416984f7029e109c3918b0918222b5c56494ad0d5e1acc57d8af50e565222608c723084e0b140a782d30e8613f4584867d107a0d3c46a88991822579cbe08ac516d62bc2608c427058a0b4c41e88d70f4a0d3c391814f0e8613f458484f715a250a42ad859108fa579c5694b09953627345b58a988c0b0f0430285bc8e870b4c0a782c5084e1c8c3a1855b0abe13f4a1489cd954e0d3c550487b8bbe2a323a1c2d3058a1d0cb8f918b10f249ac23e8705084e32340a787231027579c57d47438e860b4c16284270e0a447427b849510a64be48da961f11991d0e16984270e4621ac469971f107a2a9a169c14f2bce0b4c55a471f8bee2322169c71f058a0b4c21386010cfa4be446a88992f722a5a169c2d3155d13f61be814e85a7053caf3814f21f228ec54b814f084e1c7c33e8b5b058a16ac38286f3156a29b41698a832f8e13f455642d38b56063445382d28c0f1cb41ee86a3257d13f635584230ee1053e0a78c8885a71a7464842cd8cfe204c8d1418d8eba2c220a7c14f0e462c0c21392f905a6053c57e8c4b058a235444c82cd084e19f430397b901261b0c36080d11116595c0e8818d0dc221ec38285bd07820ee401988d3111223344298757029e16ac15684fd12ae1eac3f58743113a108c4e6814f15b1273634a8c708e8707440c5819e8c0f0b140c686e1059a234c444885311aa2264445814f084e0ab438284fd139a19f436186c101a2595c0e885bd078200cc1d787ad108e122427b86070e8513f627e96fd0e85181e33e86c30d820344b2b81d11942) (ReplayFast.packedGroup 6 0x16c42da83d305ea10cc2258cdd19c2337c66c80450e76163c0678ae10a9a151c4fc8b87199e00c4a84860e93f333740228ce10dfa139466884c313f22192639c66b0dfe19642d985b718e607640ed81d5039e36046b38d7504364f8c5c3911698e7364c0eb81d31b0e35bc9f18b8704a11c963928877891636a40b581611a36572c6a34725891636a4392816b02c2342cae58d368e4b371424586f10ea6357c6d48dd327823f043928d1529b601d49fd81611a811c9624580c7005e36a42d8873b02c205bc17a8ae10b6216d4a6d83d300ea10cc2a685471a7e183c02294ed170e343a307c5b10b66016c4328505109a21dc24784890d7a32643078c9d199231cc3924c99998617d43888c990ad24bda69fcd1327f634fa7e0c16b091537162458dc502d6541a6e3c4b90af936b66d68da89b8b122c6d494db00ea4fec0b094fc9b8707bc8ce4dbb99ae544c66c4db39a86057c68b4d979a86058c6cb4dab809255126c8c4030912471c27f4d79808a010c6bc4d5f826a04cc6c84cf5838e45ec9074b83819e33d212dc6ff0b6616dc0e2825b05f52e066e395351b652dee2d98b7b1706537c3008b809ab303a4a7d4c3f88660f4a5ced50b0dfe0c02245c48b1ac236a461f8da91ab258cc37e85b10b6a166c1e982f5089613846da8dbf1b9637642318b9c9ab333f49f6930a9aab4d3c6ee4d4587160be25c1c5b317062dea612d4f315c130762b3973c896b124c25a448b9b523074612848b1ab6336e2d885b52a35122e698803f0b6216d43788cd5005e488c05f81692c66354c6ac8dad291e3f046ab8d5507a656946a8875308ca10cc6af81370e76122a612cc1d1b5216c42da8c252c6636b46a28cdb2b4a36ac6dd8d9b02d233a26ddc6f1291e0e5c3a88db1a9d62be4686cddd269e36fa66dcda9261636b46a28d0d1b6236ec2cd8cda9b7736a4b198dc302ca338466f8dbb19c9370e6d496331a26346468a8dbb88ca2e7266dccdb072e1bfc991839507164b6a686cdad2c661bf4270859b187d336e686816702ca336a686cccf02d234326d8ccdd02ca343a6d6c5b105e935166d4930b1a7e34f42328d4529b52e7625f85891739351669e8da92c66350437e807100ea36b4aa584e11a8a12fc5ce4dad8b0e06126d5c6610cb21b2a612cda90b6644b460e8c251b5216c42da8dd30b36112c8c483ce9a4b43344584c259b5230942d885b51a4a58cca8d8d431b5610ccae04dab9b7636ac6d68db1215e57426ddcdb92b721f0c42695d11b8536c606293c69a4b16c42da951b1b9930966df85b3225a1194612844b1b5d30e633085b10cb216cc31894710da130962d885b507a530766d485b3187237148968c1f183a57bc37e85b31b5244b42748a990b6636a48969633083530766d485b3225a307460fd5c91b7611946d84c1d9b5258cc2d9912d0dfa1384610841b173a36fc6ec85891b952e766d49633183a52f45ce441b9a4a106a5cec66b0dfe19646128c1f06b20d4c5ce8349072208ca692d255097e130469252559b5a13146934c2182764e2a60fc6610b6219642d98c1f1842309433e870f0ed6235444585bd0be617d42fb86cb24aa2be26e2cc391b521bf42d98d5d1aae44b42338d552c6635646e284e1097e169c60e531d8b6216d4043844b263a567aaf7c04901e60b4aaebc149030930e66d48c391ac130fe8c494da9873536c03880752a96374a2fcc0d90309122e2d885b3187e30e42fa85f90915572e07694db00ea042aae4c46708d636aaae0c5b51b5216c41e955bb8dfa55fe024804d09c94cc60239330861b073418654f38b6216cca79554581d64582aa0c01f284154f606a8184aa6713fc5ff8502a5b74b6c17c5523a6464b6e330866b22f6548c1bd92daaa471bfc0c2813b2bdd0b4e2db85b5006e0b4aa85c1df04a645eaa7fc12f2a791fa61b394e684af095c95b419f861a1fa40cf53e38dfe1bc410d82dd27c553a609493c4a6bf07340db53398cc219ac99c935ea9bf17dc2fa8af8999b159c66654d58d86455c39152338b6216cc37892330e9d5316089898aa98319e433e8cc097bb05ac66b4b8f97ba2e3c1ac8b4e97bb0d6c1aa8bdca97b16c42da86f1251e0f4aa5cd4b91aa94f069e08407080a36da9e0d3c11b8d52e66a685d91abd52be6ee8d7f0bb236d2a47c2cb29a552366ee8da90b7635c29f2c71527c952262099470a447488ca41c16b02c23402a38c1ed10bd5196330865907261b42a2dc66b0cb208d29f2c67d16394f5ea6f8d1ea79f0b2411953cd848235329e5c1e30389488e9118d02a77b0a3c1d14cc5998a4eb63309660a7330dec14283a2a7270d9c1d24d7783ae033413c4d639ac616ec6bb537385c60be2128c6ff0b6616dc17d825127d53316662937d160543a632c950a995f07a4657841308b533169d6939327324dcc2f98cc50b6216cc3788751082618d40f486ff0de236546b88b8721d2347c15c8a66a75b16c45775399998a1bc48ea4cc5998a2bf29c9cafd063e3316662975ca6e71bfc17d93eb06f64d7a9b4cd711b2a0ae468f535f83c645ea9aec5b10b66332e038806f0c6933162d98cc50c0217d46654cc58b6216ccb378cc4a69f1afc6c453478dfe095c12982f8a6730bdc134530b8cd216c432c85b508ae0f4a919c751082648ca984c0f32a454ba60ef83a2a5b7035413452c78826)) (q (ReplayFast.packedGroup 6 0x339c34d89170e221d6411c8039006e00f4340913d11aa22646fe8f1d1a3a10dc21c889b0d8a01f40c581fd03a203243fd827492ab223c4aa871d1a1d28464478d73142226ac6b3c71d1acd35ce447803d112a46bc34389a49adf1a1c8d74d6d91c62264bd14d6981ce0c943a74d67807600f434685d49acb04144c14d4d8d361b0a4c5c03b007a262a4f8c06900ce0194035809b070a233485491ab2ca60e144f892132fe6288258ec88f070a1a6c3508a01240e27fa4aac03b007a4c54687488f92aa0e146738b1d0e0e1ca4033806500d201ac04d8d4d111e357e34d86792975223e01b803b03fe484c13d888f13553536034806700ca01ac04d838519ce2c743409487070a1a8434d92132ca6288258ecce7006e00ec4f0871103fe484c67d827b15f20d4c11886790d2a1a3c4d68a17163a17d4b298a249a9707fcbbc4d47807200ec7774ce799ce25326a0c039006e00f46fb96af1e3134fe4be8601130534f6033806500d201ac04d4d3780824a52699c037007a391c83c8439212d34b685990c12085349e2b390429a371a0c2ea4d158b56477a687d2131421342e76d8e1502ca3d6a682c6790edd337e2cc8794870b43e41c24cdb8e2219e45df48cf8cf2233a5d0c151120126464cc80390022003c290815102b63b424c5c71d2629223e34a8230870b0e144f481ff1316041401c8037007600f413d8f1d04621a3c34a888f14390e169008384911f0f0c4d94385a1f20e14156831313210e161c290f91332262c14c8ba1145e27a41b58a31242609ec4478a2a974343e4675895513d200e4b818f0c944f37c476b81611d8926f60998efe911f00dc01d81ff2ca608c4513868f0e56223c50e499193160a7ca62495586a633ea467c563119d25161ee913e926726446788996925b1cac2fd91e6870b0e144aa45cb8b964642487c90f13fa159c4dd49278e2a49f248fc3eb09d1243e2b0856d137923ae23c8ba08137336c03c855b06fe55d4abb8927013655f23a1d2b322051ce65ff96288137243c48b809b129a15bc48f849d0ab6159c49685490a7a19a468088f900725d0204dccdf0ace24b42b7891f2922242424e87630d0234148d290b5068a05341a9876b11aa222c44c809b11f2039c90093572de6251449987391271026e10488eb006e00b401d809b1266484c34782310e8624fa682c56f123e156c0a9849d006e00ec2a2865d0ce25d9a680c0e7053e0b1267dc27b2d2533d633c9184924f156c1bf8cdb00f2249cabe856d121d33c6390972082270a7c189811299cf0dac6734ceb81ce0a7cbaf4ce783fe1a4ca974ce1a29a4daa66fc70b0e32251490088f899b7156c1bf8cdb2af909b602580470ce219941364cdb99b63376491856f1225336e02680490ab613a424e8cd9922615b44954cd78752016c41a93fd07bd002e2dd800b2e1133460f1840d0bca18d2664c4092f55330e017803f29ed327635f840504ed32669da80e72ae530fe15c8f0a973b0df45f342578ab260442a941a9835241bc2329068835311ac233906480af015c61f80bd0352095c5ce814307721bf433586ff0cb231ccac380fd24f20e3c1ca8c7116c30d240ab425b9ad24f5c5b08b5f16ca458c5b3425784a230fc9f687e28353015c37f86f104ae5404a4c8c3f00ae095ca8086ff043a06a43f1825b05f9095e02b8c3f04ae31cc5cec3990fc754ac67880c51b05095ea898057187e02f4335801f072a0e644654057987e27e437e86ff00ae27e46ab89f9017a03140688ced1a9e095c5ce40579aae03140688ced1a9e0214639821d01fa32644fc8d4b2a1635340c48057017a0ab43f193b89933534c1284c73806e16dc2da9330987f33a406480cb13f2355c6c18bdd873209424fcc9f92a391f8ea1a87e293f3030467e8085235227e25c1c3a907bd1fce3f9811493f303346c4472583b2076c0ea89f91b01183e2d885b7038e07440d88d6c89170fec8cd41439b5258cc6d485b10b6a56946d48dd30b6216d4a8d8142846f35cc10e920e8287122c0a182370e4a075430781d913f2546410d8bdd1a0927e633586591aca4f3ca7a4725828608dc3078dd30916346c39294f5059205b46cc487781ae095a392c057091636a49078cf51ade08e40e882ef1b0e34b4a858c1319f61f440af87bf1a8e5f8c98e8ce6828708dc3078da91ba6122c2d885b52a36050c9fd88772a26075466b81611a6508de3078da91ba64f0424585b10b6a1c946db89f92a36050c67093fb1a8208dc5c38d2693f31c946d48dd30b6216d468a83d308963f0467047258e4a36a42d885b513f20f4c6d48dd30916163c225816b19bd27e624587250b1e183c6d48dd30b6216d4a83951b028634fc0b08cde8e4b36a42d885b5187e36a46e9848b13f2374c9e0860f0e4a36b464c8b83091604d41818c9d198631cc674805b109a05846648d0f2d0e34f2664ccc902864fec6a44cc99a26340424784650d7e33ac9468d089987336c6d44c9d9ba636a42d885b51f82546c6744c999706122c09a83031b5216c42da94db07a601d4225951d18e6016c426848919be05840b58d3e98e700c4019802f1b76333a5c1cd7905de53b24fcc0bd17065474042959e8e4b1c9443bc87719cd1c966d48cdb1ba5183e6d48dd30b6216d463987250c1e546c673460f9b52374c63987250de21d4c2458d5f2782) (q (ReplayFast.packedGroup 6 0x19dc01c803d2cf25b3c1e181651e35062e04d802d12de43844b187090562257cbab8960813b027401c803d13c259944c28105250e5fac4d6409d805a027494389e9031602742d5931f0d2659941b589752a5e27744ce845f17da263c14c8355174207cc34f841d2a05062e04e802d2bce27a204ec09d049200b46788039006e00f4034806b0c7628ac300818b07823c6c719970302e20da4822418b805a00e4a34854d2e063caa04ed6650e1233c40c583c3013a5d5c476409d878619fc04d8065007200dc0078013007a01a4035863b08b215e405a92ed038a1a448d18f1b1b4e38cc74d9071201a22146b2809d086a0914afb46918c0217dc510445980d201ac31d83c300ce00e401e851b08b218046b288a713e911661e1920c831733c4033806900d623c431d84590a36062c69f897312f2153484c44598af21e5448486650cae00dc01e854d08b1062e034806b19e223c431d8039031627d44cf8601020a1534795418b80d6019c28d806919e223c431d84ef03161a4401e80370a9a1164332946e831700e44d5818b0c023c92478d0e105625ec44b989a1133e4c7c3ad872d034e2632476c45f00ce00e401e806b21c25ec44bd851b13d60414453c4ef1e2d117e01689e921c2274a1e0c02d13660f0c4f442b18a9a489a124c28f12c9062e0c5899c805b00b44f883c1022626141b586932a5e080c4ca8355056200b44f883c106d61a4ca978203132a0dc46788a170a9e2be433b866703e65a4c1378113130a1aa458e88b70e5e206c1248a24878300b41e083610d26243a1e0c02d0226117c1e0826f12c9117e394854f0562264c2218982878300b4678872902260ac4478836b078224cc4be844386aa2c721e0c0690a9e01ac0168cf10e6a18ec39482b10d5200e438486770c02515c361948b06e222ac4b8882b13fa16fa016c11311e22624478802d145a0f042a78a2905621aa401b803b007a23b46878a191436238c34788990ba217cc361867b293a26bc4cb845512b65a52016c02d007200ec22f84431ddd117e158854f11da23c4514898b143619dc1e086a9293a265c0fb88b727d21e2c8db88a711ce1b143cd845f139123b64788cfa88870adc18f8bd0878300b447882b10d5209bcb49835306be265c1b881f705322c743c586d7100630fc160402d91e2153c51488ed05621aa401c802d007a110c137827104e65a4c1a9835f06ce265c4c4837103ee256c14c8b1d0f1628b436b88031316286c4f28105057e3c7478983c1071647a47714c8d82ca3dc2221c8f1191a23c4158844303ee33aa221c8f10a9e28a468e898b143619dc01c803d088634f44538d4d0b763c7415d82b9208e0e4c8194d3d85621aa4478831f293a265c1b8878b056a2f42221c8f10a9e28a468e898b143619dc15886a9007200ec01e8efb2d26110c15d835f0d86265c45383710f1534764788a2d11e2153c51482b11a3a343c50d4d1d8a9e1ca44788a29056200ec01e868f262e17542e889890e0a17cca4e899706e22c7415a93d89a1f23c4a2b8cfb86e233aea4e899699cf039c8694c8d8226262261fc10513c92f4601c803b1fce0aec7814b1d85324f9a508c68512bb1c6c3bd495b8e520d4c15888f127ce0a641b3898885630ac404d88f112da0da467582b191e2026c4b6895b056225a4342895d0136256c01c8a1112c204147864a11813623c41b5896c8563026c158896092bb026c1a983552a5e080c4ae496586d65a4a158c09b12b6026c478896d19e2259433b869b0d761c5c01c8037007601a4035836b045a09bc4f8896b0c760ac43948601291627f615a8c3e93e31c6c9bf42b1813623c44b68cf112ca19dc35d87170b561d6401c803b007a01a4035896b0c761ca4300945f0b7e3bb47f6888509560ac24d1c3570fe12606b758454920317cc9f048f1a93a026c478888f0cf224044aac3590fe124fe082933c8fe30dc43f8493986be08b22f4c6ad0bd1243e101952e8fe307dc3f8488f927e153e34491ae886f1c442b692f6870b0dc49b8409b813600dc01d8d4a8137026c69e854f19ce245c447838525ea30ac397930f1346267c4d4837b063e10da04dcd3d0136268404d8b1d111e0c7c1bd854f13fa339c48b83852592233485491ab0f1227fc3988bd128fe27aa3fdd2fd2325153e1c2854f0ac21fec04d92131401153e673858701361d9c487854f12aa24e48484955921e339c04d891713764c3c4cd49398ff6339c04d89170e2211dc4d08c8d1421243e3fd8ce70136245c3888433142219f46b78a01177e27123fdcce70b0e026c3b38037007a1fec2c3809b070a243c67389173026235c3d286790ece00f42a789391a82120483684ad0b2124e604d891719ce1c444d08bbf13351fee2a98452886f14245e8875083fb0c7c3aa409d820a260204dcce7122e1c441c2809d227a2334854806700ca01a4035809b2ca646ac49c418b820a25ca04ec18b013a245c9098d6483174804447409d99ce245c01b803b03fe484c67d83672ece19d434a818b03fa27d44aa89ab1306124c04e41fd99ce33ec1a989170e2227c4391418b8076062c195803703fe5d9c32e8011001e12740fe81530a8907f601d818b0656339c3b3803703fe5d9c34a865d070a1e0c008800f0aea15640a985408317351c01b803b03fe484c67d835f2ece264c34a898d070a) (ReplayFast.packedGroup 6 0x38c26286ab1a0d00de2c48036922f430cb6943398f46205c14c944f0c8a0ce2484c30105f203dcb2e48f18e324eba475c71b00be013402480630de644aa1e7c3cf139e223e02388f11d5d0f3e4758931003a018c4898935111e242c1e7847712360f0c836488f911e10ac475801d00c60f44af548f98de61392475c9131262159c47c88eb00be013400c88fd021a246c484847d1282565449e890fa356237c3d1932e921323f40828f2091f3244c4988567111e013402388f90b06421a47cc5b11a0123c6026909108ca420a476c04d0092127427248eba58a2542453c13502661d02447c581111e33640268047210e244a447c04d008e283450289cf0abe421a443d10128fa468a420d813229a5fd241cc14528310b7e07382de902b20545ff8ae109da2b1a40acaaf155613cc55b4779801e44bc8c6474d983a5cf42af8ad88d8b58dc00281a08d571efc41880af000e0f7a348c02f017e1e82190c32105f1186e043853302a9153e07988868a5701c4037863889931cb434e83dd0bf6176c420846c896f0bfc9b082fa89631c1c3888c5288bf1c1c389918088b315bc55e4435828a32621e0c49b176d0d7620c869d08d90ac609b80d10f5d08ee1218241201108d67408e77047e3a3a0d4cf0d02d638ba0acc0e706b9044e34a8205014a08c204dc033274101ae095811680d312dc36d84b080cf20748db886f11b214ac321876e80cb1a4c1168233007b06440d8403b801e01e40ac81ed0e9d00e634186230b9d00de09884c12a6600b643088b0802b1c4494c966a8027186c365400f8226003a008c6570cce08d2007c011005a026c0d48015002600e4007803712bd004e01d803d26421742007c015002601a404d802d0352438c0e28065001d005601681a921c6153c034806b002a18d2032d063048e405201cc02d0352438c0338011007200de0d48037005900e64d485f51349003e0d4800f00ca026c05a8e91002601a404d802d0352438c0e2800f00ca02d447c8039007639e47378e55047e0aec15c8e831d160e4c74341a986fa00b2033c02d06fa153c0168011135600de01b803d28721e5a008c02d294200442a7802d2942005601d803d00d201ac4c5868f0c721742008c0111386153c4e2806b00d218d44df85f51a65004604d854f00ce25a423c869d002225b43408419005a23e4009803b00d200542ad823b26922354421889908da1b041eb85f303525c940e289670bb23f6211dc03d20e506a604d803b007a17cc2dd96e8802b026c2a7806712d211e4035802d002a4bb41f581a9223a42520d4c09b001e019405a8ea880cf223c008894d0cf623e43ab8713227611e433d86ab08320194016800f013602d447c801300d22354466884311321b1436085f300ce11bc67983d709925c9411d81c51ce9019e23c867b007200ec121823d048213246bd8d9f1a2235ac17582b91b1d00b647c854f002200b404d806700ca01a4035896f146228ac4e5869f0eae1c4c33c82b1141611f421a89b3083249dc46a88992f721b141e081a9145e26644c581f7102a0a5221ac011005a28c433c809b12de1a7c01b803b007a44f446a88990d8a09bc34a898085e319c422a42b1805a23e42a78a2b13960ac446a88cd13d2439c44c8011146219e40338065007200ec034806b05e20f04517843508b226cc6b38547052a280cb81849525ae16ec7774459802200b451888391316287221ac02d0a9e28ac4e58435136611e48484435805a153c51589cb0562235444c88f9119a439c17883c1145e019c032803b007a01a40358d67052a41dc2dd8ff485e300440168a310cf2026c4b7869f006e00f436082f108f2114c4d943c1805a00ec01e85f30c025b8450e42f1802200b451886790e26026c4b7869f27c21b040d48479133226cc14c835703ee0cfc2a3815114050ac6016854f1456004451888f904931c4c89e41a984de00dc01d893883170dbc3cb409d88fa0f7483f401186d600441be87970cae199ca974011813a00b44f88a2f0022282c033803900d627a428f84f72e063c9a04ec02d13e228bc6788a1d00d201ac9b194690c7628ac4d986011a650046016809d0e3657ec0c580110d0a5f842a48917049226cc1e08a03297e00b404d8065001e005401e806b016a272c1f582b103523a5c74c84631d290ac62ad859922021d3443685f31795092604e80110d0a5f8438d9209231e1abc2cc86d1071a1d42008c18b013a57ec38d8cf1005a0054034806b002227a44ce89dd21c20bc44db89d907d618d423c85f5247e41f41ee89d0802300b400882490a92280c04e966527225c0c4c84249813a1c6c34987788023062c04e95fb0e3633c404d8011002a01a403590e105e218d43a6923f09d6129c124855b086a0ac44af91fb12c510d64cd91fb13750ac60348cf100d6027438d90e105e218d4afd818b007a1aac15889a1140227fc1e188ea85e3004400a806b0d664bb48718579094e0fa488282f10be10ac624a809d21c2062cafd871b19e2004400a806900d618d43a6923f09d6129c124855b23f626ac4cf8e031351092691b871b0ebe1e543cc86612b010916073946a813b02740c5c02d00d2019c032806b19e20a54349836b2a5e0df49ce409d99e2026c034806b013a25ac0c5863b048a4a1c4af42458136062c4b4802d12de43844b189610c02)))) (q (q (ReplayFast.packedGroup 6 0x41a6e2c0e9080635645ff88609b77076c018812f282d17260988135026e3b5212ac44b27e508460c78255009610442e48211138655b26d6d441296d36ae0a485169b531d5cbb94da7885e10c44fe4d9faf1643046934d9986fa0e8a6c9d7f526860e6a459c3dd1166216c89f4d8f9f1616347b14d1d9a3a3ce26c3c15114f1360eb518a7e99e333c47f98fef1cda3d9c79d8465278936067718ed102c237f26a3d69b14e515762ae8d4715c935ee7d890370b1e40d26bac0d501ae0e8a6b9c04900960bfa6b7c8790b2535ae02581e300f1359e797815f1fa928762b08a1d11be46aa4a6c1331299265e2c389969acb49bc2a84d4b82e205bc76f4d47a3ca2b326a0d427212934fe7158f0902d63eda69ecf711f161afc7cc455d9a7a2b642ae8aca9a7b15942b08abc9a673aa44c48e3a9a5b16342c5908c9a3b16347a54d11806a00cc0178e1e849b054412648378ace20da687c5671645341e67d8aa915ca158c5654cfba32e159c2b28a988fe705443f94997932e158454d4cf387ea475a678cfe3025e3baa675c07700e6145a66cc3c3111a215c0344cc986e228ea50ec81722ea0544b1785270ca62872658c71929c132761b889689917060c0c08c8b140a326628886d49917060c0c08a05298532060fb8371067931f614f831905bd12f6396914b11124d9c2ed84bd0e79318638591b490571c2441588890b7e1cfc0cc830305b5314e34f889c989337f421c8f22988b07a40f782de988322545ea4ba5a5fa5fd25d1c2991a292df69ea8b7d0e3231825cbc1eb03ce08b250fc02f0192466a430c12b0a06218403548a78ace34b219cc3570671132623c84c88c8f033c3a0873d114e287a292c6490c8e1492594c65d0cca1124aaf9598964f16c438e87028fe7105c2b092dc8daf1dbc3b6863d0dae46522e7c68f0b9d002614f82da800b076464e4003839600243de80ad000600143f94a1186e24e9a20bc56111ca105c3c7481d8c2a1c743a7478d841627f220bc56111ca1e6c3c684172ef51e3647288d70ac24e2220bc56111ca461c3c684170ac223945918c41240e2e8a3c6c4170ac223949ca878c882f053c40e89f1082d0cee375833a882f105c2b088e5272a2ada40ec56111ca4e5440e878d91ae461c3c6878f0dae18f489d8c48903b1584472879b11ae28448c3878d0f1e1b5c31e913b103a3112508c56111ca1e3c47288d70ac218f450893870f1928462b088e5164631ac20bc5870a42105c2a9481da40e2ca220bc8e50ac21e3c8c38417172e1e6c9ca8b2702a2284220bc3530ac223943cd881d082e31f41dd936e882f0d4c2b088e5272a2c8c40e83bb230e1e3c63e8a77174a481c20b4b978b0e14845cb855297472ca43c74b97972e15846298361174531f62c3852106ca154a5d1c8e5272a2c8c53b879b230e1e3c20b8ba3240e2e925cbcc5311ca15849ca879b230e1e3c31e8b97164e2e9c508cba314222e92593c6a90b0e14842a990b5164a28445934b978ac22e5a591c6a11645314e2b088e5103a4ddc2b088e50f1d0ec666483b12e46138261fd6cd2d2d005621180152d2e1914b154c1d826e550a605c0ff06060b725f6c1dd2dc92f46866958e8393010cb6b81c8979700bc019803500623ba46f6844b1dcd2efe01780351c5e414c2259046976f1c4c6584ba18cf24ec4bfa4a298e2628a25c1c509249917667fb8ff10bb23f6a584c08702a50b060198031058128c68ae876a887f00bc01a84190cf611e421f4a2f919245948af4a2d8a12476a515c5090e3a476a514c03300620d5c6404a258a92053a510c03500622ffc0344a1d8dd60cfa50dc76f226e5f62160c853100a5b7c37582c0942f00bc01a968c941b04a408a95912221003e0078daa9417003c9844a05801e423a501c00f18f928060079198841f003c10741b5801e06d236ac00f0da927fe007935a93fb003c9a949f5801e59524f5c00f2dcd27a6007967493cb003ca5149e1801e496a4eec00f2509276600790b693a7003c8fe49d1801e49024e7c00f23d9272e00791ee9393003c8ec48a5801e22924e2c00f23750a4e00782929387003c8b749bf801e4582468c00f11a126ee00791088057003c0154079801e01e2194c00f065126de3b2876302ad26ce35488a0935f2cfc39149ad8d6e1acc0e247d5a1f21f524d5d5370ef5045609481149353161c8de49a582a243fa4b9c0e712e500de201803693431d6c58446c583a21b12005c1d5001513f601984fc91431cc4450499f8eb64c324cec711177d266e38892f692df1c3c4b749998df210d21aec47906b9265e3c18c1c932b04ec0c249938276552a4c8c5b71915263e38596c090b31c1c42c42bf8e320afa4c6c56525e5262e1fa8b8282b30a840ac41c9839256fa4c4c0bf2fc5128615384a0930b039c981498381ce57f216dc0e705b50b8607382e085bb039c16e472781ce1c9a4c0c57b216125f60739400858f1bbc37886f3058d25ee1bd827f0372098a372c28f06be5942210c6e5084125e6073917092eb0084b8e4973853e54921a3d607068d25c6343942292df1d5c94f496d8d3a5e7215fc299057d25ae38c93a492d31c4cb9f41a78eb6069a4b3c65d2e6911a63ad846892cb1a0c86749638e524f624b0cc0b0285257e33d96d492b7003c20981ed23b125360eb94ca9273039caa44933824a) (q (ReplayFast.packedGroup 6 0x329e6538fa6839306240e44f21a04e403c81a8f4b1d523c2e06190629c130c7c1be91049b9f551c01280f5063e0df487f45d39e4216647e885d30ec238247858e2d1dae02a401195891b9e198421a90989b9f02a404582050ec21aec70f937921665c941128c6f1b9e59fa785c5d31fa23c842cc8e090a22144c78583a52b3a42ca790c51520e21d8420f91a7086a3f4479050d38f2619ca7e8c59d27653e4e1be83a09e17545c4e94eb9863e0e9270bcfd320a6058c7ca4e099c12385c7da403b81b600ea720c16302be3c2a2e9ceb921a6051488385150a3616742cc92d10826103c110811101ce0b542e98c6f1fa23e4c0b08e40a20f434c0a28eb9220e1664acd90b2a213388c72386bf1c75441e75c8514a20b43e425b50ff8faa0be228ec06300be1472869d0d31d7243862cc8514a183430477d50d39d721454867c59d2131430679886bf1e4541be054822b2abd3ae675c90c120dd43361c99232a18305142cc948f0a2e4ad42ac506f9d721d8483750b781ce0b2c3a750b3a12242be81586bf214541be6e984349d7341bc2cc859d1d7208845134eb9a0de16642ce837d0746567475c9090a1335d447e9508f8d7616cc2d892c71a1941be837907193e21562837c57d20de3c867a38f20a0df36ac209838b072a1d3c3cb86f30cca150a80ed0e3096d3f2677d86bf1e613c867c38f2102be3f22689d5051a253e2e7e58f2302be3e2a513ca271fa53ff669e906902be3c8a11dc62100f108d611d82351ffa4072836cefb02be3dc271ccf211c7205947c35069a20e3eaa832c5e505f9418e094800285e3197c1784e29ac6640da216c453004610b4af24e099c1238a40b08f7a9c13058c7045045a4a6151270dc1571171334e6698e1a9c0b057c0b58e04a06f196433484509d733dbc35f8eb89ffb091c7fe5017853e0b727eec40f18e2055a7e0c6ff0dfa3f027aec1671eb93f6e10a8225223d3d1e73f8fdb08f22a7272dc0411cb538b603b8e2c9daf01c4036851a9d7f104c31c8e2d80e6146a4d6c18f135937fe11192209bef3b5c7a38fdd03aa405a6f5c47b090a2a72513d23d1d9605846fb48b99172289c6f58dff1d7d37ee700816b1d85334e6fd8e2d02d63c2a667d22319aa520c667815f19a540ce0d58fd89c1305bc7044e179c2e05a47ae50159a72356a11dc23b046940360999130a01300840d85005a52e50148fa5003842a08943394fff8cb219ac1194f79abd602a2782cf0502be3de27fcc65d26490a6e32b829a9e573fe47958edc9ff35a2c0b7816d1bed3caeb448e169c373ee477081711c35301630085fb18093ae67e88f9302be3caa732ce651d713fce20583ee9c27059470944fd857213f27f7c69508ad3fb606f95749fcf0a7c16f4cbd8b5616b465e4fe58cee1c24a4994a49fc70e0c9d14fdf8452570a7ecc65d2dd52f965f28ae09e8b19e4a558cb98e261c8a2dbd5a3280a16da173c2e70e0619ac65c4de39bc63f6272dc0451cb53b961fb83fd1e893b560eb81d11dc93ae675c8eb702523b527edce7f15113b5e7a38ed69bc703346f14fd99bc603440648e129bdb00c4019802f1bd931be6378aeb0bf62b9a65cc26922f5180e30186090bfa32e2637c60118dd241e5538a6b06ae294a3c3c65f0f0d10fe483843f12193f0607e89be9f6f28e423c8a369cb3010472c4ca7819a329a7d3cf25194d39960968e649f3b07440eb8f9c9e8f07640e881d709ba3f9276bc4dd1e8d16de2db870289bb137476b4f4783a6076c7ef4e59808600fc72c4e4b8096077c03c4d41818a033c7254d2d9a5a350279ac0cb017e3aa24dec5c913791b263648ae09d7304bc09681251e6936266c58d890e0539a60c4935e9c431e5c2bf43fb9c42425c1fd907e9c4310141fb90889c1f3a14adc90229bc7378c06380cf1c41378e70780cb1f4d37866f18de11cd139fe240847d1501378606580c51bc139a670980bf1cd1378e06380cf0182378a73cce831cf139767998f4b1cba56e47a34e658266049c75c40d3808e034c03c4ca7a792399473f46c98bf6329a363c6c90c7a1b1a7b3c6790e0e53527add2a301bd3cde0968f369e7718e466380788813013420480789cb700fc72d4f378262049479b4ebb824e04d475d4f25818639aa245c0450915393611f82431c993c6e0748a0c9e33102c26c8f17827e1472784c4c313e53bfe3e58c129ddb1d8c3af8587239d3bae1cc821d05b53ba632c866908a93b9e07594209daf3b5c77381d90396400a773ced71ff2073c80b4ed7839a076c0eb8ffe9d8b40140e590189d3719cc29d815c9d33076cb834c57824a315c60949a9892a26a2708c5652ff922e6513816f11712f9657c848108fa2f926f5c16702d237aa513ce11144d000e12080029d2f134c179493388d624ca61fc1f7187d363e6c78f969d2b0fdc23189329d234244721843920ed3a3e742846520453a2e843846708c63a82743cde708ca38da741ce5708ca3c7a740c1d303ae3f8273ccf031cae3b44a748ebc98a73234711452583ee314a159c525056539de23e869d084611b48d6913c9ceb1a8ca3649c393860edc0154e6f89364aacbec4e6d8bf62c3a72ac67b113220ec21d92930d8138ce38c93969c5707fc70fc5b10d1e19ca70ad6531491380e3339476904b03b49d443e187522094414941d07c137c609480e3056e) (ReplayFast.packedGroup 6 0xf84b5841f188663d7406681f1212e42242c6846321a107c621983fb03b21afc6e0907f008a335c1d487a10f523a2c41687f703e2034c1f1970903ce07842ec409b813641a26efd11d1df5026e85b90c11ea6049c02084b911621f446ef9119204e40bc06784050136089c7f04ddf9ea612e412f90b7218222c43e88031024e45940668e9b1ea601048d78ddf212e3fdc2ac871b1bed3fde22590792b7a07441138ff6a35f076435f848b233641fc2008f9d0896565a8b2cfc9216f42dc9da5119a21243fe7fe95791d35431629984cf2b4e1c6c8b04ffda0d2058469e4b4192ae2d0449d4b0b9472292c58597ef1481097e6e9825e9f6b13546da425f84be42cc7da84132b653ed6859825f1f6a43fc7fe956f2c464fcc0a590c526360e8a87fc4cf1f6a42cc12f86bb1ffa26dc8b2956f2d564fcc2e2835f2bd614ec0ab4ffda166097cb11814521313ed6859825f2c460514b974e9581b2575a242c7c50f9622c212fc25f090a135c269804921661d2c1d1874526462e1c6ea95b1288e26444fa91611be5121612f90b30e960e8c3a2850f0a1a12e40c28dd501b2035421a8df31d2a127487f91191d22121274ac25f21661d2c1d1850f030a036406a8dd5086a37cc3a29161099e134474a4485890a390c7da8eae890b3cb44588f4e84bf0e2c12f8763093a10d4859874521324594b97425f87160e1c4f884b91ffa1d147e98dd52072097c848902b086a3a5c70981d71e5a3d3c018804111621f443e5919b0fba12140bf51ad93fa0bea4cbc7611d2d024e5708093155d1d363a6973d132e2aa28cec70727c126be34d89ae92131c0448449bd825a26f28ccc75b2e29465e093811885831c6416051958cf25ee2348c03f0d2111662b684589f1303e47c4518d828217e275dc12d1d752ca63368b28879310a41e449ad8a125b220d5c62b035507760ee89ac9417011c50547799ae61de2210c6e3084100060198000a2c700c498c4c33828a55a239cc70b0e7100160688004833f074c0cf4c03986611e460150ff8ec643fc2169162a30b0d0c1d1518186ce4ed28bdc2e92fbd45c62c0891ea2df05846714df7810e37dc9be849d22cb1c0ca048f88a2c7502488b8152a2334464b4c91172bb5458688b8156a2bb01242698a00a29b1c0417d50259f8a553c7df425f819a033c81241f181a65434113825f03e13e161b693b49c731d7c21a49278ede1c449e9449f892a249a17ad52905ea127c2744de59c72119c6f247c188ce4242058c0c301621f0413a4bd19c863cb47578f4f17a222c26fbc75f06ca3e140ad44dd89ba37da88bc765269542964588fb58f9a027e3da809e9f473eac73580c3220d3e7683c911720413e6e69e815f21813dee3af9409010e0d940ad4a0da04e118c81140e59e5a40e48158f4f1f2a3fd407282b914193d7684a90a520593a568488f2d1d5e420c8158f4f2142030c74a4e5188c6119c7284f07a8c216fa604cf9d1f36074c7d14c05980a3022132c6570cbe09922e9c0df0ba53a9606780c11d493b767838f5d1dba058c7654f5d9e0e05b47ae4f079e0e3ed40af8f7aa28f3e44794815f1f9d06ae0d585cea24700c49174e5fa2460bea6f2ce531bca059472f513f804206544654c0d9fa6390c0b08f9498133034604513b882653243184e059c0a41ea88ac325074943867a39090a10f41b47d54e8b9d16451c84350818dea0bf27f1c0c501a23a121a3c3472bd13afe5538aa521fa2a82751c0c90196409a0d4c1a91f753a6e840906889fb40e47fa8f2d202604bc27e4dfd82de05b46fe4e13825a049c75e4e09825a04cc7814e0588d63a8a6fdcdfb02c2057c6f74df39f2a3cb40b28e428e931d247638e051eb11d263a48e0502c237ca3a4ce131db1174ea718078868f0d1cabc85d2868f1aec2e987491c123f8c89d8ebf21c614542bb931b0d6638b49bc841310be1d841a391151d36055c07c913f28213a6e34786b30ec2085c2e383831d350d1e34a83469c131d248708e090aee174c7f1808702ae055407c90b3227f08841bc9304a277174c7f187491dae4fca88ac695222a055a840d10902d643027f1ce090b321674b974e098a2a1d262e98e090aee055c2e99081010e38242cc85770ec23f8c3a4913b1c5259b289dcfe30e9644ea7f1c5d32aba3f8a89dc5d31c12166484093f301b642ca840ce090b3a16642899080a2634c6c87b512b8a664c6a213d0e3084e441288ec16b1c45441e7d58e6b1e72000c7d04e0999d652842e9955d1c113e26043834502a53e169be94089c773f2c6e7ce3b02d63c8a2e9c5d31b9e166488387611c5210d2730cf891cc211947c251178d7e41ca883cdcf219f16648674fc1814a3f048884eb58d7e3ad26e7c515063e373a869c15f02da3e026e7d3b30ba6445c6e785150ec21aec88392330d2a088410a90d3073d445e215857ca2231a5410c8672a15b04940978f409b9f145487690ad0ba64ecc6e7814b064a0ca4088840f28721e5c1c388b89b9f14546758dcf220e4ecc35d851519d61d84919843511720e2481a5107a766366287fd0cb08a65c5c251840f26213ff62a990b29f9341a469e8ffd02be3f227e8c6990d3e2912676d3cd19d936066c08fd12439418e0b281671c5d40d68719104a01f1a541194fd19b02057c0b58e0c9f4f049c0998f409ea73d4c79f86bf1e95))) (q (ReplayFast.packedGroup 6 0x1634797816b1c8909ae5c390988117022c2078003044250e422983f50aa610ac6ff408b80060e2404587972e66088413543e38aa64262135c6650cae154c22b408b8116000c1cb858104d6088429995792e5d09ae001808b09ae0e5c2c0876309aa0e4c13784b9086a3e2c6f582211cca396c6f0826b243e2a9c554890d152e37ec1f187110d3620fc3d0426ba59a373c741816b1d0d022e0018389072e0e4c137835309721e643bc882d040e55e41108e651bc2265c11c808b04d6143c85889dc84d737ac027809308fa2a9c554890d154a19e434d919d290e182c68e858d0f4209ac735499780060e243cc8353132e2a9c5548a390cf21fc41af8a6a932f000c1cb8389072620b4103957904423a2c02689d30a1e024c23e8e3a932319e48ac8d04905b1e6425c874d1faa42547a88eb31d4a3e9c8cb87cb0fba05fc23e8a9b154e2aa49ef87ed8cf244e23bcc003009204fc4e947778cf257fc682425f8dea0be2089c69b0d322bda001c0031a1a1aec12f80032c661bc432c85b322763a74209935d1ad616c43308caf29a2506c4f88559022649744df466d85723f82267c4811805023e805823f048639ea045cf231a6634947a5400384be000c04581492c46023c3a289f10ab2154c24e842b222e575c26796910d2a044c9fa8bd68793406479f8c571df5023e12f808b00060524b1187450d76023caeb805d01aa332c4f885590aa618ac24e82c509aa0f24ac189fc811f022c00181492c4627c404745d99e2638c40b28f828687314c77d408f84be000c04581492c461d146dd85590bb218ac26b85531d2a0e2c3a5881d2ee21354aeb80bd1cb6156c310873509d612e48268deb06ce5e7ca028b0b1bda47dc8568c5304e2466c89987d102323d02001c003011e022c12f86bb0686104cab796232d564fcc12a822700e604fc34685d5043218e437786f30eea113cad397288b8b06ec17f43f58cb619b422a434384be0fd4001808b011e588c0a583a306861aec20980730c7204fcb55825f0d1a26dc98d925f093a10ac27485e108aa1714b9b400384be0fd41b5808f0eee097c35d808b0826588c0398639089254b409f93ed194e052c091862b0aa613543b191111f16178c00147778116023c209952d1b010fd61b5855887c7384c3dc87cb1cba045c45880e91da10bd61d483f507c5037e0b58e2681a7151421889ea811f023c838825e813f20b41f1408f81161d142878413011e1de412f899713e2023c04584130a1e027c0698ca704be36ec3a58e650c5613547c580df0007441c001906c81bf029c6b54003800639e204fc25f1b763602047c08b0e8a07a40478113099d023e04784d709a6037c12f408f81161d14047809f010e133a04fc25f011e11240458dbb0e9639940f48bcb03c618840e393ed194e3c844c884d51cf2027c059400382be3ccc73180031ed5027e790804f194e441c35d87632a4244446f586b902be1e8411c8f771ed63da43f68e68811f097c04587451b76188404784131b02431426782f50046025422a877707d6027a6ddcc331c7247423bcc4cf010e1de2047c08b0e8a023c346825f0896089c2ea499193e218ae1038552811f1a3404586150c561d143a5841304be1aec4c884d309b2026c1e4808e932f135c26980df93e2095a047c50f009201e426b84d30ef2037c12b875f011d2646045874504be104c30a89910e96360486284cf00460fac04f84e90a9644c48a64991986654ec4cc87610ec6009c8b84779899e02347f644cf936e50240aa8153068a0b12059c9f10aa5023e2698e9722ba2644059808f0d721de204dc4d7132e1e62045c09b1c6a022c2678e9504be026c71a808b099e55bc9f98ebf1f91022e12f956f1b764fcc2a880a9093a022c2a24e359c6a2e1c8608e371d2a41a40968031013604fcb9c8f1909ae10cc25c851f07e6024c8348f5d0b1a4fb4813909720e641fc65381d907c138de71a809b170e55bcaeb8e9a9c6b097c71a8e371d2a3ad475fc4351f0a474275ad0691d6a1dd42a58f7b1f353ad6ad38fc89d53059469e4e379c6a133e12f9109099e026cab795d71ffa14ccad3877522c138d67a98e3504be112c219809b09723a540498f5d20d2049c020858d27da409c84b9073194e0764200803507c2466c83f87d1081622c4a9690c09c6b026c6ddd1092ade575c87f4cd7af662bfa506c4eb1d7e13acab7809324a602e405b847d0b22082c43f8673113219d43468c6f2f71027e274849d0aa5026e12f907101363a5466b84d909ae026c2ec8e8b086642dc8609109013e40bc74284d92046362c75184d71d16563c3de8dbb22f6406204fca0d2b1e027c3dd4cd78136335c74a91089bef22c435587d099af026c66b8df704be42dc8608165218a34f26fbc4e90de60e543a74cd79ea6097c04d85d9216e4304287850d0972013426a8f5d024a01040188cd7204e40bc74284671fc6101445887d10f7e466cac781c72aa2442266bc125008210cc0188a0d0186429445891090fa246bc7fb9096941b3ad475445d98a1e54f204dc09b20d10f8602287a900b61fdc41a83e087f738d40b58f1c87c30ea4a0e83e283e33c7c0b58e368137026c26b84d904be42dc287850d097207c42a885590ec645ec91b41f187f6430409680311eba10cc74d844b08923e740f89027141a40bc81180cf0b1a) (q (ReplayFast.packedGroup 6 0xa6436c4b2fa1363d3c261908296574fc485f4b21898637da456c371228900f61478689115a08cc5cb803c963f414c58dcfd302de390a58bcfcf02da3ca2586cfd302da3cb23cdcd6d0f3511de03897d0885b10b423b4b0b854a2c9a03fc83f15f901f603f807d11352c1e073940694231c44387871316c52836189897293d70c7418d807893cf1ca4a28873e93bf1c2439f49dbaf022c5a4ebc75d1745229e27b88a693ab29b453a83c314d126fe2168cb48403080401549b99fa6426c2c590a0936b07648cd46918f721a42434c42310d25e224cdc65d0cca1b424cbcc252eb90fd67978e4502d63f520aec3f5287205724b7cf971c8a05947974959814e0632473c37d21c6441497482fe906f20dc76f8e1902ca3d7a23bcc1508ee311a460ce4d1de2090472748799cae09047794837906e3b340b08df8906f05ac0af8e0a8d931ab4307c329224d17ae330865918721b2a159c561092a0aca2c9c6af2cbd114620986ce8653104c369432783720bfa143c70d0e162d9a0c6c6870d91026e4f8818d275a026a0c6c35f031a026c330972b01361434a6d86690cb20a1c22883670bd50a1e0c6850d0136536c33086690dee000c2ac8367276a0a1c26b85331dd225047e042878a1a026c866855906ce06348588327040e16cc0018af1198a1bc43a7828726ba575a193c3270652029c4ec4287a19a1bf433586590de21d3c1d185f30fd20dbc118854f09d20f5c9df418d813616c4001835309d6063462a8cb31952323c388867d092a1dac469885309663154082836716e5063604d866100060d9c8668553276a361468b860f050e37343ca81430b6216cc6628af10e5e0632143c143006a135c26a80571a5253b46d7812519e5063662885930ac25eb42558c9716de0a644b7409b8a1a143c0c682870136000c56f482da36e57c2407c49520b9026e1af809b101e0634287850d050f0e4c1c48d7305250a06140828700f1203e4f8818d0a1e14340018837105a0d4c001880f0ab62bec57e936b119a42a48738a79107e0eea407c003031a0e5c1c48afd101e20fe53c8371148d20de4a089dc905b277c4e9480fa0c23ef42c6905a8fb72b4c2af8aa28faf054461f401585320052364d4390da118ae915867d133e2352301c1051e3917c68bb876d119a462c85488c08bbf30dc43c4593978e164c5ec44cf94da29545418a3b059b1a04b1d42958cfa266a0c6c18d0137026c18f837d23aa1e6437a970081371d143a5809b06fa109a0c6c4cf0da60a541b385df031a133c8fc843506a60b342f896270da627c42ac85f30e9630c479690390c561b24583860316551b261b887f112d21a045a9462b96922eb4301c2b92fad17c6b138689243627c462c8bf11766318c65d867f18622cbc60c837103ee20da166c4cf0da6133c4f886892436177c2ac818d23f210d400183530be6188c61882cd0be2180c3158b1b27ca2cea315c71106e211143158bfb256230ba315c67d27ca58ec5ab4603972a4f945e145f18e961cd41a984eb26d640ac796903911ae04bc0eb87a5061e203c3ff82791aee03442cb42cd8c465c8c4f8855923f210d41668c0116ea303c65542cd93e21564311972323f210d41668b1f161a303c5a242cd8be6188c16683710c050b365cc8bd3059a2e9a2efc4cf031a1b241b3850f06a617c436986872436188c31589d51372275c4ed86a70ace19f438785de8be31a1c90d89f118b22d9c5d98c1913ce31ac14c85670c561cbcbd485f1165d1de685c8a108d930d9c26786d30d92133c0c6850f06a61d2c315805d2bae0e8c1b7893126d62334bcb89128d93133c4f8850f06ce254431586d28c0729f453288b7236e2a9c57a88e71a1d17c61b88a1121725eba0c6c35f03190a563a285f0831b0d9c30189f1099e47e421a850f0a1a0d4c344921b0d9215643698623197a0a545da8b6917e61a049a48c31119a306c0c68b30852b13ac3eb85f30c461d2c14a8c310fb61de45ac93e516fd1de608287791ded1f6e59093e5168d1de63bc836f048635d472942958c4618bc2f98a05052a4f944da47d797362d3c9a4810511a6214c03483b907863102364c4cf0d921b4a3bcd63b0cfa2bba364c4cf0a1e2564315c6890c46281405396612872199c303d53f0461180e4f88b028be3578c26990c28bd7000c9da8ab513e21564796810514c1133e1af8367099d164e2b08bbc899f000c1a984eb276a17ac2678ab513e205e45308adf26d6235c3d287d90b26156c08281731e5a053431544cf80062ad40018a61242a13ac1a98003099e17ac53c836f0e220a645cf88df26d6234c466885321ce181c37090d68bd7000c4f88afa899f000c57e4453853205cc3eb87db21ce236460843e18ac22b4a0eaca8f08ee2a8a045d4af141d000e001808b043616c42d986bb07260e5c919975d0c06050c01a85b10b661aec25c8d711b2a3584bae8dbf03aa04cc4fc86c9090216341f08fb51bb1037e06f8f02849f494c127408b86d6022a12cc25908ad10b62678c0308fa2fa2214c7791b9d096621496b68117022c2ac90e084a73abc841909108ca2f42045c003011610b4209840f0a1a114c2ad914127da096412985eb07ea2832229c003251a4fb43158452885b000c045804723524a348a093ed04b2094c4ee850f085a154c31587630ab613542f88a0c8ef3) (ReplayFast.packedGroup 6 0x3ec278ad22d13761d525bdd75d26d22dea783d0d302ce3d8a782c1a91bfb37f470e81711dc53c060b58f269dfb058c7684ef98aa637d275ecebd05723cf277bc6bf213d37d67968f9502ce414a69bc1291a6d342e6fa8d0a9d57163caab8f8e816339ac0588fa09af735ec7d18f210b1e3aac8148f4d1e16404237cc6f30df21bf4b6c4ef3811e407c80082471d093ba692184e48cdb2f14356866c9d9f1424922466d9d9e197e32f921087930f243368efa9d9f1b4c344818d2b5208c21fcc3f907fe41aa761c75f26fa380606d8ece9bdf37bc0b481711d8537be6f781671c013b9601a80331fd53b3e767967e832b0654b8d4bc38d122f0c1174edb8bca4f2a71fcf2902e238fa769c73b2b2539ce7fc8454847f08fc73942778eca593ca738fde807f00fc13b4ec987fa0fdc8334ebb84f2475c3fe83f707fa3b943e788b11e292fee75d8bfa84ef090c13b4eb78cd2300a1f2c3e50d713a7e10c822b0ce52786273804d13c1381e0628467278d3816702846308ce3a7a5fdcf3717f604ac75b4b95972a17942954df59c0e37d40b08ec89c0f05ac0af8e0699673b4c7aa49bd99663ba22e4c9bd0b923eb409781331db53bc6287850d00f108ee30f823a9ddb100c1fe90409dd33c147d94ee19a72354a0c9c19326d939ce1218e729da7059c7694ed9831e44fa0c9c1932c9d37162c78dc4937f178435c442d885a26fa659ccb302c605b47634cb39eb2059c76c4caf996632ba58bcb1720a139de2af8e769dbf100c3d7411b8222043c9da811a8a07100c2814e7d9ff639f2767c215089d3afe7818f7702ca389a752cea51f013ad60a092a09d530504ab54ea5a0c63c3274ecfcd2a023a0a74dc72f1b9d251639989449adf30dc6b74e9797fe32c2743c07101513a0e84d909d1e4e38f429981651f1d39fe83d84c31e9139eea7c810f094a432a73cc5fb227a455c8ca4e6989e65fc2416c371105a5eba154c29905511fee39487070ff5398e7c795571f99397661b91cc89ef158427b849526a25bc4a264c798cf2149a582c2b91df1276e4ed835b06b22c12120c35521b502c612080b08cdb19b480c4c298cee3c1a5ccc695173208ca611cc290ada15ac6114c29985215bc63c4e539f5e3dd47804e4fa7e63b5c2d34e4d8a36169a720c02907d938e624992d69c6f0dbcba5460d8d3a17ec3064e358e0e44f2296c3dd0a591bb646b8713259618fc3764e2b8ada5d4c712c86f1c3323948214e138c023f9222ec5ad08b9359e1aa8d669c171ca40d34d678e5a359a6fdcfbb1c5e05847c04df9970e36026d4ce4320a605c47964da58e0e1cf25d8d2e325024f924cfc36713a644524b6c7110e0e2ec23fac1cb036d1af639484428d4706cca0a452d8c0a091c9a644cd87ba0cba263c75d05321c649e844758996410a22ec2991b5111161ac844487b716b43ab86790e0e17ec39587231ece2354469889711322224b7185db0d825b7439e81cb07b611fc22e81370f56226c3fa81f703f206da236c8cd215246ac46a8899112e1cbc2ed84632f4502b61ee86a30e6616b424d8569084614b4436886b1086225c42e847508da25b446484c7099a1af423d85ff2c36267c8cc87bd03f602b262bc4931a65202699b8435252d132e46f87a327090ea662b8309099620241d48da48a5b15a42964deb91be1e8c5884d67893605442b48d670a59373e1aa87789b770d4c6824bbb835e2eea6d9d2d5267936a608290f08c5716ac3154da793a60e8a5d6c7110e1e2eb219dc33b2d85190e0a885270c8614a236cc1dd05bd149e3b588cd2316054429485270ca61bac36c4c5386e2314a6c2c0c52c1a4f1a6bad673060109b6218842f04da00aa6b6d04f1e86130482a4d6785321c343ae97c88a5b05442964d4b89365a0269fc6b1050a563225fc6790e0e1a6c39194bb11aa234c44b8889097d22be1b89765190112fe2fd88af097e1cf23d9c6a10bba124c3d94d338e2636a2696c7570e22124c99597769a4b1ecc45d4d1d970e0b7a68cc2570a7d343e38e947299e74af44704445888a4ac2672c70729624e1265ac6c90da132ce659816302ce3b82659cecf02da3d82657cf7f1c823ee2655cdb31ab532a6a8f8d5298d73c347dd815f1f0122de9da90988ef30dc43bc88b698c749247d5477386b219e43b94c599aba34640b58ce498ab359c7cb4c5198a234fa629d74d21723202586cb0d20a531466a58e1902da37e2623cd3d20d205848844c418aa63b7261fc65d0cca1b2a617c5451b4e2f3a60dce251dfa05947b94c1983b6315a60ad11120dd30468608ea92211303e7a7903920563c6c7ca4c038ec61974332842b2cfd30066b991ac817f02fc9e24b759f9a2dd47c74bfb9d763cdc76d4bf1839a075c8004be995ae2f66538835714b12f5e6828bd3a6d62ad25cac40d2a9a35aa5b6c14307723ba25b2cbb109e62eaa5afcb5f09ee13b45b64b5f96be13cc5b241d59cfe0752313cb950c4d2f4671581ff26692e566968b948c4f34b47e646258c4e189403c4bc79ec6162c7cb4bc3a2fa0b8a5d9c61927952e9e14d9660974742043a84b9b882235aa5ccceed089d2e5e142960e972b3f542c48fca96eb058471e4b73851e3ae25b3ccfb15c92d5e300897896a727c40494b4b95c60d641ad8b4a969f0dec1d04b498eaa1d4438e9474968b01cc9c54b3b8e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ffc27e83a716bd09e657c8b892e85094e82990b31711000608c82350bf2048c06c95d707c614cc039838b044e4fb4848905f1e5a3abc84d902b1fea40e42018fe304860ae4000423582320f8c039853b0a663fbcb4891892bc208d4610955d09be0f3474890912eaa3abc841846517bd08d629d85331fde5a448c48235079a3a44baa8a82846b4624a0f84d50972094a0d2c11907c608d413c8543034a431c87b8f1a834b0f8c11a8279023203640c285410a5e01cc2a18123132a4fb4aeb9189264606942c1458f86b60d6452743a78bca13920d2c689073a197c369965f2f2246441b785f30d5a56a431b85c7034a13945e183d71e52156472c83a708662e147909031177e3bb4823973b1fc62fc44114541a34e300c2a0454381b21d8c4ca93ed23124c8c1c5899b0bd647147818c1484f322dc13c445786e22d0c1ad8a4e84f308d41f1827905e7266c2a04235846a2c2400c811901b2575c4ca83e30a7214ecb48918926461d8c179952708ae3f7c356858e88af0f8c08c823516120bcc07c80d92bae265429c96912312582459a85830b1e419427242f39612006406c8995010e5a441c591ac84bb1b4436986ad0c6d08d61f1853b2d220464991876313b259245d385330d1214ec22b94c723124c8c2ad838b2cbe197c36986ad046256a47948637034a56ac11a8e912122420cb1c84651631046603983e3023214ccb97825d07c60464299853b0b061274039876307460e942a78e651f12021c9f684b9044e2dec8158e9f06f60bf448b86b90bce23e481c80030f9d097608c83a3074a0f8c58480250a9e3e242c1836b0da63b0c344919127960bf208cc0731b020e941b58073074a0e8c08c93ed194e160c25c83e30ec6089c10c9099210e3e2c37c8b7b0a62156474f844b014a2f2c17984d700061354732825c85e742642ac84331f1612e41bd84a101261ae4755956513d25f6c9669024823301cc08c8d8084f319b42ac411987c6160c24e899b0a861b4c9f68ca70d760e8c1d284b900e61d8c1b582272cc2156433080a7210e1be413c87fd05e6399408c8f1885e70124179811d1e4d34267c583f91d9132ce6648a6c98135dc435c47c78f8e37c2078c0f11966058c0b68ec08df330240eb8ed503a2057c7b2425d9cb63aea078cfa51dea057c7b64073a9f254046bd88b700e635ec2ac8c0c80e753e41f186f91af643bca80810f02224ed41d1802501e203bc039812313b209746f482fd04c2160c27285e5188d098657c8afd0e5239f212ed10d04ba098468446f9a9f2160c37c90ef2196043c08893b50a96009c07780750b1e3b0e59987272ee135ee1f18c41195e35ec9da918d0ab247ac0494e979e8e2b7a6bdc3e3231a0e94115821921de1d8c2158e7b021e04449da852f004a03bc0398d7b0b06139488f82fc9af70e8c1bd8de8995f0dac863810f29e20442620c0ed1611163e1f5844f89ca160a1f1c15707c6113c1c98399071a16042c790e3051e310487b8631195e31bc0498af9156a29845698e97154531060ab8c408b1f43bc2c7444f87c6113c6bd932301ba265481a8580888f111c53d4e1780060d1a6bdcd7b02ae3604227839f04420f8a6bdc3e3089e43bc13d8289203a160245cce471fae05847cc444f87c60e241c88157089e37ea3bfc6931af5113e1f18389072216043c9844f044a3b0c3bf444f82ae154c70b43e382ae0f8c2278ef91e923be41f188b89a6b0a6c3cb48b982ae22e49918f3d1a693be6a69844e86030c6c3ea83009bf738346fd4de9838a0bf26bdc5510efd113e1f1844f116f0dac79e93230749113e22783e302ae154c6f9444f889e01b4088444f87c6113c1b5829d02ae154c606444faa020e92223c15115a90f8e2c083e306d6053c2a880a7088e49e47c944478b020f8c1b588b687c735ec2278395088e055c1f1444f9af61604227932301b20e2c4ca9034889f35ec22385810ec2055c1d18793089e155484c444f843208ac11381572132113c3688b7a9af737a46bd8ee581b249e26f4c581116f0df41ce4447a31a111c1b5937f1bd20e92223d0ef0b023be422383870b1f4a9c871802501de43e46ba44479df246342c0815707461e4c2238555116e15548c681571f2a47ac6a344478432089c2a9918d0ec2374c9da84471fa640ac77290392136163c8484ef9a31a35ee7c985809a6b055c77c4d099af6024a497cd091a9e057c69a458f8806163c497894c9cbf397c25b40f58242009407a94949cbf01cc72f4defaade575a60dcdef183539f657e8a4714c2110c53c4b85971e4efc53b835906aa2e1211fc23f1cf93d4eacc808922d13cde79b904a9ea31ca4a4087409e9b4df434996092abd3cde79b901a9e570e1c7954ef79dee42327a5c4032392140a6fbcfc31dc639ac79c92cd1bee3f127a4c3951b013d06796902b1d5e417c7a78ff51162090c06181d12fa61f4a79ed0f700c93cde35f905685031ac414086d087f70fec7df4f33806200d478e4f258e36257404d87509d7b43bc9da93da9c4f2ffc9354e0d9c1a5dfc7b14e0d82c605bc7064d779f623ddc0b08e268f9f075c08c87fd1aee3c9413c4119901a1f3c18481191d793ca636986d1081a1ab41f54f038d5a12da06fcf0301be08848184f278c4a1c9a78dc6d32b320084a72979081bf037c7d84f039f6205b47814f19a48e) (ReplayFast.packedGroup 6 0x16d431b85092ff6144428985d50cc219a437e86ff0cb21bc466f8cc500ae11449328157246a4fb43c9803b0da22a8c686908f188a0d7c13b44518c6e142402b866119be33142ea93f32ae201bca6e908f02ea376202bc6370cc2337c66285090baa167c2d985b52ff61bf437f86590de22f3c2ec93ed1a261e4c02b86cb0e9e0e4c6aa8aa280af175431b85090b6616d4bfd866119be331437f86f10dfa2f3c2c386c527da1e4c0a1859f1a260ff421985d90a22144c01a874b00ae012401d892f0fc64ce411386f9091233bcb3b884b100209d47048cec80af18dc2cf85d90de21b143a585d50a1216cc2da97fb0cc2337c66286ff0dfa2f3c2c393ed0f26050c68983fd08661444289803500ae53b422889132cee00ec3f486f9125d1e4e60f845919f11b1637f86f10dfa17545e7868fa6fa155a31dc5d50b4d18de37891da8c1f27c42ab45e78cc219ac32c86d126ba232a2eccca92a3e34c40b38d028bab1bc46e9859923b5170e69c8ee119aa05a469844d589aa356a2a1c6f12af25a1c3a8454181e62c2229dc01900be042a295cbff16c90026189800889fb2b8450385f714110b96330865905c91396110826089bb018c030885e82d7358468f816b044233a226ad16f1a8511462288d5102523482228c1270266348a227c5b10b662bc4bae94df15d110b658384db22490f8e74095428233521408c41d583aa3a5a1d3c7071cf10c765c3887a85cb135c172430186ce0002179cbf11d890b962288f16857b546466a8d5302e2340a13ccd7505f5025604a853b02a90986a668d5a80035274000423582a229ea10cc52b0c6202a42ea808980465a3a039d2bb1bed000610c807321de0f8c3b1800105120a3c146829d01124ed411a8caf043a089410a8111021e534c0498075003e12941cf80a91cf610ac22594d71c021e4c1d385d10e4e44a211ac07304320004146829d011237ea10cc00100e60e241c990ef021e4bec013801f23590226a7c807380e6000406e899507320e449919035000209ec11a821d04320f8c3b1807301ba265404495d7072e0e641c893231bea2dec594852f05fe12dc7ed844e846b0004039839901ba26541c89323206a000403980dd132a0e641c882352bb24dfa11ac00100e60e5c13d80890722450426a4219851e0002044c073000203744ca839907224c8c81a800104f601cc1cb925f029e0e4482f845720a501ce039808901cb31ac7838efd1dc502261f180730a662c32039c00107c608840398d80800300040728ee529a60222078d6610da61ab4ab1408987c602242bd82350a2a205473140a594d20dc451b408981e20224000831d046a03941f1855b07420d4c113821906d608ac0528fc915f22bf457d84751545029684c852f2c4602949f682630b060bbc5ca84e484a73ef4789815f1f05029684c8f8b0a621d8c2f9975d0ce61ae429887630ce61a5c2f9852f0606156cab285e10b06113c250804927f21c14129844b014a270a129c42d13ce2f92078c3e30ec60004072823501120bcc297831d06360e84369836b28ca160cb1180f1014e1562078c6d3137613940248f2727f102261f1823500020e1c76e852f05da03941bd950d05d603c4172837d06de1d8c12989bd04f2431c87b808908ee3f24130427998d609845a589db08fa09c443c90d301610226078830301520084044827921ee1a4c695822e84f331ac1309785171e2d2c35f84811522294415e896284a70c6c34486d32f22597ca7a86ad0e06160c4be85c70052183c79488f8846b039458480f301f250c4000823506fa0c0211ac3e30a662c3400080e507c60e1c58480f30a66089c2c193ed09723d02072c00104a6039487792a7004a03bc13c838f06010396129800101ca36041c784dc81cb0f8c12980010a66039411a84dd872a34d2129c00104a609e49919279071e0e5406a94d31e7a135675285d92be6115e5c783c988ae276a13cc00129a63604129c00107c6443c2998253072a36a2129c001221e08d603983e281cb0e3c795400187c60004072857b26460df487187970d6e44140d2c13b01e90466369942d0da103966cc800080e714ccb9740018232156c1f18073034a000407282532312431c6f7932302f243dc31d82352b323d4c3498021135508d660d82351d39094e0728001034a04648c4932300e60f8c3b18df50a6214bc12980d9132a575c13c8c390c72113c5ca85e10c760e9c3478fdf0112568417e86f50ba909e613c90c11a7a059c79b43a78c7218ec22785e11c3d094e6fa918926463a941168b89182218ec2e193ff1ce61562072c36b00e604640d2800106a64624991817907c61d8c2ad8def04a60364113899516f6300c74f80e50a5e15642258093074e0f24b7086390bc2113a1e4c55b0e4e18ec26e83c921823e7477b84ad15722aec55b8475152d0e9e57c8ab515fa4bc457d425387c601cc08c81a500020e2c6f7918926461d8c2ad904d1d7e0d0c2ec89d901a2075c129843308561a5422a8e83080604dc11a86390c764ffcbcf85b91bda08c43338091009e4aa43d687ab04861edc3f58de70d8a39c2129c00100e615646f9423598222be439d8e471f3205947984001834a046403983e30a7614cc29c823501b2021c4ca95d700024fb47bc814f23124c8c82990911e5a426c81c82531696100c7f182b70c72)) (q (ReplayFast.packedGroup 6 0x3c11bc03b0cc21bfc32c86cd00020b74191908f089d08be007803b060107ae01d80fd0826217c0f1800f0b6616c431882e52ac64faa07ec6590cc2079c36680fc829708bca8983a4801f00ec0a186610b6219642d9800f02962db40f5825b29121b2c11b8ddc84b71bfc37886fd0b3255e45e78b6d0cd6196411993b506d2155a11bcdbf19d2258421c85d483d7052c007859f2395052e007859f029607acabc84e483d7003c32c814b0cc200ec37f8237043a522417086cb16f6003c0a582370b3e07ac1c685b30bb20b4c13d90a6846f003c0a5859f0cb20e94335950e8297003c8c082210cc21964368814b0076089c1b38b7a82970d7c0a582d3070e198433585b30636429c13495870a8e055a0a5c6ff0de21bf40078599179e4df40a581e71a1a050c1dc8da30cc219643688cdf198a167c2c386690dee155c18d84331f82029c501807905de35e42838237187a0b7c611812d1ab903f601d814307724f5c07e975c83cf00ec33085b10cb216cc368863081fb00ec2d885b318ba0baa02bc1e70591003e9be800f170e03f2007c00f00ae03f437f83f108a103f602b800f01fa096a1f8c39107320bea12dc6ff1ffe36341cc82dc80af003c37f85e700ae096c8778eeb09a9096e2f3800f0cc200ec37f825b2cc23bac1cc821d16f5096e33586592a1e075202bc5e7001e19842cd8795198a1bf433586ff09c6015c65690ab0a8e2d8401d814307721bfc1c782dd03aa4f8c12d4057801e166c37e84e30bce015c0a0803b02860ee433085b10b6616d4b30863109aa274c1f884148bcf003c07ec395072e075202bc6fd09c619843ca8cc50cd21bfc2d985b52dde03f463983f108361e4c0a183b927ae305a007c05716da169c04b800e8bab301460345b79ac205bc674400f801e170c02bc00f00ae150e85584e59ac2366c0b18d4889ab19ac32c951503a9015e00780570b4e0946299825085d700ec2d885b318cd094633590bf02ad015e2ec800f8b4e015c5b6800f012f14cc2ab400f80ae0bac228839304a219a4335800f012e035c9a380b888a319ac32c81d52a2608c2175cb6d0b4e155c2998cce80af015ca478b8704a2075601d86610b6219642d986d10c6236c202bc5a7007619842d886590b66114402b822122561b443cb8631198a34342ad82ea80af0884219805703aa161c01d8143077219842d886590b661b443188d0d15f253ac0f384d505de08dc16f80431426358c6be42df807616cc2d886610cb21b443188d0d05be050c01a805b109a123c6df44d58cc219a437b8fc088a3169c2ad803b0cc216c432c85b30442155c36885770c62331468682eb8b6216cc5788afb12fe2ba2045c143077216c42d9948d01150aee6cd8d1f057635c2173c7b92b71026e284809a859319ac32c823083cf050c1dc86fd0dee16c437881e7059216da16fc9f91aae03446a742778a8e5442130c2eb05cd07560a183fd07fe36da02bd5311b7900ee31b803b0292015c9b286610cb21b4401d863700ae16c42d986f126464b1c8ea416b8136145a01dc16b007635a416f416b8c6e015c37e85b30b6a05ac0ea809b0a1a0af42ec95ef123d07560b580570cc21e542288cc482d718dc02b865902d6026c2ec895d2b4e2c320b5c0570cc205ac15e826103aa333a0b5c6f100761d3c31b805702860ee4334816b010e09dc8768f7884ef015c299857c82d717643308583070e1e5a01dc63700ae1d2c209816b0076051428b863700ae1bf432c8f250136150c12b8276807718dc330816b0f2a331402b803b057a316404d8cfa807718dc330816b0f2a3314209874b00ae1bf437f86f108a2026c64f850f0bb20b7401d808729ce179a228ccfb1bb105ae0b586370e96015c0a183b90cd21964228845509aa3c9404d85590a86405226ac63702d6051420980570a2d114631b814508261d2c02b86610dfe16c432c85b30de20b7c29d85170076026c36882db03d24b1a16fd3b50c6d05ae31b80570cc205ac15e8261199e026c0eac533225638820b5c6370e961bfc0b5863729b21d2c02b86fd0cb20b7c26b8f25013648e42ec81d52b4e38a20eac6370826015c33086590de2545c01d86d126ba4fcc0ea8d1285bf539c31b805702860ee4330866b0b6219642d98ceb258e1b4416f90371956139495c42df8cc215f42c185330f2e0e242ec42779b2e356a0b5c2df044e0b7202bc1430cc21bf437f86f10b0e175402b816b04ee1424289957902162f3c00f84510b3e1e54662976919c637346dc8d4308b233dc1fe84391b09114637f86f10dfa17540b582772af22f3c02b8143077219a432c84d508aa183a13bc63b02d61bc43a8951300ae19ac32c8399046105ae6e985d500ae18dc2cf8c590cc2337c66285090cb2333c15e8cdd04ee1b2c0ba816b1a1909de28885130e9609dc149923284ef167c330866b0cb21b449ae928b0ba5015e0a183b90cd218dc28980570216007c13b845101b23de2228c6370a26015c29d93b50a22267a13bc6ff0de21bf42ea863700ae55e45e785b30b6a1424bfd866119be3314347928f27da1e4c54c8a97154e30ac54d405780ae09dc2ea85a480171f943fb800a84ef19a42ea80570b6616d431b85092ff61444289814307721bc406c90371ef2545cac3801f007633dc6dc8d171b9a36bcb3887e307fa24cc69440578b66) (q (ReplayFast.packedGroup 6 0x83410dc5750aad083603985a70ab622541068689297e0a3c5b986d306a617cc5818a93043608da106c00f00e6169c2ad91f90aae14c410693372c92135425a8287952a28dc5288a6915062a141b8828689ab0d4c5b944b58d022254508876b11a6233442990a9096a08de34494bf051e598434b831f07460dbc59182370f2108362d385570a66083225aca6715762bbc5658105078612d2106c8a3063e0dd48d28755041a2eca228d1ab15a10bae34d8b3f1a09093e522837114ed035e8a0800f01ae093a173d20b24ce2a02039c2eb05ce01cc22885570b4e15dc57e445188a2169a226c00f15f203fc57d8ab5151e4b244698853267a1134562445181fe155c2ba840195f22bec55a8a8f158a1004964407385ce0bac03982910b4d113e54a8b0115962aec6d992c8889b340475e441b96b6094c13b88cd215245441b795dc8803233485488d310a64cf48af8a9687f32b1c8af8aa484ef341413b913c8523155c2ad85330aee15d41488a9516022b2c55483f915750a462008aff15722b2414884ef2119100634d840104a61e2446f87a3227a4be438389e315d51006088810f29a601b400f80a9188e2dd47068d77117209bc39d8aff05be1dda1fcc4ef08f24232175c3f105ce0bac2ab82db15f2169c2ad8afd15f62984551835b08e906560ca81c487e30d9c0584387a4622c02175c55700e60baa191c6012fad0c3657f8ac914ca2ae453e845d15e90bae2d3853304c10b9e03981fc85cb1cc462b42bd87ce2792130cfc901df03941108d8080e701cc077826084ef0d644b642618aae169c2ba85770a66156c2f9826104ee17cc13083671bf509de98b84772d5a09da130c111021e01b400f80a9057a383413082530592464a077c0730b0e155c3b18b8728ce169c2999337170e044408794d300ea01b4013801f07d202dc054800f1bf603bc39a82fb28060e246f18b751aee04dc0278d111aee2dd46318e8107f221944a692ba85c3455cb5f42df952211e455242db8aee169a10cc37504310b4e5198a3d127e28ea164c8e111be214c3d18bd714ca2b2457f893f15710af65808a9516062b2c3a18aba84c32be45628afb156a1d0c54742538e521cc45634251952a11e4554421986de0dec10c8a67160629344b48a7e8433086404f87291cfa454446f87a3227a29f4525844314c9086653d8aff156e236c52441eb801e089c11587630a8a3a7c37989090bc60862039c2510aae161c2d3857700e502c6189901680e7155c29980e504c2155c2988533001e155c3b18f331b023e2cac382211d3e089c653804f210e02c44bd86b504720dec31c83a304c60fcc20682ef17f601cc954817f03a21f747b48e7105ce3fc2058c00f210e360474f95871f1602c435c83870bc6094c0478fb700fd02c60078d811e32421cac38e9f03ae013c35c89bf0bc607ac96680b084c3155c29885330ec60d3433381e71b01094612882610b4d0aee007933e85232a9c23c8a92850f0a6487a42618aae14cc6c0425b8dea1d42128c2510b4e155c29980e5001e155c32b865d0ec63a7a128c5570b4e14cc2bb80e50aae1d8c29882510a66088418f87352b0e013c2e483a3194e421c78c8f3306f6495c4df8d08845f2a541178aba84a3003c7008e9f1d7108de3988ac2845f2bbc9f28b028437238c46f888b112e1e8c10d91a315822b9c4648a9e84372ac49158ab883d73ccc6849087129a3c620f3c00f1d3d0786093817e83ab0d5c59d41c98aca49b20a5c6a91059050e148895881fb04a4186409f8e0e0a1a045c1e104c1015e2b48e6e807700cc0e44035813e1e82007cdd3001e017c01a805d0076167c0c24035801e00d402b808a8077003cadd803b09ba013402580490b66372c69794af1e1236d2045c03b09ba013402580490dfa16c42d98c9f0a3a106c4fd89ed13de27cc2fb8dd72971015e01a803b001e1374031830100ae54b40a5823680af00ec26e804d009216c42d995bb29ae27b427e8b80806b003c01a86fd193e017c031803b1c9900d601d800f09ba013402580630b3217ac01a8d0d00ae022c6cd821d0b6d015e01d800f09ba166403185eb006a3434026804b0436022a01ad5bb0076137402680490b6216cc4fb8a151446537c5c0400fa6fa050c00780350dfa03f48558256806b015c117803507324f8c1cb945a80af08bc01a821d072e015c33086590d9607aa02bc22f006a003c01d918928e100d601a90e900ad050e5b6825a80af00d40f386590cc21b3c01d85b10b66343457c8ddd1b3611341ac819a806b08bc07e800f03aa079c01d8143006a198437e86ff0cb21bc43ca86cd00ae33146ec8d891a3e37746748d9508021c9461280c902ca04bc2b385651a92548c6bf80430f5a466c3de87d12b1e22c467e8a0b1a5d0756007839501b2575c0ea422f801e03f4128828f045d002e00587a884b7003c2ac4251801e03f433086590da208be01d89971bb236fc2c68d6083d7377401d814307721bfc2d885b3291a0b8415d8b7881fb03f40f580dd13262f720f5c0fd0076003c11786ff000207ac16d821d04a2170a0f5c1eb2a2608bc2a1945a83d7003c07e822f029700ec37f8001057a087417040fd83ce03f40a5800f007607ac8c4952c83d7196433086cd0076343457c94eb2a264634164414b845e03f43358659029503f607e81eb045e) (ReplayFast.packedGroup 6 0x1bc0f296f685cf0b9c039452994f2069c53042e78a9a1524a4e82e704f60dac5a742e78b4e156c3b5878d0a522a3c2ad826711be45d4543855b05cd14a639487690d521e9c41f879111be45d4569841d2202592c29447a78d521ca413388e311be222c8ba87a714e22ab422196bb14b22cf456747a7883a06b4294879382a229b23b4c7290ed220fc596916d166d1da613388df22ea1da451f478d952a1dac57e878d15b2156c6c1841d0a5221c48db8abb14fe59e40fb8aef139a2cf4533478d96722cc46c1967922922d1a3b5c9f115f22c04548869b0ab627c433d8a4915aa2adc53d841d02a20dc4b2086df25350b9e541849505cd1da68808a3a812f2bcc04b8a4914f616b443681f71fa2226a3a1d69109c51c961479392861f075c8f1830e8e07116454d46ff956a2b1457c893f14c11bf68c283a48df315b4553442d82a229f2007c00f0859024600780908def003c90c46f1801e3802366c00f1d511b160078eb48d73003c5cc46a3801e3052347c00f101119ce007900282bb003c0ae466b801e2c1a334c00f22c11986007958a8cbb003cb3f4659801e37fa323c00f1fbd18ee0078dac8423003c1084639801e2ca231bc00f186518ae00789988c1f003c41c460d801e340221ac00f086917ae0078c888bcf003c50042c5801e0b122f1c00f2db1177600797488bb3003c88545d5801e59222e4c00f22a5170e007960a8b6f003cb0e45b5801e26122d9c00f2ad516c600795808ad3003cab44543801e510a122c00f048914be00794488a4f003ca2244fd801e500a27dc00f2185042600781088963003c8974401801e19ca1a0c00f0e0508de151837513d60e8c17c82fb023a392a0f3c1f724fd072e395860c80e70d040f380730a8e2b5c2d385790a8e08dc38881cb2bce528456a8a9b157a2b4c9618ad08397072c2d342378a8e2ab20e5c579046d010e44486790e221a6465f885921fa5b742fd81cb008613ec29386c08683079c03985470b4e15e41a08aa712962b24a50837d10262bd420080ad14f90d060f385a70af2156c03985472bce0df4200823706821c442588a6b09fa2a8a1a0cab714da0d0455a44fd86b231e211bd0f906fa5284af39801063e08da200d645080112c6912899d10de19e446b977714f110061518383255e43e49c190e311ba09e45a281c4868319e438382da846f1c743aa88e707463a2414480f483cf01cc2a3823703ce2b5a148caff06822a9c437856d1c31079e0f382370522169c2ad8aff06823894553434195725d4c55341e7846e01cc2a38ad70b4e156c0f3823705222ae4553922510de239418f949d2356461c12d8af506de467c5a14277823e278211bc2370522079c039854709fa09dc2d3855b15aa2a6c821847511be0d6c3d18a5925f25efc567427789620d04a4e84b115aa2b4c538892512522ab454d8729143219e434d827706b2236c1ed836f11aa234c51f8ad11132222431991b12cb60f9c3c6434191be1e8c200834089fb0a4411b84fd0b4e156c29788df0f4e22043b4835b029a2954b42835914d914be8d5852f0e52410c97a8a968a5f2a9457992cf290a2baa27ec291046e13f42d3452781a2307227ec55b09fa237c3d18769156a38d455b44fd896a19e41339179154912d657c90431545100689e92f9265e325c1b18b6e86834be43b6835306b22f645dd8008846f0a440f3823700e50a568c188bb06de1a8a11bc5472682169c2ad949d046e1a1c5c1821f297e005452c8a71147e3a6c56840158b1e0d0414a815121f6320451c801514650a56535829514e90d0654b8a6d156218ac51d42378b1e0c7c3aa87510be61c1438e8341046e2b4c11b8aa3052a2ba21a0cab514da0d6411bc9af046e0cf634d899085230a44581430d8d0e52fa16dc3590a4d0a46039854705222b62164c28f06ce0d02148c5a70ab601cc148820d0a8e2aec554922510da21c44378897236e235c164913d15f90b26580821f2cc20a3c52686970d5a1b4c3368af70be64fb439585dd036652746c18a7f06b231fc0fb833d14ce0d9c11f429183ce0a440394095812a186c22a42918a8e4d042d3855b15b22aec5338aa9265e44dc912424d917a191a106c7070e2231d20f3c0730a8e16142d3410f98560934536407380e60b6c2ab4097952229ec56a8d4b158d01ce2d380730ab6025c27e810f03ce155c3b185750a5e30c41dc9661051e1ab43699475096a5efc1a9830d0a85079e0398097021e589c14794750da5043e10685570a6215d43b1855b021e3e2c6c080e50a3a0d4c0f3836704a60b2434b8788821f155c2ba80ff021e15a42008291293651d22b4c44f160513f604b84fd00e5150e54a8b0315962aec53386811c7113f6b42810f09f914761288afc89fb0d7c07244e588062532271c023005210bc468410f821e044401380750799083618f8b4880e70834af3807284374e149b5938d17dd0836106821b0b4d137657f8ab719c20fe2106c00f0aae1d8c10680730b4e156c299852f0a62598414796490cce1ab436984e5096a0d4c1b384dd061b1d64129830d09c629ec524877914c5137626e8b0089cb5a141af82ab01c9135626a8b0089c711d454b8a3911b629aa26ecabb15962c0c54a8a67020a36cc8bf44d5957613bc56544b5801e0a3cbc983a5074256042e38726846f09bc8e9420d8b4e)))) (q (q (ReplayFast.packedGroup 6 0x1d2c21a89710cc2151c2cc8281051612dc41b931b18a1025600e85b10db218b431186872bf6463c04a80730b36096204ac6af0b621b643118cdf12e1007618f801d0b621b6431186f10b3e25c200ec05f0096007402485b10db2188c34380950de20bf44b895a50a121d14151829f0a8e04442cc815d231e0a2c41b4095808e16c46f08019003a012436c86230d0e10cc8fc86bb0b0e1cd43a58747063216a42d385e32b4a151c04a8bfb094e12e46858f4b0e9116c63b5877f0e05129e3a38019003a129c2d892090b091dfe3b5804b0032007402486ff0db2188c18695fb23f213ac284959d086a54a46b982fd18f60dbc14b82a3053e5ae4482895114220d643bf8599173e463c42d828b122624f448d894512451dfeb3d8c431db91dae36c86ff0c5e029c3b4407380e616a23b4d5fb13a2273c03946ff99161bfc5e286d90c460074381859f2b4a59ea381c31f0de11bfe36c862d0c5e1bfc4e587030a1256741c88d728e0751ec37fc6d90e8a1d1c64586f18092012c5d146d9851e1b4a364c755073216a235bc09b0ea51aae35b87968d4b0d1c55146758ea21d5438289008ad71c442b545a3807a168a334c2250de1195691d86608c7b13ac6d2406f86ca456c037463787ee10e44c3898a8b6f16dc92246078b36166403945eb8092492a2e9c5330cd115ae211880e89bb00043c044cf81364cda264c67b2d7d12fe43d837d28de1e7414f831302721b6222ec7070e525d2a22cc72916ae286218ec31d0161113e4f89665000257a2226c4950ac235ba20dd1ab15e10fc69dd91e686171ab4b30429385261b42178c36b0efd0b262b284f32ff90a162fd8f4484cb04a4ae2830a846f38c40b48f82811f023c80f421b8d3a227210cc72b097d080610282008243031423286aa802b02dc00a803d0147141c2858292802b00f432f86d3016e142c2838599024201fc3b382190a8e2f1435680a30a162f1433184350be6141c27583f10cda029c4f586251b4e0e941b78353043600543948ce4802b2b54552856d0029086e55d8a7f15b229343eb8aa88433266c2ab849d0a8a4a8ca4e899b093a151432f86d30e860862051c2a306ea08dcb22834d04f245ac95180f3014600aa10cc6890ba63ca42a084e882434e64142919102421b4ca17803c83d71c1ca5940b7816e57a40bac59900790486142919106f6070c13240b7a93a01fc01e82c9016e151c3b3859909d61d0c090814d2af2393c2678e3b07ea37f4ac4851d09ba3a2c0ba90fd14d622bc5508633147104863b3812101fe4ed45c3844f08361132090c7671dae36040728eb701520d4c2a28367003e086c38082192ce2234c17d81eb10a6048437f40b78ece52742ab84331dae16642c381570ad60514a9d80530a36007c1f9828b016e42547598f971d163612164c03d00fe16641648547293a116476b87432d320bc40a68e4f08ba1324ac48e8b155229ac51c82531bfa314a178c4591b021d8c7168ed71d6e17ac2a2828f0d921bcc17882271a350b26a4e803d059215ae2cc828b02ae3152164c2c92769133e76b928a89930a141bd85ca88bb4adc5cb93992b3a1b4a22cc76308690bc6369959d07490a1e33a87070be652ca090cfc90726039203fc287007a1664af485110a261d9c284812100fe2bf42758abb2bd20bc42498aca85e357a453f87110ee6234c42984b3020a267c5334121863e1d941ba95e311460e8c330938b0242392c38e820f069a009c06d952905e2155a03fc07f007a1444289831f08b214242cc845d02ae132463b8ddb086a3152264c711227a233485484c9099e29ba264cc2b0e6228fc8a8837114e1117603f869b007a1444289831f08b21424275854708ba0dbc264856b119a42a48a78731155515ae33c876f06a6274c1d244c98d361c4489e88d3119a214c8548cf5229e1b8439884af0992133e46d8a3c89932e4453b83c3103a2ee222ec31f1b4d01fe143803d0a22144c18f84590b3257a4284876708ba14842ab807f0eca0dd4af188a3074619849c581211c961c741a6802701b654a4178407f80fe2b142b58d87114226cc31e8649134a2c5222ec28715a62ad4143803d0a22144c28484eb0a8e2b1454784930666267c530445993ba4afa199c71106664d22222c71125f90a1e01e8513050e186464c405787ba015a145d5f905161c0a173c10514b90a1e01e85110a260a4c36a874b07460dbc1d291f90c6e485c1ba852f050e0a7c63e82d397da0bf2143c3530a262814bff865f0b32463c2848689050e029c3038142850f17cc267828705a64f9453a423193fa5014050823085a7284414393e5153e1114521428babf211642b58a9881e3124433540978d365f9201ec073007a1a94af380970a9215340788b9317d61d744f88bf92cca52845ce8b5517ee11745fa40f1812e152456989f115aa57a4a508b9d1536156c5688abd0832132204bd665012e15345348a5115060544082835506d6598a04bd66521f210743ad85490a9a57a44f894a1173a156c078910110d621c44378853236e1bfc33d809705a60a2c0fb89cd0caa297a145ca4f127e29ba078ca55156e2a5c5368d67155500f603982e70a9a599434289f126fe0a3c1b58721074a5e4c01e828b1356008474380f08d4b01cc2a4854d00dd19562d686a50ca901be1b294370d26080c9cf92b91356) (ReplayFast.packedGroup 6 0x2afc39887630d121e0c147921b15ba30c45208371063e2a745b3978707ba373c94180f114b500e63068a5b293a27c4571835b14e60a646188a41070a20648db880511b22abc1de922b033200e456d412d98fa031e99b91f9086902fe2f984eb0ea502be44484bd161e2afa019d1b1038618cc35a81bf04160f9c4ff89fd023e4e3a005d56f013643b2003c00b1f5602bc79f8033205204ac0208007018e3bec0a0918d053a388c05e80d5204e00bc7428403025a406c1ca90190266444c0868f71004e038405f81151da63a3c3e8902f28560bcc6614133855a0b541f1412d80163eac00380c71df60a748c68e2302d2584c7b840c7818e406c09681711c4504b6063901b00163eac0038033205202bc79f8ee520320adc071811504ca1f345ff87c6818f002c7d580af1e7e038c1ca9019022a1f4c40894ff1fc2089c711902700163eac1ca80af20323cfc07181150fa62044a7f8fe10fa21efc01990291da640bc018812b0082100c065919b05e6063c0638e8502ca57847b840c780f655644c4902304723b6a019c00b1f5602bc79f80071b16052481580c7203206148c4902701aa03647428e230c1e3bec0718343022a1f443df958f08ce40b42998032818f001c0058fab006f05248c4831f0a3d00ce00396031d1d002e0058f71006e40a400395791bbe04f49f6902d204e3a14233858d1539002e01b9029026605e40038d8b029a031c0b18c6320da4fb49da901b2a76013c16a948f0c1e007c7f0901900e20fcc2078413015200cc0e99021205e10cc005406d89a619aa01bc03709d605e4003902b00da388c631812d02de406c1809243026901b68158037000e04f47b8906d02c62e1c80d8f3f0602409c6e284b90986408c1748d8b09d601b4a47875480db14c418486a300da15a2184c5e128490ba65c38f3f006e001c6e38dc4827b40ac00385330c36209407d8efb02da406c09ac5d30eea569a01bc179205a00dc25c84c11e7e04e48438ddf027a1bf42a04037800e40b42c58abf09d6362c09a8f3f006e16dc0494037800e3bec01b9026826b001c1748e85204e162c09a84032a66218ca67416b82d6147a163c40d1db61794720412d9c463eac6ef8c6302de558480d40afa04e04ec00381851dce02bc06c8342815f3b9c77d813b000e17e471180af20320e540b8901a815f04ec00385f91c46265406a8e8500f6462409680cb058e1ef405742c79dce3bec097813b000e17e4711899501aa3a1403d804f231204b40658c210062203474c94ff205e3f84163901b205602bc3dd87b506120d7caaa94312b9e4082184c60d06d2154a163c12f06a60c0c15b839d058e0c22096ce8508ce3a3c81695c709be328a042c22d05363fe45e84007800e40aa040c1db0915001e0038f3f0b0e0204814859f170e3eac8138efb019e04b420b82e91d0a021426c902307ee04848ff4417810240a42cf80071e7e2e1c25c9553210d02167d580071e7e04fc0af938b1ee102060038f3f009213ac01e859b010212e45c380071e7e30847b89027080640b477d80851c464fb40278e851fc6119c9e384170f7902160038f3f18423232040c0071e7e0124275803d204e100c2cd902d0b0e02149f6804f1d0a3f8c23384891ee202046c280af08661ef4acc801f2842105e77d8417006204c480c81672036089c74087ac891303cc65680872cfa3082042c0071e7e0124275803d010a03545c3928b068502160038f3f009213ac01e8e231d4600bc2cd902d204e161c0278e8508ce02141a18c212b1e3bec098902d08ce100c27587bd0f86218c3d6884d0a0613fcae8848d2fba10cc30592ef082240ba042c649000f409c2448085000e40ac29d803c891302146c58434810b001c7d58ddf1df6001c7d580852052057c7b88007205616648168489098a408c25c8fab02da406c1af96912b1112260038fab019e049c2c391dd1161021677d80071f56033c81584eb08064fb401e8e85009a408c7478b20800f161c81380071ee203a4815859b0b3e40b481484c1080653ec03587d10f7e122477d97dd02ca388cad0844b010a565c70744899b1610e60a08111078b039c2a143b380460ecc7bc4007a05658d477d80072042409c2cd859f205a40a426084032bc23a147f189331162408c3e89597106610ccae84007877258d400397dd0b3e40aa003d6351df6049481384390b0e188c00393ed1c463a8c815859b0b3e40b42539028800f409c311843907fa161c7428fe30912211c42288290f720f1400380ae8c47578474284670c4510e62198439195a388a324cb871e7d0ba65c393ed1bbd031e06380c10c92388a163c2f705e504ce6c581350266049c096902920323cfc77d80eb02720ba416384d3068119269f68e848c4740b42cd902a8bc7038ca0682b90f91105e77d85e3082e3dc22f1c14701b2021c656838f20560e542d8c1850a8e05540ab80f92609129e2608d90882f059c1ca901a861b07bc4dd42819c8a38742c58e3c84b305443f984170dc21bac437962f0ca6192440f415d8306060403c4095812a1b4c0ae8509012a4814379957f007a1b220aec509012a1d541cc86d3012b27c42848095191601ca04ac509003a2e0c2f988ed0bd6156c485891b1256221c49a401d812a00742d886d90c5a18bc311830d0d0e57ec8fc86ff0ed201cc03685090e8a)) (q (ReplayFast.packedGroup 6 0x5c03f4293802e0a4a05bc017016d00f600b803c87c7005c61740d3802e034a1e7c01709c508ee00b823a8743005c7784377802e18921b6c01719150d8e00b8dc286c3005cad64343802e256a179c0171409083e00b85e6836b005c107415b802e06d20aac0170da9042e00b89fc8167005c4b3409d802e27d203cc0172aa1018e00b95b080c3005c4ee405f802e274a02ec01713a1013600b89ce8097005c4e44049802e2292023c017138900ae00b802a8037005c03c40198f3a2fb468e401792260d84024805f00ba011c0c28019002e006c1e7857f0a66152c29d80a91b01006e023801b00710126023803912a2012400dccc7127a244c00c892300362504026809c8093012400c80470072248c00d894100be017403080632afa15fc5d0853306b20d6c235890480930064023801b1282248c1e7834708d9011e0238599111e244a023c047246a14cc00c8488808f006400d805f00ba01840318047128223a4491850d2af9011e48980191246006c4a0855b009a012c023894904ce238c470889711125e3449e891b220617cc2f740478032248c00d89410ab6246c02395fb12a21114bf940478a760064491801b1282017400b80a9121611e4262859b0e91006600d805f00ba0134024806100c602cc4a080192afa244c02384e70ab615d4281892b12365d4c43788e504ce27c44a44047922602cc0268047021648d42ba8e8a821702cc29d8913009a011c8678e8a8033006c4a080b300be01740268019002e011c0308063198e15e44c084371e7624f42f581551292244c2fd853b1cc20f8c1d082e91ca2119c231859f02be399a059c15b02160bcc1a180b3079d0bce01c801b128214ec1b1898111da42c41e780030a660bca0adc10b0a760d8c00d8019002e056c4a08039079e054c05988ed00060bce489847d1379056e00c80171302056c3c1853b06c6006c4a080391256241448d8151122611f44de8ec71f0e04142a9836d05e5042e00d804d008e042c18085eb00063a2c4e3410b86c6116c0858019002e254401c8153120a0d64072953b24b1042e02f80190216105c67382a10eca039c1b1801b161a3c1407295170892191c91a83772626302220bc04d008e000420b445b86c6006c02e804d0096005c030806311d6119493790f70cae02a422d96ed0a76334c63789408a1b331c2bb893d122624ac05683431209140e4a8867900be017403080630af215d4abe892b22f2244a1edc69d07b5131602680491cfe422a244c46d1245105e745891286c7017c02e818484fb10d416e401b84fa48d4489801b06c301340238e8a803709f429985030aea006c02685e91226248c8aa893c8037006413e801702a6156c26283610ece244c12989490d4e1c1c23a878906b6237c47e87a30dca0d8c93b84890036105a281c27d0a66579c1e744c5abce017c02e806100c655f2235d68511f909f613e834d040609f6af3836100be017403080632afa2414235827d11e911ae46d891a86c313144a8836123421bd41ba91e08037006400b846b0d5a006c2e481552d09131626289f112a113164a8827d26c6579c48288f511fa252402f805d00c2018c35e957c88371594bfa841a898319dc58944a78bbe164224fd0e50f1109f60ff827d0d624942235c04d009611aa244c9b125f2269a236c04d00922cba235c6130bd91196475877a886f013402485792c2d107e82d846520b1105e02692f9210627bc4e08a0e87e3099c39483f087c7013402390851d62119484943a1809a011c83e846b1d4d0d0e1bc82a323c10c2634e97a685e7113c53342e99c0a3ab216aca9b15022a5c24f8a9e84cb1ca4a4f8a18837f1c64999418b93ae23820b2c6af0bb1058e34e841908f211c209ec59b02e904d60fb8c268267075c0ed86c280732d4c403803915c619e4057855b12620d6455787110ee623544668899215204cc572869b0fe226bcbf991ab14820dbc55f803315b904ce5718039155e1dcc46690e711a620141ac80930cf204cc057857b157e0d1c249813515ba1acc09e8a5b05324b5c15f83031a1e2b6c1e18a892f3e29040c597ae827b00e409980af0af60d1c99b8092826b02bc0998a9d007215ec1a38abf0ee6235444b88d301265c2c46482990be6518c52d4133812604cc3b0949d1a8e29cc56680af0ab627c418f90f906fa2b8c20f8a41001e0d6487d81f7139a296a099d49d1a8e2b34057855b00722b944f887ed15c502be0578a4116a62b8ca4e8a7306b200e433c87f115ca0df4a4e8a7316a62b8c1ac80390cf202bc52087f10f322b92057c0af06ce09ec1bd83a10162463414e80d52be502be1bd8a5b02662d4c5718713293a29cc1ac80390cf20dfcb298ae515ba044c2d6872f049234cca5d8491015e2b8418f81350be617d456d871d0d6e33ea09ac03916a62b8c33c846d153902be5a98ae30072092446a889711a61c4ca4e8a7305321d5c2fd80ae82672d4c571949d14e60d640998763136e351c69d413384f60e840428ee5073900e656f96f915be024c01c8acd13e22b8c3c191f902662a742c0973d2c4e2b6c33e8135266e296c1ad8437155d04d65668ae31262026c21a850d0a1e2abc2a98b17086e4c8caa88e3e82671a24147921b15ba00e45668783157e157454e849b0e5e5f64ba3886d1086225c618852d148100e6a4e8a730072) (q (ReplayFast.packedGroup 6 0x3ac0d49567161902be2f3804880974fb40d44049800a3d0c0758f0d009201c403a840f0816104c82490531826415c823904b000a3d0c0758f0d024a00c43e888312b0a4154025848b01020764818901b07320954072404b819e552c7dd4049a09600147a180eb1e1a038c09280af029236ac28f84b90e6a045c3e987d110220124818804b01fa401c2bd800703ae0c42024c0051e8603ac786812500620104024874b000e415c06884051369012e15680051e8603ac78681250062010481892290096001c06881d7233656f420290470322415a090c3f7024102be21c8f811f7603ac58680af04ab0954ad380e70e36000221ccfbb01d6057c78640eb81d6367421c42eda55a411a12ad5a70a663592075c2ed20a600f492c8038800b03ac12a80052aa6174a12ac0051f76176482a85bf007217a478685d9000a169c26982551b3a19ac2ef45e98bb200142d382ed9b3a10d2075c00501d61764222425584aa03ac00285d920aa412c2d3846309b2412212ac0eb000a176482a84452ce2009c825958908c64122075c0051f761764057d0550b7e00e2002cee72096176482a80eb209e1624057904b0bb2415412a8e8d08ce03ac2d081830009095678693ed0bd602268318f80800b03ac8278f0d026200c482584030bb241542c485e9097204ec6ce804f1d1a03142f68e2f011200141cc86692062195c12a973b1dbe36440ed81cd0866415c80385c32b31095612a821126523e02002d03f209e3c34098803108061624003839d0486586400287bd20ae218c1b1973b09fd0226075904f1e1a04c4018904b0806176482a85890bd212e417683912062001c0eb87af10ca59dcb9d974308660224ad045eda0963a34075904f1e1a100c2ec90550b1217a405881310972563c3de886309fe041452945eba98e42d494445e98bd2161c075904f02723c34a5b801f18423e042ec90552096100c2f58e8d08ce3614219959920c517aea5b801f2ed117a6075904f0bb241548258589015d03ae07585e78b3e414a075cb871e1a367407584d30cd613642ec899501aa3a2c2efca53020a2a5a075d4b718423e040758f0d1d2a418a2ecc5df0bb11796956973a8bbf414c07985331656497a2ecc5d9170e3c347c08df520c603644c94211a062074c1088fe88bb32e1c0728b0d1e0a03cc30d45d3970e03922e4c0cf209516fe2c6904a842340c46ce81cd03ae076c803901b20ae56bc10845b78b3a36aa025c1e50095168e2cf95d68af7077c0254191881e0d0cae781e9005206441b0900f2ab5150e0a09121266e1b1218ec301063a00021b2c0172bd10b8633d82e1259105ae0a4859d02d50176026803d00b9017e3a7875103d2144c0ae805f074908f633b8b56813314841b28543293a2aec6c185a30132000462d81570e9a363ca808def1d9a389c7c6409986ca4a1c1b285430a9a52745c7821f0a422aec6c185a302ae15ec7638ecb002e0a3c766866d1d824fb452680991c92119c11e8ba917c62d722d1c157003a27c42a985810e9a3e422bdcabb020a299a2a6d3b52a0201ca2a1c5430a97527453f421b8eb6108c10d454395760d940a88a6715fa0a641aa841d119a48ac27b8b028a7715347ca441da316439cb5e857a86cb0d9429d949d17690d9654a83c3092a299c29083651c66360cb62884e86cb2a5420e849514ce080c1e1867f1c664b5c42a8b0306ca1a4c931453b8a96213c29d85430b76299c55d8569892a38ca2a5cabb14ce152c8c596830a425a8a2a5d0e723162fcc4e686530af5150e2a186530a96462c2b48bf30af71254b8645698a962aec8c596b28a97299c442854b27362aea2a1c543092a2aea2a1c54314ce152cb4091b91399152e401829917e60d541de454394ce439c4e6453b95762a5424a8a670786468c44688571c6514b6385870d0e122d8a286d3b52a0200f21f0c4a707c2323a253c5610071072628a81c8889b167c05b424d8e121ca424a844d23f630dc12684a68a0737acbfa44f7a50e1374a34836b293a27c428680930e9a140c296965309ee2ab45368a3b06e2096227bc1570126000427b452d93e2140c0ab809300020dac29684f789ee2b5411ac2351efa0d5453d452d93e2140c0498aad14da2acc1aa8a1c8a07024c5318a5509ef099c46f917511c2214c34d8bff0e16367c27b8a9a89bb27c494384dd18b651a4286850306aa2d745c68b6910ce2dc2273c29909de139a287c1051da1143600097ca89bb27c41b5949d250e2f345ed8ba9176a219c5e0972d09b9140e19580012f961d340ab96a306d63df2273c4930b5a1ccc45944e3902a4272268ca51152229a435e8a3685632dfc93d8b58833b1c2430086770e52238c470888b113222244eb945d0b7e5e8c6a694a513be126c1ff819d0561131605b85a88527004c356829280271ab40094489973a12fa236c6770c021c2434d8729053e00244bc819904ce384c2c48c2887cf5884a0583a4841f0184319837b12ee50f426883e70dea1bec105820e88d72c247ad445f88be1c8a232c6270071116e0828068818f0d9c06380b085a31aa4168444984fa4cda0eac59b00fd04f60fb81d4802f005c09e4033802e00ca0bac01702e9111600b85a280e7005c039415d802e057221bc0170c0d005600b80148403005c1004231802e08c2051c0170145105e00b874280ff) (ReplayFast.packedGroup 6 0x8e41b0831f07461a2490d949d2c4e27c400592430052105c68c9431036207145d1854f01e608042124029851e197c18f800b064e0bb411c95e7051e0d0c05c90ef07460bdc3aa862d2486096ca4e962713e2160c08e84df023e0bcc01481b1084a029c050899b16920edc01540298052065ca1883d1044e050c2ac8a2681731d54316868924362e8c0e281c10b05002e19395e70136160c8fc831f05da0c9c1a1828f04720d844f8949d0d12486c04d83290a2e04fcb138417040a0e4417e81c5286234640058491030e0b8c1f68123086a0e8c1b783532bce1aec39a80b9072e33ec53382d315ee2b2c65e8abb0e66131a1cbcca7207633c41878b05033d0e46a0280d31f121092102d11b040a042c17e4361a93a579c4f88361012a00742ab85850b490d860ab91f90aa60d842c089b900710d8621a809b0afe15748a34343851e18bc36941c183823ba2193c2ed063e0a3c1d2836d23f21b3499196270cbe0c9c09d90052f210c9e991918900f25fda188c31f051e0e941b6932323120d845d342eda3f20c9417680e723aa133c11c861902590b4eaf38a7e825b0c9407391f9053e04b432a82d285db0a7c22442c789460eda15ec6f50e9d0ace66c939a85631d842a1429d8eba149212cc151083904a609485e28197032c31b4225acca3cf2108c56104b107961be879c81a71c0406941e18a5a2df20e6c39d00220e7a0d4c0411bc90466ac6811883270d7c0c9419187423c520bfc7570dd905d61ac864282e30d5422941118eb60aca06ec09915dd00b6593865b0b9900461c8802d002203741cc8185264604ec81a402d82220e5c1cc83912bb24e0400880dd2bae0e6408883912bb2476c1cb829d202e00049d1802d171e2d2c13d845720c2159c4834117949e0dc45194111827600449b2410785622e2a07eca7b13e229f2075c3430b410246745890680230a3c1c88399072e060413d80eb012203f4008828902ba045c08380dd044a0854088802d02ea1bbcaec85411bea05c42cf863908ae43dc8ad80a92c7e008c2e181c507a6447c20a4175a7022e3c1e48da102e212c458441719f06059c7894117820e044417f85411bea005c12f82ff05f21bec31d85070cd20f947e34091872e0e4485e401181fa03ac13d83970722045c0a78391072e0e6413d80eb01fa045c0a2875f0302044400b859f0a92055c144969500224dfc349809108021bcc37a95cd05f2446c0b8828b12dd05c625082bd09c105163cc80172c85045e0c08111022e0044a3740fd830203ac088827b072e0e641c881e5043a527407e8107022f00b4086c4571c6205c4789410797ce438c07a903481fb4dfc87b86f526e503ae1cb8399072225ca070c5110c521d52067c72906e2132cba64041a7da010205ac3ad076501067ca8041181902be0a29614808301046f980d506f6550405a40899b0e2b4a020cdf3181a390c0b480eb00820ab41658b87072e303a020c16901d600bc0a080d521de043414e8f4f003e03841cb8395008202d4003903903ae032409481150fa2466c1f9832702b901ee04d875080b3104c6b5404b885a2b5a01fcd650aa50016002802d0b923eea016c00501123a34062904a800b00fc024925900b240c42c38399000e413c01684ed00963a340028f4301d63c340718ee5071e38bc81f807b04865f3c035405981d60124016973b007e413c276904b080600147a18f0d01c600c418182111a6d00b6024904f007e412c2c490550806161c0028f4301d63c340718125008200b425c84c309e6412402c8107055a00040679031015e448a067c03f009249642c380eb1e1a413c825858920aa00b425c90531dca418c2be85331f0102be0248303039a075c3aa9007203609ec1634059800a3d0c0758f0d1dfe1f12016c0051e8603ac7868485000a3d0c0758f0d024a038c024904f007e161c82584030b12415408382ad00021cd40168500809700fc024808924b100fe07580af00b200fc025808981d63c349f695e101110166024904f000a3d0c261904909720ffc176403f81d63c340028f43024a02bc02c8e8d097201246b680cf007e40c42f18fe9209e130c8248031008200e400b8da901b2087400381d71e164ab42829007076650acba140cf81d62c340ba8038807f012482780051e8602bc26190491ada03ac78681250062051c01c80171b52412c06c838f061a40fc1cc9057000e1afc0ec803e815f012482780051e8603ac78680e301fa53ec0bf811701fa033c4238049209e00147a180eb1e1a038cb9d905310c22ffc01e801720aa412c0c880af1d190646024904f01d63c340028f4312665744b029048815f50cc057417f81fa012482780051e8603ac78680e3024a00c402087a10f9601aa08bc0fd000a3d0c0758f0d01c600c48188d370092413c0028f4301d63c3409282112e7600b427f40fd8092413c201904a819f00147a180eb27ba3c32057d05703b20e6480d40598092413c0028f430986412425c80eb0bc901260678059009202bc7dd85c90b0e00147a180eb1e1a04940d48b0d01ca412c00b905502fe1f743f087b90f9620cc45884b901fa561cab88e8d000e119cb0c8271091903f62c384330a8e123c1a3828a819f01240578fbb0b92161c0028f4301d63c3409280310082412c06787ad0fbe0782067c3f707fa412482383ad015e))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c3af870b224a19ac1b78491268a28620afc77d011627c4049936301fa5cb4306852b02be2a0c5d78e111755057e9b1819b01fa1c2c3068369016203fc0458d9314dd0516345848101161a6c07e80e70e52238c47088df11ca20ec72a971117fa205c3d286530dd612ac2cb815f067e05bc21e41118e161ca42b08111092a26a414b8c3706060b7442796d0820f0dec0e6408b81161aec0cb8107029e00f42a4949d13e20dacb3290f70a1a055c130841307cd022e0cb8107029e00f42a4814513e20dacb3290f701160a3c36983290616558c1d24197a93a053c083854902ae166c0cb4107820e2d4a0cbc1970022078432f90dc83c35994a4e8145029e15246c18197002205141b58225045a43dc0f481e0832f065c0a78011028a10cca4e875f195a18e406c959906d61a4c9bf96650cba008487b96090de625f42a28d830da6078669e808a820f065c21989f10b0e041c9b1828f000208c410b899b03c2189c65685450de65fa20f0d56f0a2a4fcc24e81e084630dac0839363051e161c87b806526460c6c1d24229a64e32d2083c14515fa065c0a2949d01fa59941b590f7000a041c5da835516d1041e219927b020e0d545ea421788660bc20cbc217032e08a454592c506ca113a117c3550009065e54a82170a96065c290949d045e05440ab853a845f085c0cb80fd13e2024c8a48c6517fe1374660936316fe32c461d4197845e1c840cb8c9a845f49d456c4217828a085a114d287089d0516227836b06fa051210bc9f1042e4d8c54a8099250e0004be58ad8842f2a5427b8afc832f0dac86a40fd832e1d9ca4e80fc832f065c4f883552cca298a102c31f0399080e82f82431d5d0806331974483df09b42a241e1933615120e2d36314ea29741aa8196837b004400341b1862a0c5c00d4193872a37d20c7c3e907de54e4976828a830f061c290949d02ae111c5318f950a1a143c55b4187894e0004290949d02ae111c7cb4147a93a27c400081e1021a061c1b58146830f061c47b8a5511f638ac5ff83810499061e2908157030e1e4c7cb41878e5212545ff81051cb9051e2908157046a298a086ca7514ba2bac7058ab0808f051c023410991a623849724091909e214c85488d325c9021606181d70109023e15281bc8117329404c8cc0810b090c954407988063b7c082954280e70fac1744063947215b451f4047863e00441ca8063010a32b418d8079071e17e406c80870b62011c1e58695032650c40d89609011e055c29c915b00e626dc393808b04060712023c69518e257ac3c38157008e0d22047c695293a3f742d04085863e018c8898395010a000400b8da8810b0c6caf4806322260e541c78011010a0894a4e810d000901ce0318395071e00449f68085298d018e10093ed072a004403180732c1251ba039c011071e01cc131822f21be023c0e2407380c6080406c8231061a0c6c1178395071e437c0088ed90faa0714b04935908ae061c483406384020364118830d063608bc03c8395071e437c7728011042e018c171818f127208a430b917d04d2198c03980051bea166c0484063845e0e541c790df0022018c0028263011f115c04789da80c700441c78263040203641188363045e0c6c03c90df1dca0424102806282131e643cb8629002e19940d880211ef1018e1c782011dca438c3b0801104c60364118836303de0c6c031822f072a18c4af485c7086e042481e8c2d047e28ea118c22f03de00441ca838f21be08c2117c31b072a43dc1174231800a534c5c48167a182059c69e41ef80221b4c10080d9072a0e3c86f81ef06ee08bc002858f2f0629f2117c2011dca03641ca915b045e4024054422f872a00443af820122b63d340544203802232b4abd93ed22b6080c0ff82059de6276a100c395000a0e3c1ca834b04020c6c008829b044a51bc22b82368403004404241c5872a0012042c1ff0466196c0424185830a5d520e0c59f00fd065e1b58004832b00443694187883e3a4a0c2d6990b41050e01e85a8804b007c0128276827700f41408038825b02dc2d2412384e209cc8cd40f38302060c00883770da5031e5539363293a02e654b8a53034e29aa053cb0126ea2b52050c5930b0901ce27e92a680530f0c1df8826803b47ac2d480388017002c61880290071002e00589f106da01ca005cc3100520a3c18f868924360c441a1809b0072144c00580f5096d002e0638311068630c4014800b051e1a2490d949d013600e402680bd0da6266c32f8ff3003a47e421a83292c4e1aec18f89f10e6a0e2c1b083d5058e14bc1188e650a4e129423580a1016e292a014c00b13e2292ca4e8a35051e1a2490d80b90b0e00a41b78a33014e0d4c14c871301e62e7cc058a44814f029ca4e8a3506ae0012014c28f0d12486c18f8029074503ceaf38a4c817347e418f9337053e09f4267812c814f27c452540298d120a3c18f81cd068600a2005c327063e0a3c11c868924360d0c005836d071600a625b813b01ea061403d80d9032a097a005c2ed064e0d0c147868924360d4ca4e831f2c4e47e4af386bb13e21cd411c83a306de0d840058095003a00a421a804d2e463fcc32f899b0da602f416382310be614bc2938e6509221294235822f014202dc5328cbb190e29f42638ab88143394c1878f6e8053002c4f8807280170bb41938343051e) (ReplayFast.packedGroup 6 0x2af45628cdb15910436af480b5002e13bc25c870b021a042c1a3909a821b13bc25c837921c652a400b909b0d4a12e484d83471fe64554578410b80422bec3ab8ab514f22e74a5095e9097e2a8c5628af10ab6139c53040b5821602d48c7410b8d5e2f14bd8810b021a2aac541918f0ab615dc9398aac821b042c8c786af178a5ec42ad8577021a2a149878abc821b13bc39686d3050e1b42085c6af178a5ec45638ab715221c448c7855b0aee49a456a40b580425ec45648ab915fe13bc3578bc51526156c2bb801715ae426c9698e2d0652046457640738042155c6ea828f005e16942d086d3030603cc02084eb0a0e17cc0ae82d50c3a0304174807322d602d407e81a881d703ac8df40c181824abc010802f01822f9c1b792ed2cb25ec40ab8f970096022433c810b02a22674536410b8042012c494892514e228fc568835912d20f6c0028a59099e111a060c021005e52740ab8f970096360c35380c114e20d6423a8447012a022433c82eb1a0a1fc41b788d5119a28fc44c90a900661142060c021009617c42c78359268229ec7158a6c80f34eac2d44041abc20102035c31f23b60decaec40559736097a017c575005e52740ab402f804201e42bc84370aea12e42c38f9500823abc7a7804f01d200bc060859d00d6426c02a892512a624346ac8e2b10c1030601084b9086e01e47a78f9501d2010475785871fa60304a77812723b901ae7ca80e91baa12e42c3859d01b2424484d80c5080601ac09594fb0fa24a5409081c7210603f4baa8181081103f601083c50a9900be01084371f2a03a4020804f181a37cc721859d005e05a479a90912136004400284030256001c94a81d7291e40e203cc021086e09ac008800709ae136c25c858701fa43bc023909101a2426c81c80411e5a075c09b804f006201e207ecdd50cd5024e89e88d51132210c33c855f08fa52d486486e708d100860108092818f162c78040b98ce21994218842f2cd2042c13684a50681029609f866081171d8c073860d0caa514a03bc47d0f35008603b928700425274b3280fd011627c48a485870e520434052856d017102960528ab5123229545368915033a099a052c7290a521a6c1578e2b035a2d4203bd2872cca022c07e8729004252744f891490ece1a148c8828f0da617cc03b80c7021a053c24a8887014a5d1a0a7ca5514da090451d40778e5215b4063406f81ce0a7c37b406583e23f12010c9f1250e28948a4814f04625994286806f02ae0dac0108e1b0022019411681e9000a304411a402182ae008400880ee80430dac9bf80fd02ae1a4cb32875f046602a432e80212c1225f44d58d2b00ee0e94ada974302ce08d65b78355177908ce06c847704c22b4a118c69322924dfcb30836b051e5e4c14d86d312fa07a40108e8704b903ae2d2899b01d630fa117d4970aea0274162422995ae1be458140578e66015a112c187044a0c0400080fd15fe00141ac8890844b0894af480fd15fe2c0434d8679045229241bd949d04f6594c53d8be115e60d64531872f2bd908a658080fd15fe19e4a4e895514f5089611295e9160108960c38c4f15c1061e0c38a6316b629ec0c38a632cca2bfc10bc35904230d9c002418781fa0ab41088b0115fe19e410b8a7b1346574c14c8a49119a42a40c3965315aa2bcc2d691ab0e5e156c699849124ca08a408d822484532b1c6968ab6842f2bfc15682111602061c1248ad5119a42a410b857507f1085e57f821116020ab40c38ad5042e524475e8225956e041416f8f22842f092446b87d904222c04156818715aa0d6c38986790d362b1c12992d9156e0dbc2498105036a249c0a684eb02e605e42224211aff22b5407e8aff0cf21224531824906b623348c590e7042e52a42bc8210842f2bfc531835b0e262b5453d844702ea31fc2ad837f149108465638a1b154907869518040820f0c4c08341c586260a7c1bd96b481f3308413c409d8e020a9407c809c832f0354af0904482f73c8c83984ad2119019e3b6876f0db61b743228067067d05be14c870d1169057e87c8a34828f04e405841458c56095a088c553012752741b590f702222d4c04585610126051a088c111012629b41178a54822304440498145234229841178a78828b05143908111012603f40458b530e5227c4000815f082e0f4c0b78a8f14c229e45748ca108862bc4b298a4682df024c07e8bff13e21a141478005038a08a483a83c313aa0d54528415f8aa2202c5694145812627c4000878114b208bc538411181fa022c5ff8b531b3e1a6c04987290222464c1f8849f0702513447086090c162a7c243817b10a62224390868b144231845fe810511f6550a088c0fd01162ffc5a98d9f0222024c4f8800101161e0c3a687811501044607e808b16a643dc3948bff10a2229c54f4093a6c60da404580fd13e2024c00483130162066407f815f02225cb4306816f17fe065c54282b303c22b0404580fd09021a6c1b480e70e521a2c0a28bfd22a221f4455836f0b2e4d54bd241e1a93632120cbc7290aca4cf44278857215221244638789083643ac8f3869725bd05be306972d06d203f404589f101264d8c5418ab508da0b24a4d8c4c8223057c1b4808b13e2024c0888aad04220dbc506411186d202c45c3808b13e2024c9b180fd17fe044456980fd01160da45ff80b101fe)) (q (ReplayFast.packedGroup 6 0x21434d80790e521c1c89e88cd215206948a7408580f21ca43068ad3156a4b8455140638a1201e427581ad046a1c2c0318121013e06a414f808504ba07c413292c106de601a04fc0630242142403c82350e1608c40d687290a16141c2758299041e09740f8873d0b5a231445f9667113208dca48818709920902042c4eb282625dc2f9836f04c9018e2848079046a1c2c0d6869b04621e0c275823906e2018c16b8f5106a605a4181806d053e4a72036c23106aa06a2031c50900f20104394806d041a016c0908231163a06a202dc69b013e1ca4284850b0a0e13ac25c974b0cf2117ca43836f022e2354469883b10862264444873d0e8217cc304860b0bf60c0c183824f003e02a400d80bd00c6524421f822b06e2240c5358a6900b6106423c843b228620d404282f508dd08ae21f88f3147228dc02d87a10832257c23c88350f72110417a898908dd018e115837100c508ae5368a7125c229aa036c50900f21ca4275822b0e0e0914ba586790d361c8c1b794bb11aa234caee855b112e222403684d909a639b439e866325d6093a122ca47019e29e2115c50900f213ac0d6823504ce0b5c385816904ca089e2f989e2841b291c53c95df14c1082612d8413057907460e8819d0407004400e41d1802211120e0c111214106ee1c1802880cf05445e4913700cd068e33e944b119a42a457c8729069e349c57881c5034606961b7819283475d34592403fa68200fa02fc31f01ce0d9c4c193370a22017a0c9c367141904de09b898282eb0d4c347403f81ce4cdc18c829f0c1a026c13e803f1ba905ae23e877682ab5e2c05f97b8826303e401c411fa67a302c7d441018672237c1ab83bb236642ea00cd42906260a7c00c95dc81fb07dc1b886a90f1503e61be8028818708d44338236815b1c1c89e88cd231602b40ba8ad1074e2a6a056ca77074e29aa03cc22515f100a687c802880ab01841d14029a41200a402a883d15a501563cc80170052438c5f38a4715e22a8c56281e120be3abc1238c352fb100f618f81fd23b6096c17d825f03c60692014cbe7068e015403c8445007a00a46064079a706004441e800717ce0d1c03c90e3015a080c00b8798815b28d451e8a45147e23bc0568a3880ab030c41e8054805315dc5f38347028600a402ac0f902ad00a65f383470286036400b801101fa00a4011819321662f9c3b081810f2e109cb3d80550c7500a68718be7027200a472f40fd9bea0ac405a40c397ce0d1c222857701fa055c01e8b0d068a030a07ecbe7068e11142bb803d21c604e441280fd2c8a2c7c1a2827881fb2f9c1a39261088903e68718be72c8a0a8c07c938280f301e49d5803c81870de49b640bb81764a8c1a840c18ace11d2037c1c123b501960ab8d831f29010628585090a0e13ac1198abb1602010456c94910c1a15d454a8a671d7a0ccc1ad81050dc2339479185f302aa1472020c5210a122aa4020859f0b3203045548abb092a08cc290820d09d60194259884f10a6462c4699697265e05346c1968514cd01965548abb01fe041453380e70186119c231806f27da3c146c0806502ae0d144db86f680df3a2c67f806e8187039c6e08f8b1c76055c9f682a10dee3a2a020caa90a42009e060802f0b4a0104095401f804e007c08f8c00815317140dd943b0bdd01c6054807121da16dc2cf862b2c6a14fca80824505164282010d579004102a6aeb85a31baa03f2014c2cb008d008e6f9909901b202a40119587009e37d41138221000e3e547968eaf1fea00c406181d1024a0824014909b0262458c3d597550fd60f4c2dc81a2805342647968df51be6089c7fa81250442001c0e895871d5e030c01880d90152008c027822b2d3241dc08083290826424485790a30ba216ec62f8c07020600a2080d0991bea05ac080420987e60f3483b83fd212104066f9909901b202a40118df5044e088400395871f2a3cb47578ff501860744080909b024a08241f983ff079a41da104cf2d213604c401895871d5e013c3d091630f725d549e3959705d1049615682b9008e40e2080cdf31bea08840039099044e03640548ff503a2561c75780c31e5a00c47ca90a10046013cb4c909120ee0ff470387bd0fce1eb40808125025e4ee47a7903905de404a05dc20901750a9601785a0828b16d429a81b4804300840a24229804208a214dc021249d012e010804a852300842a6428780421be213bc021085909c6010829084d7008468c426980422fa2133c0211685027e010809e84c7008466b42618042204a12ec0212f65081e010820684af00844a742538042252a126c021159109060108aa6847f008457f423780422b5a11ac021157108ce0108b028463008453e41f180422bd20d6c02115f506a60108a64833b00842ac418780422a4a0b4c02115d9059e010855482cb0084393414f80422e3a0a0c0210aad04de1b380b12cc2199c1b382cf0e4a05048c6936528a904ae3e08eae80b3052402c4127824219e458888d3293a008440288530eb228d44ed8a3d147628cc3988493020a0afc14c8927127e3454181970b09d629245218d0f148904860108a4a82330a643ab88e111be22d43d197c4821b380c0b240b5816a04340c38af8821b2e74010810d155602d455a8ab90cf21c1caf48577155a0f0454b410d816a0434af480210b0e156c2bb85792bea) (q (ReplayFast.packedGroup 6 0x641fc856f11c6238446f889710ba1e8c9158aeb290a2bcc55b8a2f0c0a25141ee81cf080e13c4750861120fd018656a980f00922c04030823f0d0229ec3f88c3114910186024835f00090126024949d14f501261ac823e805b0a6c3068228803701d400d8049005a0d5402ad49d0461006e01680550072006c03a80bb0466026c12687310aca0d7c1188dcf06f60482016c1a906ce01540d4802d02420bb40d6801b06de01d40248061222a00e427580bb04660a2414683a1049a08d4bfa930711c205b44298d9300d21c541dc931702d1018602a81a9005a048417681ad064a039c01c801b06de01d400895d701b208b40d781690cee01842f9874e80c302ec11980770031015600d837b00ea02ec1198509049a1cc4090949d00be08c422181a8805b0dec00dd49d046201d405d8233063e07341a9809b049a1cc400d86f50df60a5c10482bd014a17cc17f81e3005a4f9c090402d836601d418f81cd0136093400581ad017608cc0e181f11176452c47097f50072144c0ae80548037006c0c981a8803702ec1198075063e073404d82fb2ce203dc14d813f05f206cc126873106a6002c14c87790242070c0dc80c302d200b4593805500c2006c06a8200818707c405d82330e6206b43ac85ab0e2e459c44993b7046901d605d8233018607c4397807506de032c18f875504b61d4438e8169293a099c00582f9035a4a4466581b30372459c0c8914b0ab623848c940cb849a0c7c99b81a90eaa17cc12d807506de02ec11980c303e21cbc2d68759293a476c17c8231046a1c140d982990f6501d60fe8131082217cc03a80bb0466030c0f8872f0b5a1d64a4e831f266e476c11881a9046a1bbc38282990b6604140658f0f1e22097c254813383663492098c0bb0466030c0f8872f0016527418f933723b607f4118825b03521c7431a81e30642032e1bd81210176110c11940c383fa527430c81ad0c2a05a4b2980bb0466099c33b861f0c4206b42f980bb0466006403b803902ba050a03bc56700ed00f61be831f007a0e8a05dc0bb035a03e401c8131047e006406180cb113243e409080bb035a058ca4e8231026605a4a4d81a90532006407c80392f72190431f847d0d8e04c411f837d112e08d49bd824d295a31b435992a329f207c4b718105036623020b1c0bb01f204cc0b4813106fa098ca14949b000104ce098823f01f200e40658899017606b4b54801882630df407c80390196226405d81ad063e438c0e681f11c2e00648ed847d0e3a13040b440cb826202ec0d680cb08fa0062065c0cb103604cc118816302ee09342b1801882ef43e4090860d03520d5463f837d029a31b20b1c2370abe0062099c0cb0ab652a2065c87f10da08d42c884ed049a503c11b971f003102f618e879481771aec130409f8cf228c44af402388f2106446a88cd1076210c44c90a92c0211040b1835d2286461c8d58243131250fc17a4019a93a003e54b800f21f20dec11c8023007209043888a6b122224345548019154a002c05e831f15465df4529808f0cf22e94c09829906ae2a6446a88cd0176007c44b889921ce156c3a6826d006612742a28aa1029a16b4397833f1a6607ec0fc849709321e7c41787ef013e22ec3fa833c813f17f42ff83df036e4fba00cc37b004600e4120872900322a8cb298aa1069e2a7c341809f0be6480a04fc72900322a8c120802317fe1c4496081b32f1d00660118bff048219e439c809f03d5003e011803904822a5c5358a39001e2aa41b8896914a6526c4c180bd153e066455281370646068a007c00f152e008c01c82412bce2a8cc0988d310a61c4454c839b097e177a007c241152e579c5519813119a439c1be8a6b147207dc0078a5306ae31fc0a68c6d139a2a6a007c37d0ec20c4c0078018813f17cca098aa080472a5c04f81770c1a09040118aa30cf2512c46690a901963af4af485df29222a0425c8aa92efa14842c38f2f0ae23c8c43a84831002527452982410cf2512c469880511aa226453588db057e28e4099827b04ea001a0bbc24100462a8c33c944b119a42a404f80cb2bd22aa4a4e8a6b082e09041ac8a99092619e439888db1472591c55085ad043234cc55280bd14a5032e0118aa30ab615dc2ba8aa92fe62a6204fc2410e22008c55186791536027c2ad802f05b616140dd8a6a813f090404f8a99185657a4554409f892a09040118aa30cf2512c46988530e222e7455480a914a6177c2b484b309d609040118b9d155202a408d8a5306b6177c002977d09722a8c33c944b11ae1f6446a8899112e161c7978f23088a05e400881bd071605dc04f86bf1e2600cc06587850bb62a82054d3410109008e1208a97034a2a640548a81259223348c5802f041a2a6c0a08c952d660534535802316b6046a106c1a5153200bc1478a970482579c554860d093a03ac529801506b6001404f838b032e172a054c2412bce02a455441a58482579c5548a97034a2a0410f828f013d06960058aa5152e09049648cb711a62a7c42988890d0647cc99e80e70bbd02f605e85c100162a8cbbe805f04820d6433c803928b2019c05d8a9b0c1a33ea05ec24105da2a8c33c8b5b12aa29aa05dc67911aa233444c90a923561e3cbf982d115420dbc54c8033147102a6147821f152e027e51c88db14d62d6c1ba82a30bbe0a4405d91f6810b) (ReplayFast.packedGroup 6 0x1e8c5e9404d806e01e400d8393103a013433c867d15d10136029803700f2006c0108039072609bc1a9835f04f61dbc02687f1148e1a6c007809b0ce901360268a7880a70e4c01b8079103a006c010803904de0d4c57e8aef298248ac026c8d511320c2400c4037806e000a010c003004200de39a830080430e2435595e7007201e41c490e3072600443cb80210136239c871813f19d603d2010c7510eaa47ac38e81ed0c6a104411094390339000eaf480031a0e000c0108139007200447ea804d0442554c01b404d8272004462a40218022000c0108d071fa900860088039009a03bc029802123e1014e4dc822102762dd40b08bc6809b0e4c1c495d900060134abc91db1a0e138a026c039044210a201bc281018e0fd2001c039009a0a3c0298003006e0702029c01113720444026c389009a12741c980530a8a0f3c2188c0080a7013424e876307260e2417f95d903be0b14274809d0a6e09ec1118213223e12da026c04d023a088401c805308560164b9c822308a90166008862680a7014c02c849d033a14f202cc0110a6e47c2029c011044237e2026c49d0ec60e4c1c48011277a026c03d84e10eaa1c7420681ed0c6a17840e8842b0cb100de1f08afc804f001c9d9400f949a28f42818120800f060c013804d038e1cd42cf800f00e2004401b800720723cb40978053216601640f490131fea0624092819e80a700dc2cf903900e23cb409780312122167485085110b0e43cc0c79082804f003c038859d0b3e161c00880370292146c0298413081e42cc00390a1212240e479690831e66075c03a400f8b3a167c01380eb001d009e283815d0a1252740c1859f002201dc0ab850909d602d403c8041000e42447ca80630e52022433c86bf03d5003e2cf949d004e003a03bd491292e08bc8df93f32066059203ac12f21e500de01b859f0b3a060c1ca80470362141c038949d1bea36a45848cad02ae03ec9324073817608ca034c7070016007439480690ada0062034c52321424bd40178aaa80c317c400c404980920044005801d0a42168415280a080930044194859d0da6197c0ae81e9214210949f6812b003100565808015158e00746158ab6802b02540308521012a2b545808049002a03cc575867d22f20062024c095005e029c850401d80c2004c00e8049003201a4039801900c20074009868100921c1c3ab92c911aa234c46688d721521f6403a8abd0146603c56586a7208601dc8a7855b06de0294537835701fa30c451e40a5855a06d40a694f9020a0d6c0b98f2d02f202da03bc0191076028c03b84eb14ae285c21986a72086453c2ad844501ce1d8c4b28ac30b5a029407888b4814b0dbc2ad80e70ec6248414b8421068229bc25284a3028a50840c240a38e52603c565407794ae2224113873c80eb4b24469888910a61a0c38387570e5a13bc2498b7723e6039c03a930114b2603c53340759ba211346e4407380e60064030804900261c1c00e8ac1159e2ddcc078aee80e700740308013009201cc65b83af0be617dc56186ad166901ce00c8061003a004c024806995562ab43838b77301e2aea030c01d00c216e40b28073003215d416282bb054e034c20b81530d120234745828f1e510186bd8801300d22ab40308ab080d35ec4009801d2592235c3ec80730c1a15d424e806902ca08bc15d83e3002a29d40a682e702f20d640b94073886601ca034d7b100c315d407580f30029004e00e8049046e004c30681a9046a01840b4849d0aea183400c811b020a3cbca428f2308ce118c72b8f1f27da065c8968c4907f5018624e85750c1a10cc2dc83c302ca0ec41f194f90c05004e34480610d5a093405d82330032457c470888911be1a9c20c87630e521d64009948502d216ac33f8709113e07cc200842f07d21b2c36885f301ae1cf474584eb0a62080a030c24d017608cc00c915f11c2217414d8068803b012400e80bb0466061c11b868708565244b8c8763049a006414d915f11c221740308169290a01a611a84cd03e1018605d823322be238c44b871f03e21ab43398bc4803b012400e8a8701f201840248ad90e521c1c00c8069002a16942d4855b09d6028c3698cf3208501a600c868700d200445e2818d0d6259ec9f68a3f0b362ab474588db01e63ca45388165076a13ea034c06900222f12034c0190d621ab49d5912d005e3a2a030c049157a2b6400c858522be04b4470888900c217cc0ca4061a2062ab200ec01d00c21a1cb8c93ed0032524463892ad1d16156c0868acb09aa2aec249828f178a1b4c35685f31cea2bda030c01d301e2a5200ec7830e0e006400e806100d21db423a8a83002e235c2b787d9150a183424e8a51002a0a3c0828179133651e40b94069803a006403488cd2152410c8af855b01d62a12034c01d00c248ac545800506be5efc61884d080c30d64a4e8a68803b006435387290d0e5c649f6949118e24ab4745855b0f12238c44b888b0772151c03080690d4e1ca4745855b0f1223844448853003a263c561897f158100763438293110606042f9863d003901a63838aab156219f438f85bd25ce2aca030c0190d4e1ca4343971927da524463892ad1d16156c3c488df0f464e143438c712922151c1a980f3098a02bc58640498d7608fc4a3894315aa01845488687021a5244b8c8c711602012456393ed255a)))) (q (q (ReplayFast.packedGroup 6 0x7fc01d401f91be205c039800d010218340d48299115a048400d823f0e520dec38688e10eb20d5419f864f03f622d4b2981f1003e08d201dc76300d6017c044805d00ae4fb44ba80b912fa027200fc3550532238440288e3112e0afc1de8499092e0c0c01d801f2dc601a2006c081003605340068083046e012c24e860d000209aa041c32b04ed012e00d801c801b012c00d823f046a1c2c0a688e1100a238c44c88df010201cc394825704a6025432780830ca20cdc19a81f90662125424c84971906003411b87eb0c1a06a40548019057e0ef40c384c903b60682025c14d06562384040864d0096106400c409591c62264039801b015616b40f88095014209c411b40a1810201cc00d823f0e5218340d48019099217cca098443024102560a680810036061c04a849d0c1a0282055c8e300e61d64047814d06562384040889b0cf6012e0c3804b015308d40408073003608fc394875903520a640b789a1092208dc050d8090002081a025c60d00950256195804a811f01cc3538018810308d403980810d4207c43548121282617cc126801b047e440c45e90a9011d0206050824d00e6006c11f872904ae094c00c829b22be238c47087f91086226442e8889015207c411a849326760cbc7d49103012a5dd407483d707b2470408a85f30d6a17bc3e881210366048c04080ab08fe432412540a9815e14840548073049a00648af88e3112e006c11f978d002502be039829b003209348af88df22ea08dc24d920a8153093400d823f007202ec2c181c900e50286a4e8231011e237c40b88e1049a01cc00d823f0e521d64054870d05320d54221833f0242192cb2981f1097a17cc04380a08153023c4708889049a006c11f81a90152093404788e110a62224a4e80af03e2006c11f85f30bee278c0b440af853e08c4039801b047e1ca411a91030be6504c0908c5306a6047a054d1030469023e126807322be0062034c763011e09b403540318d7600c2014c069005101260248028810b1aec04240a78d7602a2009c0130051018e35d8062803b007401440a5826e00a2051d4bf00510286bd480288017002c014409d884a00a204dcd3f005102566498028811b0a3c0144089a38600a2043c6bb04c501e610f802880ef5e3c0144075abce00a2038c5dd005101b6599802880d71754014405f8d6200a202ec68900510166341802880af1b3c0144053947e524451b404f807201cc0b58018807b15b4434402b8e26046200ac01500f1004618f803d06f6023c0038183002207f43a8806b248625f461096ef1d6e3f62014cab5033606b4014936b25f20d5c574949b14c100a60148afd033606b446690e700561cc43978729158a2bc457c831f007e29841c28a4706f618cca0981c30d6a023c00f840d13d2082c0ad402b919a42a40148afd00565df43c4402b80522bf4015804d8ace0062014c02b0b0e00a40268a610626079443d8b871fce077405e404d809a2b140148af9035a0d6c388876d11a6214c49f404d86fa013456981ad0e225d6c636860d148e0534530819b06ae58c463f404d86fa06b401585870a4200643ed971f10de235c027804d15f22ffc9c2856b06a603fc058949d1699013e00c85210056161c562857d09da50a402b8af0807b0c7c1bd83a304fe0a0c02e403789261cb449f885702fd00c628491db0e3a0c7c12d81fd0aea26b42228cd11a89000e00183a4805700e40d68711293a29e41ac803115f2042c57e936b11a6214c444802b14c20a7c0428ac506ce047a015c1ad14f20d64018871115f2042c9b588cd2152234c402885315fa033c523837b0e520ab408281a7127e0afc5698ac5060612742ba84170236007c047802b003212d40f7808d1cae119c7914031835a29e41ac871100be298414c810500622b14249802915fa1cc487a817f06de20fc42b84b309d607f42f9831f039a06b43ab965304f62bc401b85ad02660be2018c31f035a14240178ecf088a07f4916811d02f2060c206817104760534461808880530df401340038006073200ac015047d000e1c480050022000c0728dfb006200a410a82ab0b1e01b2018c3890022000c10e8dfa80530e24004400380060e240088029002e2c7c5868375188100a61ba80110712000c22281572af23c1458685472ae1000e1c4801100523c1400183750a8100a600883890052001458d957904aa1192014c38d043a021c076815302b253e2001c011071a39941be8003051e001478280e5161a037c06d93f30896087416c80291e4621dc9e18f1d1dde3b8c6a0804f07fa0ad40e980390b1a40345338a610ff606a2014c16d1f960adc79c8f9f1f7e299c0d483fd00724fb40e980e30062013c73580c50252263494a4027807a01340148027063e073400183a2807b014c02686ab21c600f2029c02900060812026c04d2baa081418f86f500f501363cc97330052044426b8205005200e490490e323d6026c1ca91892646324403d40378dea0e8c12d807b004d008612f82ff00f61952001c28f0042000c2ad8353006e01e400d804d00a619e402c807111521e8c3b7407180422bdc089801b0cf209bc36185f30bea58945774059806e01e400d83530006156c0108039009a014c33c839304de016446a88cd113242a46a6841b235617cc561809b0ea901666dd801a80a72bc457e91ab11be) (q (ReplayFast.packedGroup 6 0x3c533800115ee003409e8023aca6293200dc00b004e003c53382991596003c0138b0114ce003401b8aba80030034013800f14ce175ca4e8a7f029e0a6499688d3003e013424e8019009602340138023001e299ca4e814f001a4cb446690e714fe16b43898001009e2a5400d92b100762932027c027001e10ac038854505522932025c00f004e008c0258b008047009c007949d029e29fc026800d14ce1c4c01c800b0d321c8c46a88cd11ae226487387d900be2aec011814d254a31fc1b988210ffe00640278105232a07640be82748047127401c800d00160c7c3b18027001e006423e9195098217cc577871d164e2c2c01186b7054e02ca02fc00d00161c4c39188d3004e003c53f82990bae007a026c5ad004e003c56c804d00162c04395805f1575006e013800f06de0dec00d405f801a009c0078a670eae2ffc24a930111a601669b5949d029d01464788aba809b003c013800d15b2012c580831f14ce092446988530e2601342f985f515de1c743a984eb1576125425783b900a10136013800f14ce009c007800d0e261a6433c8ad90492235444c86c111a6214c02690d91575013601c800f004e003433c8ad90b120b6c2a5402780ea0164013404b807200341d38018804f012c1be8027009a017c031887b0c1a051c561830125d9018e52f8b6b14ad017e1be8019001a01d401382250e0e39a401c404d809a006202eca57147a0714561404d801a01d41be8027044a1c1ca4e913d11aa226402580392d5246542f9804d00ae157c73b83d72e4a02b202bca5915a2071451f404d801a024c52c89e3159d012e006807506fa009c1128707007219e4a4e80190096013402b913d11aa22648ca85fb14ee2b4452283570269015e026804b00ea006434e803908fa0df40138225001a19e4a4e805700ba29dc09e814d18da2b0c4678ab280bb01d402cc01900720df40138225074e003202bd49d001a057c522835705090136156837d004e00041bf404b855a0df40138001285100fe0068a6f06ae295a01ec35b0779008e006981311aa2264388849d0a8a156c00c97ef017e4652007c039001a012c0268841007e00f401187830c1a236c007837b038a2b0c39c808b158d013601f800d06b200f4011860d0072012c5558ba10019012e0528022807f00f401182ad0072003401f8a6d0c1a1c4453787311082159427684930016042404884b314f62174444851918c230648f3403f96b6008a01ec023007200345ad803d14e2129c02c8353007e29ec02f92ff011a124433586630cde375435c8166807f00e4011800d16b6002c01f8a6f108229b201fc03f004500f601c800d007a012c0338a3f019e1fc40398ad480970d64006403d801a0d6401e800b009a012c0068057270a2b5202bc4a70dad013601181c5007200340338ad080972334854878300d100f60118039001a00f41ac8ba100ce00fc55e403d804600343c18225010a041c38387290aba0d4c6af4023801a012ca4e8057009a008c5388c9d2ca628fa011c00d00961c4c01c80770eda235c3d288d3100a235444c804d007a3274514805d0cf22e84040802300325e7c2b3978b232a11f418488f300c5008e34d800d0cf2233485488d5113200642b3979500460dbc0198a3680bb00e4006804b007a327403b804d00ba028c00c856708ea3852040d653147900f6006804b0e2600e403b876d009a52740408a6901060174051803d14f5020e0068681174229ac2b380228103527447f8903001a012c389803900ee1db446b87a5119a42a4469880511aa2264026979f146a1aa400c856708ea1e2453d86e3001619e4bc5919508fa0c24203859503b209cc8f4896b14d901de006835b009501ce33c800a80d729bc58e8a3c80d31d348d5404d80d20034025890f009a00e2034c039009a52740258039001a29dc080824f06de0d5c14c814b126e24ec02b8ad10e261db446a88d711321e9413d803b0cf20064bc5919508fa0c24031c4070b2a076406693f680af012c02b801880bf00343fd822480af00341ad85f08097012c02ac00d293a163a025c039001a012c531805500ae297433e922b11aa233444c90a906f6002c34d97f514ae00cc52f8ccd00310166030800c80af012c5318039063e0154006809b0cf21c743b788d511ae22643d28155003101560068a33001619e43f8949d149d012e0068039007b030400c402d801a1c4c3888a54803f00343ab8af7159606fc55d401b801a2a541668a4c802701642e8400da93a0204039801f0026018c00d823f0e52023c00687890ab602ec00c8229005a5244a53811b030e565c11a847902f5004e039801b047e1ca4047800d003e1e241438012803f01cc00d823f001a00e46938018801b015446f881700e6006c11f87290656003401e801f0242099c4568c5303ce0a5c1a981a9047a526c0b4401f803e00e401e88e11112006c11f965303e224b411a401f807a007c00688e11112238c44b88df011e0204039801b047e1ca43ac804b06de594c0f880870b5a5b8c0d9879d03521c340b78491005e2c3a025c817046e312c0d4917506760d4c083403d803e08dc006832b11be205c039801b047e1ca4025812104ce22b4375803d0031012e1bd801f046e238c44b88e100e6006c11f87292ca601dc0f881b30b5a5b1c0b4949b03520a644d082348077) (ReplayFast.packedGroup 6 0x182c304889b1076226444494130882450c9388a4d019201f40fa9134802700040058015001e2aec0018a67000e004400686791a66152a008c001001a1b843968acb29222a5417087370665001e0078abb001a19e4000800b002a2b6471a88d5119a225c44c918b0032108c4ce96970396053457b80070dbe086c0f9834d14fe0a740114007801e000455d8ad9001a19e400c800b002a38d4466918b2d2e053424a80030132009c533895312ae001c10d8d3303e60d3453f4007801a38d4469888924e219e434e885311aa226438385af000e0b84b6d86c10e7e034423d83050f521fdc1e38568800f003471a88d3100a214c003400f801a002c34d8001002a1ca433c80030e0e006400780110e4611746af88d506de15bc44b889914ae072c52f8033293a045a008c00300a9003e000800b002a003434d8679001e0d6ca43400f801a0d6c00c856f0002002c00a800300220034007869b0e5219e465c845d11aa234c1b788971132201444481cb24e2004c19589a31452007c00b8053003600cc56840179972235444c8843107611e48a184190cf21c1c7a2860b0c12005c22086911311007e561965300d5006e00686790002524451b80331519005e33c8419013e110423780c9008a56dc17a40138002002c00a80030022003465c88d5112e19e400c88990396210c22e836f0ade156c34d949d14e229bc53b849d292200cc5348a3500b611e48a1841909c2090cb50400f80321a6c394800d0cf21c1c52a800f197211746af88d506de15bc44b88991556072c559803319920022007ca55001e0032008c69b0002002c00a8729001a19e4001801925c215b452a9487001f0d5c004d49d14d9001e2f98521001a1c1c1ad90d90ad2041439d83b9058606642e8868d02825cc2001c00100160054001800e800b0004003800c80070004006800306a60014030801c800f05040144005801a1c1c39188d31112217442987291abe117400080a716b60ab400282190ade001c55981c51965001e99e910309de124c4c78fa90206182c30483a8800b0034383872311a6235444c88cd14de247455580fd00860172001cb5b0e520ab40068707000202c407f8003014e002471a88d511a6233444b885321524cf48a88a6f06de0dc43ce972700b9000e0588b5b06260004006801d000600142918007009250841ac8017004a29ba004cb5b14da00240cc829f000200340538aab0022526c55840118cf21ca438387570b5608f43008e1308b2464c41596570976234c44287b1065a1c8a007c00d16b60042005c00d293a002c0078011842e29fa007c00b001e1d8c0ba8210801f00040059341293a003c38e800d02ae00bc10b8a708017003c000800b002228ac00d401180220004007871d000e476a008c01300165274007871d000228b40068001004204b2005d49d00020034005858f000a004c00f8a55149e236c51980310021007e009800d0002002c016949d0b1e1c8c46a889711a600140078679003e29b401889a30022049a00fc80510a61c7408282c1005625ac00f8303103a2d02015c00d001619e4375892709d6476a00fc00d0002002c34d81ab0e3a161c4b5803d0606066407085cf262a05742f983b900fe3f4c19e8f4509ca116a009c00d001600b4a4e858f0e46234c4028005001e1c7455d8a6714fe0a6415f8303103a01ec00f400fa93a003c000800d0056039c009806f00c9004e007802b02ae039c1568013001a002c0178acf14e22ab497c88db11aa233402b8897215217d414a402f801a002c34d810f00020034537815100de3e52015c013001e003400586790036009c015800d159e29c45568abd0b560b92015c02d001a002c015803f14de2aac391829904b22332015c69b001a1cc4615849b1eae29b40c58ab0804f037456c40218ab600b4006800b004209a455e87311abd0086006800b0d3600845558a6d0e62126c0158f568043000400681d50ab60c7c00592f51856025c397803f14de0dbc1b88dd51586001401081c31479006e0068a6714aa295c6158a58802700049a08509001a00bc2c78445000a06040c180470716064403d875503c61bbc010400f80020034005800f26825274018858f0009003e3b1800d293a003c00983530d1e163a009c001001a002c008949d0cf2004c3f88a43147a049c38787311c6e022a009c00d00162eb453787311abe15bc00c400f800200340058011063e527433c8abb15de2b2c53f8a4d0e2216ac1ac869f0ee22ec454a854700320784757846121210006013800f00022d6c53f800d00262bbc33e870f00362b643a682da80370034007802700262bbc387867d00020c4c01c860d15962aeca2588d310a60e6c07f8367202d004ea4d8001801e009c0068a670e26004c56c874d157612540008679296a0062000c027001e000457b801315b20374046806c8027009c0078a671576006c007802700162c045ff800d0e264cbc1ad810511a6214c22d84b307721b843758ce5176e17cc2dd819900262bba00dc00f004e2aec0008af70036006425c800d14ce1c4c4a98957007219e4124847d0d3a23544218899232a0c242f981d928262934139949d14fe00ec4b4814d0486081c2ad97ef08e611c427a84f9075600d200dc027001e152c006801b0072009c0078a6706ae1c4c39188d310a60144565403b804e))) (q (ReplayFast.packedGroup 3 0x1c00e808d0006005400687571576299c06e849500da2bdc2d6872b001e234c0b7854a801f000c55d80590019001e001800f14ce2aec4ab800d0cf2000400580150b0e001c29080110c9a1b7c00c8013097215d40209491294e2a5412883d725920b8446a88d30c16182441d884311322224220835d228649c450f88730ae5004e00780110dd2000c5338abb001a00040058015006e2b2a008c019000e003c55d800100160054006801115ee0e1c8b982e11596524454a40118002002c00a800f1576000c533800700221a744a98957001a19e43ab80130926126424b8acb29222a5412892c905c2106446a88d30be6) (q (ReplayFast.packedGroup 1 0x1c00e800f0e52004452a800500f228ec00c8c6911be205c1c28008800b00040058015000e0074007852100090046394800d25c20062007c0010016) (ReplayFast.packedGroup 0 0x603e400040038002003400580150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35794 : (runProg 6 (evenMask 217) (s35794,get4 s35794 0) p35794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h103 h104 h106 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35794 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R (R Z7577 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4634,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1834 4),Z5691,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2677,Z6768,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3762,(R Z7827 u46 46),(R u1 Z186 1)⟩,⟨Z1215,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1215,Z1215⟩,⟨Z2044,Z5798,Z2044,Z2044⟩,⟨(R u53 Z2761 53),(R Z6978 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z4066 u15 15) u79 79),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5055 u15 15) u79 79),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2266,Z6106,Z2266,Z2266⟩,⟨(R u121 Z2944 121),(R Z7124 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4294,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u91 Z1590 91),Z5408,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6450,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3209,(R (R Z7361 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R (R Z7666 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u86 Z1116 86),Z4694,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u53 Z1883 53),(R Z5720 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2701,(R Z6823 u104 104),Z2701,Z2701⟩⟩,⟨⟨(R u86 Z257 86),Z3806,(R (R (R Z7850 u46 46) u64 64) u128 128),(R u86 Z257 86)⟩,⟨(R u121 Z1268 121),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2817 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4087 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1429 91),Z5257,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2295,Z6174,Z2295,Z2295⟩,⟨(R u121 Z2977 121),(R (R Z7159 u46 46) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4482,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5536 u103 103),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z6600 u64 64) u128 128),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3325,(R (R Z7422 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7743,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z4930 u15 15) u79 79),Z1135,Z1135⟩,⟨(R Z1948 u46 46),(R Z5745 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2723 53),(R Z6879 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3860,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R Z5023 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2196,Z5859,Z2196,Z2196⟩,⟨(R Z2880 u64 64),Z7056,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4108 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,Z5297,Z1473,Z1473⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨(R Z3075 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),(R Z4532 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1726,Z5565,Z1726,Z1726⟩,⟨Z2585,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2585,Z2585⟩,⟨Z3388,(R Z7468 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R (R Z7795 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1175,(R (R Z4948 u15 15) u79 79),Z1175,Z1175⟩,⟨Z1981,(R Z5776 u106 106),Z1981,Z1981⟩,⟨(R u117 Z2742 117),Z6930,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨Z1339,(R (R Z5039 u15 15) u79 79),Z1339,Z1339⟩,⟨(R Z2236 u123 123),Z6010,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2921 57),Z7080,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4214 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1530 96),(R Z5374 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2404,(R (R Z6346 u64 64) u128 128),Z2404,Z2404⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7305,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4578 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,(R Z5658 u103 103),Z1788,Z1788⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3472,(R (R Z7511 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R Z7601 u46 46),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),Z4656,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),Z5695,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,(R Z6775 u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z207 65),Z3778,(R (R Z7832 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4995 u15 15) u79 79),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2052,Z5810,Z2052,Z2052⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4074 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5201,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z6122,Z2274,Z2274⟩,⟨(R u57 Z2948 57),Z7134,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4306,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1634 96),Z5413,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2459,(R (R Z6490 u64 64) u128 128),Z2459,Z2459⟩,⟨(R Z3232 u64 64),(R Z7386 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R (R Z7681 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u86 Z1121 86),Z4714,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u117 Z1903 117),(R Z5728 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R Z6844 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),Z3827,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5839,Z2138,Z2138⟩,⟨(R u53 Z2821 53),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4091 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5266 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2319 u46 46),(R Z6218 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7167 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u86 Z901 86),Z4494,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u1 Z1663 1),(R Z5541 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z6626 u64 64) u128 128),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3351,(R Z7430 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R (R Z7753 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,(R (R Z4934 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1959,(R Z5750 u103 103),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z6885,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R (R Z5027 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2212,Z5866,Z2212,Z2212⟩,⟨(R Z2885 u64 64),Z7063,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4112 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z5330 u106 106),Z1495,Z1495⟩,⟨Z2377,(R (R Z6290 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3094,(R (R Z7279 u46 46) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z973 4),(R Z4546 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1744,Z5569,Z1744,Z1744⟩,⟨Z2602,(R (R Z6685 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3417,(R (R Z7475 u46 46) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,Z7800,(R u68 Z166 68)⟩,⟨Z1179,(R (R Z4967 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1988,(R Z5780 u106 106),Z1988,Z1988⟩,⟨(R u117 Z2747 117),(R Z6940 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3898 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),(R (R Z5043 u15 15) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2241 u123 123),(R (R Z6026 u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2927 57),(R Z7091 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4238,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1539 96),(R Z5381 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2412,Z6362,Z2412,Z2412⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7319 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4586 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1813 u103 103),(R Z5662 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2660 u123 123),Z6732,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3493,(R (R Z7530 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R (R Z7626 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u86 Z1103 86),Z4678,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u68 Z1860 68),Z5701,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,Z6783,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z214 65),Z3784,(R (R (R (R Z7839 u46 46) u64 64) u104 104) u128 128),(R u65 Z214 65)⟩,⟨(R u86 Z1224 86),(R (R Z4999 u15 15) u79 79),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2083,Z5820,Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z7007,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4079 u15 15) u79 79) u103 103),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1420 u32 32),(R Z5225 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2285,(R Z6145 u104 104),Z2285,Z2285⟩,⟨(R u57 Z2952 57),Z7140,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4398,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),Z5523,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6514,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3237,(R Z7392 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1125 86),Z4730,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1917 117),(R Z5735 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2713,(R (R Z6855 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R Z306 u15 15),Z3833,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1291,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨(R Z2158 u46 46),Z5846,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u117 Z2836 117),Z7034,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4096 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1455,(R Z5276 u106 106),Z1455,Z1455⟩,⟨Z2323,Z6234,Z2323,Z2323⟩,⟨(R u57 Z3011 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z914,Z4508,Z914,Z914⟩,⟨(R u65 Z1694 65),(R Z5548 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6642,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R (R Z7443 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3708,(R Z7763 u46 46),(R u4 Z145 4)⟩,⟨Z1160,(R (R Z4940 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1971 u104 104),(R Z5764 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2734 53),Z6894,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3875,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1329,(R (R Z5031 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4116 u15 15) u79 79),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1499,(R Z5352 u103 103),Z1499,Z1499⟩,⟨(R (R Z2396 u78 78) u106 106),Z6306,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R (R Z3101 u123 123) u128 128),(R (R Z7291 u64 64) u128 128),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4554 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),Z5573,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2609,Z2609⟩,⟨Z3427,(R Z7484 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,(R Z7806 u104 104),(R u68 Z170 68)⟩,⟨Z1189,(R (R Z4971 u15 15) u79 79),Z1189,Z1189⟩,⟨Z2001,(R Z5785 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2751 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4054 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1378 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2246,Z6054,Z2246,Z2246⟩,⟨(R u121 Z2932 121),Z7098,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4258,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1568,Z5396,Z1568,Z1568⟩,⟨(R Z2423 u15 15),(R (R Z6398 u64 64) u128 128),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3183 u46 46),(R (R Z7342 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z1018,Z4602,Z1018,Z1018⟩,⟨(R Z1817 u103 103),(R Z5670 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2665 u123 123),Z6738,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3501,(R (R Z7551 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R (R Z7642 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u86 Z1110 86),Z4683,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1874 53),(R (R Z5715 u103 103) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,Z6790,Z2697,Z2697⟩⟩,⟨⟨Z228,Z3799,(R Z7844 u46 46),Z228⟩,⟨(R u57 Z1242 57),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5825,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2807 53),Z7013,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1424 91),(R Z5247 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2291 u106 106),Z6158,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2956 57),(R Z7148 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z864,Z4418,Z864,Z864⟩,⟨(R u96 Z1649 96),Z5530,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2481,Z6562,Z2481,Z2481⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1129,Z1129⟩,⟨Z1937,(R Z5740 u103 103),Z1937,Z1937⟩,⟨Z2717,(R (R Z6870 u46 46) u104 104),Z2717,Z2717⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3840,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1302,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R Z2857 u103 103),Z7042,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4102 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,Z5291,Z1469,Z1469⟩,⟨Z2334,Z6254,Z2334,Z2334⟩,⟨Z3062,(R (R Z7201 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4516 u103 103) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1712,Z5553,Z1712,Z1712⟩,⟨Z2560,(R (R Z6658 u46 46) u104 104),Z2560,Z2560⟩,⟨Z3382,Z7451,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3716,(R (R Z7781 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1165,(R (R Z4944 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1975,(R Z5772 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1335,(R (R Z5035 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2224,Z5986,Z2224,Z2224⟩,⟨(R u57 Z2916 57),(R Z7076 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4120 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u14 Z1510 14),Z5362,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6330,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7301 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z989 4),(R Z4570 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1770,Z5583,Z1770,Z1770⟩,⟨Z2623,(R (R Z6706 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3456,(R Z7495 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3758,(R (R Z7817 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z4975 u15 15) u79 79),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2033,Z5792,Z2033,Z2033⟩,⟨(R u53 Z2755 53),Z6969,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4058 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5051 u15 15) u79 79),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨(R u121 Z2940 121),Z7115,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,Z4278,Z758,Z758⟩,⟨(R u96 Z1583 96),Z5403,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2433,Z6422,Z2433,Z2433⟩,⟨(R Z3205 u128 128),(R Z7356 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u53 Z1041 53),Z4609,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),Z5684,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6745,Z2670,Z2670⟩,⟨Z3540,Z7567,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3563,Z7586,(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4646,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1836 4),Z5692,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2678,Z6769,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z192 1),Z3763,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z192 1)⟩,⟨(R u96 Z1216 96),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2046,Z5801,Z2046,Z2046⟩,⟨(R u117 Z2780 117),Z6980,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4067 u15 15) u79 79),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1394,(R (R Z5056 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2267,Z6110,Z2267,Z2267⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7127 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u96 Z804 96),Z4298,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u91 Z1592 91),Z5409,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6470 u104 104),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3211,(R (R Z7369 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7672 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u86 Z1117 86),Z4696,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u53 Z1885 53),(R Z5721 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2703,(R (R Z6828 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z258,Z3808,(R (R (R Z7851 u46 46) u64 64) u128 128),Z258⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),(R (R Z7023 u46 46) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R (R Z4088 u15 15) u79 79),Z546,Z546⟩,⟨(R u96 Z1431 96),(R Z5259 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2310,Z6190,Z2310,Z2310⟩,⟨(R u121 Z2979 121),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4486,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5538 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6606 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3331,Z7423,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7744 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R (R Z4931 u15 15) u79 79),Z1137,Z1137⟩,⟨(R Z1949 u46 46),(R Z5746 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1314,(R (R Z5024 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2198,Z5860,Z2198,Z2198⟩,⟨(R Z2881 u64 64),Z7057,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4109 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z5299,Z1476,Z1476⟩,⟨Z2346,(R Z6278 u46 46),Z2346,Z2346⟩,⟨(R Z3078 u64 64),(R (R Z7256 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4534 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1729,Z5566,Z1729,Z1729⟩,⟨Z2599,(R Z6674 u46 46),Z2599,Z2599⟩,⟨Z3390,Z7469,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,(R (R Z7796 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1176,(R (R Z4949 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1982,(R Z5777 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2743 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,(R (R Z5040 u15 15) u79 79),Z1340,Z1340⟩,⟨(R Z2238 u123 123),(R Z6014 u46 46),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z2922 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4222,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u86 Z1531 86),(R Z5376 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2406,Z6350,Z2406,Z2406⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4579 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R Z5659 u103 103),Z1789,Z1789⟩,⟨Z2646,(R Z6725 u104 104),Z2646,Z2646⟩,⟨Z3488,Z7519,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3582,(R (R Z7604 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),Z4670,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),Z5698,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,Z6776,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z208 65),Z3780,(R (R Z7833 u46 46) u104 104),(R u65 Z208 65)⟩,⟨(R u86 Z1221 86),(R (R Z4996 u15 15) u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2053,Z5813,Z2053,Z2053⟩,⟨(R u117 Z2784 117),Z6999,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4076 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5202,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2275,Z6126,Z2275,Z2275⟩,⟨(R u57 Z2949 57),Z7135,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4310,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u96 Z1635 96),Z5414,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2461,(R (R Z6492 u64 64) u128 128),Z2461,Z2461⟩,⟨(R Z3233 u64 64),(R (R (R Z7387 u64 64) u104 104) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u86 Z1122 86),Z4718,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u117 Z1905 117),(R Z5729 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2707,Z6845,Z2707,Z2707⟩⟩,⟨⟨Z291,Z3828,Z291,Z291⟩,⟨(R u121 Z1280 121),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,Z5841,Z2145,Z2145⟩,⟨(R u53 Z2822 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4092 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R Z5271 u106 106),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6222,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3001 57),(R Z7168 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u86 Z903 86),Z4498,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u1 Z1672 1),(R Z5542 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6630 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R (R Z7433 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3694,(R (R (R Z7758 u64 64) u104 104) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1152,(R (R Z4935 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1968,(R Z5752 u103 103),Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6886,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R (R Z5028 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2213,Z5867,Z2213,Z2213⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7064 u46 46),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4113 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨Z2382,Z6294,Z2382,Z2382⟩,⟨Z3098,(R (R (R Z7282 u64 64) u104 104) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z976 4),(R Z4550 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1750,Z5570,Z1750,Z1750⟩,⟨Z2606,(R (R Z6686 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3422,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R (R Z7802 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1180,(R (R (R Z4968 u15 15) u79 79) u103 103),Z1180,Z1180⟩,⟨Z1995,(R Z5781 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3899 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1372 91),(R (R Z5044 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R u57 Z2928 57),Z7092,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4242,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5383,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2413,(R Z6377 u104 104),Z2413,Z2413⟩,⟨(R Z3180 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z1013 68),Z4590,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1814 u103 103),(R Z5664 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2661 u123 123),Z6733,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3495,(R Z7542 u46 46),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3587,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u86 Z1104 86),Z4679,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u68 Z1864 68),Z5702,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2693,(R Z6787 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),Z3786,(R Z7840 u104 104),(R u65 Z218 65)⟩,⟨(R u96 Z1226 96),(R (R Z5000 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2086 57),Z5822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7008 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z493,(R (R (R Z4080 u15 15) u79 79) u103 103),Z493,Z493⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5229,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2287,(R Z6146 u104 104),Z2287,Z2287⟩,⟨(R u57 Z2953 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1643 96),Z5524,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6526,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3257,(R Z7393 u46 46),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1126 86),(R (R Z4921 u15 15) u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1924,(R Z5737 u103 103),Z1924,Z1924⟩,⟨Z2714,Z6861,Z2714,Z2714⟩⟩,⟨⟨Z310,Z3835,Z310,Z310⟩,⟨Z1296,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1296,Z1296⟩,⟨(R Z2159 u46 46),Z5848,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4098 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1458,Z5278,Z1458,Z1458⟩,⟨Z2325,Z6238,Z2325,Z2325⟩,⟨(R u57 Z3013 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z917,Z4510,Z917,Z917⟩,⟨(R u65 Z1698 65),(R Z5549 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6646,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R Z7447 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3710,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1161,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1161,Z1161⟩,⟨(R Z1972 u104 104),(R Z5765 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2735 53),(R Z6897 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3876,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1330,(R (R Z5032 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨(R (R Z2910 u104 104) u128 128),Z7070,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4117 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1500,(R Z5353 u106 106),Z1500,Z1500⟩,⟨(R (R Z2397 u78 78) u106 106),Z6310,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R Z3102 u123 123),(R (R Z7292 u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4558 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),Z5575,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2610,Z2610⟩,⟨Z3428,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3754,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u68 Z171 68)⟩,⟨Z1192,(R (R Z4972 u15 15) u79 79),Z1192,Z1192⟩,⟨Z2002,(R Z5786 u106 106),Z2002,Z2002⟩,⟨(R u117 Z2752 117),Z6961,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4055 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1379 91),(R (R Z5048 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2248,(R Z6077 u104 104),Z2248,Z2248⟩,⟨(R u121 Z2933 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4266,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5399,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R Z2424 u15 15),Z6402,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7343,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z1023,Z4604,Z1023,Z1023⟩,⟨Z1818,(R Z5671 u106 106),Z1818,Z1818⟩,⟨Z2666,(R Z6742 u104 104),Z2666,Z2666⟩,⟨Z3503,(R Z7554 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R (R Z7651 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u86 Z1113 86),Z4686,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1877 53),(R (R Z5716 u103 103) u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2698,Z6791,Z2698,Z2698⟩⟩,⟨⟨(R u14 Z237 14),Z3800,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u14 Z237 14)⟩,⟨(R u57 Z1253 57),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),Z7014,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z523,(R (R (R Z4084 u15 15) u79 79) u106 106),Z523,Z523⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5251,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2292 u106 106),Z6162,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2973 121),Z7150,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z873,(R Z4470 u103 103),Z873,Z873⟩,⟨(R u96 Z1653 96),Z5531,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2484,(R (R Z6566 u64 64) u128 128),Z2484,Z2484⟩,⟨(R Z3263 u123 123),Z7399,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R (R Z7731 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1130,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1130,Z1130⟩,⟨(R Z1945 u46 46),(R Z5742 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2718,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3854,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1305,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1305,Z1305⟩,⟨Z2190,Z5855,Z2190,Z2190⟩,⟨Z2859,Z7048,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4103 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z5292,Z1470,Z1470⟩,⟨Z2336,Z6256,Z2336,Z2336⟩,⟨Z3072,Z7212,Z3072,Z3072⟩⟩,⟨⟨(R u91 Z952 91),(R Z4522 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1718,Z5560,Z1718,Z1718⟩,⟨Z2576,(R Z6662 u104 104),Z2576,Z2576⟩,⟨Z3384,(R (R Z7452 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u4 Z158 4)⟩,⟨Z1172,(R (R Z4945 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1976 u104 104),(R Z5773 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2739 117),Z6910,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1336,(R (R Z5036 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2228,Z5990,Z2228,Z2228⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4190,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u14 Z1519 14),(R Z5366 u103 103),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2401,(R Z6334 u46 46),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7302,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z990 4),(R Z4572 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1771,Z5585,Z1771,Z1771⟩,⟨Z2634,(R (R Z6708 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3458,(R (R Z7500 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3759,(R (R Z7819 u46 46) u104 104),(R u1 Z176 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z4976 u15 15) u79 79),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2036,Z5793,Z2036,Z2036⟩,⟨(R u53 Z2756 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4059 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5052 u15 15) u79 79),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2256,Z6094,Z2256,Z2256⟩,⟨(R u121 Z2941 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z771 14),Z4282,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5404,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2439,(R Z6425 u104 104),Z2439,Z2439⟩,⟨(R Z3206 u128 128),(R Z7358 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u53 Z1043 53),Z4612,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),Z5687,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6746,Z2671,Z2671⟩,⟨Z3545,Z7568,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3566,(R (R Z7587 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4648,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1837 4),Z5693,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z6773 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z202 65),Z3775,Z7830,(R u65 Z202 65)⟩,⟨(R u96 Z1217 96),(R (R Z4993 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R u117 Z2781 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4068 u15 15) u79 79),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1409,Z5194,Z1409,Z1409⟩,⟨Z2268,Z6114,Z2268,Z2268⟩,⟨Z2946,(R Z7131 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4302,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,Z5410,Z1594,Z1594⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6478 u46 46),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3230,Z7381,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7674 u46 46) u104 104),(R u65 Z31 65)⟩,⟨(R u86 Z1118 86),Z4698,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u53 Z1887 53),(R Z5723 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2704,Z6829,Z2704,Z2704⟩⟩,⟨⟨(R u86 Z264 86),Z3823,(R (R Z7852 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2128 121),Z5834,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2819 53),(R Z7024 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4089 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1433 96),(R Z5264 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2316 u46 46),Z6206,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z2981 121),Z7165,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4490,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5539 u103 103),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6622,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3337,Z7424,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,Z7746,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R (R Z4932 u15 15) u79 79),Z1141,Z1141⟩,⟨(R Z1950 u46 46),(R Z5748 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3862,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R (R Z5025 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨(R Z2883 u64 64),Z7058,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4110 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,Z5301,Z1479,Z1479⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨Z3092,Z7265,Z3092,Z3092⟩⟩,⟨⟨Z966,(R Z4538 u103 103),Z966,Z966⟩,⟨Z1734,Z5567,Z1734,Z1734⟩,⟨Z2600,Z6678,Z2600,Z2600⟩,⟨Z3412,(R (R Z7473 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,(R Z7797 u104 104),(R u68 Z164 68)⟩,⟨Z1177,(R (R Z4950 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1984,(R Z5778 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z6934,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2239 u123 123),Z6018,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z2925 57),Z7084,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4230,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u86 Z1535 86),(R Z5379 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7309,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R Z4582 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1799,(R Z5660 u103 103),Z1799,Z1799⟩,⟨Z2649,(R Z6727 u46 46),Z2649,Z2649⟩,⟨Z3489,Z7520,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,Z7610,(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),Z4672,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5699,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,(R (R Z6778 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),Z3782,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z212 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4997 u15 15) u79 79),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨(R u117 Z2785 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1418 u27 27),Z5206,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2276,Z6130,Z2276,Z2276⟩,⟨(R u57 Z2950 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4374,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 Z1637 96),Z5416,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2463,Z6494,Z2463,Z2463⟩,⟨(R Z3234 u64 64),Z7389,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7686 u64 64) u128 128),Z35⟩,⟨(R u86 Z1123 86),Z4722,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u117 Z1907 117),(R Z5730 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2709,Z6846,Z2709,Z2709⟩⟩,⟨⟨(R Z302 u15 15),Z3829,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1288,Z1288⟩,⟨Z2151,Z5843,Z2151,Z2151⟩,⟨(R u117 Z2833 117),(R Z7031 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4094 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1448,(R Z5273 u106 106),Z1448,Z1448⟩,⟨Z2321,Z6226,Z2321,Z2321⟩,⟨(R u57 Z3002 57),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z905,Z4502,Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z5545 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7439,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R Z7759 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1155,(R (R Z4936 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1969,(R Z5755 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2731 53),Z6888,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1327,(R (R Z5029 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2215,Z5868,Z2215,Z2215⟩,⟨(R Z2907 u128 128),Z7065,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4114 u15 15) u79 79),Z599,Z599⟩,⟨Z1497,Z5336,Z1497,Z1497⟩,⟨Z2388,Z6298,Z2388,Z2388⟩,⟨(R (R Z3099 u123 123) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4551 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),Z5571,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,(R Z6690 u46 46),Z2607,Z2607⟩,⟨Z3424,(R (R Z7482 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R (R Z7804 u46 46) u104 104),(R u68 Z168 68)⟩,⟨Z1181,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1181,Z1181⟩,⟨Z1998,(R Z5782 u106 106),Z1998,Z1998⟩,⟨(R u117 Z2749 117),Z6956,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3967,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1373 91),(R (R Z5045 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2243,Z6042,Z2243,Z2243⟩,⟨(R u57 Z2929 57),Z7093,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4246,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u86 Z1544 86),Z5387,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2415,(R Z6386 u46 46),Z2415,Z2415⟩,⟨(R (R Z3181 u46 46) u64 64),Z7333,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),Z4596,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5668 u106 106),Z1815,Z1815⟩,⟨Z2662,Z6734,Z2662,Z2662⟩,⟨Z3498,Z7544,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7632 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u86 Z1105 86),Z4680,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1865 u104 104),Z5704,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2694,Z6788,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R (R (R Z7841 u64 64) u104 104) u128 128),(R u65 Z219 65)⟩,⟨(R u96 Z1228 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7009,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1422 91),Z5231,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2289 u106 106),Z6150,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2954 57),Z7145,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4410,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1644 96),Z5525,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6530 u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R (R (R Z7722 u64 64) u104 104) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1127 86),(R (R Z4923 u15 15) u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1928,(R Z5738 u103 103),Z1928,Z1928⟩,⟨Z2715,(R (R Z6862 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3837,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨(R Z2161 u46 46),Z5849,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 Z2845 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4100 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1461,Z5286,Z1461,Z1461⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨Z3052,Z7191,Z3052,Z3052⟩⟩,⟨⟨Z924,Z4512,Z924,Z924⟩,⟨(R u65 Z1700 65),(R Z5550 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6650 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R Z7449 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3712,(R (R Z7767 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1162,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1162,Z1162⟩,⟨(R Z1973 u104 104),(R Z5770 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2736 53),Z6899,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3877,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,(R (R Z5033 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2220,Z5970,Z2220,Z2220⟩,⟨(R (R Z2911 u104 104) u128 128),Z7071,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4118 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u14 Z1506 14),Z5355,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2398 u78 78),Z6322,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R (R Z3103 u123 123) u128 128),Z7295,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4564 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),Z5576,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2611,Z2611⟩,⟨Z3430,(R (R Z7487 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3755,(R (R Z7811 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4973 u15 15) u79 79),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2003,(R Z5787 u106 106),Z2003,Z2003⟩,⟨Z2753,(R Z6965 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4056 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2253,(R Z6078 u104 104),Z2253,Z2253⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4274 u106 106),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5401,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2428,Z6406,Z2428,Z2428⟩,⟨Z3203,(R Z7349 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u53 Z1036 53),Z4606,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1822 4),Z5672,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6743,Z2667,Z2667⟩,⟨Z3505,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7656 u46 46),(R u65 Z27 65)⟩,⟨(R u86 Z1114 86),Z4690,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1879 53),(R Z5718 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2699,(R (R Z6792 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u14 Z243 14),Z3801,(R (R Z7847 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u57 Z1254 57),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),Z5829,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2809 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4085 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5252,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2293,(R (R Z6165 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u121 Z2974 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z879,(R Z4474 u106 106),Z879,Z879⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5533 u103 103),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2487,(R (R Z6568 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3317,Z7400,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7737 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1132,(R (R Z4928 u15 15) u79 79),Z1132,Z1132⟩,⟨(R Z1946 u46 46),(R Z5743 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2721 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1307,(R (R Z5021 u15 15) u79 79),Z1307,Z1307⟩,⟨Z2191,Z5856,Z2191,Z2191⟩,⟨Z2871,(R (R Z7052 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4104 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z5294,Z1471,Z1471⟩,⟨Z2342,Z6266,Z2342,Z2342⟩,⟨(R Z3073 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4526 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1720,Z5562,Z1720,Z1720⟩,⟨Z2581,(R Z6666 u104 104),Z2581,Z2581⟩,⟨Z3385,(R (R Z7460 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R (R Z7790 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1173,(R (R Z4946 u15 15) u79 79),Z1173,Z1173⟩,⟨Z1978,(R Z5774 u106 106),Z1978,Z1978⟩,⟨(R u117 Z2740 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R (R Z5037 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u57 Z2918 57),(R Z7078 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4198,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1527 96),(R Z5372 u103 103),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2402,Z6338,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7303 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z999 68),(R Z4574 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨Z2635,(R (R Z6710 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3760,(R Z7821 u104 104),(R u1 Z181 1)⟩,⟨(R u86 Z1212 86),(R (R Z4977 u15 15) u79 79),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨(R u53 Z2758 53),Z6972,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,(R (R Z4060 u15 15) u79 79),Z436,Z436⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5053 u15 15) u79 79),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2258,(R (R Z6098 u64 64) u128 128),Z2258,Z2258⟩,⟨(R u121 Z2942 121),Z7118,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z773 14),Z4290,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5405,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6442,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3207 u128 128),Z7359,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1044 u22 22),Z4622,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u4 Z1831 4),Z5689,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,(R (R Z6747 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3547,(R Z7574 u46 46),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R (R Z7596 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),Z4652,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),Z5694,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,Z6774,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z206 65),Z3776,(R (R Z7831 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1218,(R (R Z4994 u15 15) u79 79),Z1218,Z1218⟩,⟨Z2050,Z5809,Z2050,Z2050⟩,⟨(R u117 Z2782 117),Z6990,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z464,(R (R Z4073 u15 15) u79 79),Z464,Z464⟩,⟨Z1410,(R Z5198 u106 106),Z1410,Z1410⟩,⟨Z2273,Z6118,Z2273,Z2273⟩,⟨(R u57 Z2947 57),(R Z7133 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,Z4303,Z811,Z811⟩,⟨(R u96 Z1633 96),Z5412,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨Z3231,(R (R Z7384 u46 46) u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R (R Z7677 u64 64) u104 104) u128 128),(R u65 Z32 65)⟩,⟨(R u86 Z1119 86),Z4706,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u53 Z1888 53),(R Z5727 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2705,(R (R Z6838 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u86 Z270 86),Z3826,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2131 u106 106),Z5838,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2820 53),(R Z7025 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4090 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R Z5265 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2318 u46 46),Z6214,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z2998 u106 106),(R (R Z7166 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z899,Z4492,Z899,Z899⟩,⟨Z1659,(R Z5540 u103 103),Z1659,Z1659⟩,⟨(R (R Z2505 u104 104) u128 128),Z6623,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3341,(R Z7428 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R (R Z7747 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R Z4933 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1957,(R Z5749 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2726 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3863,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1317,(R (R Z5026 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2210,Z5864,Z2210,Z2210⟩,⟨(R Z2884 u64 64),(R Z7062 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4111 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5302,Z1487,Z1487⟩,⟨Z2376,Z6286,Z2376,Z2376⟩,⟨Z3093,(R (R Z7277 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z970,(R Z4540 u103 103),Z970,Z970⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨Z2601,Z6682,Z2601,Z2601⟩,⟨Z3413,(R Z7474 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,Z7798,(R u68 Z165 68)⟩,⟨Z1178,(R (R Z4951 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1986,(R Z5779 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2745 117),Z6939,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1369 91),(R (R Z5042 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2240 u123 123),Z6022,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z2926 57),Z7087,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4234,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5380 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2409,Z6358,Z2409,Z2409⟩,⟨Z3158,Z7317,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4584 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1805,(R Z5661 u103 103),Z1805,Z1805⟩,⟨Z2658,(R (R Z6730 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3491,(R (R Z7521 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R (R Z7622 u64 64) u104 104) u128 128),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z4676,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),Z5700,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6781,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z213 65),Z3783,(R (R Z7837 u46 46) u104 104),(R u65 Z213 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4998 u15 15) u79 79),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2056,Z5819,Z2056,Z2056⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7005 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4078 u15 15) u79 79) u103 103),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5224 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2278,Z6142,Z2278,Z2278⟩,⟨(R u57 Z2951 57),Z7137,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4382 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1638 96),Z5417,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,(R Z6509 u104 104),Z2472,Z2472⟩,⟨(R Z3235 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1124 86),Z4726,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 Z1914 117),(R Z5732 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2710,(R (R Z6847 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z303 u15 15),Z3830,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1290,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1290,Z1290⟩,⟨(R Z2157 u46 46),Z5844,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 Z2834 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4095 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1453,(R Z5275 u106 106),Z1453,Z1453⟩,⟨Z2322,(R (R Z6230 u64 64) u128 128),Z2322,Z2322⟩,⟨(R u57 Z3010 57),(R (R Z7171 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u86 Z908 86),Z4506,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u65 Z1692 65),(R Z5547 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,(R Z7440 u46 46),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3707,(R (R Z7762 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1158,(R (R Z4938 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1970,(R Z5758 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2732 53),Z6892,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3874,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,(R (R Z5030 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2216,Z5958,Z2216,Z2216⟩,⟨(R Z2908 u104 104),Z7066,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4115 u15 15) u79 79),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1498,Z5339,Z1498,Z1498⟩,⟨(R Z2395 u106 106),Z6302,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u4 Z980 4),(R Z4552 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨Z2608,(R Z6694 u46 46),Z2608,Z2608⟩,⟨Z3425,(R Z7483 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,(R Z7805 u104 104),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z4970 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2000,(R Z5783 u106 106),Z2000,Z2000⟩,⟨(R u117 Z2750 117),Z6957,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4053 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5046 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2245,Z6050,Z2245,Z2245⟩,⟨(R u121 Z2931 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4250,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1553,Z5393,Z1553,Z1553⟩,⟨Z2418,Z6394,Z2418,Z2418⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7339 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),Z4600,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1816 u103 103),(R Z5669 u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2663 u123 123),Z6737,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3500,Z7549,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7641,(R u65 Z24 65)⟩,⟨(R u86 Z1108 86),Z4682,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1871,(R (R Z5708 u103 103) u106 106),Z1871,Z1871⟩,⟨Z2695,(R Z6789 u46 46),Z2695,Z2695⟩⟩,⟨⟨Z225,Z3789,(R (R (R Z7842 u64 64) u104 104) u128 128),Z225⟩,⟨Z1235,(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z5824,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2806,(R Z7010 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1423 91),Z5233,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2290 u106 106),(R Z6154 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2955 57),Z7147,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4414,Z859,Z859⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6554 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7396 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1128 86),(R (R Z4925 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1931,(R Z5739 u103 103),Z1931,Z1931⟩,⟨Z2716,(R (R Z6868 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3839,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1300,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1300,Z1300⟩,⟨(R Z2162 u46 46),Z5853,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 Z2847 117),Z7038,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4101 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1464,Z5288,Z1464,Z1464⟩,⟨Z2330,Z6250,Z2330,Z2330⟩,⟨Z3060,Z7197,Z3060,Z3060⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4514 u103 103) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1706,Z5552,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6654 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,Z7450,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3713,(R (R Z7768 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1163,(R (R Z4943 u15 15) u79 79),Z1163,Z1163⟩,⟨(R Z1974 u104 104),(R Z5771 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2737 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3878,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R (R Z5034 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u57 Z2914 57),Z7072,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4119 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6326 u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7297,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4568 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2613,Z6702,Z2613,Z2613⟩,⟨Z3451,(R (R Z7488 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3756,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z4974 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2032,Z5790,Z2032,Z2032⟩,⟨(R u53 Z2754 53),(R Z6967 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4057 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2254,(R Z6086 u46 46),Z2254,Z2254⟩,⟨(R u121 Z2939 121),(R Z7114 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4275 u106 106),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u96 Z1581 96),Z5402,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2430,Z6418,Z2430,Z2430⟩,⟨Z3204,(R (R Z7352 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u53 Z1038 53),Z4608,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),Z5682,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R Z6744 u46 46),Z2668,Z2668⟩,⟨Z3517,(R (R Z7566 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7659 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u86 Z1115 86),Z4692,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u53 Z1881 53),(R Z5719 u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2700,Z6798,Z2700,Z2700⟩⟩,⟨⟨(R Z251 u22 22),Z3803,(R (R Z7848 u64 64) u128 128),(R Z251 u22 22)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2123 121),Z5830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2810 53),(R Z7018 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4086 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5256,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R Z2294 u106 106),(R (R Z6166 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2976 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4478,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5535 u103 103),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2493,(R Z6577 u104 104),Z2493,Z2493⟩,⟨Z3319,(R (R Z7410 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R Z4929 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1947,(R Z5744 u103 103),Z1947,Z1947⟩,⟨(R u53 Z2722 53),(R Z6878 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3859,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R (R Z5022 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2194,Z5858,Z2194,Z2194⟩,⟨Z2878,Z7053,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4106 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z5295,Z1472,Z1472⟩,⟨Z2344,(R Z6270 u104 104),Z2344,Z2344⟩,⟨(R Z3074 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z956,(R Z4530 u103 103),Z956,Z956⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨Z2582,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2582,Z2582⟩,⟨Z3386,(R (R Z7467 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1174,(R (R Z4947 u15 15) u79 79),Z1174,Z1174⟩,⟨Z1979,(R Z5775 u106 106),Z1979,Z1979⟩,⟨(R u117 Z2741 117),(R Z6928 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z384 u104 104),Z3882,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1338,(R (R Z5038 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2233,(R Z6006 u104 104),Z2233,Z2233⟩,⟨(R u57 Z2920 57),Z7079,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4206,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5373 u106 106),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2403,Z6342,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7304,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4576 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,(R (R Z5653 u103 103) u106 106),Z1787,Z1787⟩,⟨Z2639,(R (R Z6712 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3471,Z7510,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3761,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u1 Z182 1)⟩,⟨(R u96 Z1213 96),(R (R Z4978 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2040,Z5797,Z2040,Z2040⟩,⟨(R u53 Z2759 53),(R Z6976 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,(R (R Z4065 u15 15) u79 79),Z440,Z440⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5054 u15 15) u79 79),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2264,(R (R Z6100 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z2943 121),Z7123,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4291,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1588 96),Z5407,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2450 u79 79),(R (R Z6446 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3208 u128 128),Z7360,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z4630,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1833 4),Z5690,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,Z6764,Z2673,Z2673⟩,⟨Z3548,Z7576,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35794 ok35794)
