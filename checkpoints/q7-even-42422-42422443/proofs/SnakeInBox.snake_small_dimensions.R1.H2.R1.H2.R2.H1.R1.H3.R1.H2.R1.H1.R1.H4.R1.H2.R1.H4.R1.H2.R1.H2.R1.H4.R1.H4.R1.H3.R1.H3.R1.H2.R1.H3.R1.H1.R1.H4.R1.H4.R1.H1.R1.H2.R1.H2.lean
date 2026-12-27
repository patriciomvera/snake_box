import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s19193 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956696973356) (lf 90119) (lf 90119)) (node (lf 8781505959783715651750) (lf 124807723647032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1859747) (lf 3309881)) (node (node (lf 10403045515) (lf 9297996782744185028662) (lf 10403045515) (lf 10403045515)) (node (lf 31339772813337) (lf 1153025967607234572) (lf 31339772813337) (lf 31339772813337)) (lf 7315693613) (lf 3539325)) (node (node (lf 1270064576834265098) (lf 1080989269525037146) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161600707) (lf 120956345843734) (lf 14161600707) (lf 14161600707)) (lf 2007269) (lf 1135006070465789957)) (node (node (lf 88859811120685952419553286) (lf 1022420479841370138) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 103367511432038939215151126) (lf 140752253648932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105599) (lf 131956697260132))) (node (node (node (lf 1597603) (lf 9371765740242601426990) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 999902478013808700) (lf 3959857203) (lf 3959857203)) (lf 108203214782563847118798918) (lf 3424597)) (node (node (lf 11879456911) (lf 9371972910223507357750) (lf 11879456911) (lf 11879456911)) (node (lf 33539064504365) (lf 7305793436785970806798) (lf 33539064504365) (lf 33539064504365)) (lf 17114734831) (lf 100064484048940)) (node (node (lf 14832328845) (lf 124803965255692) (lf 14832328845) (lf 14832328845)) (node (lf 8486466154191170060422) (lf 1153043560464629782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114783975) (lf 1144014369836744758)) (node (node (lf 3825541157) (lf 124807857881120) (lf 3825541157) (lf 3825541157)) (node (lf 14564384969) (lf 140752253665318) (lf 14564384969) (lf 14564384969)) (lf 3260681) (lf 138554572333180))) (node (node (node (lf 1171591) (lf 1135039059170656302) (lf 1171591) (lf 1171591)) (node (lf 33538930286613) (lf 1044959921273897028) (lf 33538930286613) (lf 33538930286613)) (lf 15638257833) (lf 3375461)) (node (node (lf 10182836929063844724740) (lf 1080983769819332666) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705583) (lf 855765297221861396) (lf 69823216705583) (lf 69823216705583)) (lf 958547) (lf 139646903238700)) (node (node (lf 14966841499) (lf 124804502126612) (lf 14966841499) (lf 14966841499)) (node (lf 14698504331) (lf 104457765847072) (lf 14698504331) (lf 14698504331)) (lf 2056315) (lf 119860458741850)) (node (node (lf 11745452195) (lf 846766896543399972) (lf 11745452195) (lf 11745452195)) (node (lf 14832853197) (lf 140750776483896) (lf 14832853197) (lf 14832853197)) (lf 3162395) (lf 112162266054700))) (node (node (node (lf 1253521) (lf 1135019268364009524) (lf 1253521) (lf 1253521)) (node (lf 34638441930775) (lf 140753059471464) (lf 34638441930775) (lf 34638441930775)) (lf 1958125) (lf 3285391)) (node (node (lf 3825410071) (lf 1135026966556016730) (lf 3825410071) (lf 3825410071)) (node (lf 12819292335) (lf 140747420925972) (lf 12819292335) (lf 12819292335)) (lf 2023603) (lf 1135002772535476270)) (node (node (lf 8338730055520019054755) (lf 1022407285433204758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 745555) (lf 6936723459416915230756) (lf 745555) (lf 745555)) (lf 9445872513900345131196) (lf 981902375571374166)) (node (node (lf 1433647) (lf 124809335062566) (lf 1433647) (lf 1433647)) (node (lf 14967070935) (lf 1153049060707205182) (lf 14967070935) (lf 14967070935)) (lf 3408175) (lf 1026922976333217836)))) (node (node (node (node (lf 286739) (lf 1144040757645852716) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 127558583386168) (lf 1450033) (lf 1450033)) (lf 107598382910851810972958756) (lf 3473723)) (node (node (lf 1155085) (lf 1026932877441138742) (lf 1155085) (lf 1155085)) (node (lf 1405154423310975000) (lf 8191029986742780477454) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16175177933) (lf 3441023)) (node (node (lf 1794203) (lf 1144046261378203738) (lf 1794203) (lf 1794203)) (node (lf 1459221259480481796) (lf 1153024868766679062) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443547829) (lf 837769595174993974)) (node (node (lf 127005875364007) (lf 1044959918455324698) (lf 127005875364007) (lf 127005875364007)) (node (lf 122610110881943) (lf 855775192826708006) (lf 122610110881943) (lf 122610110881943)) (lf 17249050865) (lf 1144039658604183652))) (node (node (node (lf 172037) (lf 8412553062806469427246) (lf 172037) (lf 172037)) (node (lf 12282405043) (lf 140750105632828) (lf 12282405043) (lf 12282405043)) (lf 131407143297191) (lf 3408215)) (node (node (lf 1543675923) (lf 1144046258962284598) (lf 1543675923) (lf 1543675923)) (node (lf 12685107381) (lf 8191327224318187470862) (lf 12685107381) (lf 12685107381)) (lf 17114718383) (lf 13690568711)) (node (node (lf 14832607381) (lf 1022424876948422668) (lf 14832607381) (lf 14832607381)) (node (lf 14564270279) (lf 1153018271965249562) (lf 14564270279) (lf 14564270279)) (lf 16577781943) (lf 1026922978548154426)) (node (node (lf 7046897705) (lf 15235514400) (lf 7046897705) (lf 7046897705)) (node (lf 52232909840411) (lf 140749299974192) (lf 52232909840411) (lf 52232909840411)) (lf 3244301) (lf 139654083960958))) (node (node (node (lf 204807) (lf 918834391621746740) (lf 204807) (lf 204807)) (node (lf 93091568025196665124454420) (lf 1044959921408114758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8855486620552901755048) (lf 3359079)) (node (node (lf 1237015) (lf 9371972912422530613306) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 120956211429396) (lf 12819325103) (lf 12819325103)) (lf 811091) (lf 819750798618968110)) (node (node (lf 14966841487) (lf 124804502323220) (lf 14966841487) (lf 14966841487)) (node (lf 1062962225558880396) (lf 140750105313312) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007675) (lf 126457528238085)) (node (node (lf 12550758539) (lf 1022425978070679588) (lf 12550758539) (lf 12550758539)) (node (lf 1826911) (lf 140752387293240) (lf 1826911) (lf 1826911)) (lf 3244321) (lf 1144013269854748716))) (node (node (node (lf 1646745) (lf 9371909858729212428340) (lf 1646745) (lf 1646745)) (node (lf 65425170161703) (lf 738667307118886924) (lf 65425170161703) (lf 65425170161703)) (lf 1941675) (lf 3424627)) (node (node (lf 5972959257) (lf 138554572898428) (lf 5972959257) (lf 5972959257)) (node (lf 17248542909) (lf 82467130441750) (lf 17248542909) (lf 17248542909)) (lf 1859795) (lf 1144009971319816199)) (node (node (lf 88253503491431971867082756) (lf 1022420479572934678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698569875) (lf 1153012775078117412) (lf 14698569875) (lf 14698569875)) (lf 2089087) (lf 1144031962022789206)) (node (node (lf 34637904994319) (lf 140754334040102) (lf 34637904994319) (lf 34637904994319)) (node (lf 778329) (lf 8560289158177139441734) (lf 778329) (lf 778329)) (lf 3244337) (lf 117661435084844)))) (node (node (node (node (lf 1597573) (lf 6862999539014284247086) (lf 1597573) (lf 1597573)) (node (lf 11879702697) (lf 1022421581634715708) (lf 11879702697) (lf 11879702697)) (lf 134705543946405) (lf 3350935)) (node (node (lf 13758472331) (lf 1144026467752984630) (lf 13758472331) (lf 13758472331)) (node (lf 94905178115550791936065562) (lf 999877188910317582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1957999) (lf 100064484048903)) (node (node (lf 12550627475) (lf 1144046262049292388) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878649892996) (lf 8191237156723686408214) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8523800631) (lf 1026920779524898870)) (node (node (lf 8486322024707362447494) (lf 124805710135328) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9076798002144061571270) (lf 7010609516003201613862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227907) (lf 1135033558256893957))) (node (node (node (lf 1220741) (lf 963882482120966190) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 1022425979815510078) (lf 12550856883) (lf 12550856883)) (lf 9076870067985174806694) (lf 3440987)) (node (node (lf 10134659219) (lf 1026932877709574202) (lf 10134659219) (lf 10134659219)) (node (lf 16980091067) (lf 8560289127390813863950) (lf 16980091067) (lf 16980091067)) (lf 1153054011731837160) (lf 125353386082348)) (node (node (lf 120958896783508) (lf 1044959917515800588) (lf 120958896783508) (lf 120958896783508)) (node (lf 15638143177) (lf 120957285204000) (lf 15638143177) (lf 15638143177)) (lf 17248985305) (lf 131953878056967)) (node (node (lf 11879653541) (lf 127558583386144) (lf 11879653541) (lf 11879653541)) (node (lf 104576584825607806998102042) (lf 1153030368069730352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277077) (lf 810743593928343596))) (node (node (node (lf 1187975) (lf 918836590645035060) (lf 1187975) (lf 1187975)) (node (lf 1098981675319574692) (lf 1130525566756962392) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 892971) (lf 3539303)) (node (node (lf 12282175639) (lf 1135039059975962682) (lf 12282175639) (lf 12282175639)) (node (lf 1564855) (lf 6125057704176870785044) (lf 1564855) (lf 1564855)) (lf 2023669) (lf 112161864065070)) (node (node (lf 122058542629006) (lf 1022435872601735188) (lf 122058542629006) (lf 122058542629006)) (node (lf 581647) (lf 140750776483872) (lf 581647) (lf 581647)) (lf 2056379) (lf 16107798535)) (node (node (lf 26941055082509) (lf 140752723410980) (lf 26941055082509) (lf 26941055082509)) (node (lf 778327) (lf 1153040264479834172) (lf 778327) (lf 778327)) (lf 3309861) (lf 981884780365135916))) (node (node (node (lf 1006739467) (lf 9371972909123995729972) (lf 1006739467) (lf 1006739467)) (node (lf 105015642742935) (lf 140746883858444) (lf 105015642742935) (lf 105015642742935)) (lf 1958059) (lf 3187075)) (node (node (lf 14563877013) (lf 1080983771698380886) (lf 14563877013) (lf 14563877013)) (node (lf 17181425852) (lf 8191093041535610290198) (lf 17181425852) (lf 17181425852)) (lf 2007157) (lf 837768495663366196)) (node (node (lf 8412526037914533249156) (lf 1022439171270885398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1531287650886631492) (lf 855774093315080228) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 14093884496544365527102) (lf 131956026155098)) (node (node (lf 91277957943849737030778894) (lf 1022424879364341808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 193520355442720) (lf 140752388325470) (lf 193520355442720) (lf 193520355442720)) (lf 3424565) (lf 139651667968044)))) (node (node (node (node (lf 1335435) (lf 6863008546213539004462) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 972880880249536572) (lf 16174686353) (lf 16174686353)) (lf 9003074083391570215076) (lf 3342663)) (node (node (lf 11745239183) (lf 9371909859828724056118) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 8191102044336818536462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1040495) (lf 95666571690028)) (node (node (lf 10403094669) (lf 9372081023002843512934) (lf 10403094669) (lf 10403094669)) (node (lf 127008023060679) (lf 999920073622405142) (lf 127008023060679) (lf 127008023060679)) (lf 2089207) (lf 131953610252342)) (node (node (lf 3288670247) (lf 103360737280032) (lf 3288670247) (lf 3288670247)) (node (lf 9076798002144061472918) (lf 990896382766727206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3383707) (lf 1144040758250029158))) (node (node (node (lf 122887) (lf 1080983769014026286) (lf 122887) (lf 122887)) (node (lf 12550824083) (lf 1022425980218163268) (lf 12550824083) (lf 12550824083)) (lf 132506789404901) (lf 3318163)) (node (node (lf 14161207443) (lf 1144026468021420090) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 8191029990041315360788) (lf 16980091061) (lf 16980091061)) (lf 1153054011731804336) (lf 16107216940)) (node (node (lf 12819062935) (lf 1022420479036063758) (lf 12819062935) (lf 12819062935)) (node (lf 13758980291) (lf 999890383049900064) (lf 13758980291) (lf 13758980291)) (lf 140753999134936) (lf 1135009369739460666)) (node (node (lf 1400875) (lf 1022408385884373028) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675162) (lf 140750105313336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927) (lf 131953072652332))) (node (node (node (lf 1187973) (lf 963882482523619380) (lf 1187973) (lf 1187973)) (node (lf 1098981675319459988) (lf 17181728988) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 811083) (lf 3342697)) (node (node (lf 7896026202252887867526) (lf 131955758301270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2089151) (lf 7010510426915794632724) (lf 2089151) (lf 2089151)) (lf 2007219) (lf 131953073365038)) (node (node (lf 2617548835) (lf 140752723279892) (lf 2617548835) (lf 2617548835)) (node (lf 6375923727) (lf 122060555403296) (lf 6375923727) (lf 6375923727)) (lf 1711436586065756220) (lf 139651668025470)) (node (node (lf 90673421238059478307651620) (lf 1022420480646676518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 69825364451415) (lf 1153030369009254462) (lf 69825364451415) (lf 69825364451415)) (lf 3375405) (lf 1135007169977434156))) (node (node (node (lf 9597722763) (lf 1144046258828066868) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161174) (lf 1153012773467504652) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1663147) (lf 3416479)) (node (node (lf 50031738707979) (lf 1080990368768245846) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 8191102048734865047574) (lf 4765294659) (lf 4765294659)) (lf 958565) (lf 1026919680013271092)) (node (node (lf 30239724216359) (lf 124804904779802) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232775720983) (lf 990895283120865316) (lf 52232775720983) (lf 52232775720983)) (lf 9445881521099733975230) (lf 1144034161180262490)) (node (node (lf 96218744414351) (lf 140752723509296) (lf 96218744414351) (lf 96218744414351)) (lf 811043) (lf 3473719) (lf 1026940568519524396))))) (node (node (node (node (node (lf 155655) (lf 1135032458745249836) (lf 155655) (lf 155655)) (node (lf 8781505959783715651726) (lf 124809065988152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1876069) (lf 3359035)) (node (node (lf 11476787339) (lf 9371783759039157452854) (lf 11476787339) (lf 11476787339)) (node (lf 11511025036863824265240) (lf 140752253452300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8389500973) (lf 3359103)) (node (node (lf 1269907) (lf 9371972930014716657754) (lf 1269907) (lf 1269907)) (node (lf 8338874188302428700867) (lf 999881586957025302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007221) (lf 1135006071070359604)) (node (node (lf 100617059377319) (lf 1022424877887946778) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311441748167) (lf 1153043561404153892) (lf 119311441748167) (lf 119311441748167)) (lf 17249067249) (lf 1135032458745249797))) (node (node (node (lf 7158066364012550996100) (lf 918836590242381870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187619) (lf 1130525564877914172) (lf 3557187619) (lf 3557187619)) (lf 108203214782563847118798886) (lf 3473749)) (node (node (lf 11879456909) (lf 1080990366620762166) (lf 11879456909) (lf 11879456909)) (node (lf 68723570860085) (lf 8191237152325639897102) (lf 68723570860085) (lf 68723570860085)) (lf 16175194287) (lf 102258474057733)) (node (node (lf 14832607387) (lf 137998104789004) (lf 14832607387) (lf 14832607387)) (node (lf 1035945575462789254) (lf 999883785980084250) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17114783959) (lf 1144014369970962486)) (node (node (lf 7046766629) (lf 138001997414432) (lf 7046766629) (lf 7046766629)) (node (lf 14564384921) (lf 1153043561538371622) (lf 14564384921) (lf 14564384921)) (lf 3293449) (lf 139654083887109))) (node (node (node (lf 1237127) (lf 1144046258425413678) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 140752723673156) (lf 31339638464533) (lf 31339638464533)) (lf 16175145189) (lf 3424613)) (node (node (lf 12147925139) (lf 9298140900131284402234) (lf 12147925139) (lf 12147925139)) (node (lf 69823216672815) (lf 882786895388737556) (lf 69823216672815) (lf 69823216672815)) (lf 958515) (lf 139646432804871)) (node (node (lf 12819030159) (lf 137998641659924) (lf 12819030159) (lf 12819030159)) (node (lf 121509793800333) (lf 122052099375136) (lf 121509793800333) (lf 121509793800333)) (lf 1024123) (lf 125358016864356)) (node (node (lf 12550791339) (lf 1022420480512458788) (lf 12550791339) (lf 12550791339)) (node (lf 16980353243) (lf 140751984590904) (lf 16980353243) (lf 16980353243)) (lf 3195163) (lf 981883680853491756))) (node (node (node (lf 1384593) (lf 1144026467618766900) (lf 1384593) (lf 1384593)) (node (lf 65425170178103) (lf 666609712812425228) (lf 65425170178103) (lf 65425170178103)) (lf 1941731) (lf 3482023)) (node (node (lf 2214797333) (lf 1135032464114155620) (lf 2214797333) (lf 2214797333)) (node (lf 140200551833775) (lf 1153024868632461332) (lf 140200551833775) (lf 140200551833775)) (lf 2056419) (lf 1135002772669693998)) (node (node (lf 1351717) (lf 1022408384944848918) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 7010510435711887654948) (lf 6107619411) (lf 6107619411)) (lf 9445872513900345000124) (lf 1035945571099918422)) (node (node (lf 34637904994347) (lf 1022439172344627238) (lf 34637904994347) (lf 34637904994347)) (node (lf 17114587355) (lf 8191246189211708604484) (lf 17114587355) (lf 17114587355)) (lf 3440943) (lf 1035930175722176556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138554572242988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 17181728824) (lf 26941189365801) (lf 26941189365801)) (lf 107598678076771388835266596) (lf 3506491)) (node (node (lf 1206988890263601156) (lf 1035940076695896118) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1531963) (lf 1153003977508569102) (lf 1531963) (lf 1531963)) (lf 16980484325) (lf 3473791)) (node (node (lf 12550627475) (lf 9372081016405773746266) (lf 12550627475) (lf 12550627475)) (node (lf 918844288368394372) (lf 990896381692985366) (lf 918844288368394372) (lf 918844288368394372)) (lf 2023543) (lf 837769595309211702)) (node (node (lf 6715398561535624495238) (lf 140752723329050) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119311441649815) (lf 120957419585574) (lf 119311441649815) (lf 119311441649815)) (lf 2105585) (lf 1144039658738401380))) (node (node (node (lf 303109) (lf 1080966176827719726) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 140752723607612) (lf 12550840499) (lf 12550840499)) (lf 9076870068535266394310) (lf 3424599)) (node (node (lf 1812111379) (lf 9372080996614564446262) (lf 1812111379) (lf 1812111379)) (node (lf 1548475) (lf 1153040261392826382) (lf 1548475) (lf 1548475)) (lf 1144046262788341934) (lf 119855693643820)) (node (node (lf 14832607373) (lf 1022435872064864268) (lf 14832607373) (lf 14832607373)) (node (lf 15638012103) (lf 140747823579162) (lf 15638012103) (lf 15638012103)) (lf 16577650871) (lf 1026922978682372154)) (node (node (lf 11342766245) (lf 16846127136) (lf 11342766245) (lf 11342766245)) (node (lf 12765696389844703002698) (lf 1153024870511509552) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383) (lf 1144052852273938437))) (node (node (node (lf 335879) (lf 1080963978207084596) (lf 335879) (lf 335879)) (node (lf 99517816152213) (lf 140754334302278) (lf 99517816152213) (lf 99517816152213)) (lf 909421) (lf 3408231)) (node (node (lf 10256632912558071889926) (lf 1080990366889197626) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564859) (lf 999880487445200916) (lf 1564859) (lf 1564859)) (lf 811059) (lf 819750798753185838)) (node (node (lf 104463940632718) (lf 846758100450377748) (lf 104463940632718) (lf 104463940632718)) (node (lf 8707854107422429315212) (lf 140750239547424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072827) (lf 126457528492134)) (node (node (lf 837765199679471754) (lf 1022435873675477028) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376087639) (lf 140753058463800) (lf 6376087639) (lf 6376087639)) (lf 3277089) (lf 837769590141796396))) (node (node (node (lf 1646761) (lf 1080983769416679476) (lf 1646761) (lf 1646761)) (node (lf 93696104730989123407855654) (lf 882782497342226444) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1958115) (lf 3473779)) (node (node (lf 5973155865) (lf 139654084526206) (lf 5973155865) (lf 5973155865)) (node (lf 17248542897) (lf 855766396733489174) (lf 17248542897) (lf 17248542897)) (lf 1859763) (lf 1144009971924451374)) (node (node (lf 88255274414891845003001860) (lf 1022424877619511318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 981902380672499858) (lf 792723698129174564) (lf 981902380672499858) (lf 981902380672499858)) (lf 14093884496544902529118) (lf 1144031962157006934)) (node (node (lf 61027123601455) (lf 124806381371440) (lf 61027123601455) (lf 61027123601455)) (node (lf 6376071201) (lf 1153043563685855302) (lf 6376071201) (lf 6376071201)) (lf 3260721) (lf 125358016593964)))) (node (node (node (node (lf 1204359) (lf 1080962878292787246) (lf 1204359) (lf 1204359)) (node (lf 11879702673) (lf 882808887701962812) (lf 11879702673) (lf 11879702673)) (lf 9003074085041039229124) (lf 3547567)) (node (node (lf 918813498284261508) (lf 8412679167994082541622) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124557991190806554) (lf 140747018076174) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8523735143) (lf 16107216903)) (node (node (lf 14698111123) (lf 9372081021903331885156) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 8191246163922941165590) (lf 1630279) (lf 1630279)) (lf 7986798679) (lf 1035927978913873974)) (node (node (lf 8486322024707295297670) (lf 124806381305888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8191327264458147414166) (lf 7231970444888118886438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479) (lf 1135033558861054054))) (node (node (node (lf 1351813) (lf 1135019267961356334) (lf 1351813) (lf 1351813)) (node (lf 12282388643) (lf 1022435875420307518) (lf 12282388643) (lf 12282388643)) (lf 1908841) (lf 3473755)) (node (node (lf 10403094675) (lf 1035940076964331578) (lf 10403094675) (lf 10403094675)) (node (lf 1548469) (lf 1153043559927758862) (lf 1548469) (lf 1548469)) (lf 9445818464107210014896) (lf 126450682658821)) (node (node (lf 120958896783500) (lf 140754333827084) (lf 120958896783500) (lf 120958896783500)) (node (lf 1663051) (lf 999889283538255904) (lf 1663051) (lf 1663051)) (lf 16443580633) (lf 131953878687802)) (node (node (lf 15637749925) (lf 138004279394336) (lf 15637749925) (lf 15637749925)) (node (lf 122610379350219) (lf 1153040263674527792) (lf 122610379350219) (lf 122610379350219)) (lf 3293461) (lf 819750793317302316))) (node (node (node (lf 1253511) (lf 8043618184630142189620) (lf 1253511) (lf 1253511)) (node (lf 1098981675319574676) (lf 124809469722718) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 909411) (lf 3178857)) (node (node (lf 14429659287) (lf 1144046259230720058) (lf 14429659287) (lf 14429659287)) (node (lf 17114325175) (lf 6936714443421567451156) (lf 17114325175) (lf 17114325175)) (lf 2056437) (lf 963865986829303854)) (node (node (lf 122058542596238) (lf 1022439171136667668) (lf 122058542596238) (lf 122058542596238)) (node (lf 778255) (lf 120960775290912) (lf 778255) (lf 778255)) (lf 2072701) (lf 16107798663)) (node (node (lf 33538393350157) (lf 1022413883576811558) (lf 33538393350157) (lf 33538393350157)) (node (lf 8523604055) (lf 140752253845564) (lf 8523604055) (lf 8523604055)) (lf 3227943) (lf 1026920777309929516))) (node (node (node (lf 1812045835) (lf 1080990366486544436) (lf 1812045835) (lf 1812045835)) (node (lf 135801968320663) (lf 1153011673955860492) (lf 135801968320663) (lf 135801968320663)) (lf 1859787) (lf 3219847)) (node (node (lf 118757524684948) (lf 9371927891819419615318) (lf 118757524684948) (lf 118757524684948)) (node (lf 140750240579760) (lf 1153011674626949142) (lf 140750240579760) (lf 140750240579760)) (lf 8389566565) (lf 837768490630152199)) (node (node (lf 1026919682161262724) (lf 1130525562327777302) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1531287650886631444) (lf 120957285367844) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 115457101795695841518534718) (lf 131956026171482)) (node (node (lf 97318524510351) (lf 124809335144496) (lf 97318524510351) (lf 97318524510351)) (lf 827491) (lf 3473717) (lf 1026938369496236076)))) (node (node (node (node (lf 1597579) (lf 918834391219093550) (lf 1597579) (lf 1597579)) (node (lf 1080961229026295952) (lf 1022435875286089788) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1892455) (lf 3440975)) (node (node (lf 11745222795) (lf 8412697182392592056374) (lf 11745222795) (lf 11745222795)) (node (lf 9224218816401005428890) (lf 1153012773601722382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 8523735087) (lf 98959536521221)) (node (node (lf 12684845205) (lf 1144052859924365436) (lf 12684845205) (lf 12684845205)) (node (lf 127008023044291) (lf 1044956069896192022) (lf 127008023044291) (lf 127008023044291)) (lf 2023655) (lf 1135007169977434117)) (node (node (lf 3825541159) (lf 124807186710560) (lf 3825541159) (lf 3825541159)) (node (lf 9076798001593970114710) (lf 1153025969352065062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761) (lf 138554572242949))) (node (node (node (lf 188423) (lf 1080989266572247086) (lf 188423) (lf 188423)) (node (lf 6863008549520194945170) (lf 1022435875822960708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15638257893) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 8486466146488078221370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 738671705165398036) (lf 1564735) (lf 1564735)) (lf 1153054011597586608) (lf 16106487815)) (node (node (lf 14966546583) (lf 1022424877082640398) (lf 14966546583) (lf 14966546583)) (node (lf 14698520779) (lf 140748628738080) (lf 14698520779) (lf 14698520779)) (lf 135256306680024) (lf 1144016568860000314)) (node (node (lf 3154485291) (lf 747687706351681572) (lf 3154485291) (lf 3154485291)) (node (lf 9224371956933029609626) (lf 120959030247480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079) (lf 1135002771930857516))) (node (node (node (lf 1253509) (lf 981896881033134132) (lf 1253509) (lf 1253509)) (node (lf 1499191) (lf 17181925596) (lf 1499191) (lf 1499191)) (lf 811051) (lf 3359083)) (node (node (lf 1253401) (lf 1135024767532761174) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 7231871355800711905300) (lf 12819325111) (lf 12819325111)) (lf 2056439) (lf 131953072652295)) (node (node (lf 87650737709102135901454371) (lf 140754333892628) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12322920488879004368910) (lf 17181671456) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1711436586065690684) (lf 139651667968007)) (node (node (lf 90673421238059478307651596) (lf 1022421580158320678) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8523604059) (lf 1153040264614051902) (lf 8523604059) (lf 8523604059)) (lf 3440941) (lf 1144014369366392876))) (node (node (node (lf 10403029131) (lf 9372080995515052818484) (lf 10403029131) (lf 10403029131)) (node (lf 1107986125593821334) (lf 1153018271025725452) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9224444023323630321834) (lf 3441021)) (node (node (lf 1270046982567772170) (lf 9298194958719975735382) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13356277955) (lf 1153012774138593302) (lf 13356277955) (lf 13356277955)) (lf 7852564533) (lf 1035926877187244037)) (node (node (lf 56628540203047) (lf 137999044313114) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106488855) (lf 1153024869706203172) (lf 48934106488855) (lf 48934106488855)) (lf 9445881521099197104318) (lf 1035953265466703877)) (node (node (lf 105015105872015) (lf 103360737280056) (lf 105015105872015) (lf 105015105872015)) (lf 1876195) (lf 3522871) (lf 131956025802796))))) (node (node (node (node (node (lf 155659) (lf 1144039658134208556) (lf 155659) (lf 155659)) (node (lf 8781505959783715618958) (lf 15235514424) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 57731139018789) (lf 3391803)) (node (node (lf 13624270987) (lf 963882482657837110) (lf 13624270987) (lf 13624270987)) (node (lf 11511025036863824265240) (lf 1153043559793541132) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16175177957) (lf 3383707)) (node (node (lf 1269899) (lf 1080990369036681306) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 140747555143702) (lf 1613893) (lf 1613893)) (lf 16980549861) (lf 1144013269854748677)) (node (node (lf 127005338427555) (lf 1022435873004388378) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311441748119) (lf 792724797640802342) (lf 119311441748119) (lf 119311441748119)) (lf 17249050865) (lf 1135032459349426276))) (node (node (node (lf 1089541) (lf 7896044228741662457902) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 1044938474623098940) (lf 3557187603) (lf 3557187603)) (lf 108203214782563297027211302) (lf 3490133)) (node (node (lf 96766755192972) (lf 9371981917422762115126) (lf 96766755192972) (lf 96766755192972)) (node (lf 68723570860077) (lf 990900779202691086) (lf 68723570860077) (lf 68723570860077)) (lf 17114718439) (lf 102263507337260)) (node (node (lf 12684796045) (lf 1022408384273760268) (lf 12684796045) (lf 12684796045)) (node (lf 1035945575395639430) (lf 140747823382554) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17114783927) (lf 112162669371450)) (node (node (lf 3825606697) (lf 124809065988128) (lf 3825606697) (lf 3825606697)) (node (lf 119311374549144) (lf 1153049059096592422) (lf 119311374549144) (lf 119311374549144)) (lf 3326217) (lf 139654083944574))) (node (node (node (lf 1368199) (lf 9372080992216517935150) (lf 1368199) (lf 1368199)) (node (lf 33538661720085) (lf 124809335324742) (lf 33538661720085) (lf 33538661720085)) (lf 16175145161) (lf 3457381)) (node (node (lf 12147957909) (lf 9371927876426256826426) (lf 12147957909) (lf 12147957909)) (node (lf 1432213954964701230) (lf 891794094777696276) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 974931) (lf 139647037456428)) (node (node (lf 14966513807) (lf 1022407285298987028) (lf 14966513807) (lf 14966513807)) (node (lf 1062970472097464516) (lf 17180327968) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1040507) (lf 125358016593927)) (node (node (lf 11745452171) (lf 1022421580024102948) (lf 11745452171) (lf 11745452171)) (node (lf 16980353229) (lf 127558113624120) (lf 16980353229) (lf 16980353229)) (lf 3178785) (lf 1026919677798285356))) (node (node (node (lf 1646737) (lf 8043744285419708792884) (lf 1646737) (lf 1646737)) (node (lf 31339772698647) (lf 8191029985643268849676) (lf 31339772698647) (lf 31339772698647)) (lf 2056429) (lf 3359091)) (node (node (lf 3825410069) (lf 131956832043110) (lf 3825410069) (lf 3825410069)) (node (lf 17114325175) (lf 8191246162823429537812) (lf 17114325175) (lf 17114325175)) (lf 2056403) (lf 1144009971319816197)) (node (node (lf 29140078338083) (lf 124804636540950) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698602707) (lf 7231871364596804927524) (lf 14698602707) (lf 14698602707)) (lf 9445872513899808129212) (lf 131955757736022)) (node (node (lf 34637904994343) (lf 1044959919260631078) (lf 34637904994343) (lf 34637904994343)) (node (lf 17114587351) (lf 8191327255104513048646) (lf 17114587351) (lf 17114587351)) (lf 3457327) (lf 131953878057004)))) (node (node (node (node (lf 1138821) (lf 139654083887148) (lf 1138821) (lf 1138821)) (node (lf 1369121227842879528) (lf 17181925432) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 128108474179749) (lf 3522875)) (node (node (lf 147335430619140) (lf 131955087032374) (lf 147335430619140) (lf 147335430619140)) (node (lf 34638710399003) (lf 891790796242812942) (lf 34638710399003) (lf 34638710399003)) (lf 15906676941) (lf 3506559)) (node (node (lf 12550627467) (lf 9371981942711529554020) (lf 12550627467) (lf 12550627467)) (node (lf 8412634141899923931268) (lf 8191210135125922136086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523800679) (lf 112162400935990)) (node (node (lf 8486285992611741450374) (lf 140754333941786) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 135804250415255) (lf 1044926379994841126) (lf 135804250415255) (lf 135804250415255)) (lf 3162371) (lf 131956831461478))) (node (node (node (lf 565253) (lf 9297996778346138517550) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 140754334220348) (lf 12148170915) (lf 12148170915)) (lf 9076870068535266394278) (lf 3359067)) (node (node (lf 1812127763) (lf 963882482926272570) (lf 1812127763) (lf 1812127763)) (node (lf 16980091067) (lf 999920073085534222) (lf 16980091067) (lf 16980091067)) (lf 132507192074417) (lf 119855827861548)) (node (node (lf 103364428988556) (lf 124809334849548) (lf 103364428988556) (lf 103364428988556)) (node (lf 14564270277) (lf 1153024869035114522) (lf 14564270277) (lf 14564270277)) (lf 17249001689) (lf 1035930177802911802)) (node (node (lf 11879653543) (lf 124809468690464) (lf 11879653543) (lf 11879653543)) (node (lf 12765696389844703002650) (lf 1153025970023153712) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303) (lf 1144052852743716988))) (node (node (node (lf 1188972293469028356) (lf 9297978767246163886132) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 103915996881045) (lf 124809335472216) (lf 103915996881045) (lf 103915996881045)) (lf 893027) (lf 3424615)) (node (node (lf 10256777027746147745798) (lf 9298194943326812946490) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325179) (lf 1044916484389994516) (lf 17114325179) (lf 17114325179)) (lf 679987) (lf 837765197128482862)) (node (node (lf 122056126677134) (lf 1022420479438716948) (lf 122056126677134) (lf 122056126677134)) (node (lf 1062970472097415308) (lf 120959432949792) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2089211) (lf 126457528508518)) (node (node (lf 33538124898317) (lf 124809335046180) (lf 33538124898317) (lf 33538124898317)) (node (lf 778331) (lf 1153025970828460092) (lf 778331) (lf 778331)) (lf 3359011) (lf 112162400288812))) (node (node (node (lf 7379454317793767374980) (lf 9298140896832749518900) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 93696104730988573316399126) (lf 972854491231813644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056431) (lf 3252619)) (node (node (lf 10268893333) (lf 1144052857508446332) (lf 10268893333) (lf 10268893333)) (node (lf 17248526513) (lf 999881586956828694) (lf 17248526513) (lf 17248526513)) (lf 1728691) (lf 819754097153851444)) (node (node (lf 810740302977712260) (lf 1022425977131155478) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5570600981) (lf 8560081973902582349860) (lf 5570600981) (lf 5570600981)) (lf 14093884496544902529086) (lf 1035947767908483077)) (node (node (lf 34637770711055) (lf 846773493613166640) (lf 34637770711055) (lf 34637770711055)) (node (lf 778273) (lf 140752254074968) (lf 778273) (lf 778273)) (lf 3309873) (lf 16107798572)))) (node (node (node (node (lf 1597575) (lf 9297969756748374245422) (lf 1597575) (lf 1597575)) (node (lf 16174686383) (lf 1022424880169648188) (lf 16174686383) (lf 16174686383)) (lf 9003074085041039229092) (lf 3195205)) (node (node (lf 1171471) (lf 8486466144289054965814) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 6125057700878335901710) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 909415) (lf 138547391594503)) (node (node (lf 14698111115) (lf 1135039062928752742) (lf 14698111115) (lf 14698111115)) (node (lf 6912925767) (lf 1153030366324899862) (lf 6912925767) (lf 6912925767)) (lf 7986798647) (lf 131953610235958)) (node (node (lf 1384489) (lf 15234170912) (lf 1384489) (lf 1384489)) (node (lf 9076798002144061571222) (lf 1153024869840420902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023) (lf 1135033558995271782))) (node (node (node (lf 1613957) (lf 1144026467216113710) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 1044959920871243838) (lf 12282388627) (lf 12282388627)) (lf 197919140266024) (lf 3490139)) (node (node (lf 10403111059) (lf 131955087065146) (lf 10403111059) (lf 10403111059)) (node (lf 16980091061) (lf 675621310113693716) (lf 16980091061) (lf 16980091061)) (lf 1085498367919587504) (lf 126452763508780)) (node (node (lf 120958896734348) (lf 1022408384407977998) (lf 120958896734348) (lf 120958896734348)) (node (lf 745547) (lf 140748494503968) (lf 745547) (lf 745547)) (lf 17248887001) (lf 1135009369000722437)) (node (node (lf 15637815465) (lf 17181728800) (lf 15637815465) (lf 15637815465)) (node (lf 122610379350171) (lf 140752253747248) (lf 122610379350171) (lf 122610379350171)) (lf 3162391) (lf 837765192095219756))) (node (node (node (lf 1384583) (lf 1080966177230372916) (lf 1384583) (lf 1384583)) (node (lf 1098977826827436180) (lf 138003609256030) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 909387) (lf 3228009)) (node (node (lf 14429642899) (lf 9372080998813587701818) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 7231862348601457147924) (lf 1564847) (lf 1564847)) (lf 2007267) (lf 981880385338818606)) (node (node (lf 999903581216882830) (lf 1130525562193559572) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 6375956551) (lf 999917870841004064) (lf 6375956551) (lf 6375956551)) (lf 1711436586065756268) (lf 138552156397692)) (node (node (lf 33538124849165) (lf 124805710282790) (lf 33538124849165) (lf 33538124849165)) (node (lf 1040479) (lf 1153043563014766652) (lf 1040479) (lf 1040479)) (lf 3260711) (lf 1035927976698888236))) (node (node (node (lf 5033271307) (lf 9371981916323250487348) (lf 5033271307) (lf 5033271307)) (node (lf 855784546461073558) (lf 6936723446222775697420) (lf 855784546461073558) (lf 855784546461073558)) (lf 1859755) (lf 3375485)) (node (node (lf 1269787) (lf 1080989269256601686) (lf 1269787) (lf 1269787)) (node (lf 17181425840) (lf 7305658333195195957270) (lf 17181425840) (lf 17181425840)) (lf 1024117) (lf 112162266718260)) (node (node (lf 1026919682362613892) (lf 1044959918186889238) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1531287650483863572) (lf 1044925280483213348) (lf 1531287650483863572) (lf 1531287650483863572)) (lf 9445881521099734106334) (lf 1135026961925505114)) (node (node (lf 105015240155303) (lf 1044959919931719728) (lf 105015240155303) (lf 105015240155303)) (lf 843875) (lf 3506485) (lf 131955757334572)))) (node (node (node (node (lf 1335443) (lf 1080963977804431406) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 120958896332860) (lf 1466419) (lf 1466419)) (lf 65427989127207) (lf 3457359)) (node (node (lf 783705509597364358) (lf 1080983769550897206) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227823600260169882) (lf 1153018271159943182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 909359) (lf 98964972404780)) (node (node (lf 14832328853) (lf 124805710831654) (lf 14832328853) (lf 14832328853)) (node (lf 963880284776317062) (lf 140752253534230) (lf 963880284776317062) (lf 963880284776317062)) (lf 2023639) (lf 1135007170581987382)) (node (node (lf 7046766631) (lf 124807320944672) (lf 7046766631) (lf 7046766631)) (node (lf 1777753) (lf 8191246172719034187814) (lf 1777753) (lf 1777753)) (lf 3211529) (lf 138554572316796))) (node (node (node (lf 319495) (lf 9298185929530488422446) (lf 319495) (lf 319495)) (node (lf 1482805) (lf 124809335308356) (lf 1482805) (lf 1482805)) (lf 16175145191) (lf 3408225)) (node (node (lf 1220629) (lf 1080981570796044346) (lf 1220629) (lf 1220629)) (node (lf 34638576148527) (lf 747678904554356756) (lf 34638576148527) (lf 34638576148527)) (lf 974965) (lf 138546786959365)) (node (node (lf 12819062927) (lf 1022425976594284558) (lf 12819062927) (lf 12819062927)) (node (lf 13758980235) (lf 999895880608120864) (lf 13758980235) (lf 13758980235)) (lf 140753999036632) (lf 117661435469910)) (node (node (lf 3959791659) (lf 1022413883442593828) (lf 3959791659) (lf 3959791659)) (node (lf 9224362949183415074970) (lf 140750239547448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463) (lf 1144009971319816236))) (node (node (node (lf 1384581) (lf 1026932877306921012) (lf 1384581) (lf 1384581)) (node (lf 31339772796967) (lf 1130531064717836382) (lf 31339772796967) (lf 31339772796967)) (lf 614443) (lf 3391851)) (node (node (lf 1677910037) (lf 1144031966787518550) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 8560036929110215540756) (lf 12819325103) (lf 12819325103)) (lf 2023651) (lf 131953073381422)) (node (node (lf 11208532131) (lf 124804636344342) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 140752387293216) (lf 1728595) (lf 1728595)) (lf 14020088513050675347516) (lf 139651668041854)) (node (node (lf 90673421238057828838834188) (lf 1022424878693253158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8523604055) (lf 1044956072580546622) (lf 8523604055) (lf 8523604055)) (lf 3457325) (lf 112162668757036))) (node (node (node (lf 11476770955) (lf 918836590779252790) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 140746884055052) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1941613) (lf 3473789)) (node (node (lf 1270064574753816586) (lf 1135039061855010902) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14161584323) (lf 8191147084731138834454) (lf 14161584323) (lf 14161584323)) (lf 958517) (lf 1035926879268028468)) (node (node (lf 88858040197222780681601030) (lf 1022408385213284378) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232641372183) (lf 1153025969217847332) (lf 52232641372183) (lf 52232641372183)) (lf 9408965512754617893054) (lf 1035953267547095140)) (node (node (lf 131403384938639) (lf 124807186710584) (lf 131403384938639) (lf 131403384938639)) (lf 1892579) (lf 3227961) (lf 1135026961187029036))))) (node (node (node (node (node (lf 286731) (lf 131956831207468) (lf 286731) (lf 286731)) (node (lf 8781505959233624260750) (lf 138003608223800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 107598678076773038304280612) (lf 3440955)) (node (node (lf 7453250302387237781643) (lf 981896881167351862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1405154423445192728) (lf 8191020979543525720078) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16980517101) (lf 3408255)) (node (node (lf 1532059) (lf 1135039062123446362) (lf 1532059) (lf 1532059)) (node (lf 6778560579) (lf 8191201127926667378710) (lf 6778560579) (lf 6778560579)) (lf 16980549813) (lf 1144013270325116980)) (node (node (lf 127005875298467) (lf 1130525562596212762) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610110881991) (lf 8560081975002093977638) (lf 122610110881991) (lf 122610110881991)) (lf 2105597) (lf 1135032459483644004))) (node (node (node (lf 106501) (lf 8043618181331607306286) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 1044959920737026108) (lf 3959873587) (lf 3959873587)) (lf 128108608413863) (lf 3539285)) (node (node (lf 1204243) (lf 1135039059707527222) (lf 1204243) (lf 1204243)) (node (lf 68723570810925) (lf 1153030365788028942) (lf 68723570810925) (lf 68723570810925)) (lf 16040911023) (lf 13691297836)) (node (node (lf 14832279693) (lf 846753702403866636) (lf 14832279693) (lf 14832279693)) (node (lf 13490512069) (lf 1153012774407028762) (lf 13490512069) (lf 13490512069)) (lf 16577781975) (lf 981886982408585274)) (node (node (lf 7046832169) (lf 138003205521440) (lf 7046832169) (lf 7046832169)) (node (lf 1794139) (lf 1044931877552980016) (lf 1794139) (lf 1794139)) (lf 3195149) (lf 139654083887111))) (node (node (node (lf 1630343) (lf 6863008549512073887796) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 1130525565549002822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16175145129) (lf 3539301)) (node (node (lf 810731505810817156) (lf 1080989267377553466) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819325111) (lf 972858889278324756) (lf 12819325111) (lf 12819325111)) (lf 974899) (lf 810743599364210734)) (node (node (lf 14966841495) (lf 1022408384810631188) (lf 14966841495) (lf 14966841495)) (node (lf 990904631520952460) (lf 999902477677985824) (lf 990904631520952460) (lf 990904631520952460)) (lf 1007707) (lf 125358016880740)) (node (node (lf 12550758563) (lf 1022424878559035428) (lf 12550758563) (lf 12550758563)) (node (lf 138553297944780) (lf 17181671480) (lf 138553297944780) (lf 138553297944780)) (lf 3211553) (lf 131953475354668))) (node (node (node (lf 1384601) (lf 1080981570393391156) (lf 1384601) (lf 1384601)) (node (lf 34638307581975) (lf 1153003977374351372) (lf 34638307581975) (lf 34638307581975)) (lf 1941707) (lf 3391859)) (node (node (lf 3825475609) (lf 1144040762880540774) (lf 3825475609) (lf 3825475609)) (node (lf 12819341489) (lf 1153043560330412052) (lf 12819341489) (lf 12819341489)) (lf 2056371) (lf 1144009971790233646)) (node (node (lf 55528894341157) (lf 846759199962005526) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569923) (lf 7305658340891777351716) (lf 14698569923) (lf 14698569923)) (lf 9335178535360133824700) (lf 1135024762902249558)) (node (node (lf 26941189316623) (lf 140752723427366) (lf 26941189316623) (lf 26941189316623)) (node (lf 139652943790294) (lf 999920076843630662) (lf 139652943790294) (lf 139652943790294)) (lf 3211569) (lf 1144016568389681196)))) (node (node (node (node (lf 1335429) (lf 1144052852273938476) (lf 1335429) (lf 1335429)) (node (lf 167129056133160) (lf 855787289937690684) (lf 167129056133160) (lf 167129056133160)) (lf 130307497435301) (lf 3162431)) (node (node (lf 147337511018500) (lf 1135019268498227254) (lf 147337511018500) (lf 147337511018500)) (node (lf 94905178124558541550665770) (lf 972855590743441422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16980484301) (lf 3539327)) (node (node (lf 14698373275) (lf 1135039062794535012) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 1153025968278323222) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523800663) (lf 981884783385329718)) (node (node (lf 8486322021408760414342) (lf 124805575901216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609976533143) (lf 140748628885542) (lf 122609976533143) (lf 122609976533143)) (lf 3195139) (lf 131956831207431))) (node (node (node (lf 1155205) (lf 9371783754641110941742) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 1022424880303865918) (lf 12148170899) (lf 12148170899)) (lf 9076843046387410583718) (lf 3391835)) (node (node (lf 3422740499) (lf 981896881435787322) (lf 3422740499) (lf 3422740499)) (node (lf 12685107381) (lf 140752253468686) (lf 12685107381) (lf 12685107381)) (lf 132507057856689) (lf 125353251864620)) (node (node (lf 120956615032972) (lf 1130525561656688652) (lf 120956615032972) (lf 120956615032972)) (node (lf 15638012101) (lf 855774093314916384) (lf 15638012101) (lf 15638012101)) (lf 16577798361) (lf 131953878671418)) (node (node (lf 15637749927) (lf 138003608223776) (lf 15637749927) (lf 15637749927)) (node (lf 12765696388194831515674) (lf 1153029268558086192) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195157) (lf 1144052852877934716))) (node (node (node (lf 1106053) (lf 9371765743541136310324) (lf 1106053) (lf 1106053)) (node (lf 846776247694688404) (lf 1022439175700070488) (lf 846776247694688404) (lf 846776247694688404)) (lf 893003) (lf 3457383)) (node (node (lf 10256777044238889312262) (lf 9371981919621785370682) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292335) (lf 140747420729364) (lf 12819292335) (lf 12819292335)) (lf 111830139851395718072385586) (lf 837765197262700590)) (node (node (lf 122058542629014) (lf 1022424877485293588) (lf 122058542629014) (lf 122058542629014)) (node (lf 778311) (lf 999907975236206624) (lf 778311) (lf 778311)) (lf 2056411) (lf 16107798661)) (node (node (lf 33538393350181) (lf 1044959919126413348) (lf 33538393350181) (lf 33538393350181)) (node (lf 8523604059) (lf 1153029269363392572) (lf 8523604059) (lf 8523604059)) (lf 3195173) (lf 963870381587218476))) (node (node (node (lf 1138699) (lf 9298185932829023305780) (lf 1138699) (lf 1138699)) (node (lf 105015642841239) (lf 999876089398689804) (lf 105015642841239) (lf 105015642841239)) (lf 1958091) (lf 3449251)) (node (node (lf 14563877015) (lf 8412697199984778100822) (lf 14563877015) (lf 14563877015)) (node (lf 12752224432) (lf 140747554947094) (lf 12752224432) (lf 12752224432)) (lf 9224480056518695862450) (lf 837768490630152197)) (node (node (lf 1026913085091496068) (lf 124809334931478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973254165) (lf 1153018272636338212) (lf 5973254165) (lf 5973254165)) (lf 14093884496544902398014) (lf 1035947770123173978)) (node (node (lf 91277957943850287122169894) (lf 1022420481317765168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 729121) (lf 1153043564893814872) (lf 729121) (lf 729121)) (lf 3375413) (lf 138552156323884)))) (node (node (node (node (lf 1204363) (lf 9371756733043346669614) (lf 1204363) (lf 1204363)) (node (lf 16174686377) (lf 891816086956720188) (lf 16174686377) (lf 16174686377)) (lf 9003056068993060733092) (lf 3227975)) (node (node (lf 1215997189164187654) (lf 1080981570527608886) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9224227824150620029082) (lf 1153011674090078222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449927727) (lf 95666437472300)) (node (node (lf 14698373275) (lf 1144046262183510118) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1153040261929697302) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7986667575) (lf 131953609588743)) (node (node (lf 2751782949) (lf 16844783648) (lf 2751782949) (lf 2751782949)) (node (lf 9076770979996205891734) (lf 7231979452087373643814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795) (lf 1144040758115811430))) (node (node (node (lf 1105927) (lf 1080981569990737966) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 140752723623998) (lf 12550824099) (lf 12550824099)) (lf 197919140249640) (lf 3539291)) (node (node (lf 12013723795) (lf 1135019268766662714) (lf 12013723795) (lf 12013723795)) (node (lf 2072765) (lf 675621311724306452) (lf 2072765) (lf 2072765)) (lf 1153054011731837104) (lf 126450682658823)) (node (node (lf 10403111055) (lf 846754801915494414) (lf 10403111055) (lf 10403111055)) (node (lf 6107521035) (lf 855775192826560544) (lf 6107521035) (lf 6107521035)) (lf 140753999134952) (lf 1135009369605242938)) (node (node (lf 1044931881915957412) (lf 17181925408) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 9224371956933029675210) (lf 1153043562209460272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543) (lf 1026916379263352876))) (node (node (node (lf 1646727) (lf 9371783757939645825076) (lf 1646727) (lf 1646727)) (node (lf 9002857884217955877012) (lf 127558584336488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 909355) (lf 3309929)) (node (node (lf 14429905047) (lf 981902380201885782) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 1153011674492731412) (lf 17114325167) (lf 17114325167)) (lf 2007251) (lf 1026916381478387758)) (node (node (lf 19327623192) (lf 1044959918052671508) (lf 19327623192) (lf 19327623192)) (node (lf 5033746447) (lf 140751984590880) (lf 5033746447) (lf 5033746447)) (lf 14020088513050675347516) (lf 139651667968005)) (node (node (lf 90671650296583557193433100) (lf 846767996055027750) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6376087639) (lf 1153049060572987452) (lf 6376087639) (lf 6376087639)) (lf 3309863) (lf 131953609588780))) (node (node (node (lf 1812062219) (lf 1135039059573309492) (lf 1812062219) (lf 1812062219)) (node (lf 1107989974220161190) (lf 7010510422517748121612) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2056395) (lf 3391869)) (node (node (lf 50031738707987) (lf 9371972927815693402198) (lf 50031738707987) (lf 50031738707987)) (node (lf 17181409456) (lf 990883187553255446) (lf 17181409456) (lf 17181409456)) (lf 8389566517) (lf 112162266734644)) (node (node (lf 1368103) (lf 140754333909014) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 140748494667812) (lf 1761367) (lf 1761367)) (lf 9445881521099734106302) (lf 1144034161046044762)) (node (node (lf 97318524477583) (lf 140749300326448) (lf 97318524477583) (lf 97318524477583)) (lf 811075) (lf 3522869) (lf 1144031961552699436)))) (node (node (node (node (lf 1597587) (lf 9297978763947629002798) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 124809335242812) (lf 3691421747) (lf 3691421747)) (lf 57731273252903) (lf 3375445)) (node (node (lf 9731956877) (lf 1080989267109118006) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 140747018272782) (lf 1548349) (lf 1548349)) (lf 16175194343) (lf 98959536521223)) (node (node (lf 12684845197) (lf 138001326563388) (lf 12684845197) (lf 12684845197)) (node (lf 1035937878814244998) (lf 8560289131788860375062) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023607) (lf 1135007170716205110)) (node (node (lf 3288670245) (lf 124807723647008) (lf 3288670245) (lf 3288670245)) (node (lf 729175) (lf 1153030367398641702) (lf 729175) (lf 729175)) (lf 3227913) (lf 138554572242951))) (node (node (node (lf 581639) (lf 9371972905825460846638) (lf 581639) (lf 581639)) (node (lf 33538930286629) (lf 1022439174357893188) (lf 33538930286629) (lf 33538930286629)) (lf 15638257865) (lf 3514795)) (node (node (lf 3556974613) (lf 8486484160886587736122) (lf 3556974613) (lf 3556974613)) (node (lf 69823216705591) (lf 81367618813972) (lf 69823216705591) (lf 69823216705591)) (lf 958563) (lf 138547391594540)) (node (node (lf 14966546575) (lf 1044959917650018318) (lf 14966546575) (lf 14966546575)) (node (lf 14698504387) (lf 140749299908640) (lf 14698504387) (lf 14698504387)) (lf 140753864818904) (lf 119860458725466)) (node (node (lf 3959808043) (lf 124805576065060) (lf 3959808043) (lf 3959808043)) (node (lf 9224371956382669815962) (lf 999907975236206648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231) (lf 819754091852234796))) (node (node (node (lf 1646725) (lf 131955087015988) (lf 1646725) (lf 1646725)) (node (lf 34638441930791) (lf 140754334498910) (lf 34638441930791) (lf 34638441930791)) (lf 109412288176133264657432618) (lf 3457387)) (node (node (lf 2214797335) (lf 131956026736730) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 1153018271562596372) (lf 17114325179) (lf 17114325179)) (lf 2023635) (lf 1135002771930857477)) (node (node (lf 12013838499) (lf 137998775877654) (lf 12013838499) (lf 12013838499)) (node (lf 712787) (lf 140753058463776) (lf 712787) (lf 712787)) (lf 9445872513900345131228) (lf 981902375437156438)) (node (node (lf 90673421238059478307602444) (lf 1022425978204897318) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 140202699612375) (lf 1153043563148984382) (lf 140202699612375) (lf 140202699612375)) (lf 3522861) (lf 981886979388424236))) (node (node (node (lf 13624254603) (lf 1080966177364590646) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1153024868095590412) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389501029) (lf 3506557)) (node (node (lf 1270064576834265106) (lf 1144046261109768278) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 13624729795) (lf 1153018271696814102) (lf 13624729795) (lf 13624729795)) (lf 2072821) (lf 131953476018228)) (node (node (lf 88859811120682653817520134) (lf 846761398985261082) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151174) (lf 1044956070835716132) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249067249) (lf 131956697243748)) (node (node (lf 7010555477762724118670) (lf 124807320944696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1859779) (lf 3277113) (lf 1035953265466703916))))))
set_option maxRecDepth 524288 in
private def p19193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd2210c4930841167e336859f009925de203855710df190c337867a8c5f1cac317897708da12dc437854f0a9a136c2698ca5196214e265ec1f5031916d633885b49977193c319497788fe25da506c6790cce133a4bbc0450086153c2a684e709b609ec65d8977197a09945064cbd808a27a265dc70f18c61c8a516ca2d0b7116be33985ae99731f2415187e6996f24cc2ce4cb581520332658c3a307ce297c621c3cd0a9e1534479c3d507a223ca317c46d0c5e12da2d3c1571886169a657c2bb05e932a6161882c8e73220439c88aa94b7143428a88aa949713ec334c66f0cd2133a2d5c6710b5528b633685c88c5f136c269862f0a71242e32786088c5f256c223862f10de15343d7890b0a9e086403683a307cd263615e88aa921715342a7890b079a297a499c6730b4d18be2a7862f0eea0f54499462f92b610f42a883cf09b6139c2a0862f126721bc52f854f0a9a0f9c1d18ca4903f0afc39cc2c1103d18be1e78043008a1ce43ca827b0926143438f82bf0c5d23be15282a30d391cae26d84d317fe1caa437c46d0f0f1114258472b91de24cc26d84d30a6e1114516872b0f0e0a8415188028e57154439582f68f0f139c269886f04a600c452587871319292e15280310d62263665282f690df21bc15287c492b7136c2698536926726dc4778a0d01ce134c26d8537088a14e41f68a5b14be0e94095812902460ddc1c4893312b626344bb802700e602ac01d808d019a169c33985b691df32bc26984db0a6e10f422285391952014c1d180ef12ee153c2a683e70646297c52583db06fa23ba657c4db09a614e4654854f0a9a240c65883a311ee0f2c6574cb3860a0dc2658c54d1952134c26d8537088a1e2c3c4846d194a12da657c3e714bd1cae3958729194932b6020820699571e243c5806c9953136c2698bff888614da317c3350ae61a1c33c862f17fd329e10a82f4994b086410b806c889f300427a844f0aa90c061b2830106390ce611c82370671328e2a68521094a15da650c549057e31e2315c66f0c551836309860c8c9f198c3274c538a920afc6294c9f8d06180c2b6c5450ada131c1474c9d981619d264dc36307960eaa64cc6790c79325e155810f190531561fa8c54992b0aac6414c938a1a124c2b54c9188e613a41de4c8f890e16242b04c8d8aa208c4163829c914715442b1856509b2228a2e0c6710b81322e2e5825984b20132644c5c90bfb19b42fe4c7f855631fa643c2ab020e320a300c6390c01197e32f845e990b12842ba4c5d8aa213b411b823918ba0efa2c9c5930ced320e2a881c305920a62640c1c308f531fe08382da98e731cc315462d8d0a18b22b8c5450ae131f624c857098f712842bd4c798a2215ba2d0c04d0b420a2216dc55104620b6c14b4c778aa20b7c2be43998aa2045c62c43938732137c1c94c758936151428882c30ad931ce337868898e315142aa8c6f86b231b62a2850d092615b2212c3f5084931ae171857698d306bc0d5841498cf0ff4200818c8b33166432d845e8c6b117c33a86850cb5165e2cb863498cb120c631c3db0a8a31842aa86750b3218b43418c1a98c30f6c19a84990a8a12f4260856b17f60eaa62fc6790c5d317619f802286730cf419c802297f72fec3174c5798ae1a2262dc3ff0802008a62cc36507c20efa5b8c50f07ba15aa32ec1a903462dc2302c5450ad9178629580d704f10d66625868283e30fd422f865d0b261784325868703e210941ac85728b2b0fd430286090b2616542f0864b0cbe07c4212835708bd178e2f18c578cde193262ac315084931262b98c4903dd314e113828e98a30d7c1bf4c4f86ca14ac1f080d7073515ae2a2856a989b18b4625c6850ce9179633185e498931794331868a988f02c406345ff850e01342d0c5ff04b319842d0424f849e136412c4c45808a06b40fa818a988719cc2e3410186ca0ee207fc101000a03fa620c22b052930fe114827897ef14a45fb4c3d87fa10a423d4c3b82ba05ba61cc04705fe0c7261bc047065601b22e7c6730b9d30c60228c30986b06ac022815d031d30ce0fa8c2e9863063c007806c985f01140d681909853153428c8c28985b1664615c6750ab930a625482d70aed309e2a5848b0a0a1582612cc250aba19d42cc86030cca0a3c22d84ce984b113422884cf18470a3c303c6690cde181a610c061074904561af839f06fd044e08981150045307e1b2854f077e0cfc18f4c0b8d0a180a5fdc5930d0d2fe65fc83be91cb0fcc27d84811815228e234829484af08ac12b4807900e228c48a88e517f530662a585870ac1305e1fd841297f7201c4518915120b0adc60b48f984120762451c9170a8a228c2cc867517f5228e48b862d0d060f5448b8c190a8a12642b8856b057613142878511120a23e44518c1d81ae053a482c0f502120eb44824c19879230644828c1b8a8a126419a856b098a0eaa60cc3c90a8a0f8447c850f093215aa472c3c511c9305e27f854b0b0e158a60ac4f709060a9c2ab4c138a8a15bc2b884bd0896155a608c687181f19e43024c0d84420a3a605c167081530261558294980f1514316862f0b32164c33a86870aaa112c2b54c05844e0a42601c231046e063a600c54717ff0d841d54bfd8d0a1a0a5fdc48309ea15525fcc36706d2008a5fbc3fd094e06242184bf585fe0c925f9c5250af9) (ReplayFast.packedGroup 6 0x155e01880330c8e155a364c2c1057a1c82363c6a10d2e0af4352460387ea125c28a8ada8abb1ad435086970d4a0fd424b851502f606fc5b3455788da00342ae803508262b643018cc30aae1b1c37c86f10e0e11fc27981bf0bb9178e28f8a948aaf11b43018cc3001a157456c8035082613dc2f184830aae1b5c39487890376177616086c88aaf11b4006855d15b2180c2f181670bba1b340de85568bbb003456c81bb02ce155e24184f70a86155c33e86630bba23e417a4a7782ce2df22f1c5e30d2d19de64c86768bc7330c2ae85e30d4a0b043604603801a11b42ae8ad90a8600d4209804f001e017415d860304b6062c1ab8a770d8e1be437886fd08fe06fc1138cb7051d29de027805d001e11b4006855d15b2180c12d818b06ae0aec2a18035082629dc2418b890dae1ca43be81bb181a32de0bd85150b2b125c2ca4b89801a11b42ae8ad90c0629dc10f82bb0a8632dc5c486cc996f11b4006855d15b2180c53b800f090613dc027805d04b6062c15d8543196e2b446064cb782ce0d5c0198cb70e592b6e0bd842295b323bc37882a70d49180e15d855d006a104c56c84830c061b1c37c86ed0de206ec27982d30e0e1b2624d86918a862b6a301c4830576150c01a8413004a13dc16887090e221a4436481bf044230341f981670c061a1432085d90bde101c5cbc1d9048e09240d38b9181ca17fa5c4c1bd051e2d8e301868518552b6634e8a778576178e2ae84f70a8600d420986970d4a1abc606847f15a1157612b804f00ba003c02f8011198a062c1ab8033005e00d420982cb198633542ae85e3054e1b1c38386fd058605ec5b181d514ed178e01880330d2e1b0434e86b5058605ec5b1824515b11576027805d001e062c0178033006a2e4466685110aba1b1c37c86fd093606ec16183f302f62e5c5b18a77080a074421185e303dd1576027805d001e062c01880330aba1b5c3be82c302f62d8c56c8243171115762418167043e13dc027805d001e062c0198cd30aba091c12f8b688abb150c2fb86130d021572666c0330dce1c1c3c4879702ce33325c8c6970d821ad4161817b05562e4266ac7110dda1b24350847f02ce06ec1538cd503b21b24027805d001e062c0198cd303ca2da266ac5430bbe184c3408c1499a700cc5be4cd187e619042038ccf886614da615c4f308fe150c6154ccd82f60aac5b04ccb89e6332623f8cc78a86155a1abc3fd06ad331628f8231058e186c13c8c67031a10f424f853d08560e2c18e4cc38a321282660c3f30c82176420381d9086608242594cbf8be6327e33185dc98972dec57182431771300619a8c0084af0abc01880330a06095a2acc5430ab130360df8c0c86af10f428d835696cb2d940bb820903dd30b60b38b7a96cb10f424f84b295b7155c6258c9e8c3b198c30e4ad1985a180a4ddc23b09dd242e2818ada8c5f15240df82bd051d00360068433006a104c3c283f30c5e1afc240821518521eb433c870309f6059c20386410d0a180c17a82cf05921c7439b81bd0542314a33cc0310066191a333c6450cc617ca317c00d087a00c4027800f00660174370818d121618bc38186478566093a317c00d087a1e4c24b8433006a104c3c283f3006200cc27d862f0e3a14540bd821f13762d9456884230c9619e4333836d099d18be01a84130f0a13ec006843307e632fc17b82f50d7e0a7c15d82d3058e12040dd87ad0e6e101c2a282210c5e191a65fc4fb07e6082435f84810376101c321866f0bb6076414f82a105e20b1c39b4cb782f62da2658c1d91847190c33785da9217003421e87930dc2125c219803508261e141f980310066308c381850315b6093c12a871d053e0aa410e851502f61afc39b84230376152415e890a984700d4209878502ce1afa5b3c4231217242c1474add8bca1822303c607099d2b6e018803304520952530c16713850036006803313a2003401a84130f0a290c2028a608e57065c4f2408f809a32dc047461b858e09da250c4a10aed0036395800d0c361c7426c84d1152b0b4413b495b85a20bd23a5c6850c060a3a395c72b009e003c02e81f103191cae24f84b08c37096c00685030e0613c4268803508261e14027800f00ba11b40f8818b06ae186c3c9464d82ce2d8230dc61b0f5a128416c85768c3707c4370817b009e0174007825b0316087c2a2851109360b0c30d826b0bf6184c34783d50ad5186e0188033006a186c5b2824315b5186e1f980310066186c5b18ad1059609041b68737099e06fc611462f8c1a0a3a30dc40504862b721abc49f0859003600687ad0a3214da006c3d5001a07c625182150965003601a84130f0a1afc00687930a3614da006c481001a013c02c809d0dc2003c02e841b031a0d5c0f885410e3907c602f8011009e106c18f850d037612642a2802f00660b0c0bd81f11892073c0e88a7486af0174027800f0836063402f8011063e143424086e10376003402c809d09321514019829f0a821c74161817b03e216540b38c530e060aa439b41f18a1a12642a282c302f62a545b3835703e1150628f853688270fec20944e78c9a19bc30d44138a02110c20944d38cc61912236c62f005e00d44ad843d0e5611dc23684b706921d5410a84f3006200cc2a7854d0a82139c2a884d30eb21d2c39286a70e7e1b4428682a506c20b04612822104aa)) (q (ReplayFast.packedGroup 6 0x33a616382ab05e1339e151865e8a9b1494254854c99cb141c15a856099c708cc0c64ce18452094266fc167048d337623f84831001336e1b083ac855f0abc66143598aaa0d642b74cd98a4e13ba284c509182d31e62808c7899af11641d54cd58b0214642bc4cd389061552668c51b086131662808c589983146c66642c985923302662c21f09ee3312666c5030a71332624187ec998b0fd428a8668998708ac14b4671893a19c2660c1c311f532f622685549917322c0ab4cb785660bc265ac50304a5326e229856a99330bb410042d785ae15f2648c5af0b3519de19d83c107790fc627a839f0ab219dc1f84c8f88fe13cc2aa4c85878a159a63dc36118e531e628d8c788c7713d4287839f0c760fc247dc2a911f515d629084a50ae930961648c2498e713d4603c44f180e0eac3438c7a8c7b31cc1c0463b8c7a18ec2c98bfd18fb1554225856a98f711542b54c7988762a52637c5970759312615b8564952b10ac2178461094e2a54624818a98d70d646634c6985562dea633c15f02d9316628d843b0a6d31260ae8414988f0bec18e4b5196a20d445494c41835e062a61dca0d0d0d30c627f8bf3066214e2601c4ff180530a6157829a86ff0dfc3158630984b070c14a45ed8b3a17b41074c1f989a331a60dc483198d30561e08344889f317c2c9844e981b084c108806c8af70b5c254857a9813123c2b04c05878a123c2b24c03891e2fe61e2855e97eb06c40ba4bf389fe14da5e8c1b508912e2619a83aa8d8f0dc431086308d0b0adc2b04673837e0a4a338c1bb0c7119be27d8cd08abb1b1c2ae408f804e023a336c545189119ae2a18c24889f150c22746658a9e2fe2331c047183d19861ed8c1a8a9b1534635465f8a92303232cc03b1969195e0228cbc8c3708c430d44238a3a108a32ac5471935190e2a28c78818300a4060416b805605aa0b4c02b02d10c2601683088117009c045408d804e0232066c03b0199033e01d80ce819700ec06540978072025a0bfc03d02fd05f601e817c830300f40c0463f8a92301218bc03f062d15be2a2856e8b471a142d1415b8d0a056a2eac6610ba917ae33085ea801719b400546178cda19522e9c66d0ba516e633685b88c2719b430b45fb8c2617ea2fbc6130bed177e30985de8c4b18fc31246398cc6197a2f8c66f0be1188633786208c3319bc32146118c22196230ac6110c31183e31c86568bdb18e42f645d78c72175a2e8c6390ba1163e339858e8b9b19cc30a45c38ce6170a2c6c6710b191696338860e899f19ac26745a38cca133a0adc5cd02b501362d2804c8b3b168c026459b8b3a01322c8c59b0099002e2c8800a8b1f163c0054b678a8a31f2147c549051d0a4e2a482928523152414845558a8615522adc5430ab515ce2a285728763151c1d843ab8a8e0eaa1d6c54707590ebe2a383ae880f0fcc203440987e61022205c3f30815191e023864686070ffc1814ae58a9a330a250c54d094111b62a5846c8603011c1804adb8a9a31ea56cc54b191d2b462a68c84952b0fec6344a878062311a53bc49916e125de2a78c588203153c08048fb8aa231023c4c1ab1875062e022818a831b01140c6418f808a063a0c9c04503250c860238320864b011c192431f808e0c7a18ec04706390c8e02383228e97011c5fa45798a9a15e22bbc54d0aed15ee2a6857a8aeb15342ba457d8a9a15f2396c54d17e50646022819082df00cc0b743bb8a9e0eea1dcc54f07710a762a8829c877f153c1df43b78a9e0eda1dec54f0779158e2a5856282c310040b0409d80820272218c3fd0861036602180d8812700bc04940c78062031a20ac3fb0829105e1fd8416885f0ff4217442d87fa10b2215c3fd085505b6019816c82eb00cc0ba4171806605c20b9c03302e50c3601a830c861700d4185430f806a0c3a188c03506210a562a88294852f154414b42998aa20a6214dc55105351c462a18c1488330fec20c45678a96159a2b2c54b0ac915862a585608abf152c2af4413890a104a384c54f19211bf60228c668df3160461446f183a6073c539458d8b1a002a376c2ab10fd1b3615982f68d43021423d468396920fbc5e8465b802e0daa324c135026201ec049464785fe0c7a322c48102ce07621c9c0470725155e286850f11f514fe28e839509ae14e229ec53d09a214fa181c329065a0c0a22fc0ef0a71108e1d1839686ab2a1c1a88ae4809f010c022827e801b11b402e8033009e00c4006855703e210f43668355053e093c56c4355806200cc32383548843150c568435588da0174027855703e210f43668c29001a00d420986a109061d2c1aa87290df21c443be8789037a13dc15f8a9486ab016402e805b03e210f402f8c31009e085425186cd086630a416a820103720d5421184210dda0afc37e442189e60fcc24185430841108e27983f30906150c383842182ce25da1aac4f307e6120c25185430de21cb439d870902ce1434249821f080e330432286850cc6192432d86830be61084211845f048e0d5412f85728e97155c10a88f88dfb120c2a184f314ee06f43a587070dfa2a5624986908e9706f40b382210e96330253bc03314ee1bc2350c46d00ba013c2ab821503e210f43668c29001a1a7435a86a50d8213dc47c86a1057e31bc01a841319921aba47cc2cf05e91b3610a84a303860b241008c031811) (ReplayFast.packedGroup 6 0x11c218417d82fa17542dd4ddb80d6063267ac15d031926ee67a80ca8e5b00a401683748c4b0fd4396401f803e00844dd45f58c4a17d20e2c1c50382008a670c50319c1376604c80a49baf0d942774599892a166211ac235004537560c48276821b123c0864dd3860a0d12396c5130cd110b6252852108590b8e25482e30e59374605180929b9f070c14c4dcd853a11c423c857d09be0efa6e5c46108de0d12324c43b0a3610b220bc1350146192220ac501087631e420a8417064e0bec246830a9b9303c4063431b808e0c6c0114dc788de0efa695c4a7030a0584695842c9a8b0d841d74d23808601040a94c39820e0a625fbc107052d05b620c8d4502d917e60e182dd053909ae13581ef0bca17e2203cb7d03aa2a021dec4d11a450c062838bf706560c0461c83bc877711fc27984068773371c08983b907760da41a080229b8f0d9c19f83b696cb2d941ab4d8f97ee363c28345df8bbe1a02635cc6b0c09371668e8c9d19cd349e11082a11a4d02e622280b89a530f346944d1781ca345a697c5111a5d370e073815684db14541364da3844e368a6d5c1b51b55077e07281de9aeb02846ba415b87f2056a086c2b9021937060d8816e8cb3037432c4657835a195a30dc51f0c3534960d58d2483e702840f94079813e01e26dfc32d1abd34462908d1088db1194236478980661e22697c2bf1a5e314a6d1c1bd057e0a3a117c22f1b4536f630686810ab136ee28c827c9b730cec1e083ba9b6f0adc56c4db5889611446824db38886162c28085409b6306c40b64daf80d601940b78019012536b6293842e8a1305b4284816e8d43028404e81f30d4136ae257821a9b5307140fe86a099fb0cbc67e4da7802a0c3a2f5c5eb0b95369628e839a9b4708b40114ad1804205ba250c523094109f62bf8ad0821b0f1413e410b821a042c62d4da189ae137c29c4205800a032a0ffc20508e207fa6cfc43b0a0d35462458d509b3b1a3c2b84d9b8b1610f429e4be589b209e2554caa906a22f926ccc5830941365e038808c9a370ca4036407f81be01fa30ac615009914b6298852d1a35365612182888b7f16fc18b4d9386560c7a6c8c32f061d363e195831c9a2b34540ab4d859b0a03026c6c2fb064e0c2a6c5c32d07493626039808c9b0f18042de4c8982ae32241434d858b5e171c0ab4ae58afe2b926c1c32906393606292857880ff00ec645407d80fa01fc23d4d0d865e34326bfc1ed012d35f60d58d4a9af717240ab41df8156090c06041d783ae11440ef4d798656109c3234285850a1672192c323064a019400d809c984301946104d7789120d2a0f9c08303e60272623c327188d35d60fb818d003202726b9c077012d24ae1f7892a94670fbc51949858102316a4a6c3ef130909164a689bf13fa09144a44c1989aa30626b8c24101ca03026b5c0dd0152032a395cd6b0e56273a6b7c073011505c61fd840102e125366b7894d047e25126b7c2410486270a6b6c9d90482251a50dc3ef143535ae0d1819d137135a601e8039126901e603c809c9acf359c4fa819913c9359e0d3819d13a535761948d5c949f293c4d283e91359293e1f783ed149d25461f789509ab7356c2e34d159a2a17126b2cc0b0bdd358e202899e9ac3037c066496d807e00ec4b64a4d93520fbc5264d5f87f60ffc1874d5d87fa0ffc1c383209ab724cc0454957939e255c1218a089ab326fc2028a009aaf26544c78243128135560d6818c9aa70fec1fe806900ce11226a8c5050acd353e077838b01b1353615482da950f03b45434d4b82ba05b26a4c1ad036a10ba6a3c237038e0a52620c431188210aa6a2c4190366305a69cc5191a71350e051834882ab010c02081549a83045c62e81171a820a7262ec4ed18b9350623c81c703921992639c36107b631ca69fc49f087a12c225dcc6b0ad512e625d8461097134f627f8ad89a7715546268b889a730b3469bc5810aed34d610f85170b4534ce1ef857c98bb0efc1a08c5c87330e6408b8479053934c608b82969a5f183434786048bcf083404589330bcd34b63028457051d133e31c84ce9a5706cc0ba4d299712165c33f855a9a4f06f41474d2582ba062a691c4e104a134865fe86049a3f08bc0618252987f147c61f4d1d89ee0a8c663465186ca19da2fdc4f50aa909b6301817b0ca217ec13640b9888e003403640b7816e02e4297c5330a5e13ba68dc0b9016e13ba668c46108de0d221a6ccd108910d1e1a68467068d346611b81c70535345e06082830b6718042d94d158b6a032a689c0270b2116fe30a85be962700fc01d8b129a2312942be4bef87de2fba687c0cb001205f2283c529094e0624216427d8a0e159a13ac27d09c209d2142c601050933ee04f8cfa9a1b10341874d0b8a021052684c23d018d17461bb83a482ff17442d9415984ca05640bf456d97fa302c2b64d0789d6137413d4d058c0a340e608828e82e306c40b84d018a3e09da67fc4f50ab133f6206831099f701e40494cf988961812638c6070cbd131e263828e95ab02b4065460f805200b40158ad4886f16743078436844713cc6384165844605941244cf786be0dca67ac0c10b5e16da679c86b02ce1fea678c49b0ae533b616682ab19d933be27a8c1a99db0a5c14c84e108e215da262c4c508aa0eaa336c49b0cd90b1e11882c7052933ae0b384fb080d))) (q (q (ReplayFast.packedGroup 6 0xe561ca839707920c4c212cc9318ae10921d6c3ad189a33fa714c50d11992f9e5ad83ed17e12e065ad83ef17d9061e0108187063d2a0e017803317022a0c5da4447888a111c0364aad955a0d445f34ddd8082010c7144ab397d60d445594da5808e010c1b28da49b8f014c02b83a49b73143463945218b0a14da252c4a50a4216ea699c43d08552b6e0de848315b6334a2a0c58b0a812ffe1158bfe9a5b0f4c1e788f09977010c023839a87bf34b41ef83c907aa0b2c65d4d2d87be0f5446943df85b20f7a68dc10912ed0f7e08483c91a320f7c1e888bc9a33045c6dc84e109da371a65dc8d30f521e946a04b97808e346a1efc3df08de34ca32ac3350caa32ec56e468b8d0e303c34485f10d16327c2698481037a088415084fb02ce33ac6298b969a07125c0f74663854a06f41608555893612f211ac6630aaa25dc1a082349883088427b845295bb144c62a435b812a0d6a117c5030a9e11cc1a0822e8d23153c6ee83be8c6b349c1eecc1107b90d2e048834a8c0b0fcc23f86351995130e33a855a8843108414844bd8d2212f42618d02897b181425e86908c5f144469642fb89860a420f7c2bd0c5e05ec56e81ee846f06cc0b7416d9a320a5c14c84d909c208e42348471039205b462082fb0045071e11b81c70539393e0b389c498ab125462a407b80f6008a111c47f0445375e2a78dd689cf1094273835a9c9b140c019803104a930a60838c289c9708a47014e49993a0a426e3cdc70af937d66fa83449c8f11fc71e4df582560d22154c2a9189f0b2c17846639bea313c194866297f706841dd48cd9bc62fec4664e4585aa0bba67bc39f19ed31ae1528c6a9c870b042b844c78ae215bc22b84c69803307c6004e418a2215ca71fc35f073e0dc2303c545044e181c6294ca18a2232826f7c50f1bdd38f61b08d3a9c27038c6c24d998cea18b46f14d818a2231aa5ffc2a917fd35ee26c84d11ba934c6257847a97ff0b2c6984bf98506233e2fe8d7a8aa312242a848cd89320f6c2b548cb85660bba2afc5010abd1f8e22184b88abf14645ff432186520c8213ec55f119a09f433a87e2917f06a445dc0e7191509f645d827d119d22ee28c82d91b32232a459c2d915c90b961728d8084fb2ff413e8a771175157e27f88b3091e232c2c28bf884fb09f446684ff0abe09f446683c51165157e46584870b0a157a13ec8b304fa233c3f186750c5a2ff43308101117d1f8e27a8cd30fc509f61f2852304fa232a687c21f09fa28325d9c5190af916e62dc85d31a1d2ebe5d98adf06de2eba19cc4890bf213ac19c85509bf31c4415381671c2619ea6f5c36307ae2e2256dcadb0ce921be1dd886f191d32062758df895b7151c6f545518aa232022c1c58315b50f7628783dc8aab153c2aa44258a1a10925fbc2cb17ed33ae2408cea9c5f121c7174ded9bda02840a94e3b81b2005c04e4e39857a114a56dc2d915b5175615285d49c6f0a844074e3583620bda719c2d9194538c608486769bcb0f142b2448b89163792717c58919c938b664e862e9c570af440b4dcd8a460b646e6462f844e18ba714c1090299389e0df828e861b0bec18645eb8bd6055a712c6870b2617ea711cd2710d532861138549079e0d846504e2187aa2d9a70fc2d504010f7624c83dd0ae533e616a814e98d7089c15f8db5198e33e46354e1d88ce11bc2594a8183a62a0270dc2f7188a0bc270cc0b31b91385e08481309c2b03b406c4c6b9b6a31aa690c361089933e633a84571816314a66cc1bf08a515561fe8cd888a71084147444d99f211342298d210aa9384e2f8824688630c6c2184c77853211c463b4ced820e33b2642c48f19090186030821a950707445414c17808601040a54a95982e363454a4cd986ca3362708c6890ae5159615b85649c1f0acc1294adb87c62b6a080c3c1020138362918dcc9943328466b868908a619a2705c1bd054a37ec64e828e98730ac461c4c5d835e06421ccc11707c231741cc4cf98a86283433486870cf633e266bc5470ad61a2466b86869c13308c3224e0784420922702c20905e9199e0b38ceb0cce09226b2c221037a059c1488d6504913416160849b037e3412701c2d10bc1159624385890ac93806605864083ff08540ff4a2d945a033a6ffc1a9191508d62768235067e0efa67cccf90aa930761f08109183916661fa8598884b124c2124bf785562fda2eec2a5037a120c2ee410f821e0aac16d4dfd950e04b26fdc2a519dd36f61518dbc9aeb06b46ba4df989aa0fec3c482509bef14941698d989beb14ac1b280d707c20e5211ac2330469040608483e102010ede1db8123077d0f7e1b283df077d34ce2918d329be7126c6354df187b6300266bc66918be335a6f7c3d918f534866908674899f12042674ded82a6053c040809c9b7b36f432f4c81894632026a6c1071a9937ae1fa83350b3137361f285789b730f8c16f81171b9931de29183e518ed1c260848db8838b0cec1e086770e120d9c1b481c508f526ee05480dd137537a618d8c409bcf0cb418842d78a4612a41f282d69bcb00d401984189bc70f346004de187ea125419a86389bbf15642fb86809bbb11cc27745d5844e13d42ea422f845e13ba312c4f50a86132e1af862488b7116c265828e8bab0d7c2ea4c29845630a2335c117053110ae28d842a8bab145c33545bb808a) (ReplayFast.packedGroup 6 0x10041ff82d50c0a27fc0c78c35137a01ac4e2831f005628c44ce803f11750206018840107fe020405980228bcf074403985e68c07137426a8cce8233180c08c87bd07f620fc037846b08c60aac159882f102e0ea472d89c50866210c17484b28c070fec0378401056605ca1d4c83f02ce1ef20d7c3fd080206bc0c7406f82320ea450889fd0c0613ac26a870512d21f2472682530162050c62d899b127201bc07387998f32025a3e4c7c905aa205a382c7c913fa06dc27583fd0802135401d826501c227640c78c33186a06544f782510e0a17b23e4c1b707fa10043e489d905aa064a3e4c9fd050209944b48139028626044cd89391ae61e662d586818b8a055a301c043008a180a1d4c3a902323064333c47509d6192c61289130535192e49f88d51c6e21ea1d4c11909d6135412883a9092f13542758251122e125c2758e4d1a0e3914417449789aa13ac1288917036e0ff461a86050f7a0a9424b460588d611d470f44979c8a21142c382f687530fec200805502dd09b60b389be83df0ea4302411987fa10040db81e1032604644f381ef02f60aac1fe8797036e07847158d0683df04640f783fd080206dc0f081931cce279a08cc1ef07fa10040db81e1032609b40bd89db05d60ba473689d913a611d4275829b023224940e98666823327644ea84eb07f6100426a84970232094c0b987c9039e26e224bc1191ad909b60f783fd0f321e5c13e826d092d180e4b4826513b1125e1fe83fb121a11d420088fb10ea20240b98e4e852711d427582eb05da0a52136c2e91a0d07be0f7826d0b0e125a136ce0b037e089c1fe8401036e07840c9817b04da180c4f289d50c96303c4c88293015a370c2e285b51ac20c5451389de892f382c11383fd07f6243448c847f1b8a21d424b8b631c4d125e1fe83fb121a13ac26a829f04a2058c43741ef9c16089c1fe83fb03de0a7c71386090c1a193c3408603121a332c2318ce51cdd07be17b84d508c6158470581bf05160ff420081b703c2064c27583fb0412245c1288e6f092e05ec0f78cb9137139be1fd83fd121a202472d88749997332c48c4e0b89ba13542198537044e07841fe85870b16246c737817b1c162022737c3fd080206dc0c989d513b606a4174899113b2039c15188cf919e0a22736c58b11a539ae2c588a89cd30af4733c27d02f620ba108c9e7042228da4d0c9a11322107c4d84e6587fa0ffc18f4e63947210144e44e5f821617e2715c7230f3205ec3754d639ac626c23d1c9110f4621e2683c47509d6341a6dbce2b10ad27e6455884f0546220a108c1e513f106de10881b709aa36da72dcceb1c02349a72cc993039e266a65cc93f1caa21ea49fccb9054e0a9442b49138dce1bac08546c59242264c0e8898e8ccf1b14360810a858f263c4ca823f133506de72d82c71cb224fc0db82111cbe0a7c1fd82ab12260aec1748e630cce2322731c4f709060884730c1bd08a5244e4e18210836f24fc10882c71cbe39640db83fb122633ac3208c0b0556235469382bb1385397e26e84eb05ce28ac13b493f9cb20b1c72d81b7127d24b64f989cd03a224b24dec1a1034a26f2515c3fd0802397a49fc2d10566084449f8a2b102d24fe27584dd04ee08440f086fd042e06bc4fa89cf127e074403c89309cb30b1c72c82b30f91396616382ab101e084426e84eb07fa100472c82bb04ee162c17a8e5f842e08540c64e59858e0a7c10883fb100a1f9c23f8e570f7a06fc6204e57859e28ae10a89c38b160bd2163ce5b09d613541288e570cae0b1c72c87c8858f13ac26e82111cae085410b86fd04ee0bac15d8475058e396c4e184d51cb613ac128887b10ae0a945154e5785a20bba4e1c3fb1386235472a8e5693870fec38882a70cea270c60581671a4e232272ec3fb080208da72dc21107f6100426a82370a8106de10884d5086615020c1c183036d341e085829a8caf137427583fd080209e432b8d069ac7358c4c74a1b9436266a72cca870489395e15089c29b2713ac1fd840109aa364a342c5870d0930662318c189cab244c0b3880e9ca30fec20081729c1f090c68b4dc189d613547074d93856608dc128434b88e6118c1a54d55835e1bf2513c3fd07fe364a48bc3fb080237023d1c1671019199e0b389d08bff27342028a3c8423096c23a8917058e234c33382110f461e9c6aa89fd1336289c0d485fe9aab0bdc2c3891b054a2032108c66709ba13541088d5505d614da108c475122e0b1c46983fb122213ac20084d5042205bc406825110f20a845304d5587fa137427584011aaa09da333c475122e0b1c33388d29ab314e41988bd0922f0b4448b84dd08d611d4275827904ee39440d7853505da1bf41018145149d245e7298d5906520cb41fd891107fa245c26e84eb05a2380c13b88ff0f120c544e48a49080a28e2729c4dd09aa14ea4c2c0b5130935663d487a509ba11ac23a84eb1ab2394c37e82cf04f203bc0368c0d0132080a729c4dd09d6135413b82e90a6d3566168819507f624443d187a704b6137427582770356394c72a85ff1abe356272ac3fb1222263c2028d5f133d394e50489b10bff039c2ff4e5189ba0fec1fe84d5035e14e451ac3310891199e21983fb1222100440682370902338443c84fb048a088415080bd0ccd24fe49f8a3503d227d262bc46908e212ca626c0e302ad)) (q (ReplayFast.packedGroup 6 0x260a027c1370012253c01884dd09d602cc04081050282316c49d8a2f008a013c0f589dd0232099c365407b933e01ec51e419381be02b468a41698b6a1a0203dc0df0012253c0948127142a24a403d85a71add04de51f8009129e05a4078899f148614d45208a010352039c0ab85c50b9216d42fe81371a120a220b4ca3f14760fac4cf40818082020203dc1d503a601ea09bc009129e029c058896b03263582004c009140206940d0807b93e2245c4e3400994020394004896b015204dc03d80c0826f28041fd8401047a07ba03dc03b140203940148c908013280407280290086080c2d88137127600e42cd85cf0422271c12181df0182260c053800902d201ec49481d5035e285203dc40107fe00bc03d42119402039410185b1017a13ac26a8e51047a094c06080ab035e260a09bc2030b62010c50080e507f6100409b89c7006626144c180ab018208f40b94137840616c409b89f10086280407280290486077c0608983000600244c2859b005e173c49481d102d104de5008917138e077c09b8982841b06b40fb86fc84072804072802909ba135412c803f1472080c194832b0a75080e0148a0101ca096401f8e65147107be1218173138d078e07281a11b2906de038808a835f048c51e419386ee0ff41ff837906fa28ec1908a3882330ff420081e103da064c4ee410b8bd60832081c46b08c628ac0818d550965040e10a84dd09aa162c29b88f9035d01be1fd83fd080206dc037811903c605cc08581e102060b142d285c503de080c14a818f00ba181442b88c90fce09b4140816702ae263a101c10b03c2078c342829f0ccd07be081810b03c6046403782bb08d611d4275817704ce097c103826d12ca04dc14e41038216078c342811900de0aec0db846b08ea0a2c325810302ee097c10089fd05da07bc30182928207078c342828b0c9601bc15d810b03d606dc235847507fa10041ff8295031e06bc382806b00ba080c04d8023063e14840f18685051601bc08c864b036e0a54382846b021611d415d820304220ff4200818f00d60ffc18f81eb00ba026c011819507f605cc08189bf1392263c1308281007e258464580b100522512108c2bb05dd040e03782bb021607ac1ff840107fa06dc0f186850516192c14a818f00ba11ac23a87050406026c011810309d6135426e84e907f6395408c817303c208441d480bb028a1a4406a84f70ab219f4327849702ce20243fb851518a9125e1fd83fd121a201456d8902875310041fe81b7031e1c1403581e307f605cc09481251abe24b42ff880484230ff4200818f032a1c140d7895713ea04941084295821601bc15d81b708d611d410089d905da07bc30189e4821710040f183fb02e6046403781b707fa064c08589b9052a0a2c15e83a91b6d042e20081e307f605cc08c806f04be26fc24b83fd036e38ac08c806f057611d42758e6902f60a743cb810a852b0a541fe8401036e064c0f183fb02e6046403789b9055636dc2f381670fcd0a561fe8401036e064c0f18685023201bc15d847509d60a543258e6713b1179e46482bd107d14860f1811900de0ff443a852114122924130831512ea0354434452183c6180c2c58878892f0ea440b41ef88d611d40d78c99109d07ae23584750082011410341e387fa10040db85210326046403782bb08ea23ec2f3888304c2097c4b1891713a6078c37286e903d614841fe8401036e064c23a806f057623ec08c888304be09844b185e70086245c0f1849713b107ae0d2824d128e03942f641e393a62474342811900de0aec26e84e909d60fec26a82bd03c607ac0f488d5119224d409b814512fa1a444f182ef118a0a7c0f748838bce245c29083fd08ea01bc15d88fb023210040db819313aa39a423584631b26210c2c584b28bcf13ac26a85e68a4301bc15d81b708d611d427583fd09aa14841008c350bcf0acc1284211842226242f389308a4301bc15d821511761482342c4d508c61a12427c46b08ea06bc10082150f9109b63f383fb119210040b9826d10ad1486235847509d613546408251122e0802149ca0904be2792108c9bf139e097c0d789b8823306dc27584d504221f6c48b811905da0a4c128891311060a844274119836e0fec45081190fb6120429082110412118c26a856119ca0a7c1568925109e220c67581bd19610eee26e84d50a6e14e40788446823306dc4b4821102320eec159884e877706dc49c8821042222ac4b487db0376046414f820907f6228426e84d502ce19142ed8619199e0eea4b4c1b711560844176829311061f6c48b82a5122524e60db821109d6135410a87db122e24e4176829304a227e448949398f920842489c1b707f6228427584d504a224e2290c1b709ba135421985211151084610881b71cd508460db806f05760ff4200891303260844410491380de0aec0db84dd08d611d426a8201035e14da037c1b700de39ac489493f9466267249cca61109d244e489846b08c612dc0db806f115124960db83fb11420ad43ed8167109d244e037811905ce28da08cc1b70e421c8c26e84eb07f6100426a85370a721f240da8445043201b40b780f104a20914427406f80de046417382ed146d22ee17687c989ba0fec1fe84d51ab214da382c3fd080206b40c746058c0a0114235847505ba32b4302c4eb1cbd046608c81b707fa) (q (ReplayFast.packedGroup 6 0x13408581670b0e0892018c025009a084402c801100ba086c017803300621a742c38b6f14f6075412b403180b20094008805d0436013401880330b0e2dbc56f82431751042e085877e84af0adc5d5421184220136026879d004b009402682c4831f162c6164025804a0ae40178589031e095c0e882b714fd095e15c80250b1208960c78033056e2dea0c7c02f00661bc2012c025053e34f4012829f009a00c4019818f049e1c0a0c7c04d004a0a7c15c82a1031e1cda012c04d05c20a0402682e104ae1c0c34a8225057206ec01880250066059c32285db0c3233ac2c58ad716ee2cd40728dfe85c30adc69e42579c5e089415c81bb0936013448582570e3a34bc39b42b98572013469e86be8573013435f82b9090e0a7c112849b0d3a162415686a5058206fc110865f1a0a182428685e516ca1ad2112c011009a1b842c38c030da108061518074831f00c40178107025901d61608074831b143c1e984ba82cb127c6994075837e1552026c553002200cc01a84f5009a104c2c5800d091219e43a1818f0da21bd42ee82a702ce31a4392404d85c219d4605867b0be219f464f84d300221b6424d82010e2a1a4c27a8545004a003c02e890b0dfe0bfc39786b9090606ec153831907e6059c67588e50c8a18e40ee81a7060e01d430d818d083610d43298611009a02fc1248165044a163217fc2c119cd080600882010db231d4343859305c3323c18c4293837e13d42a9800d08fa114c13fc03100660a7c12788ee8403080400885530b16003424486d0840308042a9858b001a122433c86f4840331d434385930e22063c2a9858b0019063e24486a6830b00d420983570ef9012e10f8206802300441498553030a063c1e787710402012c1e3420180221dc42c5821515061aaa0c7c18f0526004427a873f1c8e0c320c7c293002213d4186847f009638f43b8404b8526154c2c582e08023012c2c582930aa600342348467042a128c007801100ba017c16a8109040225dc4ad827f031d012e64b8679052613d40c2856900b60164008805d00be1bfc35c872f1bf60a2c1508221090606f422986750e2a0aec5fe804b1926201c17f8d8e861b0c642c5830c86331dfc144c74f0a020a22186c2930aa600d4209800d09121d0a170c48900190a4e64382930e6e161c601872485270a4c14a871d05c2162c3ce42ff83120b8e06b827485c30b3c653879c85af0e2c1d24295856e0b8a149c2d705261afc69e86b885270b8427c83f3052a06142888031006606f417187030542059c303829306da2b4a171c4ff0b0e158456c848f0e9d0b86140810b09fe2b643bf42d7856e1e74162c58b001a12243aa42b58a0614da14ac0310066093a149c6bf0e06368c70088e4851714446354289806600d42468418842300c40198210850300d43c284130f3909fe18e8d3284db1ae41ab86b484a7059c437424d87aa126425d4211856a093a103c3f31495061637c82070f4a121c0c283c50eb1083e1e18904840f19e438387ad040e1ddc01780350eb20f041a342078d82120c15384fd1b32331a0fec51303f70e7c18a8c5083df120c73041858b0a3122025c04b00da061406b82e1002207e418f81ee83f3062413a41ef8a56035c17083c9073613b42f04185809601b41e883c905c6061439e418799d60a84704418587920614384875e830b0f5c1ed8768821714142454085808a010c27684df04fd020e022804108f211bc103404b8082010c1e482e102a5012601e803915f22a240418049009629940428489091a1e2457881ef030a2bf2042c08316261d442428187007a2be40418751090a1e24578804b14ca1aa43a281d1080a2bf42578b1e8097012401c807915110126024810b14c901260fc8049010a096c01c8a89007a2be40fb8afd0006012c0e88af11afa08f41268b031a2e2ae2085c1fb00932c1c576803d15f200e454481f715fa01240418039151200f457c81cf03a62bc45328789091a33ea024c039151200f457c81f715fa0784024804b0215021601e8af9010a30d45788039151207dc57e81f903a2073c5328b0703f704ac58c41f9810a00e4544803d15f207ec04184610d6e07e45d986c283f300f401f8424830f2c44193830c810b2c4c01e8af9084e2c7c01c8a89083607dc57e81e10096083c2f486170869020e01c8a890106026401c8a890106027c53280a115fa018c01e8af9162602140c88d250852109c57884b5030b074435d408585a22c3401c8a89010602840318065007a2be45898187031a10a42138d11096a1b6c3d382c118fe1cc2041c039151200f457c8b1312e6061404e801b0032020c0428c3d1bb60c7a0c2c039151200f457c8b1312e625c40fc81f703f607f46d48b0d08f635e425a8b1305fe0ccc01b86930422094c3a58d8f030a344438b80230f4e0afc3988111047217e2129c039007a00fc18c82d70f1e1e9c24a84e684231a4c17f8d790c8e0c740c285071a220c6c38b87a7057e053c0888730840707dc0f7c1ad0142086a0bfc17f03bd07ae1a9835117c506be00489a506de25020bec5b5019904de2df8658823305f40654105807e00f44ef40b381ce280a004c00907f60ffc6c884dd09aa36fc29d407b854a331a027c0ad0199002609b8009129e00c42398475009e010c058813b028a316c04381271479013e4b5804f00f6) (ReplayFast.packedGroup 6 0xa2416882d50fa61edc28882271a0a0a7c19f4289855a05ec40282890a220b443e94289900613d415682bb02f6201424787d3044e0a243fc87eb1c620d74226448f85a20ab2243c4f70546360223cc07902950ab64008487100605ec40282ad08f20acc15587c51cae1f843db82c1050111e62c5828505590cfe23c87ea855b0ab42c58800855b1f4c0bd8805055a1f84243880309ea0cfc6c0448b845a05ba156c48b0ff2123c40184ff055a1584234866a891f122c3fc817b100a1f4c28886b109ea045c15787c5043e0e643f9835f089a20043f582c306721eda245c17b100a1f4c288848718e6200a243c2e110010cfe1518cb70f8905ee2c0817b0df21eda0bdc4870fa60cfc1f283e30fe61fe40bd8e330ffd05ee0bd8654890f37dc400433f85b23352117c33f045d121671a816e822308e4088829688f3161c6024455855a161c27f856108d20b2c61c44538f860a9442944518442081a197c0df02ad0bf619782fd061d112e0558e0e888f3384128822d031509e61518278886b02b407e4431878a0f3c63741198b16315a04bc3cf078a15bc2b885970989001e0d48bfa800b06642dc85ad012e00140038118885b03c46c54409858233c212ac511078a165c1e7854506c20eac22a84590ae6343c34341898312035c12a435b86260d6a1e2c3cf0d1a2d9a1bac2d505e10a1616882f084df03ac14241ab835633d203ec07d012507c6086829f05560acc0f883750d3609bc3514375804e00ac24183c506ea1bba1e2c4f70e220f1433d41f185660aac15b829f004e00ac01487350e021af40de822103e207742ed85f109fa09220f8c29f08a211f422584810f061e6c2c584090abe36cc0f887ab14b61c6c36f84fd078a0f541618e1084df13dc6ef826e8813009c015802d0866110c3c184810812308c0ee4375837a0dd42ad426f89ee09ba213c5190a710f160158029084d0dd62ef81dc8563028c10d426f805600a41518e06821b04343b68375041e1e42086c10d0df610b43bd84fb06ea1e443a483c5091e0ac413e8221005600a41b0872d0c4e17dc124829f04dd10b61ba87910e920f14158827d021a1bec110802b0052354414f836109fa1cb42fa824885630dd43c882b1005a1acc08686fb06c213f4396862309a623943bd8505190a1d22086c3750f2204343a44429849232fc0ee437586ea1bec3598429054a09f4115c22b17ed10a61ba86fb0d66120c013802b19de19f464f81dd037206f4614827c86eb13d4359802b005a00a415387110cf618842f88249099a0dd2213c6210be21cb4266824880b30b6402c442583d235ca1ddc2651375003600683ba88370034302416d801a05b220cc00d088d08be006822e882f00345cb4235801a08d219cc00d067110560068de8880f003421843b9801a35021ccc00d0731071600681c48753003420b4397801a0ee2089c00d02250de60068c0c86db0034652432b801a316a193c00d0cc90c6e0068c3680470034011406d801a01b216fc10705be31da18cc0e1019508962418224861b0a8c62042fb89f2391a166c4f71bf10b1627a8c00830f06f40c3407b890601ea143c2a1050d0ae61e9863a818303740604295815635c2149c2df1a310a3e2818d1e84a3140c128404980760122144c4f51a4107060e08d2a850f13ec6b2428189ee36f213fc3cf180d030605480c080c709fc5e68c27180a018c5be8851047e2ef2031c17502e6018c0d88019175a024c540427f979a309c6a388a302e6101c090829705321364234856084f3164c60782211a3a1144147426f89fe159a136c4130f51095e023804306ca14741cb4255859e09d2112c1bd054a0bec663421181de07ae19482d683a309bc277418f8a0609520c2c503150d033e2448d3e80bf074c6b7405d805a039c2cd405b84ea338c13c404d8052009c5314035833609941438d87019d00be006806d036a14da012c4a71b3e19246be8414802312142218d0a801f13d460f8d44801b19e4012800d00220b4c007871480230034012874f005e00d46688058801f004400686d9004a017c02d8433001e1e340bd8515052a1e740c2877f08fe150c02682bb059a1cbc0df859519cd003e008800f00ba328c21682d30315016e006818500b61dfa0c2c00d0511017e2c0802480b7003414a879d009a21bc0b386b8804b003401287a480b3146469b404d801a1bfa019cd2702ce302c337400d852a00942c5800d0912016402d8033053e0aac2c58295001a122402f8ae505761d542c58295001a122423e8725009a310202fc58b052a009400886e70f5a1c8439d821f0d920a4a02dc02500b500ce012803300b722cc3834033852a162c006848908c2009402d803300be1eb435f8d3905421cda02fc02504fe0a9c3528d390d81016e01280599bee1d62019c2950b160034244870d00ba0044007818b06ae00d42098033052a016437086bf0f0a1e4c0bd864c80b3087c02e8011001e062c1ab82950b1600342308035082600cc012854300b21b0434b826d0d5e34e40bd855d16c210145c9405980ba0044007818b052a162c0068461006a104c012805b00b200bc019805f031e32ac0c286d71a7205ec3948a7516c207440f5418f8066063a0f5c1bf1a05042e27d8cde809b00440df81bd0d2d00c60f58aa3069e2a82012c0250d72009410880310dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x2f740d28594886b01dc21a45a184c2097c57b459584c215522c8c1b11afa319c2f1458780522e422c2c1a103362da22b8c0e301ce2b822b3c11f05e1158e5a28aef04ca2cea2afc0df01ce2c122a6c26704ca2ef2277cb0f15f6097c58242d385a61534277455d80b20f1a017c0a1005d01e603c812e88831104036400581c2001226dc3b5078d122e2078127049503b60a8814f013a03bc076440f88c611cc1a2434d996a122c12740bb89d613a405d40b181623852002c26500090ca6077805e8347103c26d8b6b03462e9a191c1b503d505f607385a081bb05f406e427586520c8a0c1c2751afa0d340c1806c8ab700a40718c8a8aab039c64440dd81ba2ad40708abe881f136c207454b9ac61b140bd4311862206840d48b7e8a4b09841338b8a8a4309840c944ef8a4a016a05dc0bb0655007e1ff801e86eb00ec1ba417d81c605f2272c0df145a055a26dc1a7033e06940cc8b74881f0664207441182be05cc20084ee833306546a58198881f06840d48b6c839f073c0bd4391805a322a1bac03f007a2bd2188cb7303462f1216bc045035a01b2138c377188d08461f68bee81bb039407180dd15d107ae020837482fb039c06f8ab6813f010404f806c821b129c2dd40ed802e0362049c0170125017e05a80d880bb039c46740498b5e0172001c05f07da000c02f810d01da25541f78a5114aa0ca4078811d03d6049c4c383a5125e14d41c58a5d140e362402480e70a4216a2001c05f00060fb4503400380be0fb4001414381c6169a001c14300be038c014810d01da0fbc5288a550652000c0958123125e261c6c485a9074a14d40778a5d00921482001c0e30052288c12081571b0a172400185210a6a29720a1c05f01c604341bb83ed07de294452a838b12e602a40a18a23048236120a1c0a901c604ac091892f130e03342db89331b11017e08680ed00be26ac0a1832901b605f416b895e82fb03844cb4143935e050c4af838b1885050e1088329028600ec1388943024e04741d2892312f60ddc68980ad02f909c601d80290b2216d41d283770cb1050e1d18c42821b050c1f6810c842314d44d981a9132d050e0a180ed135e291c01f8a55140e039c29a8a5d0352322c0f5c029004e2554093892e8287139426d8391188626bc1f78a5081db26dc1f68a5e809b013410880ed02862d3c1a88a9081db03b40f54211809a0d3c108814306a62a32125c46308e60d22086c34f1345017e4d783e9134d0136086812700be0fa45ab82eb0099017e02682eb16b901360a1804d07d20d4c547404d809a043408e812916aa29bc59e8b2315222d1c138803900be16a42cf80eb168504365a983e916b101362a58027005a0134125810d14da049c5a9410d816200b4004802b085a0e341c28dc90a060c4409389ab021a2cc2188c503005a0024013802b12460434534424b969a049c53541d18a06043612584ee809b152c0148ac7159200b40148ac3065a03bc0158abb1286013400483431b1a33f418883a508222b14566840f071a074454a8c35021a107c55e454b80520fa42aa854a882310441884555804e15540a38a6e8aab051c0938b588a97051c56541998a9615540d38199171915562a58b85033a2e9a2a5c19b035206945c3427187d20fbc0a3854b04e22d0c0d081a516662cf40aec15d1889152e5a1819b167114860d4859e8a2b07dc0f3c1ad031505b614b829902da138423885ba82db320c0b641879c0a061a002c1e7000907461c281d08a0b2a741a88bb089ff2acc273c353069e2a9a262c16504f9130624181bb0a860cd424e84c50c7218cc33e8b890982334a262c4c9097e34ea259c0d301e50dfe1b1837f1bd5128e2bf855e893f302c5fe8227057e18ba242c4830cc5101e0de82a51a5d019e0fb86a080c3019c030431587ea144c1cf835f055b0c54506862918a108ee00c823a85130a2415644058a221434287889487070af41608890855b0ab43f34375814201b21b5cb4507de2f0a02cc2b700b10d36021804504e908ee00b823a850b087c2888cd6841f0c4c63c408781ae016a02cc20f00b1018e2cb8de280b3021c251858709fe302402c849f10b5016602c80870946161c27f8c09093e0d34142806310a10a1627f85871812021c251849f184e2174142884909f23282170c361086101661b5808705c221e427f85870ac2118402c415f82be05ca1b5c4a309fe161c604849e869b021c25184ff0b0e302424f87c086370f3c1e98864851f13e427e8870810f13fc2c3856108d2119c2308c270ac60b84147836b04a233841de824f045a33346188bf3023a031409383a505ee386c0da8bd1069a101c18d80a1010d0dae2c38c2705c2101465a80c505ee0dac5f9853d0a3a0dd41d2436b8b0e309c27f8405090a008417b81b10f120a3c107856108c61184170854b096614bc198836b07060d32259c587184e0bdc0d882e1198211241bac37500c91016270822d046e2fca035c1d5080a05ea032c06500d6086a251c58705760bc2156c7b505861f2a144c2890559127e24f84a31a4e182c2cb82e11bc6083c46f44a385c2115445a40638596018a24fc2e10fd9125e1e688f2892b2d0459782431581123e0a68cf9013910de035806707490cfe2028436855b1f6c15e87bc85130b0415f87b282f705ec3f082cb055905ee156817b100a) (ReplayFast.packedGroup 6 0x2654163898f1cb2264c34f808e8707253426d807303aa0e0a0d7c127035d167609481af9ca639740d741e39aae217a0d7c1af001225444a684db06de280c0ef85b303c501ae00483fb00d5136e1f789ca8423016452784db024208420cfc92b124103a62ce89bd033e26fa059c0e9016626922d0c03f007224f220dca5307da26a2035c98f1336248403589b081d71ce420d8ca881d303ac07489948b3b26f44f54599807a00ec4b1415993222574004802d12da16742eb89a102b103862cc899501c225722ccc0df01ce259225ec4bd11fd14ce1f78bda89df12b4698426189de0984299459581c2039c577454d9736153458745518a5609ea2a7c0d3029514ce1338b8e800b2c745d08bc7176a001455745258a4a16845804531869e0d4c552415381ae0b440a9433990fe0ce445440dd81ba0d22220c3a3074201b221fc43f0881138e6498806899b06f42a48598830f061c72d4035858200d471344bd8fea20dc47e848511790556165815488f7144c28b88a4830f0aec0c3430d87ea0c3220dc81f0205017e0a9805f02a10ce6160833887730d7c2a4822109fa31c219cc2bf10390b7627085388107106c16e855101060ce20aac11702aa0ee2157c2cb055d102628b82270cd101d616080750cbd0de62048c1106f111460108d828863119c23784b08843140c65a83e989c214da125c4d709be14da0e9c02919220a52047c1d3011d08460048305049506960d2821107d106961088b56811f06940474411845232d21f4c3e916b90ede2a783b303e611ea1dac151029a0b4405843ad8b1634fa1c3c10907cd09061208e128707356c0ab4379858219ca1a3c4050ad50cfe3f282a710a9016e28f805a867b162c5c04033890600ca187c4990ad50ba62a48450856f2d6c5f683eb17e10a261cf8aa8823f11142e74103908a263446a4099906a0e0c45c401f890606f4210400380b2000c239811f0742000c23184731abe02642d3858b02060ddc00f838913c226a44b784e504ca281200fc58b0742000c23584630746007c25b41a3876a369204cc099000611cc08fc3e1076d026600188bb0132000c037800309d214741fd84e309aa0acc2088009005a0e846af847308c6047c1c4838712da37d42d384bd12de27344d489f30a6a0ba406f819f067e165208fc00309d214741fd84e309aa0acc208811f056e273452983cf19e6240208fc0030742357c23984631be900d63068d9c803f0b9c691836c80070aac00f800305da3732001c003003e0e8c1d0837705da0b9c10c836d05ae010c60b811b024600d2001c059003e0bb400f800307c236941d1851d07420a7c17383791bda0e2c06b81a309ea0c3c67f867517fa0cf4144811f1926201c6a481eb09fd047e1ef828b023d0cf65ef83ed16950c3e4698843101a22a40df8483044e38e20d1c91b09560f545ef4003803e0e8c1d0829f0006242448388c119fe13d46c08675113a2ff4605877306f2392c41c82c10bd1000e00f83a307420a7c17380030792068c3d083790759068e1d1851d07420c3c07a81a3005e140466e82c48007007c1d083a305ce348c1bc851d053e0f346f6800307160d1c07a81a3067a11f416283ad923612ac0314347879a0d8466d85970cfe33fc48d84ab08610c3e1b083ac861b15142868c3b19250bf61b086c71bc508d663085590cea18b45fe866083070094403411f87aa22a200fc01f013316046e6407598221022019c47f02f5007e02c82b30556007c29885350b160ba417e88eb05fa147401988b519921fb414f81bd09ea360403a80991bae047c10e80f50841047e3a982351119026667f867517fa18b4187403387460e844688877101600cc2dd84ab01ae060c6ec8099023e068a17ec29f0b7e0bf4186829f09ea33fc6c086750c5a2ff460583470f8e0bfc080830e868f0a7c67f867517fa18b433d862109ea36041ce8483037a121429984f5053e03d408f812308420d1c2668cb28a671944187c3d51bc6324c41c889d0a0e201a186ccff0cea18b46f1810111810bf64688877101600cc2dd84ab0202141c4838e29100d00ce693860d0d1e388200fc2ab0566016428e83a10b6212e4299801f05ea0aec17e805905660aac3f184b9087a14cc1d0851d003e0bd415d8033053e33fc33a8bfd181631b42f3827c8067147445b87ef11c62184240803285fb23b445c87f1090606f41868862803f1f8c23684b905560acc24484b708de37d417e830f12b6007a2d8c5b10bc212f62f282ab053e22d466487ed195e06f424c84bc8bcb016447445e191d616c62f0829f0b6233fc2f286748bd3025c71187fa8bcb2ff42f245e787aa131a2f2c3d5195e2d9a2d8c5e102020aac15985b08bc30aac1598059053e16fe48d880d0b7e33bc07a86750c5a19442eecde3121116c602c85b112b616ea2e7c4431b4e1062031c063078916fe43c891b11a620340de82211c9233ba2ddc8d1057e229a2d8c05910ee241c12a895b114d12ae46882c110810cf60f586a11a9212aa017c041005d037619e809c806b037401a43b786ca0eda2bcc12317cd148e29185788b4f37d41e342b7856e0f1a293c0ad1ac108d61f08234832f151c6f04159832e0562149c3e3052510562938414838b153c0e241a382960e240a84035978e2c7401a8ba0833306640d145a58b8a31322cacbc51636)) (q (ReplayFast.packedGroup 6 0x14c2e840fb80063082060c1850259025604a8a9d167e0fb45db8149175a04fc59480c115fe14845d440c1812a2a7459f814501f5025604a8b290182025459482f502722bfc5da811d15be02a45d58b3f04822ea2060c1231769025659f809501ce2ea204ac095176a049c53d820d167d025659f8adf189a2b7c07a80c115fe02ac03b80950b8a170407e83a702f20aec0a88505071e0f9c623819904ea2eba0bcc0c115fe2cfc5d6814701f70fb45db40c195be02ac59f80e3005203d413b8077007202544fb80c902960aec12c85c50b8e172c2da85c10b5e149c12280fb093a145c060822702f206fc14a826a84b32b7c6268b3e82f305e412c4277967e35cc2d585c51b862ea2122c0df15a908de0138c8a845f180411e8282833b066c0ce8bca806300c41aa836f155108462548576818301dc05485c50b8e16ac2da85c10b5e35cc32c80fb0182145c1dc420d82ae08062e389331b2d07a60f4879883df2f541f68b4883c72a6c1328a8a83bf0a8c15287b0833f06b40cf41d983b2114c15382a30fbd076646187fd054221b20e8c4831836177c0ec41cf80860e4a0d1c365045e25da0b1c05911b2073c45681d111ba068c46d816310b2395c6d98831006608020e8c8db02c6073c45681d11bee23620e8c859110a074437c883083a30af414041cf91b6058c42c84f7020e0b2c1558bf718fe0a6464184e1110a1fa4238883109060a9c0e788dd052615f446b83c90981073e16185111be5058e0b188dd05660b642c082f082c7236c15984f50fd2120c669867d0cea327c5fe81cf10620b2472288ad0412068c15281bd03b2058c67041cf890a31d44568d4d1109068e0d18884835f36d424f84c28347068c02c88da834713d414587e8833f349422341999946051c2ba418f856610420bec13d05e105ce11a88c082e304740a6416f89b209da0accdfd029d04161558c4e8013002427740e980120eda072c00903a1019e004806680fb002403e40e180121a8206ac0090a5902de00480b68187002429740bb89061fc205cc2f9062d023e2498914810311a423884b080ff136416e4035893600d2037c50f08f501ae2c082d280930f5c1bf40378342112a009c0e503a5003615281ee80130204275819f01720204047800d0a6a004c022806b008e010c0708171001201ac070899502b2263a004c009005a00dc64540138102067c27580b9010200340248013011e05c429a8009005a2a1c4d4896f062201fa024c081033e13ac05c804880d701ac0d4819d13a901ae504819b13c901260098a87024e020432b87050b3205c4047800d0a6a1cac070819f042201aa009c081033e00241828013081e0ea2009c009060a11cc23180130692020448b819f048a13ac0c7800d0b0202441e080bb0656029c06a806f06360f9c4d68e1312a5004e0068081122e067c122858b09d6063c42f400d833e020427580b9001a023c0098dc9010205c4006819f00120c1412286f7081e0024182847308c60d2401b8048801b02040cf80c3001a2962061c4eb0173245c128400d8102137426a85370f92067c2318561011e002418284730186350c1a4800d017203bc05dc091024202ea061c08102e213540cf84630ac2023c1fe840107fe030c1d180f1078e0c8408981048187020426e84d50a6e023c198836d0f9102060cf84eb010205f40748cb504a2002418283fb08020d2c061816f00aa0caa074c3fb080205cc11b819f02fa023c29a80e882fb02040cf8009060a13ac0be848b196905f61fd840102e613540cf808103320914642817c83330024182848a82fb023c11b853508c611ac25a808107fa0f042c0806f10d621cc6dc88768093048402440e980120c141fd8a1f13e6295c4e685ff039d02060cf80e9011e08dc29a8009005a068c0cc823d1902359c0d78133010205f20d7c009005a33ec0becd69135205f450241998346023c11b8535001203a40168199150e26a403f896e8347067c07482ef0262050420d40e980b2023c11b853500120c140cf847308c610040d1811d024e0f1c074850912ee10da074c4eb09aa13a426e86911aba0024016825101d201ac54380e112da322a0d1c19f09d632d41fd840102e6023c11b819f0a6a13ac65a819908c611ac25a820d0742068c0f181af03bd068e1e3819f051a068c09641df801200b41fe83ff19f60c7c0ef420d9b8e0a3467d81e3035e0832146c40107fe0f1c089812c846f0bdc0cfc19f07fa0ffc04780030642002401689a9148a00fc11b8535140a22fc52b423794b2067e094819e83c713ac0c781e2833f08dc26e84d5033e0bb429b423780120c1423984631bea04ac0cf83fd07fe023c001832107f610046e0819902e6152c11b803f1492398c3a24237835e08461c88008841b0ff41ff8321001200b40efc5a1191506be07180e71291067e0478535035e048c0cf41af88d60fec23183fd122e06cc25b8a34833f023c29a819f07fa0ffc0018321020b0414024c009136a27444ac898b1416068402481de833f023c29a833108d6118c25b8d530167000c1d2408f949a0844526847509d6167414d8e530166135426e853900120c1423983fb08c610040478a1b035e0d240cf823704a20bac49f838312f20b1c1468850820b16841068104811f13ac2ce80b31ca60fec2008a1b035e067c11b82510706) (q (ReplayFast.packedGroup 6 0x57e07b819b13f5056e0a2810b87da288207bc0f7133102fe1c58a17007e003c30a80be81ef27ec12d8554817f0fdc1fa837707160c5c50b4083817e020c4cc40bf93f603bc48f8195033606a40d089d7144a27041398a870662039402083851841020e54389fb04b6003c025c23d17f1003e4cc80e713f5002e007800b1bca36646478335001e0d8400583f30a8e21ec12c86330c6218dc26985f10c1a203c2408ceb0ce210cc42280bf1156012c07b8107010503de43d821f101e192c46a810b04c6349a05fc5071232065c0de8c7f11a9003e05f88d3055602fc00788d304120b2c177400f90f220340b3848101ee02fc201828f01f20a9c388867d0cf6327c2f8864503ae06e422e81bb0112003c08980f5191a208410f8249017a0aac09640f980b2246a07bc059017e234c48d8879192a203407a847f054e0cd400740bf90f20d84201828f07e6151c110880d0f461e9c24082a100b2246c6638253059a003405f867b0352168c2f882630b0e092205fc2a31855002e0e8886309f60fcc2a3815f06c21d6c3ab87f1117212040b38221054206f40fd864503ba069c07c81cf011a02fc2d48249050e174c2f985ef01ee134c60585a30816349c183800b02b609a40f2818083f7327c33e871103d903e60de82a10442059c240836109f6167c2d480f903f607742ed85d90be20ba460582471a4e098c2c34181883a06020fdc1cf011903e60de82a10442059c24084fb050e10a407c808c839f0a840398337039d057e43184030fe2059c22a88ed054e0aac22a83a7078e2de40af8bf683db016447641d190c6016447682530fe1073e1b081bd04420a443058597075d044e02c882d09ea044c33a81fa8227073c0f688250a3a0744089882683a318b40e88df1105d073e0e781d1105e204427e882b03da209424c83d510460404413836105f60a144148db3103107fe28e811283db07444178059105a20ac27a81ed03f7334c3da41ed87a6143c33d86750c562ff408a8c93062613120e8c82b03a2209c411857f1b76378c318862b079a0f94067882503fa09f20e8c3e31b7620aa0e7c059105907161b183d90619068e1af83f50a260ab20b8c4d117c9047e6968909079623fa089c109002903f615281bd03a1032e10c8056815f126c7214085854201d200ac015034501b600a843e80d700542204057802a106202ac0150731014e00a81c480a300541cb4047802a044a022c01506d9010e00a8326804700540114041802a01b2018cb1707de2bba00ac031023e011400a80430792010407e8047010a2d4406f81570b8a16ac2da805500a60b4416a805704ca014202bc0df02ae17142da819309ca032c391870b0d96143c057837880ab099c1028d7e8087011c02084fe802b00c400a8043008e010407e82d900a5010e0428057094a010c02a87330dba0af4035871880af0aec28c8210802b00c4022804101fa011c00a805303da015c0ff80590dc5047e02080fd008e010c0864057802a00c402b410d86a22c5202bc045008203f4023805303da13fc1e4805703fe1b4c0fd80850daa305c367833506c61a6407a83b10c6e165c306867f0449015e2508045008203f4023805303da07fc0fd808504ba1bac632869880a70d445ec40158062011c02084e71166005416a8031008a011c0b282d11c55011602080fd008e01141a88b9e80a30d445e040158062011c02084ff0ad200c400a8c0302e215a402883e105762d9c086868680a30f9c1e08050802b15a415d8b670d0e317c00a81710aca0f0c6f88740802b15a415d804702ca005402b830b0826014a086c59309ea113c66986ac80a71d743a682230e8d0146029805100ae122419d8e31068a135c26f83a5023e14ea018c031039e162c08641fb8212305a086c5810f520f24023804503f6201c086851b085e1b7421d85350f0213cc23f8c630ee6095c13587650e32143c161835883f71ea41e48c930d121a1c3158c5f03f60f846f8877283f71ea428683c903f61d920ffc045008207fa135c10904d509763bc872705821b520e7c0590f4200c42c4857f02e31ebc02381650f2a14341e481710ece23341f0877482e3324c344862b03f902161658107182d00c601882d91a4500c6018808507ae0ddc02980470082015c12e408580b200c404281710ed60f340e7839d09ea0bec17e878b060a09b20b8c059006202140b880470eca0594639850d0ec505c60188059010a0f6c02380450086073c63085350a3a36b465d835d09da301c13d85110a1a1c4a042c7af02e2378c46687670a3a165c2888cbb078a021438f41718f5e0f6c19a8041008629dc1b1868718be0ec407a814c806301640188ddd0ee900c602980470082015c27a824500621de41ea81710ec209761d2828882e3011c0228043039e147429a8cbb1b5a09dc1ae84ed0ede154418682810e1e2e7412e8bbe8063005402b83c10616369401883d507a21daa018c05700a60e940238041008605c4018408585760212140c0450082107c1a88a9884ef011c0208be906a22ac2086c51b021909ae1688c1684b30f345c442458a622ab209ac1331c3204d2120ce2d0ab1083646888770542202a0ccc4fd099506163df82a51099025604a8bf5166905e62998b4a81fb2a7c54980fd008a010c0f184e5151503f60238aa700862a2c1bd8aab00ae) (ReplayFast.packedGroup 6 0x10ac03b8074801300842c5805b042e016401c803105ce0aac14f83c70212036c03e809f042a11b469f819103e201bc079814f029600441e483b3064a07cc0748413001212440ba8093014e00cc27a8cc70cea2ff41a3809881270dd45f0865d19162d0459b8ac1092a0eec575406f8b1634fc01c803105ce016c02c802105560a7c1e38109013e085423680ef0a7a110c25680e102a20f241b5817900de024c053c0eb0205024e01984f5198e19d45fe809280df098c03784051131024e187809880fb00e40108129006100e6159858b042e029c01c853d018a032a01cc58b00b6085c010807d0aba0e9c10a809f033e0d5c17880a701620aa4281805901e2047421680cb082614dc01c850b079205241ce82f1057602dc24c8092816f23b405b817b114223dc2ea88c8816f150c27988911172239c0b18227034502d62a484088157330c0b6409385e20aec2b986870b2602ac049888e815700cc2fd407d813e162c10c8217004200c4053821509120f0408e80c5024e0f9c1da804501960374196853c8063162c01480210b16016c04f807d07ce0ecc1d382f1028205240a383c905960aec236821500b2082432580830a2202ac29e836b006210cc221800904ca06e4336811303be20543dd8e5b107902ae2c582f10596016404180ab012730cc2b1855f02ae17142e080928157162c1ab816508a2386a049cc3304ea024c05584351656099459340ab83c62a7a049c10d151501f62c582f10596008404f8059034a07bc03e83c70073042401c407d80b6016404182bb0042162c04f80cf186609d41e0849701262f245f58ba316ba00fc0cd826501ce074c59080b115cd00e62c5846d0072092c21883be8073085410c84ad095e038403e83b5025900862c58059067a008417882bb015604d401c813101ea0b2c70b80290127192c17081d8807308640788dc90072024a055c58b00420bc410c8217067a027c28180a701e210b402280cb082e00e42098537077a36bc099817d02820912053c34d08861082010c33d013e016c10c8021014e03bc01c809301b1029e2c5821500420b9c2b38478807312242c58045065a372c3c34021867a027c02d8039025e0ca41738215070e37b2008c0690616379c0108db1002100e6173829f067a162c10c821700b6027c10a80b101e210b40658417086205940928d77185e00e415582b300eb224440d884910fa101403a83d302c5027e10b821900d6162c29e8057013e0bc4053811b0965029e2c5809f0432085c03582150a7a12bc02b84ad08da03842a7409f8432085c035858b0a7a015c04f80d30a7d027e10c821700d6162c29e80571b42027c0a38422813f085c10c806b0b1614f423682151b36111403f831f0c8e006c010800917ee072a02dc2d10b160bc41598217042a086404f8057087a034402d409f80b2162c67482f11b66085c10c85410a7a092c278817100e603bc001841702ca085c07781770432105c178829f042a027c1e4813b07ce19dc0538033198e19f432780ab02c612640c640ab82c62b7447340a791da0a7c2ab8861116e01d4419409f9aea054409182448107027c2a98083054e0a8c3e5409f8fb22204150884c81070614423407784c2153201cc525007101ce268816e80732e642928b0b04ca2eea016c51d000614e2014cb49177200e4584802d15c602a4709832f189600a42e285b51ad6096c1328d25172900b63418bd3169203c401c8b0901be00ec03983a5085a0cc45e78bd7005a37fc5dc4073969200e4584811d165a0ddc29385b7024e24cc6c48a7e80732d2401c83ed17a900e60a382f0805302f45dc823d189607840738d7d172a09940cd85b90b920cba007c1b3081a2b446864001800200a4013809f129500064cc810b000204fc039400180e600044b389370072252c054800f00e2249c0908a1c80e725fc0558073124e01dc2e189990002259c0418a1301ee116425f84c9143a0d0c0938d8d1296285c053837106fa187c3168c0b075603fc4fd852108b502ae0008967015a00ec1fc83f70b1e01de2e380771331029e1fb83f5026d003e0418a130002259c01d800f07f20fdc2c785b706a203341388a1681070fdc1f980830611027e49381271439020e4cc85cd0b8e01de000832f12cd00e608e8a1c80030004509802d07f20fdc4cc809f1296020c5108145027624dc4bf803900ee02ac2c685a48107029c4cc8083123e0fac50c8a2901de035406c40a79332042c04f894b0002284c1c48180813f0004509808307ea02c41bb809f144205140a3813b071e24dc507897f142e01dc05c86130b5a35cc2128d7f03c227b44eb819f150d027e1f689988003057c0418999013e25fc000894b01620e24085409f810604ec05a8a211a9e0d3c50b40018052266419680ef001e029c000807700e624dc493809f032a322a053c999014e056c49b40a7814e27b400783ed03d228840a38a0e814f266405383ef1431029e4fd8083123e03bc19680a7144a0c8c49b80bf016e036205fc38906a62882053c0ef0106003c1fc83f7035205ac4e081b1008207ac0518937124e00e40138d1300e202fc2c680a701b105ae0d48083005602fc19480b112fe252c0bf816a83030dbc50c416b87f20fcc121816a8107020c0afca1901ef0fbc4cc4083810603dc0af89d713f610440d08d7d1381)))) (q (q (ReplayFast.packedGroup 6 0x4c6708251045a386c59d803d049e00bc59a81a1005208fc0158093018a075453880a3006a06d4020833104de2d5a009c02f05ce0bac014801d166a08fc00980090f8d004e00982e705d600a4165800901ed004e17382eb00520a9400e8b3503aa29c4017823f03420b2c3798b5b0242049c5928013159d007617382eb005e00740d08029047e017201ac2e705d60ef415a401d85a20bac00e8b69005e161407382e700520b2c01a8af304ca012c02c403585d6014200ec2cb05ce07d40cf801d005e039c175802905b20aec07180590a2200240d681770412080c1588a9714e601c40e6879907da19b200ec2eb05ce01940d681f5088e0b440f3801d0012017c10182b115ae050c01a406585a20bac5b4802f012609945798051828e014202fc00900c2031a028c3ed170500d654b81b714e500be1758b4505aa0b9c0148009006a01440ab855f028e00ba028ca7d0b8e24cc02881d500c201945bb81b103d6365c54f40519ade022c5958071027a2a7a024c1b1056100d61758b4506d62f1c1ce802f024205240a38b2b153e0124582400785ea001c17840338596162c00482f2805f2f241f68b44800f0024003402d8a56021a00bc1c5017d001e0288017079200cc00382ed19d2033406e80b90a8a0b9c14f82b3012a036c1108035019e084c02f80bf19261a2434580d10a0200b40cc80d4800f0bb4028803319d200bc00b83c905ce0a7c1598591000e21543e38483090a204c109805f10e6143424984f50975001e674825b00ce1f94388867d0cea134c5fe8c93100e3164463816716ee2cd4003855480cf13dc10480670426017c4038c930d0e164c2ac4067821a0b043dc8711008619d4037883a80670aac00b83c900ce00bc1768209053e0acc036887f0126212c38880430cea00cc037cbfd18b2138a036c51100da1f9442a84830e2213dc33e84bb193e115c2498645100e3164463406d80de121c3e3406781a60a7c155809500de033202fc51f0a0e07e46bd845f00d9010e279804280a300bc176805118b2082415980f9122213cc155880d0f4603f44694051805e0bb4104880701f20acc43c84f705562034469871101fa088433d87a30a0200b431288fe8087059c07e402f80120bb46e682e719461be40308065005e06d4224821b0a0203ec213402f874a14f200bc2ed05ce005c2918dbb0af60b946f6805f00c2028471d401785ce005c0a782ed0af1005e176857905da005c07781a4802f0b9c0a8811d001200bc06c801d002e145408e82ed00fe0474176804300a20cec095806711b20f4c4754067974600f4033402f85ce0544004802f0466080c680406797922d745d18a8501ce066c11b402f85ce054400482ed00e6119c23b846f00ce00ba039c2e702a20284176809b05ae00be039802e81370b9c0a8811d05da01940fb809b008601fe24b8bc916ba2e8c5f380e7007a066c0958237150900be2f1851f00fe00ba08ec2ed0237000c0d2405f9b9a36ec172806100bd007e152801e81bf06f408d407f80fe0cc4008404981be064c19780490b89006e00d865a80fb0fcc03e403789ea00dc1b9411b857e0f746294113897e32f2086c2790d0e0a8c2638c9d1825042e06b852b02a60d6c1cd4103837e0b0424d856c813b22d404e801910f9027608188b90a2202743ee8483020622e424c83d51c4a15aa081c103115e160c45a4103813a040c0b1836304b2165c33f88b50946323c458410387ca36ec45a40ff838e373c14c829708e2072411c82310829020e2a18cc480b3016404140f780b20832047c059011d03b602c84bc81d7016425540e980b216ea071c0590c95037602c879a81b7016443b40d580b223f2069c059114d034602c890e819f016442040cd80b22342065c059120d02fe02c8914817301643cf40b780b22382053c059111d027e02c8860813b016445b409980b21fba04ac0591015013e02c88e2809316d42e08351009e10d428b804881270254040c0930f9e026404087d0813301643eb87db079e1f6463d850d0f9a1f5424483ac812701643ed87d90132024c3ed40999bde1f4204ac8b30fad024e02c87d914ee1a1c2c986890c4213d42fd8e3f0f9a11f4182833b1829020608087cc80fb0d7c27c80b480ef0f4418a407585860952037c2bf1b46304432140698a8a2ff464d85a280b708a429482cf1ba9011e28e8014808b038c0b48d6a8067011401988a0808b22cc44f40339112011444d803318c50116084833b0e120f0408086770792224c1ae84f50a1e0e7c44f803706e212246e9403f8a1a09fa01cc67b0d1231f201bc61f0c422ff433d8c7c801724240058910806300244e14021857e089c28881ae8033162c4ad80099166002424480390042027c2c5821508da00c417381230782006429e84ad07ce03840a84019842a002401c803105ce008409183c1013e086402d83e701d9002603e80390042162c10c805b042e0854104805900120114065824b086214f40408303082e0cb41e38165082606440ba860f00220584023801905ce01a401f806f16762d2c04a8b25168a2b3c12f803680df15c4645403f807e00f45cf40698b0a06745c74019807200c2008c4d907d100262c5821900b6085c02c8021078e01a401c809f042a00c4084829f05560b9c0048461095e14f4077814b013a006c00c831d0316) (ReplayFast.packedGroup 6 0x21fc1b0851104fd00760058001002e007400f851118e621ac15387fa803f003463f800b053e007a00ec00b0027007400b400d8016005c00084f5001a34b4478836104fe113c01f85110d0e201c44b801310ce0a8c63f88bc802731fc02d88bd015e20da006c017000213d400688970a22004c5ff88bd057e089c226835d1c62058a009c00b002e219c1518013117900360058017001a219c151810f11790036005801717fe22f415287f48017005c00084f519fe19d45fe800d0016219c0108bff117a36040818897106e016c40383d519250086006802f0017000401380250016212c000801719fe19d45fe80250016227404b802304560ce2005c01719fe19d45fe8511004231d4639800a8047009400082c90052008c44e4029802e14440108c731181009e00b800109ea009c6c08028804f0f840aa81ff10a9003600b800109ea00340138101199200a4288824c8053005c67f867d0c3a0f841b28d1b02020ccc1ea849902162232013c00d0002005c67f867517fa13d40098109117a03b46c0889707aa324c0b18027100d00360068001002e00ac000801719fe19d46058bfd004a00a417f8c750dd900a601280010046005c44e802100150096000801719fe19d45fe802502060f5411a8c9310720624403402598fe05cc00b400d847a000400b8cff0cea302c006802505a200a40178c7f05de00b401a82ff02e500b670184ed05a20b8c0d6817701ae147c0008807005a0e54109806a806b005c0c48235107100be0008017005708d44784029847a0004006802505a2005c67f867517fa00a400988bd05de040c10488370fea010c1ea88f51926060a014c2d11839009600b800119fe19d444b801f10fe040c40e82d50046227468d83e10202042417783411ba20562011c017046a000200fc001002e13d4165810700aa03fc44e880706c200fa006c01719fe19d45fe8511004231d4639800b07be0c3a005c8c1190e20e2000c01709ea150c01588790016234c16582ab020e31fc40688a90e220a9c33d8675000200a447f80ff00aa201c48483610105002e01786750c5a00ac43c8221002e0a8c27a880d001a007c15d80f50016210c12088a9004623fc06b814f07c21772011c8eb101a008c00b84f5005e19ec3108cf7017a002c421802b10f2088400f80f5037a120c33e8c9f05461e9c38483c1079204bc1f8808903b6082c2ad4023802e0ddc241802b10f20a8c08f82c51211002e015880d006a201c01180250015008e00b84f5005e19ec310802b10f20884406801f01ea00d4403803b11fe33dc05e84a711d638c41e0805309da137c1b48367025e12340e08091004500ee0158025001619444754035802e00ac43c8221090600bc33a862d0cf6189447f8de3099a24241998d1a805f005c0158879054633fa015c01709ea2034241802b11fe392c454822b11a60a940de807b0cea302c31f80f5008e24241b08d28805700ac11588d28057005c40684f5054a01ec33d801709ea188467b80bd06be0acc0c78001016a22a2014c35f1a69003e17b800f05e1007619f82a3054a1f1a00bc01705b203e415d802e802f005c01580f900520074065803501d203ac06b81f91c5202fa01ac017005603e4017c01d00c6032a015c5811c1900a600e80cb002e041c63f80d3192a0aac11580cf05be036c03a80f8803b005c08085e4802f00a406d801501f203541e9850f002e033c00e80cd010a025200ec01d18fe034a014c01d01a60b4400b80cf002a03e424d80d50a1e00a200bc0d5003a034c00b805b017e144c16786f901f2023c014c01d01a630fc06480d516e20d7c1cf83d30c79005e06d84fd01aa036c37c80f9093200740698c7f019a02540de850f0442152401480cb06c60cd401580d11b3e005a015c3f3099d00a600e80d301b631fc06682210a9203540848077017e1794013c3c10601007601380f9003a16046764027803a321c00e810701aa009c06583d906c6151428b825b019e126c16185730d120b2c15782ab17ee036c10e820701a202ac0cc80be804f0074009c2cb0556004c177401d802a03e406a851707a6033415f856f0d1218ac00e81fd017d0076344862b07a6033428b825b00fa045410780d0802b160416c80068027003c08880090cd6045c0f981c305b6052c03080d8801f0b4417582e7003a04e4013801303620b5400482b1043604b4060813301620e341c28a87002a14dc072855d001e119423b8d42804f00740a382eb0349007601782eb003a00a457d819b007a2bbc01a8a67004e1654645402985aa00a4009401d85aa004c00e802985a2349200ec02f0052066c00e803505d629e40158a9b04020cba015c2eb005e00a40cd82d503522e944f480130362028410d8dab095a0382014c01d00760b5401a82eb005e1654009802904b60994692823714f100a600e82eb005e16545fc82e705d600a411e82cb05a2016200ec2d5006a0bac0178595002606c41738029003a0104050813d04362c94056802b05960b4418c8059045e16f2015c19b00561e2459d404185d6004c017804103362cec0d58c590f1101061758a71152601c401d80270b3624cc046403585aa004c0048048805706a40cd8b5f167610e40d5401d84b605742b1401380260bac173801d049e3384128822d1c3600ac2b18147009900ae00e82eb05ce)) (q (ReplayFast.packedGroup 4 0x9a003c01507cd00060058001002a07b2000c015000e000404e40078016002400382270442224443182d11195001e00580070052218a003c017000e13dc151800b05760b5441a80bb19b1002e0008019005202740058011090e126420387c0802300a404e800b10920a8c0088235110d004600584f705460044126848301250046004850f0a1a058c44580171a360074011400b803200a404f800b002202da000c2ab00010046053825500220afc04e400b8012005c014809f004a002a014c01700121b32005c0290132029c015816300160a7c15580df0139002e0b1800905de0aec31a800b013900ae00480170046346a014c04f09320f5400b80a70866026467581870c8202745fe8e4100230aac15d8009002e0bca005c0170016045c16580110539000601980008013002400040278062000200cc019000100963f180008017002c00040239c3a0002010c0570001007e2368000803b10f400040178b160002009c4450001003625c80008017002408c4001802a005c27a800100160d7c1cf83d30572143c01b80390c560e04054800d1c26087c022400d8072150c03486690cea044a005c01f0016007400683e102aa004a00fc00d03fe0076006800b002e000400e8e4b0456007c15287fb002e000427a8ca10101007e00b84f51182) (q (ReplayFast.packedGroup 2 0x3c08d8005001e002400681a50026048c07d80b301de04140148019003e00041e0848f0476006c0614005803200240088015002600740078027056e02cc07780f10016317400280790299001609e8004802b002400640118012004400e800c80230024006802702920b540a3801918ba0024002400b85aa) (ReplayFast.packedGroup 1 0x2e0024002800b001e009c094812b0292051c000853d01e602940104001800600041e080068017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19193 : (runProg 6 (evenMask 217) (s19193,get4 s19193 0) p19193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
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
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h39 h40 h42 h46 h48 h64 h78 h79 h86 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u38 := (R u48 (R u40 (R u39 Z2032 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2035 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2038 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2039 39) 40) 48)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19193 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5179 u56 56) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1177,(R Z6502 u92 92),Z1177,Z1177⟩,(R u121 (R u117 Z2551 117) 121),Z3586⟩,⟨⟨(R u65 Z212 65),Z5429,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1397,(R Z6855 u64 64),Z1397,Z1397⟩,(R u53 Z2760 53),Z3879⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5824 u56 56),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z7244 u46 46) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u124 (R u121 Z2974 121) 124),Z4305⟩,⟨⟨Z942,Z6254,Z942,Z942⟩,⟨Z2212,(R (R Z7563 u46 46) u64 64),Z2212,Z2212⟩,(R u124 (R u96 Z3297 96) 124),(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5221,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),Z6557,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2634,Z3710⟩,⟨⟨(R u68 Z366 68),Z5498,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1505,Z7009,Z1505,Z1505⟩,(R u117 Z2834 117),(R Z4130 u86 86)⟩,⟨⟨(R u78 Z687 78),(R Z5970 u80 80),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1815,(R Z7291 u64 64),Z1815,Z1815⟩,(R u121 Z3036 121),Z4366⟩,⟨⟨(R u4 Z984 4),(R Z6322 u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u124 Z2276 124),(R (R Z7629 u46 46) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3355,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5308 u56 56),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1300,Z6622,Z1300,Z1300⟩,(R u124 Z2701 124),Z3775⟩,⟨⟨(R Z461 u14 14),(R Z5562 u56 56),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1568,(R Z7073 u80 80),Z1568,Z1568⟩,(R u57 Z2917 57),(R Z4186 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z6110 u80 80),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u117 Z1917 117),(R (R Z7435 u80 80) u92 92),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z3105,(R Z4484 u38 38)⟩,⟨⟨(R u117 Z1062 117),Z6361,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u78 Z2383 78),(R (R Z7717 u64 64) u92 92),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3441,(R (R Z5076 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5361 u38 38),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1347,(R Z6710 u64 64),Z1347,Z1347⟩,(R u117 Z2737 117),Z3823⟩,⟨⟨(R u4 Z554 4),(R Z5685 u38 38),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u79 Z1596 79),(R (R Z7127 u64 64) u92 92),(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R u121 Z2938 121),Z4246⟩,⟨⟨Z859,Z6178,Z859,Z859⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7491,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3206,Z4592⟩,⟨⟨Z1129,(R Z6434 u46 46),Z1129,Z1129⟩,⟨(R u79 Z2440 79),(R Z7796 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3538,(R Z5109 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5186 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,(R Z6526 u92 92),Z1182,Z1182⟩,Z2583,Z3594⟩,⟨⟨Z228,(R Z5448 u38 38),Z228,Z228⟩,⟨(R (R Z1420 u32 32) u60 60),Z6914,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u117 Z2782 117),Z3883⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5834 u56 56),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7256 u64 64),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2981 121),Z4314⟩,⟨⟨Z961,Z6286,Z961,Z961⟩,⟨Z2222,(R Z7579 u92 92),Z2222,Z2222⟩,(R u96 Z3305 96),Z4690⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5229,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1265 121),(R Z6565 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2658,Z3718⟩,⟨⟨(R u1 Z389 1),(R Z5505 u56 56),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1527 96),Z7028,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u117 Z2847 117),(R (R Z4143 u38 38) u86 86)⟩,⟨⟨(R u78 Z697 78),Z5998,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1853 68),(R Z7342 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z3040 121),Z4398⟩,⟨⟨(R u4 Z990 4),(R (R Z6334 u46 46) u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2310,(R (R Z7642 u64 64) u92 92),Z2310,Z2310⟩,Z3375,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5315 u38 38),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1313,Z6646,Z1313,Z1313⟩,Z2715,Z3784⟩,⟨⟨Z493,Z5576,Z493,Z493⟩,⟨(R u96 Z1581 96),(R (R Z7078 u46 46) u80 80),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2926 57),Z4194⟩,⟨⟨(R u79 Z751 79),(R Z6126 u92 92),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1973 u104 104),(R (R Z7452 u64 64) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4493 u38 38)⟩,⟨⟨(R u117 Z1069 117),Z6374,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2401,(R (R Z7731 u64 64) u92 92),Z2401,Z2401⟩,Z3471,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5389,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1359,(R Z6779 u80 80),Z1359,Z1359⟩,(R u117 Z2741 117),Z3837⟩,⟨⟨(R u4 Z564 4),(R (R Z5703 u38 38) u56 56),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1636 96),(R (R Z7191 u80 80) u92 92),(R u96 Z1636 96),(R u96 Z1636 96)⟩,(R u121 Z2942 121),Z4251⟩,⟨⟨Z885,Z6194,Z885,Z885⟩,⟨(R u121 Z2128 121),(R Z7500 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211,Z4618⟩,⟨⟨Z1137,(R Z6448 u64 64),Z1137,Z1137⟩,⟨(R u48 (R u40 Z2459 40) 48),Z7830,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3547,(R (R Z5129 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5194,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1213 96),Z6534,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2606,Z3613⟩,⟨⟨(R u78 Z263 78),(R Z5453 u38 38),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1472,(R Z6943 u80 80),Z1472,Z1472⟩,Z2806,Z3915⟩,⟨⟨(R u79 Z637 79),(R Z5859 u56 56),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1764 u106 106),Z7269,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u57 Z3012 57),Z4346⟩,⟨⟨Z968,(R Z6298 u80 80),Z968,Z968⟩,⟨Z2236,Z7588,Z2236,Z2236⟩,Z3321,Z4701⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5249 u38 38),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1274 121),Z6574,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2665,Z3737⟩,⟨⟨(R u65 Z415 65),(R Z5526 u38 38),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u78 Z1536 78),Z7034,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2906 u104 104),(R Z4168 u86 86)⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z6022,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u68 Z1864 68),(R (R Z7407 u46 46) u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u124 Z3090 124),(R Z4407 u56 56)⟩,⟨⟨(R u68 Z1008 68),(R Z6342 u80 80),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2321,(R Z7672 u64 64),Z2321,Z2321⟩,Z3417,(R Z5057 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5328 u38 38),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1336 u92 92),Z6680,(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R u53 Z2725 53),Z3792⟩,⟨⟨(R u79 Z525 79),(R Z5582 u56 56),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z7082,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,(R u121 Z2930 121),(R Z4206 u38 38)⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z6150,(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z7473 u64 64) u80 80),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4499 u38 38) u56 56)⟩,⟨⟨Z1088,(R Z6398 u64 64),Z1088,Z1088⟩,⟨(R u48 (R u39 Z2406 39) 48),(R Z7762 u64 64),(R u48 (R u39 Z2406 39) 48),(R u48 (R u39 Z2406 39) 48)⟩,Z3495,(R Z5094 u86 86)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5407,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1384,(R (R Z6792 u64 64) u80 80),Z1384,Z1384⟩,(R u117 Z2745 117),Z3866⟩,⟨⟨(R u68 Z587 68),(R Z5792 u56 56),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),Z7212,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩,Z2946,Z4258⟩,⟨⟨Z914,Z6222,Z914,Z914⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z7513 u92 92),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R Z3235 u64 64),(R Z4634 u56 56)⟩,⟨⟨Z1155,Z6462,Z1155,Z1155⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R Z7850 u46 46) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3566,(R (R Z5137 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1228 96),Z6549,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2611,Z3651⟩,⟨⟨(R u79 Z315 79),Z5480,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1497,Z6968,Z1497,Z1497⟩,(R u53 (R u39 Z2820 39) 53),(R Z4124 u86 86)⟩,⟨⟨(R u78 Z683 78),Z5868,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1799,(R Z7287 u46 46),Z1799,Z1799⟩,(R u124 (R u121 Z3026 121) 124),(R Z4356 u56 56)⟩,⟨⟨(R u4 Z976 4),(R Z6309 u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2240,(R Z7601 u46 46),Z2240,Z2240⟩,Z3341,Z4708⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5288 u56 56),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1280 121),Z6602,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2693,Z3756⟩,⟨⟨(R u65 Z428 65),(R Z5531 u38 38),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u78 Z1545 78),Z7050,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2910 u104 104),(R (R Z4174 u56 56) u86 86)⟩,⟨⟨(R u79 Z743 79),Z6062,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u117 Z1903 117),(R Z7420 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u124 (R Z3101 u92 92) 124),Z4416⟩,⟨⟨Z1023,Z6350,Z1023,Z1023⟩,⟨Z2344,(R (R Z7696 u64 64) u92 92),Z2344,Z2344⟩,Z3425,(R (R Z5069 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5354 u38 38),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1340 u92 92),(R (R Z6698 u46 46) u64 64),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u53 Z2731 53),Z3800⟩,⟨⟨Z543,(R (R Z5676 u38 38) u56 56),Z543,Z543⟩,⟨(R u96 (R u79 Z1589 79) 96),Z7098,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,(R u121 Z2934 121),(R Z4238 u56 56)⟩,⟨⟨(R u1 Z814 1),(R Z6166 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u39 Z1995 39),(R (R Z7483 u46 46) u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R Z3181 u46 46) u64 64),(R Z4510 u38 38)⟩,⟨⟨Z1098,Z6410,Z1098,Z1098⟩,⟨Z2413,(R Z7781 u64 64),Z2413,Z2413⟩,Z3527,(R Z5100 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5414 u56 56),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1390 u92 92),(R Z6817 u64 64),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u117 Z2751 117),Z3875⟩,⟨⟨Z619,(R Z5807 u56 56),Z619,Z619⟩,⟨(R u1 Z1663 1),Z7224,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 (R u42 Z2954 42) 57),Z4290⟩,⟨⟨Z922,(R Z6234 u80 80),Z922,Z922⟩,⟨Z2196,(R Z7527 u46 46),Z2196,Z2196⟩,Z3260,Z4648⟩,⟨⟨Z1167,(R Z6490 u64 64),Z1167,Z1167⟩,(R u57 (R u53 Z2525 53) 57),Z3577,(R Z5166 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5181 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1179,(R Z6514 u92 92),Z1179,Z1179⟩,Z2560,Z3589⟩,⟨⟨(R u65 Z213 65),Z5430,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1415 u32 32),(R (R Z6880 u46 46) u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2762 53),Z3880⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5827,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1706,(R Z7245 u92 92),Z1706,Z1706⟩,(R u124 (R u121 Z2976 121) 124),Z4306⟩,⟨⟨Z948,Z6262,Z948,Z948⟩,⟨Z2217,(R Z7565 u64 64),Z2217,Z2217⟩,(R u96 Z3299 96),Z4685⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5223 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1244 57),Z6560,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2635,Z3712⟩,⟨⟨(R u68 Z372 68),(R Z5499 u56 56),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1507,Z7013,Z1507,Z1507⟩,(R u117 Z2836 117),(R Z4133 u86 86)⟩,⟨⟨(R u78 Z688 78),(R Z5972 u80 80),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1816 u103 103),(R Z7304 u80 80),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u121 Z3037 121),Z4368⟩,⟨⟨(R u4 Z986 4),(R Z6324 u80 80),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u124 Z2278 124),(R Z7631 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3357,(R Z4717 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5309 u56 56),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R Z6626 u64 64),Z1302,Z1302⟩,(R u124 Z2703 124),Z3778⟩,⟨⟨(R u78 Z472 78),Z5564,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1571,(R Z7074 u80 80),Z1571,Z1571⟩,(R u57 Z2918 57),(R Z4187 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z6112 u80 80),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1968,(R (R Z7441 u80 80) u92 92),Z1968,Z1968⟩,(R u57 (R u53 Z3110 53) 57),(R Z4490 u38 38)⟩,⟨⟨(R u117 Z1064 117),Z6362,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u78 Z2384 78),(R (R Z7726 u64 64) u92 92),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3443,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5362 u38 38),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1348,(R Z6733 u80 80),Z1348,Z1348⟩,(R u117 Z2738 117),Z3830⟩,⟨⟨(R u4 Z557 4),(R Z5696 u38 38),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1597,(R Z7136 u64 64),Z1597,Z1597⟩,(R u121 Z2939 121),Z4248⟩,⟨⟨Z864,Z6182,Z864,Z864⟩,⟨(R u57 Z2095 57),Z7492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3207,Z4604⟩,⟨⟨Z1131,Z6438,Z1131,Z1131⟩,⟨(R u79 Z2443 79),Z7800,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3539,(R Z5110 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5188 u56 56) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1183,(R (R Z6530 u64 64) u92 92),Z1183,Z1183⟩,Z2585,Z3595⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R Z5449 u38 38),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1447,(R Z6916 u64 64),Z1447,Z1447⟩,(R u117 Z2784 117),Z3884⟩,⟨⟨(R u78 Z631 78),Z5837,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1760 u106 106),(R Z7261 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2999,Z4316⟩,⟨⟨Z964,(R Z6290 u64 64),Z964,Z964⟩,⟨Z2224,(R (R Z7584 u46 46) u92 92),Z2224,Z2224⟩,(R u124 (R u96 Z3308 96) 124),Z4692⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5231 u56 56),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),(R Z6566 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2660,Z3719⟩,⟨⟨(R u1 Z392 1),Z5508,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z7030 u64 64),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R Z2857 u103 103),(R Z4158 u86 86)⟩,⟨⟨(R u78 Z698 78),Z6010,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1854 68),(R (R Z7352 u64 64) u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z3041 121),Z4400⟩,⟨⟨(R u68 Z999 68),(R (R Z6336 u46 46) u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2316 u46 46),(R Z7651 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382,Z4729⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5323 u56 56),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1322,(R Z6652 u64 64),Z1322,Z1322⟩,(R u53 Z2721 53),Z3786⟩,⟨⟨(R Z514 u15 15),(R Z5577 u56 56),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z7079 u80 80),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,(R u57 Z2927 57),Z4196⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z6129,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1975,(R (R Z7460 u64 64) u80 80),Z1975,Z1975⟩,(R u121 (R u117 Z3136 117) 121),(R Z4494 u38 38)⟩,⟨⟨(R Z1070 u86 86),Z6382,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2402 48),(R (R Z7732 u64 64) u92 92),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3472,(R Z5088 u86 86)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5393 u56 56),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1363,(R Z6785 u80 80),Z1363,Z1363⟩,(R u117 Z2742 117),Z3839⟩,⟨⟨(R u4 Z566 4),(R (R Z5704 u38 38) u56 56),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1641 96),(R Z7193 u80 80),(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u121 Z2943 121),Z4252⟩,⟨⟨Z888,Z6202,Z888,Z888⟩,⟨(R Z2131 u106 106),(R Z7501 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3232 u64 64),Z4620⟩,⟨⟨Z1138,(R Z6450 u92 92),Z1138,Z1138⟩,⟨(R u48 Z2461 48),(R Z7831 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3548,(R (R Z5132 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5204 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1216 96),Z6537,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2607,Z3620⟩,⟨⟨(R Z277 u86 86),Z5475,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1473,(R (R Z6945 u64 64) u80 80),Z1473,Z1473⟩,(R u53 Z2817 53),(R Z3959 u56 56)⟩,⟨⟨(R u79 Z638 79),Z5862,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1765,Z7275,Z1765,Z1765⟩,(R u57 Z3013 57),Z4352⟩,⟨⟨Z969,(R Z6302 u80 80),Z969,Z969⟩,⟨Z2237,Z7589,Z2237,Z2237⟩,Z3331,Z4702⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5256 u38 38),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1276 121),Z6582,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2666,Z3738⟩,⟨⟨(R u65 Z418 65),(R Z5527 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z7035 u64 64),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,Z2907,(R Z4169 u86 86)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z6028 u64 64),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1871,(R Z7408 u80 80),Z1871,Z1871⟩,(R u124 Z3092 124),(R Z4408 u56 56)⟩,⟨⟨(R u68 Z1012 68),(R Z6344 u80 80),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2323,(R Z7681 u64 64),Z2323,Z2323⟩,Z3418,(R Z5058 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5332,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1337 u92 92),(R Z6690 u46 46),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u53 Z2726 53),Z3793⟩,⟨⟨(R u79 Z526 79),(R Z5583 u56 56),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 Z1586 96),Z7085,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u121 Z2931 121),Z4220⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z6158,(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u40 (R u39 Z1986 39) 40),(R (R Z7479 u46 46) u80 80),(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,Z3158,(R (R Z4500 u38 38) u56 56)⟩,⟨⟨Z1090,Z6402,Z1090,Z1090⟩,⟨(R u48 Z2407 48),(R (R Z7765 u46 46) u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3501,(R Z5096 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5408 u56 56),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1387,(R Z6805 u64 64),Z1387,Z1387⟩,(R u117 Z2747 117),Z3868⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5795,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z7214 u64 64),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,(R u57 Z2951 57),Z4259⟩,⟨⟨(R Z915 u86 86),Z6224,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z7518 u46 46) u92 92),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,Z3237,(R Z4636 u56 56)⟩,⟨⟨Z1158,(R Z6478 u46 46),Z1158,Z1158⟩,(R u57 (R u53 Z2512 53) 57),Z3568,(R Z5159 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5210 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1231 u86 86),Z6550,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2613,Z3683⟩,⟨⟨(R u79 Z321 79),Z5482,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1498,(R Z6970 u64 64),Z1498,Z1498⟩,(R u53 Z2821 53),(R Z4125 u86 86)⟩,⟨⟨(R u78 Z684 78),(R Z5871 u56 56),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1805,(R Z7288 u46 46),Z1805,Z1805⟩,(R u124 (R u121 Z3027 121) 124),Z4361⟩,⟨⟨(R u4 Z978 4),(R Z6310 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2241,(R Z7604 u64 64),Z2241,Z2241⟩,Z3351,(R Z4713 u56 56)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5299 u56 56),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1282,Z6610,Z1282,Z1282⟩,(R u124 Z2694 124),Z3758⟩,⟨⟨Z436,Z5554,Z436,Z436⟩,⟨Z1553,(R Z7068 u80 80),Z1553,Z1553⟩,(R Z2911 u104 104),(R (R Z4175 u56 56) u86 86)⟩,⟨⟨(R u79 Z744 79),Z6070,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u117 Z1905 117),(R (R Z7422 u64 64) u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u124 (R Z3102 u92 92) 124),Z4418⟩,⟨⟨(R u53 Z1027 53),Z6351,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2345,(R (R Z7701 u46 46) u92 92),Z2345,Z2345⟩,Z3427,(R Z5071 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5355 u38 38),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1341,(R (R Z6700 u46 46) u64 64),Z1341,Z1341⟩,(R u53 Z2732 53),Z3801⟩,⟨⟨Z546,(R Z5678 u38 38),Z546,Z546⟩,⟨(R u79 Z1591 79),Z7099,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u121 Z2935 121),(R Z4239 u56 56)⟩,⟨⟨Z833,(R Z6168 u64 64),Z833,Z833⟩,⟨(R u39 Z2003 39),(R (R (R Z7485 u46 46) u64 64) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R (R Z3182 u46 46) u64 64),(R Z4511 u38 38)⟩,⟨⟨Z1100,Z6414,Z1100,Z1100⟩,⟨(R u39 Z2415 39),(R Z7790 u64 64),(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3530,(R Z5101 u86 86)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5417,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1391 u92 92),(R Z6828 u64 64),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u117 Z2752 117),Z3876⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5809,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z7226 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2955 57),Z4293⟩,⟨⟨Z935,(R Z6236 u80 80),Z935,Z935⟩,⟨Z2198,(R Z7530 u64 64),Z2198,Z2198⟩,Z3261,Z4673⟩,⟨⟨Z1172,(R Z6493 u92 92),Z1172,Z1172⟩,(R u121 (R u117 Z2538 117) 121),Z3579,(R (R Z5168 u56 56) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5182 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1180,(R (R Z6518 u46 46) u92 92),Z1180,Z1180⟩,Z2576,Z3591⟩,⟨⟨(R u65 Z214 65),(R Z5445 u38 38),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1418 u60 60),(R Z6882 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u117 Z2780 117),Z3881⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5828 u56 56),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1712,(R (R Z7247 u64 64) u92 92),Z1712,Z1712⟩,(R u121 Z2977 121),Z4309⟩,⟨⟨Z956,Z6274,Z956,Z956⟩,⟨Z2219,(R Z7567 u92 92),Z2219,Z2219⟩,(R u124 Z3301 124),Z4686⟩⟩,⟨⟨⟨Z35,Z5226,Z35,Z35⟩,⟨(R u57 Z1245 57),Z6561,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2639,Z3713⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z5502,(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨Z1509,(R Z7018 u46 46),Z1509,Z1509⟩,(R u117 Z2843 117),(R Z4134 u86 86)⟩,⟨⟨(R u78 Z695 78),Z5978,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1817 u103 103),(R (R Z7306 u64 64) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z3038 121),(R Z4374 u38 38)⟩,⟨⟨(R u4 Z987 4),(R Z6330 u80 80),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7632 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3359,(R Z4718 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5312,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1305,(R Z6638 u46 46),Z1305,Z1305⟩,(R u124 Z2709 124),Z3780⟩,⟨⟨(R u78 Z478 78),Z5565,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z7075 u80 80),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,(R u57 Z2921 57),(R Z4188 u86 86)⟩,⟨⟨(R u79 Z749 79),Z6114,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1971 u104 104),(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4491 u38 38)⟩,⟨⟨(R u117 Z1065 117),Z6366,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u78 Z2394 78),(R (R Z7728 u46 46) u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3469,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5382,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1349,Z6761,Z1349,Z1349⟩,(R u117 Z2739 117),Z3833⟩,⟨⟨(R u4 Z560 4),(R (R Z5698 u38 38) u56 56),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u79 Z1598 79),Z7155,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u121 Z2940 121),Z4249⟩,⟨⟨Z869,(R Z6190 u92 92),Z869,Z869⟩,⟨(R u121 Z2121 121),Z7493,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3208,(R Z4608 u56 56)⟩,⟨⟨Z1134,Z6442,Z1134,Z1134⟩,⟨(R u79 Z2446 79),Z7824,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3540,(R (R Z5111 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5189 u56 56) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1203 u8 8) u32 32),(R (R Z6532 u64 64) u92 92),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,Z2602,Z3596⟩,⟨⟨(R (R (R Z250 u8 8) u14 14) u38 38),(R (R Z5450 u38 38) u56 56),(R (R (R Z250 u8 8) u14 14) u38 38),(R (R (R Z250 u8 8) u14 14) u38 38)⟩,⟨Z1450,(R Z6939 u80 80),Z1450,Z1450⟩,(R u117 Z2785 117),Z3885⟩,⟨⟨(R u78 Z633 78),Z5856,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1761,Z7262,Z1761,Z1761⟩,(R u57 Z3010 57),(R Z4322 u38 38)⟩,⟨⟨Z966,(R Z6292 u64 64),Z966,Z966⟩,⟨Z2225,(R Z7586 u92 92),Z2225,Z2225⟩,Z3317,(R Z4694 u56 56)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5233,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),(R Z6568 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2661,Z3733⟩,⟨⟨(R u1 Z398 1),(R Z5523 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1530 96),(R Z7031 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2892,(R Z4160 u86 86)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z6014 u46 46),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u68 Z1859 68),(R Z7361 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u124 Z3084 124),Z4402⟩,⟨⟨(R u68 Z1002 68),(R Z6338 u80 80),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2318 u46 46),(R Z7659 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385,Z4730⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u36 36),Z5325,(R (R (R u4 Z158 4) u8 8) u36 36),(R (R (R u4 Z158 4) u8 8) u36 36)⟩,⟨Z1331,(R Z6674 u46 46),Z1331,Z1331⟩,(R u53 Z2722 53),Z3787⟩,⟨⟨(R Z515 u15 15),Z5579,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1583 96),(R Z7080 u80 80),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u57 Z2928 57),Z4198⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z6130,(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1976 u104 104),(R (R Z7464 u46 46) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4496 u38 38)⟩,⟨⟨Z1084,(R Z6386 u46 46),Z1084,Z1084⟩,⟨(R u48 (R u39 Z2403 39) 48),(R Z7740 u64 64),(R u48 (R u39 Z2403 39) 48),(R u48 (R u39 Z2403 39) 48)⟩,Z3477,(R (R Z5090 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5395,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1367,(R Z6788 u80 80),Z1367,Z1367⟩,(R u117 Z2743 117),Z3854⟩,⟨⟨(R u68 Z574 68),(R Z5707 u38 38),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1647 96),(R Z7199 u80 80),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u121 Z2944 121),Z4254⟩,⟨⟨(R Z911 u86 86),Z6206,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u42 Z2145 42),Z7510,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R Z3233 u64 64),Z4629⟩,⟨⟨Z1146,Z6453,Z1146,Z1146⟩,⟨(R u48 (R u40 Z2463 40) 48),(R (R Z7845 u46 46) u64 64),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3550,(R (R (R Z5134 u38 38) u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1217 96),Z6538,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2608,Z3633⟩,⟨⟨Z281,Z5476,Z281,Z281⟩,⟨Z1495,Z6946,Z1495,Z1495⟩,(R u53 (R u39 Z2818 39) 53),Z3967⟩,⟨⟨(R u79 Z640 79),(R Z5864 u56 56),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u39 Z1782 39),(R Z7277 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u57 Z3014 57),(R Z4354 u56 56)⟩,⟨⟨Z970,(R (R Z6306 u80 80) u92 92),Z970,Z970⟩,⟨Z2238,(R Z7596 u64 64),Z2238,Z2238⟩,Z3335,Z4704⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5257 u38 38),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1277 121),Z6594,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2691 u36 36) u56 56) u60 60),Z3739⟩,⟨⟨(R u65 Z424 65),(R (R Z5528 u38 38) u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1539 96),(R Z7038 u80 80),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R Z2908 u104 104),(R Z4170 u86 86)⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z6050,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R (R Z7410 u64 64) u80 80),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,(R u124 Z3095 124),Z4413⟩,⟨⟨(R u68 Z1015 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2325,(R (R Z7684 u46 46) u64 64),Z2325,Z2325⟩,Z3422,(R Z5059 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5336 u56 56),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1338 u92 92),(R Z6692 u46 46),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u53 Z2728 53),Z3795⟩,⟨⟨(R u79 Z532 79),Z5586,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z7087,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,(R u121 Z2932 121),Z4224⟩,⟨⟨(R u79 Z757 79),Z6160,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u39 Z1988 39),(R Z7480 u80 80),(R u39 Z1988 39),(R u39 Z1988 39)⟩,(R (R Z3179 u46 46) u64 64),(R Z4506 u38 38)⟩,⟨⟨Z1093,(R Z6406 u92 92),Z1093,Z1093⟩,⟨(R u48 (R u39 Z2409 39) 48),(R Z7767 u64 64),(R u48 (R u39 Z2409 39) 48),(R u48 (R u39 Z2409 39) 48)⟩,Z3503,(R Z5097 u86 86)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5411,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1388 u92 92),Z6808,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u117 Z2748 117),Z3873⟩,⟨⟨Z599,(R Z5803 u56 56),Z599,Z599⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),Z7220,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩,(R u57 (R u42 Z2952 42) 57),(R Z4266 u38 38)⟩,⟨⟨(R Z916 u86 86),Z6226,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z7520 u92 92),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,Z3258,Z4644⟩,⟨⟨Z1160,Z6486,Z1160,Z1160⟩,(R u57 (R u53 Z2518 53) 57),Z3569,(R (R Z5161 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5218 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R Z6553 u46 46),Z1235,Z1235⟩,Z2622,Z3684⟩,⟨⟨(R Z330 u103 103),(R Z5484 u56 56),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1499,(R Z6981 u64 64),Z1499,Z1499⟩,(R u53 (R u39 Z2822 39) 53),(R Z4126 u86 86)⟩,⟨⟨(R u78 Z685 78),Z5903,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1813 u103 103),(R (R Z7289 u46 46) u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u124 (R u121 Z3028 121) 124),Z4362⟩,⟨⟨(R u4 Z980 4),(R Z6314 u80 80),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2242,Z7615,Z2242,Z2242⟩,Z3352,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5301,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1288,(R Z6614 u46 46),Z1288,Z1288⟩,(R u124 Z2697 124),Z3759⟩,⟨⟨Z440,(R Z5555 u56 56),Z440,Z440⟩,⟨Z1564,(R Z7069 u80 80),Z1564,Z1564⟩,(R u57 Z2914 57),(R Z4181 u86 86)⟩,⟨⟨(R u79 Z745 79),Z6074,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u117 Z1907 117),(R Z7431 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u124 (R Z3103 u92 92) 124),(R Z4478 u38 38)⟩,⟨⟨(R u53 Z1032 53),Z6354,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2346,(R (R Z7704 u64 64) u92 92),Z2346,Z2346⟩,Z3428,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5357 u38 38),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1343,Z6704,Z1343,Z1343⟩,(R u53 Z2735 53),Z3803⟩,⟨⟨(R u4 Z548 4),(R Z5679 u38 38),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u79 Z1593 79),Z7105,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u121 Z2936 121),(R Z4240 u56 56)⟩,⟨⟨(R u65 Z840 65),(R Z6174 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,(R (R Z7487 u64 64) u80 80),Z2083,Z2083⟩,(R Z3183 u46 46),(R Z4512 u38 38)⟩,⟨⟨Z1101,Z6418,Z1101,Z1101⟩,⟨(R u39 Z2418 39),(R Z7792 u46 46),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3531,(R (R Z5103 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5419 u38 38),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1392 u92 92),(R (R Z6838 u64 64) u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2753,Z3877⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5812 u56 56),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z7235,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 (R u42 Z2956 42) 57),Z4294⟩,⟨⟨Z938,Z6242,Z938,Z938⟩,⟨Z2207,(R Z7538 u64 64),Z2207,Z2207⟩,Z3263,Z4674⟩,⟨⟨Z1174,(R Z6494 u92 92),Z1174,Z1174⟩,(R u121 (R u117 Z2544 117) 121),Z3583,(R Z5170 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5183 u56 56) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1181,(R Z6524 u92 92),Z1181,Z1181⟩,Z2582,Z3593⟩,⟨⟨Z225,(R Z5446 u38 38),Z225,Z225⟩,⟨(R (R Z1419 u32 32) u60 60),Z6898,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u117 Z2781 117),Z3882⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5833 u56 56),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u42 Z1720 42),Z7254,(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R u121 Z2979 121),Z4310⟩,⟨⟨Z958,Z6284,Z958,Z958⟩,⟨Z2220,Z7576,Z2220,Z2220⟩,(R u124 (R u96 Z3303 96) 124),Z4688⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5227,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),Z6562,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2649,Z3715⟩,⟨⟨Z387,(R Z5504 u56 56),Z387,Z387⟩,⟨Z1518,(R Z7021 u64 64),Z1518,Z1518⟩,(R u117 Z2845 117),(R (R Z4142 u38 38) u86 86)⟩,⟨⟨(R u78 Z696 78),Z5989,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1848 68),(R Z7331 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z3039 121),Z4392⟩,⟨⟨(R u4 Z989 4),(R Z6332 u80 80),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2295,(R Z7641 u92 92),Z2295,Z2295⟩,Z3373,(R Z4719 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5313,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1310,Z6644,Z1310,Z1310⟩,(R u124 Z2710 124),Z3783⟩,⟨⟨(R Z490 u106 106),(R Z5573 u56 56),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1580 96),(R Z7077 u80 80),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z2922 57),Z4190⟩,⟨⟨(R u79 Z750 79),Z6118,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1972 u104 104),(R Z7450 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4492 u38 38)⟩,⟨⟨(R u117 Z1067 117),Z6370,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R (R Z7729 u46 46) u64 64) u92 92),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3470,(R (R Z5084 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5386 u56 56),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1358,(R Z6763 u64 64),Z1358,Z1358⟩,(R u117 Z2740 117),Z3835⟩,⟨⟨(R u4 Z563 4),(R Z5701 u38 38),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1634 96),(R Z7171 u64 64),(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u121 Z2941 121),Z4250⟩,⟨⟨Z882,Z6193,Z882,Z882⟩,⟨(R u121 Z2126 121),Z7494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3209,Z4616⟩,⟨⟨Z1135,(R Z6446 u64 64),Z1135,Z1135⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z7827 u46 46),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3546,(R Z5114 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5192 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1207 u8 8) u32 32) u56 56),Z6533,(R (R (R Z1207 u8 8) u32 32) u56 56),(R (R (R Z1207 u8 8) u32 32) u56 56)⟩,Z2605,Z3606⟩,⟨⟨(R (R (R Z254 u8 8) u14 14) u38 38),(R Z5452 u38 38),(R (R (R Z254 u8 8) u14 14) u38 38),(R (R (R Z254 u8 8) u14 14) u38 38)⟩,⟨Z1469,(R Z6941 u80 80),Z1469,Z1469⟩,(R u117 Z2787 117),Z3886⟩,⟨⟨(R u78 Z635 78),(R Z5858 u56 56),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1762 u106 106),(R Z7264 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z3011 57),Z4340⟩,⟨⟨Z967,(R Z6294 u80 80),Z967,Z967⟩,⟨Z2233,(R (R Z7587 u64 64) u92 92),Z2233,Z2233⟩,Z3319,(R Z4695 u56 56)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5234,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),Z6570,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2663,Z3735⟩,⟨⟨(R u1 Z401 1),(R Z5524 u38 38),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u78 Z1532 78),(R (R Z7033 u46 46) u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2898,(R Z4166 u86 86)⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z6020,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u68 Z1860 68),(R Z7402 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u124 Z3086 124),(R Z4406 u56 56)⟩,⟨⟨(R u68 Z1006 68),(R Z6340 u80 80),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2320 u46 46),(R Z7666 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3413,Z4732⟩⟩,⟨⟨⟨(R u68 Z159 68),Z5326,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1335 u92 92),Z6678,(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u53 Z2724 53),Z3789⟩,⟨⟨(R Z518 u15 15),Z5580,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1584 96),(R (R Z7081 u64 64) u80 80),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u57 Z2929 57),Z4200⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z6138,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u40 (R u39 Z1982 39) 40),(R Z7471 u80 80),(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z4498 u38 38) u56 56)⟩,⟨⟨Z1087,Z6394,Z1087,Z1087⟩,⟨(R u48 Z2404 48),(R Z7747 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3489,(R Z5093 u86 86)⟩⟩,⟨⟨⟨Z175,Z5406,Z175,Z175⟩,⟨Z1379,(R Z6790 u80 80),Z1379,Z1379⟩,(R u117 Z2744 117),Z3861⟩,⟨⟨(R u68 Z581 68),Z5790,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z7201 u64 64) u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,(R u121 Z2945 121),Z4257⟩,⟨⟨(R Z913 u86 86),(R Z6218 u46 46),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u42 Z2151 42),(R Z7511 u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z3234 u64 64),Z4632⟩,⟨⟨Z1151,Z6454,Z1151,Z1151⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z7847 u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3563,(R (R Z5136 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1226 96),Z6541,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2610,Z3645⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R Z5477 u56 56),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1496,(R Z6958 u64 64),Z1496,Z1496⟩,(R u53 Z2819 53),(R Z4122 u86 86)⟩,⟨⟨(R u79 Z641 79),(R Z5865 u56 56),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1789 u36 36),(R Z7286 u64 64),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z3015 57),(R Z4355 u56 56)⟩,⟨⟨(R u4 Z973 4),(R (R Z6308 u80 80) u92 92),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2239,Z7597,Z2239,Z2239⟩,Z3337,Z4706⟩⟩,⟨⟨⟨Z88,(R Z5281 u56 56),Z88,Z88⟩,⟨(R u121 Z1279 121),(R Z6598 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2692 u36 36) u56 56) u60 60),Z3741⟩,⟨⟨(R u65 Z427 65),(R Z5530 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z7042 u92 92),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,(R Z2909 u104 104),(R Z4171 u86 86)⟩,⟨⟨(R u79 Z742 79),Z6061,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1891 53),(R Z7414 u80 80),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u124 (R Z3100 u92 92) 124),Z4414⟩,⟨⟨(R Z1018 u92 92),(R (R Z6348 u64 64) u80 80),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2342,(R Z7686 u64 64),Z2342,Z2342⟩,Z3424,(R Z5067 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5339,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1339,(R Z6694 u46 46),Z1339,Z1339⟩,(R u53 Z2729 53),Z3799⟩,⟨⟨(R u79 Z538 79),(R Z5672 u38 38),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u96 Z1588 96),(R Z7094 u64 64),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u121 Z2933 121),Z4230⟩,⟨⟨(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),Z6162,(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z779 u8 8) u14 14) u15 15) u32 32)⟩,⟨(R u39 Z1990 39),(R (R Z7482 u64 64) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z3180 u64 64),(R Z4509 u38 38)⟩,⟨⟨Z1097,Z6409,Z1097,Z1097⟩,⟨(R u39 Z2412 39),(R Z7768 u64 64),(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3505,(R (R Z5098 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5413 u56 56),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1389 u92 92),Z6809,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u117 Z2749 117),Z3874⟩,⟨⟨Z618,Z5806,Z618,Z618⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z7223 u46 46),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩,(R u57 Z2953 57),(R Z4268 u38 38)⟩,⟨⟨Z917,(R Z6232 u64 64),Z917,Z917⟩,⟨Z2189,(R (R Z7521 u64 64) u92 92),Z2189,Z2189⟩,Z3259,Z4646⟩,⟨⟨Z1161,(R Z6489 u64 64),Z1161,Z1161⟩,(R u57 (R u53 Z2524 53) 57),Z3570,(R Z5164 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R Z6554 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2623,Z3707⟩,⟨⟨(R u68 Z361 68),(R Z5495 u56 56),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1500,(R (R Z6991 u64 64) u92 92),Z1500,Z1500⟩,(R u117 Z2833 117),(R Z4127 u86 86)⟩,⟨⟨(R u78 Z686 78),Z5914,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1814 u103 103),Z7290,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u124 (R u121 Z3029 121) 124),Z4364⟩,⟨⟨(R u4 Z982 4),(R Z6318 u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z7617 u64 64),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,Z3353,(R Z4715 u56 56)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5302,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1299,Z6618,Z1299,Z1299⟩,(R u124 Z2700 124),Z3763⟩,⟨⟨(R u42 Z456 42),Z5561,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1566,(R (R Z7071 u80 80) u92 92),Z1566,Z1566⟩,(R u57 Z2916 57),(R Z4182 u86 86)⟩,⟨⟨(R u79 Z746 79),Z6094,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u117 Z1914 117),(R (R Z7433 u64 64) u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u124 (R Z3104 u92 92) 124),(R Z4482 u38 38)⟩,⟨⟨(R u53 Z1038 53),(R Z6358 u92 92),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2347,(R Z7715 u92 92),Z2347,Z2347⟩,Z3430,(R Z5073 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5359 u38 38) u56 56),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1346,(R Z6708 u64 64),Z1346,Z1346⟩,(R u53 Z2736 53),Z3806⟩,⟨⟨(R u4 Z551 4),(R (R Z5683 u38 38) u56 56),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u79 Z1595 79),(R Z7117 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u121 Z2937 121),Z4245⟩,⟨⟨(R u65 Z845 65),(R Z6176 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7488 u64 64) u80 80),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3205,Z4590⟩,⟨⟨Z1102,Z6422,Z1102,Z1102⟩,⟨Z2439,(R Z7795 u64 64),Z2439,Z2439⟩,Z3534,(R Z5107 u86 86)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5427 u56 56),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1393,(R Z6847 u64 64),Z1393,Z1393⟩,(R u53 Z2758 53),Z3878⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5813 u56 56),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z7237 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4298 u56 56)⟩,⟨⟨Z941,Z6253,Z941,Z941⟩,⟨Z2210,(R Z7562 u46 46),Z2210,Z2210⟩,(R u124 Z3295 124),(R Z4678 u56 56)⟩,⟨⟨Z1176,(R Z6498 u92 92),Z1176,Z1176⟩,(R u121 (R u117 Z2550 117) 121),Z3585,(R Z5178 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19193 ok19193)
