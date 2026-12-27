import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36883 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 17046683692) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 16845488142) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 138547525812268) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 8043618185729653817398) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 15235153968) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 855787293628661786) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 981896878013235276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530070) (lf 9371954898024021098554) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1567305453124927564) (lf 6493974566855176880140) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 140203773386943) (lf 8117414159328276348964) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832378005) (lf 1135026961925505114) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 138553498501216) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 87970459942926) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309881) (lf 882808886426894396) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 100067638165556) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 1022435872735952918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 999889287296352278) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887652990688889487364) (lf 1026919680013271092) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 16845865020) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 6789140497428692369440) (lf 16980549861) (lf 16980549861))) (node (node (lf 963853893275631750) (lf 1026933973664432206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 833265998702641304) (lf 119860458373196) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025162959) (lf 828739302619283468) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 122058542727206) (lf 3293449) (lf 3293449))) (node (node (lf 1812127759) (lf 1144039658738401380) (lf 1812127759) (lf 1812127759)) (node (lf 918844288368394372) (lf 9298239994716249522262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 891790796914212878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 33538124898317) (lf 8043699249423435006004) (lf 33538124898317) (lf 33538124898317)) (node (lf 12322920481182758551566) (lf 1022413883174158368) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958119) (lf 990896381693231126) (lf 1958119) (lf 1958119))) (node (node (lf 927820697673220230) (lf 963870384741597238) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995749) (lf 112162668904506) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549291054346862616) (lf 124809065988176) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 134155989614776) (lf 103364830920736) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 8486529206778466173004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555735073) (lf 999920072951300108) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326229) (lf 12752126000) (lf 3326229) (lf 3326229))) (node (node (lf 2886000675) (lf 12214255660) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 1022395190134030348) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388489) (lf 6051252713483388846100) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342673) (lf 108864805060676) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187975) (lf 102263507337260) (lf 1187975) (lf 1187975)) (node (lf 16040583345) (lf 8855401024664405458996) (lf 16040583345) (lf 16040583345)) (node (lf 62127843434569) (lf 124805576261668) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990128) (lf 14899396630) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 12483338298) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 131953878499386) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 2056414) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347516) (lf 122056528756768) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 17046683653) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 9372026966613175435342) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 6493947546356924235790) (lf 843875) (lf 843875)) (node (lf 3326247) (lf 12752191544) (lf 3326247) (lf 3326247))) (node (node (lf 125906229469349) (lf 1008918473160097836) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 15234859020) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 104463537405972) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 1044953867785797712) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1135026961187029036) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1022424877485293588) (lf 13893197963) (lf 13893197963)) (node (lf 7584194637) (lf 6493974572352735019030) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 819754097288069172) (lf 1812062219) (lf 1812062219)) (node (lf 16174686353) (lf 9371783759039157452854) (lf 16174686353) (lf 16174686353)) (node (lf 14698569875) (lf 124807321944120) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 122058542628890) (lf 2056371) (lf 2056371))) (node (node (lf 1243022086067363844) (lf 1026932874287022156) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1515577) (lf 8855473085556978401338) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 8117288045344570212364) (lf 15101305051) (lf 15101305051)) (node (lf 1148555359906676926) (lf 12752027684) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12684796045) (lf 1035951068658057312) (lf 12684796045) (lf 12684796045)) (node (lf 14161584323) (lf 139653278580836) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 107764756545596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 7527109350565335220276) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629957) (lf 15234940950) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 6789194535126662774806) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 1135006071204577332) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 16846143678) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 6936723457217891975200) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 1135020364855738446) (lf 1253401) (lf 1253401)) (node (lf 11585104750433446215706) (lf 131955086458956) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140202699612375) (lf 8117414146134136815628) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301))) (node (node (lf 157231907782670) (lf 1144052852743716988) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026932878649892996) (lf 9372081016405773746266) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 9530114062) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 118760007204944) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 113261777895476) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439694991) (lf 1022425977802244128) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 8117450180428713984022) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 1008906381015384118) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 9371864826031473524794) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 1859664) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 990896382364319776) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 119860592590926) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323032608) (lf 855765302590472206) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277079) (lf 1044931877553176624) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 12482723884) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 1022405085738827788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145129) (lf 8117288049742616723476) (lf 16175145129) (lf 16175145129)) (node (lf 3490135) (lf 13153992772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187973) (lf 360453) (lf 1187973) (lf 1187973)) (node (lf 12819161231) (lf 9298167918430513791028) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192781) (lf 16845668388) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 6936696432321592819738) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 1008908580038639674) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8265105217603160948794) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 639588118269378572) (lf 122610245066907) (lf 122610245066907)) (node (lf 139104127525053) (lf 999920074293477408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805797013) (lf 981902375437156438) (lf 10805797013) (lf 10805797013)) (node (lf 17114325179) (lf 131955757547606) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 7305604285601620901902) (lf 1859747) (lf 1859747)) (node (lf 3506477) (lf 108863999754296) (lf 3506477) (lf 3506477))) (node (node (lf 1026919682161262724) (lf 1144026463994478636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270277) (lf 1022401787338113038) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 108861583835156) (lf 2056429) (lf 2056429)) (node (lf 3375457) (lf 1818704) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144037459110920236) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 16845537300) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 7231844335302459260950) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 927840488345157684) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 9298077847537477845046) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 124807321976892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126034062429536434) (lf 108861986488346) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1237015) (lf 1135019265344110668) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 9372080998813587701818) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218701) (lf 90169349013516) (lf 139103322218701) (lf 139103322218701)) (node (lf 3416479) (lf 6789194543922755797030) (lf 3416479) (lf 3416479))) (node (node (lf 846764701211852940) (lf 1144037459580928096) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8338874188302428700867) (lf 138554572243056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 999902480899211278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 1044938474622943292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 3020251171) (lf 8043618184630142189620) (lf 3020251171) (lf 3020251171)) (node (lf 990904631520952460) (lf 1022413882771505178) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927759) (lf 828744800177422358) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 1144013270459334708) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 8265123229802647207990) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917878962077846) (lf 124807723745348) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986667575) (lf 96767761055776) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 14362402902) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 8855401037858544992332) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973774) (lf 990896381022142476) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162383) (lf 8560118009296671146032) (lf 3162383) (lf 3162383))) (node (node (lf 270353) (lf 927840484519739436) (lf 270353) (lf 270353)) (node (lf 98530627489893313900199942) (lf 9372026976508780085344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 120955809267726) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 122060287754328) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335879) (lf 98965106622469) (lf 335879) (lf 335879)) (node (lf 90673421238057828838834188) (lf 9298086853637220974644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 999912930287337614) (lf 1044959918857977888) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312605488510795824) (lf 108861718052886) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 1035927978913873974) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 8412643141396086767674) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 15235481688) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 8117450185926272122912) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 16107044869) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860077) (lf 139651802185806) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025179297) (lf 6936651389728249266190) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522847) (lf 14899609648) (lf 3522847) (lf 3522847))) (node (node (lf 55528357437477) (lf 1026922976333217836) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 1007725) (lf 792714903646765076) (lf 1007725) (lf 1007725)) (node (lf 3277145) (lf 120959433146436) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 117656670355500) (lf 1253521) (lf 1253521)) (node (lf 1071953479747289230) (lf 9371972909123995729972) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 1044959919260631078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 8117288053041151606810) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 9371909862027747311674) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029609626) (lf 7231790286609372577804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548160517701820) (lf 8560036937906308562980) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10403094669) (lf 1135024762163740679) (lf 10403094669) (lf 10403094669)) (node (lf 4094107681) (lf 125358956118106) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 6051252710184853962766) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326257) (lf 118759604551736) (lf 3326257) (lf 3326257))) (node (node (lf 10847144912192706764806) (lf 1135020364117164076) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 120956211920916) (lf 2056431) (lf 2056431)) (node (lf 3514795) (lf 127557845188696) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1144040757645852716) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 1022420479572934678) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175177957) (lf 999887088273063958) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476885643) (lf 12080701492) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 9298086854736732602422) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1022435875286089788) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 999920073890824218) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838921751) (lf 963883579015348302) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 8412643151291691417676) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232520908) (lf 792710505600253964) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178761) (lf 101166210285606) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853150860) (lf 1135032458745249797) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11953940559313576148996) (lf 9298167937122211463254) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071984270166999206) (lf 12751847438) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506497) (lf 999920076172525628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 9297996781644673400884) (lf 1532075) (lf 1532075)) (node (lf 1062970472097415308) (lf 1022438072027676698) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 855787293360226326) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 927841587856785462) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 9371954895824997842998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792317210438467608) (lf 1022438074980466758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 101165807632416) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825475609) (lf 14630838362) (lf 3825475609) (lf 3825475609)) (node (lf 105015911211163) (lf 8486511192379956658252) (lf 105015911211163) (lf 105015911211163)) (node (lf 1144036915530088654) (lf 108861046964236) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195157) (lf 103365904662576) (lf 3195157) (lf 3195157))) (node (node (lf 15100813457) (lf 1135006070465789996) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 9372026978707803340900) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 5903633724897170210836) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490127) (lf 1818814) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598041) (lf 98965106622508) (lf 598041) (lf 598041)) (node (lf 12819243175) (lf 125356405981236) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092016033906830) (lf 1022418281489170468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 118757322850326) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 918836587625283642) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 119859250413626) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388745191309338) (lf 14764761180) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727329366109) (lf 8117459193125526880288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 16912449541) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 9371954909019137376334) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095008) (lf 675618014800035854) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260709) (lf 103366441533496) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 927853678659469356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 124803965648908) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 7969840197942238478356) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 999920076843614278) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1646745) (lf 119855827861548) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 9372026952319524274228) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 124807321878576) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 91269800181786) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 13690830853) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 9298140900131284402234) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332555817037) (lf 675616915288408076) (lf 53332555817037) (lf 53332555817037)) (node (lf 1720444884832141422) (lf 101166076067876) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14832328845) (lf 1008926172358901850) (lf 14832328845) (lf 14832328845)) (node (lf 175925887434800) (lf 139652607492186) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307766132933) (lf 7231844330904412749838) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 104466221760572) (lf 3359031) (lf 3359031))) (node (node (lf 127005875314855) (lf 15301640236) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107521091) (lf 124804099866638) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 6936669408524805292054) (lf 1859755) (lf 1859755)) (lf 3457381))))) (node (node (node (node (node (lf 90119) (lf 3506535) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 1008923970718318636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 1022407285298987028) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 999883789738131478) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 139646903238700) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 8264979114614571089974) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 11812167728) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 999902481704517658) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1008918475777507404) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 8855464078357723643962) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1567320846489067596) (lf 6789122472035066576908) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 140204511707358) (lf 103365099356196) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12684894349) (lf 1144034161046044762) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 90169483231246) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326265) (lf 8117450201319434911804) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 8043600170231632674868) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 1022438071759241238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484301) (lf 6789149499130388987926) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797105876965343236) (lf 1026919680147488820) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 15235268688) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 6936714450018637217824) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026202252887867526) (lf 1026933973798649934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 123158993305676) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 8117396131735627300876) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 12752044070) (lf 3326217) (lf 3326217))) (node (node (lf 157232310468630) (lf 1135033558995271782) (lf 157232310468630) (lf 157232310468630)) (node (lf 8412634141899923931268) (lf 9372026971011221946454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 108861181181966) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 990899682912469060) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 8265060178308352278580) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920480632667160590) (lf 1022420480244023328) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 122058542596118) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 103915996995733) (lf 8265060181606887161914) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 124809334456400) (lf 123709622509769) (lf 123709622509769)) (node (lf 15571026104) (lf 891817190561988640) (lf 15571026104) (lf 15571026104))) (node (node (lf 12416393367) (lf 15301640197) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 8855464088253328293964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 120955675049996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 882802289357127728) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 1080963973643681836) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1022398488668962828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 6789122476433113088020) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 972885277557784644) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253511) (lf 102263641554988) (lf 1253511) (lf 1253511)) (node (lf 16040468623) (lf 9298122882434240004148) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192783) (lf 1022438072698765348) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957360) (lf 127553416003606) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 11437512781245968695334) (lf 138550948364346) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610379350171) (lf 15571116136) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675216444) (lf 1044923081460154400) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 17046741118) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198964) (lf 119861129461846) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 6936669404126758780942) (lf 1876195) (lf 1876195)) (node (lf 3375405) (lf 882806687403638840) (lf 3375405) (lf 3375405))) (node (node (lf 810740302977712260) (lf 1035940071326973996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 16845471756) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 122058542579732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244381) (lf 14496235600) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1035951066443415596) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1022438071625023508) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 6789122477532624715798) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 837768495663366196) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 112162400469046) (lf 131953274978448) (lf 131953274978448)) (node (lf 981902380672499858) (lf 1022438074040942648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 12751945754) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 1035940073541779532) (lf 12147925139) (lf 12147925139)) (node (lf 3825655861) (lf 9298194943326812946490) (lf 3825655861) (lf 3825655861)) (node (lf 139103053766861) (lf 87970325725196) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 11006509092) (lf 3162371) (lf 3162371))) (node (node (lf 14832279693) (lf 1080987064931844192) (lf 14832279693) (lf 14832279693)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 828740402130911246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 108864268189756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 7600896326860307644468) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 16845553686) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 7305703369191469744150) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758472331) (lf 1144013269854748677) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286629) (lf 8265105215404137693238) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917878962176198) (lf 127558584090728) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800631) (lf 7305658338692754096160) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 138552156323916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612367) (lf 999902480764993548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260685) (lf 120957419880486) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 1144052852877934716) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8855464099248444571744) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 118756785979406) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 120959030493264) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 90671650296583557193433100) (lf 8265069185507607035956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 124805307826208) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 107762206408726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957263) (lf 1008906381149601846) (lf 5435957263) (lf 5435957263)) (node (lf 101716973625493) (lf 113262180548666) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272265) (lf 2056272) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 122058542678048) (lf 1007707) (lf 1007707))) (node (node (lf 14563877013) (lf 15435874309) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 123159127523406) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401054597152) (lf 81373390077966) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359007) (lf 11811815472) (lf 3359007) (lf 3359007))) (node (node (lf 12013887651) (lf 963872580610506796) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 1022407284762116108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 87970862596116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178841) (lf 8560262135479863541828) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 1089580) (lf 1253509) (lf 1253509)) (node (lf 16040583311) (lf 9371954894725486215220) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395921) (lf 1022420480646676518) (lf 53331750395921) (lf 53331750395921)) (node (lf 958547) (lf 855771900465643546) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 1026922978548154426) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 8412679170193105797178) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 78074720927756) (lf 122610245001371) (lf 122610245001371)) (node (lf 1139548161054703836) (lf 120957017227296) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805797005) (lf 1008923973201428566) (lf 10805797005) (lf 10805797005)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 693632413309550606) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 990893079265935416) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682362613892) (lf 13825065004) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012101) (lf 1022405085873045518) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 9932767252) (lf 1941707) (lf 1941707)) (node (lf 3408225) (lf 15570108496) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 1135032458745249836) (lf 7046766629) (lf 7046766629)) (node (lf 44535388921869) (lf 1022401787874983958) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 720658409120333846) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 12080021509) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 113261912113206) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 1022424880169648188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 990876586591518746) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 1144026464464650316) (lf 3691192343) (lf 3691192343)) (node (lf 11511025036863824265240) (lf 113263388508236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305037) (lf 6789194529629104635916) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8560081975002093977638) (lf 3514795) (lf 3514795))) (node (node (lf 990879889287708812) (lf 1144037459715145824) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 103363622961166) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 12617121852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 8264979113515059462196) (lf 3959791659) (lf 3959791659)) (node (lf 1062962225558880396) (lf 1022420479841370138) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735119) (lf 7969822184643240591382) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301739535) (lf 837769595174993974) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025198314593337380) (lf 9298140897932261146678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 1044959921273897028) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443580633) (lf 6936804522011184791584) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797333) (lf 14630469637) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648939) (lf 8265123241897275113548) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621479638) (lf 12751831052) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211535) (lf 101166881374256) (lf 3211535) (lf 3211535))) (node (node (lf 794657) (lf 12080021548) (lf 794657) (lf 794657)) (node (lf 98531217785703672605851654) (lf 9372081019704308629600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1044957168870948878) (lf 15638257893) (lf 15638257893)) (node (lf 3408207) (lf 14497071192) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204817) (lf 100064618266629) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 117659824472116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071970524325265550) (lf 15235022880) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488242360368) (lf 990874387568263190) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288604689) (lf 1080963975187660854) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 8855364999165921312826) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133398212635) (lf 16846094424) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056411) (lf 8560172043696106668064) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 16107217008) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 8855401038958056620110) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961569) (lf 855766402102116366) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 127555160834096) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 1080966172666970156) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022420478901846028) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 96766955749396) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 14899773508) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1384593) (lf 117656804573228) (lf 1384593) (lf 1384593)) (node (lf 1071961176731369614) (lf 9298194940028278063156) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 15235072038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 999887088541499418) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8265123232001670463546) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 81373255860236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9335178535360133824700) (lf 855780697229885476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684845205) (lf 1135024762902249558) (lf 12684845205) (lf 12684845205)) (node (lf 4094042145) (lf 126458467762266) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 120958627840056) (lf 3375413) (lf 3375413))) (node (node (lf 10847144912192639614982) (lf 14362001452) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 1022420479036063758) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 14899380244) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 14899970140) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1144046255204073516) (lf 11342766245) (lf 11342766245)) (node (lf 59929625468997) (lf 124807321665558) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980517101) (lf 8560009908611962896406) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624369291) (lf 963869285364187188) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 1022438074309378108) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 120956614574106) (lf 2072821) (lf 2072821))) (node (node (lf 84023517546404981246148614) (lf 981897977524863054) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 9298086866831360507980) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195735) (lf 96766418878476) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 7969840207837843128358) (lf 3211529) (lf 3211529))) (node (node (lf 2214813719) (lf 1135032458745249799) (lf 2214813719) (lf 2214813719)) (node (lf 11953940561512800755716) (lf 9371954913417183887446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1044962122311188646) (lf 882783597659455502) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3522881) (lf 8560280145480326545468) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 9371783757939645825076) (lf 1400971) (lf 1400971)) (node (lf 1695823) (lf 15234973722) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 8117414151631694954518) (lf 1974511) (lf 1974511))) (node (node (lf 113809185431691) (lf 12214255621) (lf 113809185431691) (lf 113809185431691)) (node (lf 103916265447603) (lf 9298194941127789690934) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549291054346977304) (lf 124809469542470) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16376463576) (lf 855787294031314976) (lf 16376463576) (lf 16376463576))) (node (node (lf 5972959257) (lf 15033171973) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 8855446073854818779212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 122055186579468) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 104465416454192) (lf 3227925) (lf 3227925))) (node (node (lf 123156108083344) (lf 1144013269854748716) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023060679) (lf 9372081021903331885156) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 6789077440436839301140) (lf 15638257865) (lf 15638257865)) (node (lf 3211601) (lf 15570813032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598057) (lf 100064484048940) (lf 598057) (lf 598057)) (node (lf 11879637135) (lf 131953475846196) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412365) (lf 1022420480512458788) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990184) (lf 999920073622388758) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805715087) (lf 927843786745823290) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 123157785346106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584816600607743361050) (lf 15235514460) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 68727329235005) (lf 999907979665391648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 16912523388) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 8855464089352839921742) (lf 12685107381) (lf 12685107381)) (node (lf 123709958062240) (lf 8117243010447808053262) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309861) (lf 104465953325112) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414894044026257412) (lf 13690830892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 1022435872064864268) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 8117414150532183326740) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 120959567364166) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646761) (lf 123154228576300) (lf 1646761) (lf 1646761)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 124806381568048) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 96767358402586) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 13691297868) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 8412724206189379584058) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 8117243009348296425484) (lf 68725987057755) (lf 68725987057755)) (node (lf 210015244730486) (lf 855787294299750436) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 14832607387) (lf 1026940570734198874) (lf 14832607387) (lf 14832607387)) (node (lf 175925887434784) (lf 125359358771296) (lf 175925887434784) (lf 175925887434784)) (node (lf 130307766132901) (lf 720654011073822734) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 990896384243367996) (lf 3408183) (lf 3408183))) (node (node (lf 12282290339) (lf 15435874348) (lf 12282290339) (lf 12282290339)) (node (lf 6107521035) (lf 1022438071222370318) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 855768601662275606) (lf 2056395) (lf 2056395)) (lf 3359079))))) (node (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 1080981565829988396) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1022418280415428628) (lf 13893198019) (lf 13893198019)) (node (lf 7584194661) (lf 84672461881366) (lf 7584194661) (lf 7584194661))) (node (node (lf 2885787659) (lf 139647037456428) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 8855274924974350483510) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 103364428267546) (lf 2056419) (lf 2056419))) (node (node (lf 1243006692703223812) (lf 1026932874152804428) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855785096552431766) (lf 9298185936127558189114) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709890977997) (lf 6936696424625011425292) (lf 123709890977997) (lf 123709890977997)) (node (lf 140204511707326) (lf 882809991575666724) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14832377997) (lf 1026943869269082208) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 131956697071716) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 747675608838094862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 999906882032795708) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 8855256909476329340980) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849541) (lf 122055857823766) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399366860) (lf 7305658333195195957270) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9887797121270128132100) (lf 1035926879268028468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 124809335259228) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 90170691190816) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870386017198214) (lf 1035941173053407310) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104750433446281258) (lf 125358016593996) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140202833862863) (lf 101164465455116) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 108862791794726) (lf 3178765) (lf 3178765))) (node (node (lf 157232310468622) (lf 1144040758250029158) (lf 157232310468622) (lf 157232310468622)) (node (lf 1026930679425286276) (lf 9298167939321234718810) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 990869989521752078) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342661) (lf 13154893892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8412634130898297126964) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 124807321747488) (lf 122609439695047) (lf 122609439695047)) (node (lf 2089199) (lf 12751912982) (lf 2089199) (lf 2089199))) (node (node (lf 1140973581) (lf 981884783251111990) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 8855355991966666555450) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 15235530832) (lf 15101272279) (lf 15101272279)) (node (lf 2056315) (lf 104464342712352) (lf 2056315) (lf 2056315))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 9372026965513663807564) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 14899314700) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211543) (lf 107763951239216) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 918836583665713196) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022399588180606988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 6936696429023057936404) (lf 15638241449) (lf 15638241449)) (node (lf 3424599) (lf 122058944675908) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384583) (lf 112159246352428) (lf 1384583) (lf 1384583)) (node (lf 12819194023) (lf 9298140896832749518900) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 1044959919126413348) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506990739632) (lf 6051252716781923729434) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 792721505079378060) (lf 963872583764852794) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11437512781245968695318) (lf 139650460008506) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 121510733439131) (lf 5682236762817187397644) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050138345532) (lf 10738073632) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 120409073868939) (lf 17046683655) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 123159664394326) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 855768601125404686) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 8117450199120411656248) (lf 3440941) (lf 3440941))) (node (node (lf 1026913085091496068) (lf 1080976068271767596) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270279) (lf 1022398488803180558) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 12751896596) (lf 1958125) (lf 1958125)) (node (lf 3342685) (lf 122060555386960) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1080987063388209196) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1044959918052671508) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 6936696430122569564182) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 918833285130780679) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 8265060179407863906358) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 15235219512) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8117450182627737239578) (lf 1859763) (lf 1859763))) (node (node (lf 12147957909) (lf 1080976069681348684) (lf 12147957909) (lf 12147957909)) (node (lf 3825655849) (lf 9298239979323086733370) (lf 3825655849) (lf 3825655849)) (node (lf 14832853197) (lf 6936714439023520940044) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 120957285662756) (lf 3195139) (lf 3195139))) (node (node (lf 14832607381) (lf 1135030259721961479) (lf 14832607381) (lf 14832607381)) (node (lf 14161600707) (lf 138553901154406) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 101164599672846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 990895278289190972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 102266661453876) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 1022405086678351898) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 792716003158392854) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758505101) (lf 1144013270325116980) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286613) (lf 8486466144289054965814) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917878962176150) (lf 1859774) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986798679) (lf 91270202834976) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 14362386518) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 139651667968076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699579599) (lf 8560136003903971360780) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293453) (lf 14899527718) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 837768490630152236) (lf 270361) (lf 270361)) (node (lf 56630687899719) (lf 9371972933313251541088) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 999920073085517838) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 1556560) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 8412643138097551884340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606491791) (lf 1022435873407041568) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992464) (lf 8117459187627968741398) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 1026920779524898870) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025317) (lf 7896134307331279798330) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272217) (lf 1022438076188426328) (lf 15101272217) (lf 15101272217)) (node (lf 1007675) (lf 12751994912) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 15436128358) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 131955220676686) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212121) (lf 6124994650483552600078) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408159) (lf 118759067680816) (lf 3408159) (lf 3408159))) (node (node (lf 8338730055520019054755) (lf 981886979388424236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1022408384273760268) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 7231862348601457147924) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 118760409858116) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384581) (lf 360455) (lf 1384581) (lf 1384581)) (node (lf 855780697633505422) (lf 8486529193584326639668) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192777) (lf 1022425978204897318) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 7231844337501482516506) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 1026922978682372154) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8855401027962940342330) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 5903624713299868942348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703804) (lf 14899478560) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684894363) (lf 1026938371710943318) (lf 12684894363) (lf 12684894363)) (node (lf 139650796044470) (lf 139652339056726) (lf 139650796044470) (lf 139650796044470)) (node (lf 64328477483045) (lf 8117261024846317568014) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244337) (lf 1044936275599687736) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 1008919572671741996) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1022407284896333838) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 8117540251321749930004) (lf 1941675) (lf 1941675)) (node (lf 3473761) (lf 120960775323736) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 1144039658134208556) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 1022405086409916438) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 7969714098252183502870) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 12080685108) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 8486430115492035936310) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 1022425979681292348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 10335420442) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 1144026464598868044) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 7896134317226884448332) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 6936768482219049484300) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 96768163708966) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853200020) (lf 1035953267547095140) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11953832472922519257092) (lf 139654889193596) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 990896381156360206) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 8117540273311982485564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (node (lf 3020251147) (lf 8412553066105004310580) (lf 3020251147) (lf 3020251147)) (node (lf 1062970472097464460) (lf 124804905173018) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 8560117995003019984918) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 918834388602028086) (lf 5301723147) (lf 5301723147)) (node (lf 93091568025198314593337364) (lf 8412724203990356328502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 15235317828) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 828750297735561248) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410069) (lf 14630821978) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 9298140910026889052236) (lf 103916399648923) (lf 103916399648923)) (node (lf 1144037465621479630) (lf 999906878811570188) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244303) (lf 855787295105056816) (lf 3244303) (lf 3244303))) (node (node (lf 6509830169) (lf 1008905279020367916) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9298194966416557129828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 14899331086) (lf 16175145191) (lf 16175145191)) (node (lf 3440975) (lf 122060556189788) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335889) (lf 1105925) (lf 335889) (lf 335889)) (node (lf 12819243179) (lf 119858847760436) (lf 12819243179) (lf 12819243179)) (node (lf 1071978770998050958) (lf 16845635616) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577312604388730732592) (lf 122055857668118) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436088337) (lf 1144014369836744758) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 9298086856935755857978) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388745191374922) (lf 124809469722716) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2056379) (lf 107762877497376) (lf 2056379) (lf 2056379))) (node (node (lf 6107127827) (lf 16107044871) (lf 6107127827) (lf 6107127827)) (node (lf 8389107765) (lf 8412724217184495861838) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095064) (lf 7231799294908138962958) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 846777890384609336) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 124807321583628) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 828743700665794580) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 13288210502) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646737) (lf 119852807585797) (lf 1646737) (lf 1646737)) (node (lf 1071961176731336846) (lf 9371981916323250487348) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 16845684774) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 87971265249306) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1144016568994218042) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 8412697184591615311930) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 5903633720499123699724) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 96768029491236) (lf 2089087) (lf 2089087))) (node (node (lf 14832328853) (lf 1144031962157006934) (lf 14832328853) (lf 14832328853)) (node (lf 3825606689) (lf 131956025983066) (lf 3825606689) (lf 3825606689)) (node (lf 107598382910851810972958756) (lf 6936696425724523053070) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3424565) (lf 14899675192) (lf 3424565) (lf 3424565))) (node (node (lf 12282306727) (lf 14630469676) (lf 12282306727) (lf 12282306727)) (node (lf 6107537483) (lf 1022425976594284558) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 127553281785876) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 127558113624156) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1144052852273938476) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 1022425977131155478) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177933) (lf 87970996813846) (lf 16175177933) (lf 16175177933))) (node (node (lf 7453250302387237781643) (lf 981883683739484212) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1044959920737026108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 14899429402) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145171) (lf 1008919575289135182) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 9371873843126332932172) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195727) (lf 6936804511016068513804) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 8117414160427787976742) (lf 3227913) (lf 3227913))) (node (node (lf 2214813711) (lf 1144039658134208517) (lf 2214813711) (lf 2214813711)) (node (lf 125907840311491) (lf 8855464093750886432854) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 8117450176030667472910) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 120958896275516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 7600977391653600460852) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 16845586458) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 999902481436082198) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 12214902838) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 9298239977124063477814) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854838808) (lf 15235334214) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16376463544) (lf 846764696245076000) (lf 16376463544) (lf 16376463544))) (node (node (lf 5973155865) (lf 15033475168) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150620029082) (lf 9298167931624653324364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 9395896332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 122058542809136) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 837769590141796396) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 9298240003512342544486) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257833) (lf 82473304375316) (lf 15638257833) (lf 15638257833)) (node (lf 3244369) (lf 8117459212916736180292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869320014184452) (lf 100064618266668) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16040468647) (lf 138550545711156) (lf 16040468647) (lf 16040468647)) (node (lf 62127843434573) (lf 1130506871569350692) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 8560280124589605617686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456911) (lf 927843786880041018) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 125356808634426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388194831515674) (lf 16846127196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 68726792364093) (lf 108862389141536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 16912449543) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021045) (lf 9371981930616901648462) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709823844512) (lf 999881590177972238) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162407) (lf 122058542874680) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414894044227608580) (lf 963882476215304236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 1022438071088152588) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 103364025614356) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 14899789894) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7379454317793767374980) (lf 125353251864620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288702993) (lf 7600896327959819272246) (lf 3288702993) (lf 3288702993)) (node (lf 6107586627) (lf 1022438073504071728) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 828746999200677914) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 13690830855) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 8855446063959214129210) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605901) (lf 82472767504396) (lf 68725718605901) (lf 68725718605901)) (node (lf 210015244730478) (lf 7231970443788607258660) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10805747853) (lf 1026940570868416602) (lf 10805747853) (lf 10805747853)) (node (lf 175925887369248) (lf 126458870415456) (lf 175925887369248) (lf 175925887369248)) (node (lf 134705812644005) (lf 8117288046444081840142) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424567) (lf 122058542907452) (lf 3424567) (lf 3424567))) (node (node (lf 15503515811) (lf 16107044908) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 124809469083662) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363)) (lf 3408231))))) (node (node (node (node (node (lf 548871) (lf 3260777) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 1135024762163740716) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 1022420479438716948) (lf 14698537163) (lf 14698537163)) (node (lf 8389533805) (lf 6051252714582900473878) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033271307) (lf 819754097153851444) (lf 5033271307) (lf 5033271307)) (node (lf 16174686377) (lf 9297996782744185028662) (lf 16174686377) (lf 16174686377)) (node (lf 14698569923) (lf 1022420481854636088) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 990896381961666586) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 1026932871938015239) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855784546461073558) (lf 9371972912422530613306) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103322218715) (lf 720652911562194956) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204511576254) (lf 990896382632755236) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14832607393) (lf 1026943869403299936) (lf 14832607393) (lf 14832607393)) (node (lf 13624713411) (lf 138553766936676) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 91268994875406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 8560172059089269456956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9297978767246163886132) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 124809469149206) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 8117315072439892623382) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 1035926879402246196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6863008549520194945170) (lf 138550679928886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 15235530942) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 6789149504627947126816) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 1080977169327194190) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281242) (lf 126457528238156) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122610245099727) (lf 855787292689137676) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195149) (lf 11140726822) (lf 3195149) (lf 3195149))) (node (node (lf 157232310435854) (lf 1135039056553410672) (lf 157232310435854) (lf 157232310435854)) (node (lf 1026932878448541828) (lf 9298185953719744233562) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243881) (lf 122055320797198) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 13289111622) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 8855355988668131672116) (lf 33538393350157) (lf 33538393350157)) (node (lf 113813078204559) (lf 1022424878290599968) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 882787995705966614) (lf 1958095) (lf 1958095))) (node (node (lf 2214731791) (lf 981884783385329718) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 9298077849736501100602) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 127558583386192) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 972881983854805024) (lf 1024123) (lf 1024123))) (node (node (lf 10805780629) (lf 15301640199) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 117661569302606) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323098144) (lf 127552744914956) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227927) (lf 108863462883376) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 927843783054671916) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 1022401787203895308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 720657309608706068) (lf 16175145161) (lf 16175145161)) (node (lf 3473751) (lf 1044942872669454404) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646727) (lf 113258757996588) (lf 1646727) (lf 1646727)) (node (lf 12819193999) (lf 8855446060660679245876) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434513) (lf 15235055652) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 6493974574551758274586) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 981886982274367546) (lf 1204243) (lf 1204243)) (node (lf 11437512781245968597014) (lf 8043744288718243676218) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 122610245066955) (lf 5903597691702104670220) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852565098911132447113276) (lf 118757993938976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 981886983751221386) (lf 17046757502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866551) (lf 125358687682646) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 7231817309306648477710) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 1135019264605519916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 8117459186528457113620) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 14764703824) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 1135030259721961516) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 15234924564) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693645) (lf 855771900197208086) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 918833289090400308) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 8412634131997808754742) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 16845832248) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 107762474844186) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 1080976069815566412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825655833) (lf 9372026955618059157562) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 855774098549407756) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 14899511332) (lf 3293443) (lf 3293443))) (node (node (lf 14832607373) (lf 1135030260460388448) (lf 14832607373) (lf 14832607373)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 8117414147233648443406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 122058407804988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 7896044232040197341236) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 1022407285701640218) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523735143) (lf 96767089967126) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 1144013269854748679) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339638464533) (lf 9298122883533751631926) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 2056382) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 792721500716531744) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 14362001415) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 8265105227498765598796) (lf 105016045559987) (lf 105016045559987)) (node (lf 9371954918371161194702) (lf 103363488743436) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326221) (lf 828759093828583472) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 918833285130780716) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 9298240000213807661152) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 8560280120191559106574) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457357) (lf 990910678028746840) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 9060057093) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 8855364995867386429492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071978770998051014) (lf 1022438072430329888) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312605488510992432) (lf 8560181045397803286550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 1035927978779656246) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 8265069188806141919290) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 124809469689944) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 882793493264105504) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 138552290541646) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 6493929531958414721038) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 120958090969136) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 1008908577555300396) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 8117306064141126238228) (lf 893027) (lf 893027)) (node (lf 3227993) (lf 999920076709396548) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646725) (lf 1105964) (lf 1646725) (lf 1646725)) (node (lf 1071961176731369638) (lf 9298185932829023305780) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192721) (lf 1022438072832983078) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 720660608143589402) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1035930177802911802) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9298122885732774887482) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 6051198665889813790732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 127554087092256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14832378011) (lf 1026938371845161046) (lf 14832378011) (lf 14832378011)) (node (lf 4094107697) (lf 123159932829786) (lf 4094107697) (lf 4094107697)) (node (lf 57731139018789) (lf 84671925010446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 12348686392) (lf 3309873) (lf 3309873))) (node (node (lf 10846928731713944436742) (lf 1080977167783411756) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874296258756) (lf 1022408384407977998) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1958115) (lf 118757188632596) (lf 1958115) (lf 1958115)) (node (lf 3490145) (lf 14899937368) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 1135033558256893996) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1022408384944848918) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8117288050842128351254) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 12080021511) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 8855364996966898057270) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 124807186874428) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 118757591285786) (lf 8389566517) (lf 8389566517))) (node (node (lf 3691175955) (lf 13825531982) (lf 3691175955) (lf 3691175955)) (node (lf 12416639157) (lf 8265069198701746569292) (lf 12416639157) (lf 12416639157)) (node (lf 16980353229) (lf 855780695619272716) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853200012) (lf 1035953267681312868) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 97926681079912863791333380) (lf 8412724221582542372950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166999238) (lf 122058542530574) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473729) (lf 118759872987196) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 8855274923874838855732) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 1022435873004388378) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 101165136543766) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 927841587722567734) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025196665124454420) (lf 9298167919530025418806) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549291054346977352) (lf 16845930564) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443449529) (lf 7969822190140798730272) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893717) (lf 14630469639) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 8412724216084984234060) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621446862) (lf 107761535320076) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178773) (lf 846773492338098224) (lf 3178773) (lf 3178773))) (node (node (lf 15100813465) (lf 1080962874132037676) (lf 15100813465) (lf 15100813465)) (node (lf 127007083520195) (lf 9371981942711529554020) (lf 127007083520195) (lf 127007083520195)) (node (lf 132506789404873) (lf 127552879132686) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457359) (lf 14765506652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598033) (lf 98964972404780) (lf 598033) (lf 598033)) (node (lf 11879669903) (lf 123157382692916) (lf 11879669903) (lf 11879669903)) (node (lf 1071978770998018190) (lf 1022408385884373028) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192074417) (lf 10066984982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 1144014369970962486) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 117660227125306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696388745191374874) (lf 1044959922884509788) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 891800692518862880) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 16107233392) (lf 6107127819) (lf 6107127819)) (node (lf 8389107757) (lf 9298167932724164952142) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714764448) (lf 7305586271203111387150) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 8560136028093227171896) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 101165002326036) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 118760544075846) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1384601) (lf 119855693643820) (lf 1384601) (lf 1384601)) (node (lf 1071961176328683662) (lf 9298239976024551850036) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461164236816) (lf 1022420481317765168) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 90170288537626) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 927853682484691020) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8855419042361449857082) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 7231799293808627335180) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141422) (lf 855785095276462116) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684845197) (lf 1008926172224684122) (lf 12684845197) (lf 12684845197)) (node (lf 1441184869865881632) (lf 138553095848026) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 855771899660337166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 882809993186279484) (lf 3473717) (lf 3473717))) (node (node (lf 15503532199) (lf 15033172012) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 78071970005006) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 6493947550754970746902) (lf 1859787) (lf 1859787)) (node (lf 3424613) (lf 15571075176) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 7527091336166825705524) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947140) (lf 124804636737558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 855774099220496406) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 1008905281637974068) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 123157516910646) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 15235252284) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 127553684439066) (lf 2007221) (lf 2007221))) (node (node (lf 819738705199775878) (lf 1026933971449659397) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 117661435084876) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 7231952416195958210572) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260681) (lf 103365233573926) (lf 3260681) (lf 3260681))) (node (node (lf 2214780943) (lf 1144039658604183652) (lf 2214780943) (lf 2214780943)) (node (lf 125907840344261) (lf 9298185951520720978006) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 107761669537806) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 14899707964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 112162266251316) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 1022407286104293408) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 103364159832086) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 12214919222) (lf 13892706443) (lf 13892706443)) (node (lf 101716973740181) (lf 7600977394952135344186) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 16845946950) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16376332472) (lf 8117414157129253093408) (lf 16376332472) (lf 16376332472))) (node (node (lf 10268893333) (lf 15033171975) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 9371954907919625748556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800609) (lf 118756651761676) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293461) (lf 1044939578966605872) (lf 3293461) (lf 3293461))) (node (node (lf 2617548835) (lf 918834384642424876) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 9372081028500401651824) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175145189) (lf 84672327663636) (lf 16175145189) (lf 16175145189)) (node (lf 3260753) (lf 8560181070686570725444) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1106053) (lf 102258474057733) (lf 1106053) (lf 1106053)) (node (lf 12819243151) (lf 139650057355316) (lf 12819243151) (lf 12819243151)) (node (lf 44535523155985) (lf 1022424878559035428) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919587504) (lf 120956346138646) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715085) (lf 12482723845) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 1859806) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347548) (lf 990879885126402080) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 16912539772) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 9298239990318203011150) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 82472901722126) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 1044939579503476792) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 981896874993221676) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 124809469067276) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 891817189756682260) (lf 811051) (lf 811051)) (node (lf 3490139) (lf 127556637229126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 126452763508780) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 102266795671606) (lf 7583703085) (lf 7583703085)) (node (lf 6107586579) (lf 11811971120) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 101165404979226) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 13691314252) (lf 14161240211) (lf 14161240211)) (node (lf 855785096552530086) (lf 9298167921729048674362) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 68725987057741) (lf 8117261023746805940236) (lf 68725987057741) (lf 68725987057741)) (node (lf 1720444884832141422) (lf 846766895268331556) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894357) (lf 1135026961187028999) (lf 12684894357) (lf 12684894357)) (node (lf 175925618933792) (lf 131956428636256) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 999887087736193038) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277113) (lf 12752224316) (lf 3277113) (lf 3277113))) (node (node (lf 127005875298467) (lf 16912449580) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 15234875406) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 693636811356061718) (lf 1663147) (lf 1663147)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p36883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10440c78c3d17c610cc04183a501460e143938cbf10620f443dd847292f725f44bd807c930b26144c3807c8eab1d5438d5175a03a1dea38fc71f020a205439e51738982427602e909d0fa145b68b6871ca2e30f7409d8543098211dc8b7c7cf22db20ac3de516b999617ec01e8037086632dc5f18417120945a62fe85f120f601f40248276a0d71b44835475790561d5a8afc6d522be0d8a8b3ccaf0da21b541b6831706c545968058378a2c721248a09122a2c3054403e47df8d5211ec26b87df0fe21e3442583290bb61bfa8afc6850d3e16fc35e82c70b05457611983510651456e097813d09254566194915109b9455e240838d0785455618382ff01ee050c0905153854a0a8c86550dd8da2191486e51518f1e1e743f0514f8da218f4382514d8d9a40128a5c549208b41143eb51258d6244928a4cff9228f038c0dd51458fb612543e2c82d0f891ee63f887b8a2871e743c75141903a200289fc3c10b2d44f642087850df31b2437c8673064944ee419884310821bda89cd047106544de327827904dd42ae36690aaa0a71b340ac900d064e1784829513588f61352899c6cd02b21362898c3af19791c5e3eb81b30e2e1fa42a4512f8d1a1802896c8370fd542be2b090aea257037406051298bee1a2c279512784f20df2892c11905d1448e1d7858ca18b1fbc862512186ca3b3288fc3fd085d44761f5807ca2371b54800834120060a8c15290cea233427402e50018daa17fc11e823f20011e063f38780a22f11ec24951158e2e1d8a889c61d0cb543f631590fca22318ec33048119022178a887c6370e051bbe28386ef0d0213b2886c1191cc1442e36386a90df5433636a868f05460a9486684f4a2131b54277868f06851c463888834a20f117432850bb8d960fd430990baa20b1c5c41986e0a20708e430050fd8d961fbc87e90c4a1d343a43e251018402166287fc79306f943f63eb86f70e2e199c41986dea1f7210c3eb50c58d96136426b85d9218943e636486fca1ef06cc2a450f587823ffa879c6330df943c61be90ef906a20dc3ca47ef8d8e210442287170e2220cc3ec90ee8e271c4c3f750ef89b2135c2e9866b0dbd43b607b8126a1d718ac82750e9905a211a873c409080a00b2872d0b321c1438e1e0844ea1c31b24353862f0df116462b08590a1bf159431f83c10b3943761b48704a1b70dac382480d8e2e20342f150d98e261f7a86bc61309fa435636490d30dbe40de41987170fae210481b50d387ee18cc36486670cd61bdc82184d4a1a320dc3ec50cf881a4336205802ca197100c1ff802ca087410c3ec50c98c16210438b8817218f09fc32750b1a162211a862c6710ded430e2b385690059430635486f68f5f20743d750bf906a20dc40c4ef78432084c77b50bda012205a85dc8450e221f644208717106613f436f866b09a942e631586f6a16f09fc32850b58ac61a8430f8582a167428c42050b1905a1ffa407c80f0bc542be1d78590a15b200440e87c6a1570a4c19250a9828a047a37bc6c90ded429e23d83f709b942963eb90a3908620ca850c6410405427e077810ea13b205438f509b85421a4407d8300a1330e141e250978076086c0e181e685bb0bcc19042d385a61a0c16e5095890213ba849c0f501e61a42848c2970675423e14a8300a11b1a3c255508b892e1a42844c0ff09d2122a843c039029201f2839c59307ce41ca842c1c303c9420e34f82d69ffb013c1c583fd07853b8e1a8901a9da73ff476983d71dc54206310861d0b953ff61ef83db1d9d11162228ffd078e0e142174ffd87c610ba222c4451ff941fe31f907d87fa1802000c00d00020e52839c04d20e541ee026821f00f941e6322836c9b8b05c40bb8dc4a0ef13ac300507588021802839c20300560f1a838c4a30d2141be02783e700f941b6777864b1dc941ae36a836ca0d31594833c6d10d21419619090638d3e0b6a830c16902da0b6a82fc2c7064141760be818305b51d564188754a0b3086c82c505b829a06ea82cc04d0386080a3d3c00d0006000402e83b10e3220bc3d350578d8e415426c83270fae19b438b88330dcd415636387850f1a1c5c38988330fbe135c26c866b0ba61b9a829c67909b54146367861f0d421bb2827c6c90d561bfa410c8330e2e1e1441083250bbe19ea826c5cf0baa19ec192904b904a20b43c4504980e2133a823c8430f09411642187e8a0871c44422504188b6152280cc55f0d32184480c503f86160dea81ec29705b540ee2b18580a0731b4c20084f2a06f1b2431983f70dee19c426a479b909a0df438ac7150f3540d61f486baa06705641965031a0121fa2817c69b205b1b3c377502b8232068a814c39d0059409e36984810a4e101c27650258da61204293840709e9408e34b861506b21b82810c6c92041406e364901b0e2e20cc80a87870e222114810c6fb0dfa199c2e686e0a02b0c9c3369014a03f211480ec8370f0d406e364878510820c9c33986faa033074c2bb501788b6151280ac3290baa1b82809c6c90fae1f6438b87111066211436f85cd0ded40462f18845101f20dc407500f870a0f8c34e83a4a01b1b2c0ac8328a0171e4c804c8431081401e30a83570dc9401635586faa00713cc3478340a00313cc243848900593ffe2b28641040216727fec38b07953fee1f983af087d3fe603880770515) (ReplayFast.packedGroup 6 0x5ec78248cf8b6a233a8dbc06b055201b419091b6a37f0da41aa8697007a16048da91bda37a25b64cf896d10f946f646791b6a36b18ec2da859904b2465a467c6970c1a0d54872803b10fe46d446751bb807200ec8dccf031bba0abc7ac51b78076235444191b58616074c77c51018472256c1aa86970c7600f42c086c521b60a741b2833b068605ec782899f10fa185487289950b6a44028d9c037007a10e2783c1b31d493c1630683550d2e00ec01e8f0521ca3c248c981d30b6a21fa782c037007600f444181d31a1e3c14783841d0872244a8d8ca73107146be0d98c52a35b0d141ab91a310ad46ae2a881baa35300e401d8c0718b60abc64351a786b6468a8d2c6390cb9468e01c803b23431a7c81e519f919a1a544675183807200ec456869f230546762da865aa14f402c1bd48cf919a233c30690e48dc71b1c371497b8b6a2f8a4b6c61521ca2652490c06b00d201b4037851f0a4614944bd896d12420564853519b83a63c0a8ccc6390cc1465e2da86350cb946561b38c2aa27b11ec26b50a38dc2428c89e51939f7615bc7d247b7903a1eda8c8c1b306f5463e2708013002e1494289840ea31b005400984eb02cd462e2718166a20b44143c250e58d8e4394370518989321a423fcc1d30ff1461e153869099971a7c6655185909a43828c1c29706b60b6a3fcc6110abe1a641a9828f061615cc15987f9103a1dda8bbc28f06160b8a8b6c5f50cc1457e1ee8cb6a097412c33d4cd38a42156a665c03900760a5418b82d898e3081c6384cb7a2ee0172654c25704be0d0a647c05d22ee029a634c6390cb530ae31b870497c718d42cc4a13a08e1e4a3ffc4c50d7516062b185808f6b1ffc41687b48b031a742df858091af06cc77646c58d8a00dc01e85fb0866235c47d4997903a1fe24b7cc8518d209145f148d7999632dc20b8be28b1b18bc2c6471d90561c7402e48c388ea1e1e8b6805c8d8b235c33e8997142617242f8866112de1e1c4618c750b3e1b14344864918aa30ac35c828900fa052c6698ca9191d1d5602e875503a9334e34a860d0abe0b6416b81cf068a15cc3708cbf8fee20b441c4ca98daa0d8c1b88ca09857332c33e8c7518aa035466983dd0276150c23a87bd0f9f20ac3e784c091af19f44cb8a130b9217c4330896f0f0e230c63a85b50c9210ec6658c5501aa32a435f8cd30276150c65f83c911ae037403e831b185532fe6658cd307ba10ec343848d097e1f3c41587bd08ee32fc46b84af01ba42660a1807c997f10441e29099004a32dc20b8be301c202ba654cca9099201f406e88d7093a3382654c43b0da61b441e488d701ba01f467084cd0a5d31d68b388c70d7d1d0e417874298571b4c36886d50a720db465448d1899a01f2463c14d22bd230e2f8860d0b6a167c2af85fb0092013c22988c30d72231c46b88d0904720dc411867a91af332c65f843d18012346343804b009e12bc48c8cd3091e32fa463c04b1855230e2fd80490be2013c229804d00961b4c36886890cfa1afc18188c31856231c1708c8e918f013463a48c3896a235c46388d1117218bc8c184c5118611ec1d790aca307235c46584fb21a91c7e38f805ca30345f4082917f8f9a1ce64188738a2fb0f64260517b80ba02848bbc7270e35458e27d9162a2d713f427d8902a2c713f459147878be21e1c3304c5d96ee2e0427c8b2a96170b944238a73905a1df250bc699104b20b4412867a93e320ac3e74731905e1cc2400c36d04dd1e1e50985b50b92167c4b789970cfa45ac35f917722c60c7c0a1831b0ad607ac4008caf04be1e1a400c6d506c6285c585880114e51e1e2af86c50d0e17ec2f886d50dfe31743c389f08dff1a9c31786ff095d3176353862f08a61bfe1d586ff216216324f8c6d506c62bbc5318a0710030d1c62e47878d4e18bc37f8849108a207441b88010f0e448c56a89f1153245a611983492155458e2e485b50cfa1afc8bb859f0abe1b1434385fb0be20a248b4807d20de097c02589a3095e114c31786a722c625ca8bbc6d113561b54588856b051201f450e831f06920d8c0f58a7b18bb074c62e50ad8d5a1244856858ca2d71b445ca8a130b6a17242cf896f0ad6157c4cb85fb0c9245dc29d84cd098a45ac8bd86a90d8a17ec2f88049009e268c229862f22c71bfc8b18928a2f701f406180e101ba33842a68435075233746658be3180232dc017841901020f5c23b80a322f31eec393c8310e4d45ae4b9916aa2ef257c4cb8a1319c2172436986d10a6613248b5c28900f9459e0a7915f81c601f2509c5f10cb525be2f8896f13a316fc32d49978be2171c32d496f92de1b544cb8ca106ae0d2c4e8499792de1b545828a13069232824bec355069628d24b7c67d22ce1afc4b7897d029e31524bec96f0cfa459c35e85c70b92457c62a85fb0be21984665916b01c601f48378049197e114c600843d124525be33e91670d7a16d42e385c90d7e457c2f8897d0cc2332c4b784c522ee45e24b7d16b0bf617c4267917b00fa41bc024899712de32fc22983af124545ee070917b0a9a33828bdcbe3199617ec66e843508322c928bcccdd19c2133c0bd849f187b30f40cd8c2a92fb19f48b386bd0b8e1afc8af864900d61334264814b182200c436986d1199603548bb8cdd12fa10ec2978ce0a2ef15045bd497d99961b4c2fd851902f6)) (q (ReplayFast.packedGroup 6 0x12c8544c2b8da230aa887c04922552f8e2b28be2a20b18748cc46c58d9e1b12876c04f22ad428e368910ea1430134850509f8072427a84ac04b21d9424631990c0a10b1b4c84a50738daa4242811c21b2109403e11090728407013410143c7809e0f1a1e5c04f07950f1602783c48787013c1e143c9809e0f22383c6d10e0d1c1636887048e071b4438147098da21c220f2c03b03c913c636984f089df1b4c27743438daa0d0a27ac6d309e913b636984ec89e71b4c27941cd8ad207321c8c567072116762b2859c8243012c09041238096048a093c04b024d049602581248183012406040af806e02ba087c039021d047e025811e8b07158c2c145858ac616122cdc5650b3516662b285988b2f15942cb41e38076078a0f5c03b03d5079e01d81e683d300ec0f443a3807a0e8a1d0c03d07410e9e01e83a6874b00f41d243a9807a0ea219dc6d506750cf636a833c867f1b5419f43418daa0d02783c6c72045161e2b185868de71b3c37946f18d9e1bc2376c6cf0dd91bae36786ea91b71b1c46d487d807621f22c0c6190b013c1636991289d8700f48074e7186a2056482a900c9a23091c1218d108e171c2c0084e6d8aa2133a461c3d1118537860ce8d88812f025c3004ddf9cf23ab40ce8d869afb36dc0ce8e9e9af30f1c2b3838d0d213526348810112ed08fe2fc823f047a1a444cac483090a00b24c2cec11f26150c7cb49778bf225da4bdc137006a46024bbc5f7013a430a4b6cec11eb20dd479c496b871e103c010848a92d306640ca808d015d0e2e1c583c4924319fc35d48fb812e0302479c23906ca09ca477c049009a09c2475c565040225ea474c69d0ac6160c35e82251139239e34e85bf0d750ce619c860091cb18440e9824c91b71b2c3648ba891ab18e42b285b5227d234602784b0919f157c2b08bb4919b0fcc22d844091933dd41ba8eec910f0c6c44348c58d021afa460c8b30ab922de1f283e9072122ce26588d0914b05140a186be91431a0c44ec6bb0d7a0544190488b8c720ff422a4887863201f243fc5c906321af243ec065003a079a43dcd491bc210f46ef48779d8635dc21e8ec490e3012c026830690c335e470881a11cd9216e7388e17034235f242bc78f0f3a4612420d0090fe520d689688348faf1b1c8514785a22a1e123bec68109361afa3b9c55f0fe61dcc2b982b30b3e1bf618486bc8dc31a54306806f8d8e1b82036c56512f5005e467863b12b600f42c086fd00be005c03688eb114221f41198ccb119a42ac3c7879d109a43848ce899480db256c00b86fd00be1b1c01e85810c1a1a543708833108601b4665877d00be1b1c30686950dc220cc4218785007600f48728f0900de16d48c9477d80be1b1c370883310861e1401e858121ca25b4037c05f233e21fc8b488ee80db21044ad80170dfa017c46783631e0a3dfa00bc95b0dfa017c46786c7007a16040358069006e00ec036806f0d8a215c6658887221e005c47588cd10fa45a43c2878f10861e743c987e1124226140dd877c802f256c37e86c5007a160446788571996221c887805f0c761b1c0358069006e00ec3068695002e14ec0dd86e1106620d442188370f0a1e543eb877d007200dc430829321560c9c0d9822f02a6056462988770c0213840c947d7806e00ec42d877d83663c1c1be82451a15017e1ab834b10c1005e4ad86fd0d8a00f42c088cf10ae332c4438c2b0c76005c12a8660802f256c37e86c5007a160446788571996221c887806b0c7601a401c8037002e1a34300918d00be147c27081bb0325017e3638ccb0fae017c8c688a5113a25da02fc87b0a3e229200bc6c719961f5c00a806b00be047c34f803900760b641848871002e147c29488e912d60a4c3be9168802f00540098167111622742918525114a180400b916902b2415427b84fd236623ea00bc56500be005c03783c311de239446d83af02323072452c525006e004c00b803d081e463c21c489d80d601a401c803711d206ec8b48159032613dc82a488b92ee239c291829322d225a43bec7890d620464416877d05c921c6430887b0526148c28f887110ee1ac408c815905ca45d419347d79166216c46482330a46149428f88c1116e1f5c46248878d8e00f42c088f3133e220c46a834b0c1a1a5444e48578c761b1c450888b10ae22b430686950696436c443889da20a45a23ebc3f702b211ec8ac46fda34e256c36288cf21ba460c11c91ad0d8e00f42c088a10d2a18343708833108621043eb8f05114a22742ec86fc914b01ac0368683053a0c8435e90e10b6a229244ec34302a6058c44e86fb0ce21372782d0e1114a25b62b291b4920b13f463148cf8552256c1aa88cf120a0d8c64f4905919e15944ad83550d2e0aa401e858100d601b486e890506ca0c848de4905919e43742fb85f90d1a15944ad83550d2e00f42c080370d8a0cec1a1817b086e3c14482899f132a184c87248cf92b60d54154806b00da1b14467836312da0c848dd496d86aa18ec86d896d1efd466e159824d22031ddc3b3c81d0ecd25b61aa8697007a16048da896d06aa1a5c01d860d2202439478181d310fd440601d919b1105233e4ad82a900d601b48808321237e01ac154806d064200f42c088cf119a0c2c7b048cfa1ba01ac154806d064208e44ad8355007a160436291b72376233c35e86830686) (q (ReplayFast.packedGroup 6 0x4a02954cb9324d64312953c159254b43e437d85db0ce60cb2951c29521054a8635186ec905b1914416529f8d361afa94ec3170d7d4a6e2ea86e6a5330a5418b82d4a52f1a943485295819a029a940d26b25014a4e0e982b2a4a34a0492884d6a52319141b48708a51f0d6c14b9226a51b43745c952618c264982945c35b20e54a26523845b149d4a1e40a89fca07f0d5481f51a7a34e1b8c1aa8a46a50b0c24941c69f0d7d4a0626c83f7169949fe19a8690a4c70a4c931527d8dbe49ee85986faa4f30a4c9255277847e0d0293ac6a52075497e34b861524bd49ce1a1817b067549c6045802ca4df144c56246af8c5e1abc423904ea4db1a5c52d526b82b22b82934c111034212bc1d58442a4cf18cc82752538526494a8e4c6132391499609f811ea4c71f8486c9143109620dc2ed904ea4c318544f2525f86b21b9a357c5610d5e209292ec7ef0df5496e2148600a4b3056419685e12265495e34b86e2a4ab0a4c8925253851e28da928c52d249f11ec5b4511782321ac488b524d85260c9a925d055064d49260a28124a48f0ff4298524582c60db2921c5e109b9490614b82d6a47f050408f523d8e721c6291dc6210749446e0b1911aa473058c9175237869208cc19452358c8e1802919c6fb2062151a918c33106d948be200850d09e548b614b8690a4571b8c914c8350a8d489e11c83408f0f1e1c2395225908a1c4436f52238c1a1a5436f515d88024572910c691243f0e241d0521d8c7a1c0a90dc6a90df544ee30a835700dd404e80984d50ba6176489d86dea433436442586faa1d343a424952178f3a1ef290ad00909aa176437b52138b66482a908d0d909ad483e859806ea41b20cc80490f8a41719042cb5209838e078a903c3850785151627f91a708b6151441e52058336124a901c06f22720c9a900c5bb23fa1aea8ffc511237d47f631e83e507da165a8fdc1b90ab947e60cd8e44a3ef0cbc1b651f58a2a1baa8f9cee51dba10f46c051f1907a1b7a8f7d0d109a947b634f8320a3d70e548f4c7a500b9479e30f86a10dd547961af836ca3c70f941f386baa3c33b9c76e848f1c39477e310839f20751c8686c8720a387187c8e151dd8d3644d41f686bea3b703dc8ecc143023d475e34d9182900708b42e547fd86b60d023e4c22906411ee61fb847b0ffa200c86887b90f92137422181a1092947563e287daa3a708e419d51d1a39213628e7c78f222947361488326a397074c3b948c991923d428e4d0a50dcd471e289855ca38b046c3a1870ea3871a8481d51c18a2a40b28dfc6230dd546f6049910ea377024c06051b78bd61baa40dc4f907ea206a8dac6450e0546ce27c9170a35b143c37551a789fe467e30986dea32b188c28586ea9063116c4185157880e455a8c9c61309fa460485286dea31f188c376518d8a2e461631186f08a8b1c4c2a251838c46145c375518188f613f48b8c3f509a9457628284eca2b3190c2928702a2af142427651559d3a066c730513f8366151a89ec22303d544d634d86bca25b08ac2e5512b87ee1352891c029023d438e07b811ea1b7146c24084eca15b183437350898446078a82fc6430e0541363e2849088a317cc2284f299e52162c7eb5033870a0f1a3b9c6990ee51bfe36486fea02b18fc87148c3808e230a647c02f191d401e3669158a00b144c2aa4e71846639c2801c56121593fee43891548fbf1b343ef45d18ba241326e2c6c7202932a606a9170918f1ab489146ef8da61bba222c04f0889210e36a9002906f1b3481948318c623fea417c6d1232920b636890da90571b54654458d8ac21632414c229118d209e364913c903b1b348ae481b8d9644d240ac6c7200d0b760a182dc90271b24802481182d63712405c4972111201e112905e8ff7038414543298d9a0ca22b8c55f0ae1076e01981da83af00cc0eb41d9806607620eac03303a90e5e01a8396872b00d41ca4399806a0e62052c02f0149028601780a0814700bc05140a7805e029a08dc0430235041e0188106816f010405b41ef808a07ba0f9c04503e504260188108873700d41cd41dd806607720f8c04503e1041601881048767011c1d943b5808e0ed21d8c04707611bee36486fa8b1f15842c747f5906e1fd23f8c8430ff51de642187788e97210c3a547a3902a1e8a3acc8150eb11cae40a872a8f7f205440347ab902a1efa3d0c82b0f411d1e41587468e7720ac39d479d90561eaa3b5c79d0ed51d463ce87508f931fc43e447b18fe21ec23a7c7f10e9d202640e88108fef207440d4775905a1dd23f2c82d0fed1e463c887e48f4b1e443d247e78f22202a3eac7910fa91f063c887c08f5b1e443d6479f8fce20223b7c7e70edd1d7e3f3875e8eb71f9c3ad470d90621c323aec8310f3d1c2e417870a8e4720bc3ae467b905219ea390c8270cf5178e40985e280bb1c8c02e471b8e42017238cc71b00b91c3e38c805c80231c3c008470d8e1a00423c7c78f0f3a44a642686f6a22b056419386790d920ca42f086730bb61bdc3ecc845106e1f6426e50f38d9243ca192c6cd06490cb6366832c864f1b34193432b8d9a0caa36fc6c70dbd1b9e36386e68dcb1b1c37244d98d96136226ec6cb09b9135636584d489af1b2c26b44db8d96136a2b9c55f0ae515d62af85748aef157c2bb438b809e0e2a47dc04911f522de2b388b6a153) (ReplayFast.packedGroup 6 0x158446353d5828204829e9c68f09be13a48008342a7a31b7c852912aa79f44ec85f90c6a79b09fc64053cb8a521c228cac69b23294f260a18124a78f1fc441950cd89ea103486653c5878212aa9e1c71100dd41fe2b2907ea783056470253bf875e39429dec3930ae14eee80490e0a773146c84253b7880e113a9dac5a10c52431a9d9c1191c71457628d915ca7631bdc2ed8324a75f09fc12653ad853a0cea863c60b218d40d61d483eb20694eae28f8702a753089c0f553a787d60ea29d2c62b26214e8e2d986c0a7430ebc84888490f6e10fa9cfc1191c094e7633686670cd61a4c53987c505ca124c9cdc309096a1afa9ccc6d1272f0a54348539584fe0de29c9c23306494e4608c8e1c8feb1fd440c538f8536042c16b538d8b4215c29c5c11106014e2618b908ea70f1a5c1a7806ea70b42f437b53838296133a9c0c16326ff1204917537da6ee051409090a909360be49ba537b93ee27d427d89fea6f3172400b807ca6ef03e407d93758d661a420eac2af03a94dce091937181f603e43485365a6ca1c3a995c14526554dbe2ce85ca887310e42f58430a6db0a6414f8320a6d70a8c11e8340a6d30f3c1c18105268e0e529b3c0d50f7a11c421d808a8ec31eb43b0507d874a0e84310907ca6cb1c8c0f75363805e034438753618bda17fc21a535f8596043a22bc6a50b0d11462288456a6bb1c6c3b78284a6b7150c7f747a5872a1e94397535983663b929abc07b00ee133a9aac14f03754d4e7c9836f1edd4d4629d9348a69f1ca4051534d87ce0f229a5c5e50be610d29a4c07903754d1e3d28740a68b192c7fb5343a07e43bc9a0c6070d2e0d54037533f85be046496a8e58a67b0a5417f533b8c8208042cc53398d461bca99bc2110066010c0979118a5f3036497c47478e8e046a99ac0fd0d214cce07481048edb1cec3b65331838e079a997c57d03cd4cb6083800901414cae2508120a6531884993c69d0b054c961778690a6470bec348475b8eb61cb2990d2c702094c7e2bf83a4a63b03ac082531b8e72041239fc75b0e7d4c661c290330b660e9298bc081016d022e04580d901811be680490470df14c563ca8793203a402437c53138d1a0c0a988c6cd261a4c3e404878b10921be2986c66f0cee4c2e37b9309a03e0c92983c22303cd4c1611281e4a6070a3c980c30b05654bfe27d925ca5fb038c82d511d807a447297dc57f07514be604580aea5ef2df427d8b72a5eb120425652f388f62dda978c9cf06ae2bfa977c35713954bb665f8570a5d719cc19252e985e22f8a973c031006a00cc6e652e58a1a14ca971c2f302491e7e38d879f0b5d4b6e35390e121621632819c3e320654aa60df81d4a51b0e94217526d86ae0d2c1aa89aca34f00f401b843285cf0b9c2848b7f05ce143428784df09c64a3496d8b9109ee49b48d3883320124aa296dc35b25b54b868188548a5bf1c441aa86e2a25f1b5411c8647225e0d0296ec6150dc94b6e36a82970d3e0d042fc8690a55b1b5495652d9887a12524aac29d12a94b5e1018270a5ab050409252d38c7e07fc2ce4745820e1ce43a24d77834235da967c6a306ba0a5c37685ed06810b9e1738b74a5970d0c1528126a56f116c59852b186120dea935c239251549861099118921b0a741b392b125650b9e27b82e7121a145c95b926b24c14ade486926b121a4ada963c72b0e794ade3f0914315c248dc4fe529b85220d1c193490d85ce1454486495586ca4b2a486d0dd05ce1b3c26884f70a66145c1af92b717262dfc93081530d362554552829d068217e4348847909aa0fd4487890d24ed255693081530366123440986ab108e212c4268a730e261c542a4854707ba2ca41fa846b12ae25544a9895109aa49dc33c82972536296a930d26109b14ade86c884b17264aa64098b0915494a6e185917706fe0b941048131249f4464927528582321ac4962526187ea2ca2927c7d109792ef634d86ba961f1a6c3764b09853a0d9495742e797222ef427b9261249e1f8486c9143107a0b9c9608b0f161219b4929c159256d2c261a5929b20190b9e5de9261249e1f6c3e28a730a9a13dc291852505ce20b455242e7a4f22bb4569847b02321ac424a83ab075e2c2431e859d03da4494173928524a549865de84f72552144c5c992c121b2498486a92c723022d342908b68a59b184c37252c78a262ca2954c6f525194a1e07b8120977b2ef45c85251830e0cfa5decbbd09ee4a1c9549287177a13dc9359250a50f2ef494392c7259a054c27b92cf03662ec450688151066402437d90f925a319c42ec84d4a59f0a741b28ecd030e0cf2966c4f7218a2e4a963d28706ce4b1c14e8153259708e41a152c983662dfa963cbbd09ee4942943caa5251a204c4228711250d4b16185828f05c94abe11c9272a4f3056493c4bbd89ee134486c8bbd255d4b0e18b92a2a50f13dc9434bbd90961bd42998535258243844098bbd21ea2a92960c84b107a4afe87c86fb0b9a4af633386dea577046417252b9836640aa95bc34b24954ad6569845b15894ace1b38704a56317d41a152afa51a49ac86c883d0fc2450c5c88ae11b8b0d2c6e25279869649e2956c29d0d214a7634f929ca54b1f8486c914310964a92955c63f0782165a940c1d30d3215ca937c5e10659493e9408521249e13dc26b84d502b20fd4937528189ee)))) (q (q (ReplayFast.packedGroup 6 0x413aa73d047064917062e091dea9cb100428684f0a9c751dc2cb54e193ee18445bd86151702185c59194b98a2e479a985c5cd0baa4c2a8b0c22922c15226111828a897714f4a5c44b7874252241d24059896e016425d54df891e5376076811aa9b7191c04554d980f601d40f28023015d535e02181310e3949d60f1927503c91e7621e80cb0e521c943ce87310762535600680b6a9a717ac22a54d1898a12c2a67c64708a54bee1f592faa99b15fc0f354cb81d604dc08254c9a0464fac35291de872b04f42604007806a1e8438e80070729531e00f83a4a98b099c30054c38136026430054c1853200b2a5fc02b03c952f631c83fd0c3a1802a5dc61307ea13f420f517585260ba48ba8324a9730f5c20a85958b2a0e52916c6d5245952de28b9338a96b057c0ad90c2a3ff18741fe8263111542fe85f865084eb1a6c8ff426d84ea17d413654b38ac218a440654b18b664ceaa57ca990a4a2ada9fcc61f27f152b627884f3090214daa55d02b0ea2213482754a9a47610d2218c431086a18844a354a7853a474a9c6c605271940c6818854aa94b036c8dd54a3890214a427654a1902640aca4fc74f109552763418300a9370ebc2d09002a66704ac999549989520482a4bc14305e6047aa4ad207070a41f2a49c7410faa1302a48c72728d951161e19445078d4cd607f9334a91f1064a45c0812915523603b80730375522e06280a2a91318842c15487870651a2a42c1bf03dd520e1f2807ca9031adc849547f8896022a736c3e5029e1274736547d88220e8265bc08301a232dca39543b87da053ca1d531b897a4c6c3e645958b2a12e2850d0a10b2d51ee1f583a4a8f30f9c1e3457d8d3e15f294bc295252d51de1c283e3074151d61f484cea8e7034420b80a2a8e3034420c80a2a8df034420c946d8106028aa35c52d287151a61e883b0a8cf053ca32c0db0375518e17a821f064151862df86190cb9517e9b88120a8bb0be4348545b87ca0f0aa2cc0ef0241515e1758690a8ab089c83754538d3e0a5c8455451802a006c03e544f8026006403e42cd859a0af4348544d883a028aa25c07100e60bac15d8320a8934dc4a185447870e0e8a167c10f057e0b3c34854458c7e1662048c1332639023e04780910c01510e24f943ca88315fc1d1531f87d64c7a9f5c21b27d51c7e018871ea87f00c409b83dd0e3d50f60a29286a87700dc06f807c8ebb0f3c1c183b1072a1d743d454398c861c2237cc2330df150de296905ea86b1aac18591650ded458e1c483a698bb458c62e54338c3231a262ecc5d16de13fc5905163a2c63172131c25704c618023adc0eb26d10296052875b2551094e07582af020d092e12585d504a515f62be9096a863051424f8120a6cb06fc0229364a85f03ac8bfc137020a45fc25c542d894a03ec090542b81ee42a2a14c44b0785412603a904883b3081c0df81d8a84f08b41128582a84b112c8dd542387c6112c9034c59862e500a602c04b009a4c4a601cc0318b2321c1588c04a833031c5fc4cc7882e03440534cb3855a04d40834cb18fee1f72638ccb119660f5c6634c65a83231c4632542185624aa2a0fc08301414c1e2b18569260d507606b80c917f1506e1708a209807506c60382ab1805506e15682af18b55066109820d18ad32c61ef83db19611d560df8754a82f505c38c532d8e3a1c6439487392659505e39c8108981300c401a8c08a82b0b2ca014bef808a01045f7540787ca501aa09c0eb12f5500e2b185692805311e2b78c46983b011c0218c1c9317504c627898b1899504ea0985430a823332a09ccc30a7e3302a08c5e109b5503e2b18569044e079aa06c47b09ad502e2b18567074950262b18565100644b466754078aca159c24e83c6a80b3344664854318a5262e29e8c4a9313158c2b2806700ca172a4c3c5630aca26244c385a11315478e33f91e2a80708940f34ccf98a632341ba8c80984f32ec667848f184d50061168320a7ff158c2b293fd80f201dc2e553fb8fc2450c19353f98d421bca9fbc16102ba00b29fad16927d3284c1be42fb80860bec6af509da13a12e244bc5e50bda09ca253c1c9054d0bee17d869f213e352c0228d87094e0bd46c682fb008a361c44b82af1b061a7484b4947870a0e92253c0471b46129c2548db48b2b1e8c3e844a785f601146c380471b46403c6db859500f201ec0918027094e080a2cac0471b4601146c3900f1b6e049c17d80471b4600a401383c7094f011c6d180451b0e165434f8ec30d3a4fa46cf8d830ade251a17dc0451b0e011c6d18c0117fe129c0a284a107ca4dcc02582fb05ea1af42c98d78a7e3101c22a44a7a7e236040a08c0117fe129c9f9d371023d129e9f88d81028201146c380471b4630045ff82fd05f60bd484d84a702414fc60228d8727e20bf46cc53f1808e368c5ff93f118024dc409384a7894e1a429f8c0451b0e4fc40238da305f607249f68202a7e3087410f8d8906ea36329f7c21f04054fb62c986baa6474c8c08f509f827e427a9f5c1c303c54fa60f39097044e16629f3c2a3047a0cea9f2c587044e40ea9f1c0e10865433634790cca7c311ec26e53df8232396a9e3d3c70dcd4f7620084eca7b708940f553d9804e079a8cec63523394f5e30d92a186ba4a828e4d18109fa4722809d20f0ded199627d90128cc719942f28662918f) (ReplayFast.packedGroup 6 0x407433b880eac0f13b40bd84f4ac0b143c81686810d065802b01c4810a5213d2b00c1630a1e0d04affc5ff09e557f60b19024abf718cc1f99310a87314aca1c55f98c5e4042afbc83d233d538e31a94e2abeb16c495554e38b62538c81d55df82b24a9426b52f1abbe4bc2af9c29702c6489a2ebc6c90bad57c69859502abdf182c85b557b9e0a55ec27955ed82c625529d8cee71cb2066c74b467ba08644aa2efc7890bbd175e2eb867b104a450c2efc8472761175e2ef85d6936b26d45348353141d26d61aa8357136957ae0bb8434abd318ec88155e78c2a0d5c80955e587d6502aaf1ceeb1ee60dd47a755e1a3fe4412aefc34b2bbb0d2450755db8da2191488154ff8e1214aca7f55d98a521c1aaebc52b20bd574e31195d2abab190c2988706aba7145cae8c35f0de1573e8f383a4ab9b058c80055cb8a521c0aae4c5b10cbd571e200850d245e3c14abdc487091255ec30055c58c3a5572ae1c29706b656daae0cd951c82067c76455bf87fa10ca803c3f7200d1de63bc8792ab7b06cc1be55bba66a530c0b355b986be529aadbc36923a556d627b913e862b0a54086831505ad56ce1f483a88fdb1fdc3f655b18d42187c2c35549807a00ec2c3437f83660dfa22bd54908ad56be2008434ab5b052408755ab82c64a3aad4c16306b6065a008c01103dd569e2b0863107ee2022ad2c11d090a0402ad1c8392275208639d87bc8ba30d2c36382930d621744410806eab43433c2fb8690ab3f0f8484e559d8d3e0a5c11f87fca19f0a64867559ba9821a4233bc5df0cee0c92396c3130e5a028aaccc4c525e90e5e2b78396a7cb1a749f252d982321ac496c81a88ffb0a5c3fe559787be1c72acac64708a94aee35892ba8e5b1e04396559387b24272ac8d1392275563e2cf933aab1b0134027859cab1745e4238558983860c0a9cac35b29f143be89d90ef2729561e2848163277156160758106ab071ef43d08396a72b0d5c9ca558184664032008c75f0021546614f9518aaff101c28e84f0aafb454494d5187805200ac8c3557b847608dc01652998d3e4a62abcc4810d21414e87d904720a555de015839d27c955d6150802caadf18b4ab755738c8e101c3005571874a10e2a5bc623296d3486323844e9a3f348420a8d1eaadf1174326556da5f2064a26dc78909b61774412556b8c7a1662ab4c0f1021d559e36687db0fc220948a185df065955961f483a0a00f056480347b9875e1ee4463556384fe0df2ab0c43907c610c2a95d52b02cd557e0b380f103311c26322836b0e11160e209865088af115c2c183eb074155761fe8434aab700a40b34f6ba66a059a691cf6b082e348a83ac61d20e9556607080aeaaaf185c404510781ee525a814c62d220d10b63529028884f109c2168600aaab525c08f810d05ad554e3fa90c6aaa317942f9842eaa9f0e1c1d3554d87d20e92aa5c5b30b3125a60cc80e112d13afe6c78ebf033e38ea814c621207640a42c1554983be00b2a53c365294d551e9f2952d074155161c383a0aa8701743e08470aa8314249dc553f8d3a16cc90985830b0a0f8c1c28621074154f628a86f2aa77052c0875539809e0efc0165537844654a2a9ac6050b424ed43fa92808fe31fc440b5533828a0482891c07922450e3e1c7848aa21344242ff84f0aa6309bc8878276a11b423485484b2aa5f0094060552da7ca01ec1f581e30b05093e305824ea19710e421a803d219554ae012848aaa530374145502983be40a29f2c58727ca078aa93d1410b21059614e8955090205942438ffb03f600b28f7d0c108f647bc4225525a18e203440b55239e1209246995521847241caa8fc19d1b255476149815908f6412c926551b8a4646d2855c6ab2012411c37b85db2155546611b81fb0399545e3708833208e402434a860d24060ca433985db0ded15ce30686950ae5433e347829b219e13d2a8ac5092a27543c9fb84ef09e21224a88c40d0059543e243840b09d954360858194aa170d1c30295050f0a4e4aa84c62b06a609fca1a55078c3627f2a82c1d304664eba89bc641267608042cf9136aa070d2c0378833208e1aac85585db2025539e41985db29cd54060ac90f90df6176c2ec8671200d53fe7ff933b29fb0f9c1e154fb80de42ce8598812a9f3142488d515d890245728e8c3f509fa4742a7bc60f0c22276a377c6f10bd61bbaa75c76b107d4e4e148834d27254de62e39378a4ef1b5493b46ff8ac21bfa808c6c9202152562fd94eaa44b181c912520f8c0e483a2cac3d90b29514e1f19494a63704dc98d40a5840e0292167c149059d1abe36486ae847f1b5411f4d79809e35e23c7c6ab0f1d1be61a486f8a7431b54a29530d8c664e822ebc5d7261953d61499392a9bf04c4a6f54c9807653221cac3e10729094e09a8252a52f158c94b5421840e5082a79c1330209075610881d4a6330fac98c548981c25222a66c227299952de1b094b6a65f089c9975459827e5162a20c3eb28814aa610392a8a6bf05249af533d862e4cf2463c631118d4c5e0629316a9e3088c0f252e382864b8a2c6c6a70b19202e1c4880aa9df08a43fd42fb80820bea4a3c3e3128d53b61f4940aa40f0f8c90346c58bd21b12811c03b20451e3e3c790aaa023158480890e0a9d74cd404d8166a44b489482754c185365302a74d0cb22a6056c1a0520fa41e)) (q (ReplayFast.packedGroup 6 0x5d366be8eeeae97067c76c843d1dbd5d2631c85eb0cb55d1e1f2844eae8b16d42cb545580765152ba1c029078545de3559176ae83012c02784b2ae7f058cb9ec5092afd0fe61fc84dcae770dcc7bf526581de4992a41c04f29055ce61fe9737870a114ab80c30b2e01412e240904aae6b050c9435733908a40749c95731836640fab97c3472229535602e871d0f5a1cd4a6a83b2acdb59b402e50118c5e08cc30b9010a33f13f48cf572d833a365a22cc64308b156561fe9594ac0719b403750af8d5a42baacdc69f0da617dc206959aab431a7c36984810a525684b01572b89d21c0ab94d4592c815c9e287972586c21a8aa92c60b2a495c8e41d9721932e4a02a81c6952a054c2611983510faf1f5cb90866d26115c8637b86670fad5c7e303806eae3b19b4195571b8c3658dab8cc22703c95c5e151823d06855c5630d86ecae270ffcb6f57119c7e067c6c950af8c6242bab87c47909b95c361fb84d8ae1702340165709a4321362abcc6d32af1597611983490649539e985965d29ce01bab83c69f007600e416c503d8d3e4e3c085930520795c161fe844eae07363471b819f1d711d560228754addb0564b7656c98366183427f845b2d9144e61a8881d22721b82b80c34922d2284c8c856ffadfe10ba282c4010a0a10bab7fc18f08655bf62ff842eadf73d142b78ef4a1b7142486d56f987565bde31c844e84a30944067824cadeb08442b95215a1f64852b79c22f0ff95bc60a9928eabff058caff87fca19318ac86456efa6762aba969d00925d504768db83c1202a4b4c08e90e6a5d743e437d85db25d55bb626b867924a54d2603a9348836b03340da872c8e8b03a40958744a61f1b2431983f3261d1f1e08881ed0f8e12523dcc6ad0f715bae2d09688add318ec83a56e786964452915c1b3069648aab72c6590c015b8e02380450b215b8631b93aaadbf1874af451578a3a455ab5cc3f72d714e2e9c581a2adbb0d2488a56db88f6056426e56d98b7e198ab6bc63713a15b5634d91f4a46706cc91956d38a1a409ab68c44f2d9f0f941e3504183664102b66c4070a5613b2b65c7eb0fd2434480491b30ce21bea4e8c61913a15b2634a86df106a1522b63c0e3051547c69639332a18b1fbc86292ff21f2436433385cd23e15b161238d42ad87008409056c18126059ab5fc43d1cad5af634a913aad7736d40cf8e60ad7318cc8f751ad8c361a6c8d6502984fe40a2b5bc59f25015ad60e582a6aae708dcab956b38c5643e23aac2070ea95ac6a40810ead5f1a6c37556ad8d6e126c34856ab804a008caa347218d96206c23d8720ab9b210c28795ccacab497c1ac81d32caa20e2b54c639222548d611c9234abef4364afb56a788f644aaa5dc3d907ba52eab52c61d0cc15a8e074871eab2356448b456a187ea20222e8c47b0ba15a7e85a93eb0b3158061af9600abd31b54af4439787b60e5aa7fd61529fd55de3109576aae71b4cab950758da641d23cec3d10f39572630c95c88b231a9c2c855998a365662b45c61d2b7d4a0630892809087143c1af816306821a0cb458842ad3b00cc9b2569b8c3a1972b4cc1330e3d5a5e21a843926960ffca3d9112ad2b148cb49c70320f21c1ab47c3612d1d5a4628a91e6ad1f145435155498c3e5522b46d5cb0be6143ca51568b8bd61bcab44c6290c995a1e1c9859f23855a1629190a2a05318248145683997e1b7ab40c347056559fe1c283a2a4df4074868926eacfb3dcc7b785411d7159ee31c8452acf319d48d9567788c61942b3ac4690c121942b39c62b0c9959c630489e6ab9318d4ae4566f89f613fc4ef42e9808a010c174566d8f5a0eca937d26f09b91a8e351902c9633118c2348b18947b11a451e467b8cf65882b35d2f92ab2102422a5501a4c61362377c5070ddd445688a901f2a0159a631d8270accf17fc13856658a1259928dbc3c1096513c627784f10d0246dab32c51d0ab157c614995f0acc719042cc5661859606622dbc0f12a750eee2db86350776165ab2fc5130ab11a960558403086917f62fe8272824704fc09144578d4a115ab2ed30b2025593e31a85b10b2d0cb6149832ca823006cb2744db85261b2c0ac956709b65042b2dc32522721b9a66cc51919b159662f98270acaf1a042f584f2a41f18ac90756558eea0acab29c61d234d594630386deac9f018c087564da07651dc905564b84661e3aa93c4f723cd1f1ea9387c6ac93050c09152258c564892a08d411065958161af9604ac8f1b34119955787e6555a825c3c1278a50ac25945dd8bc217748258836aacf0a4c0ac9566904f209cb22d0432181590e31590c0ac83408c181563f85220adab1ec48125594ce61b09338ac7717fc1395639a08e1fcab1bc6a306c21bb2b1ac63b0da61874ae355d5abaa1c12826d04d108d58ce813816f204958c628693dcac5f186481d562d83f60bfab15c68f2aea102c27a5629873a0e42a88d50f2a2213b2b13c7111e0d58960b0840d09e9588e0fd9530ac4318cc37b45918c5e1642b0fc401294558761d383eeac3706540cc9619811a059ab0bc0db01812cf659e8b5708ba2eba525ca4b148558562948708aaeb0a7caba5613a94658462f995caabb35764ae583310be6580a525ca6708ba292ab07c5292145583637c8762ac17186c37555fb8c2e57ea22bd54908ad582616086908cef) (q (ReplayFast.packedGroup 6 0x8ccb2d48b185ae0d8438788b119120b5c02f91e492eb179c33f86ea91630c2c52f48ad8aca15a4441c22104050b5e16b8c910e1e321c44188b1115a46a44d248ad80be1c3c4ba8c87110622b44d249758d1a321c2b2867f18d522c602f836c9107012c026897485af1c3c2b182d71106006c031887d1162043c601488385ae220c45689bb0692269451d488386a60d1c44189a513ad0b5e33f870f0d1a0b542b1856905ae324e03281e485af1a342fc82d70682017c2b2867f0e1e0b5482c85ef2f0e200216bc70f0d1a5c1c33f82d701e2430c02f856505aa4164049805f0bde17e4a5a836d04ed31ae16a82d720b249944bacc1905c231aa387c70f12ea19fca7686ba98eb01e403d8320976f2edc6714c5f858e500a62cc1492ec131462b2856927dd311e247909c92eb1c3c2f38c5912e930267828c5c976f31cc2c58cbc92eb15a42b1930512e92856a4981089323338c65a856f18cd25d64ba89910e1e158c6718cb518ce15bc4908bad02a246ba4c8c9750aca017c2b4822904061c3c34686850ac619fc49084cb098a35e46718cb518ce31cc65e858b0ade2eda4c4cc4718a125d6387856319c632d46338c810ade2ee413f8a148e1f017c11686b9132225d44c493ff2f364474190870f05963024346867f031641742ae4c098bee179c219828b199232d45f0979f082e27a2387c70f045a017c4ba93ff0ac615a434681e520c91c3e116897527fe2624bcd911d181253bc3874c0992ea2624bcd822d27fe447402f832105920b1c15485630aca200c1e686b90ad2080c6338c5f1992320460480d719a231cc607813704fe1d5262fc975172530c66079413187526962fc868d2f6925d635c8c310bde17dc34585650096012402789a508a612bc495913112e930c62b1805f2f12167c4b18a0117122aa4baf87f9063e297a4c8c05f0b3e158c618899113262eb455c8c5f2f125d7c18f8a6b0ff2284262fcc312f3608b45d88a1105164f32618cc310d72501497e97aa98631ae4bcd905b2809267e11685630aca19fc4018c752f55244e94096392725017e2b4856300be5e7433f887f03ca5f046188c052626477435e86bf028a502c48982892ebd244e2fb868d0ac6179c01b9707133e220c45691a703a62fbc4894c3198625ec262cc5ef0cb530c6be08c31062e0c2413c867f00be179c37683450dd6158c35c91f5030e0d7ca028b01175a44045354c31af3a19fc02f887f11062214bd785c70d7231d4a0291f514212fbe6308bcb082e317a4d4c355069628ea482cbd31926105c64b470f8bee179c2198cc917c25ea465a405f80be241462c83170e1e0d8c5f78a1c8e1f0d8c3878357193d260e35c855c920b1a341b2895510e230c4346836510e2255402f979d0bee17e42b18b092516058ca5a9653280622b44d4899f1306244c0e98904af53105c59657898bde179c1448660987f2f246208245187d30c644194b498270564572405f80be5e246674be998262fa40cf8c2c985f30bc6188245178d5e2602f978918a6327c1b88c8caf135ef4602868d0cfe5ea41b1970705b205cc08581892f1225dabd9c54d19bd5ea6602895512c652d202fd7bd00be32740b68954993b1a3433f836302fe0b6202fd7c100be0964bde85f90d1a19fc16a93ad0e1e2fbe9368c9e8e1f158c50e97a914f5017e33f97bd0d1a5e74be082ff2f6630149898141050e5f0c16a80e305be5e24a53805f00fa1c3c9368b11943a0d24588470f879a2fbc64e8c5b190e31ac5f98c9707da00cc10881bf03de032c64c8723027a1c3abe1c68d0cfe05fc16c836506c55f06bd5979c80bf26a4456805f23515efe0a786beaf5717bc2f38660af532c44bd497aaaf7b5e742f785e72f025e1c32f57bb8bee179c27b842f2f2231728d7d147235d5ee6783938713ad5ede9578362af6b52d41a057b38b3e5ec6bce97af8bde179c32d53138d1a0c0412c9312988f311c61f47218d5a1c82bd6c34306c55eae1a68c5aaf532eec0e98a1caf4f1ab42c75455844e5154bd2c3ed26dd5e462b485672f215a0eb41857096bb18a43168b5caf3b5e7418b85630aca5daa8fac5e70cfe47d2bd1c291069e0acabd0c5e70cfe060c0c286f2af3b19fcbc293ff2f2a5e6c35f83ed2f3a06eca04579f98ce32041228be0af3b19fc35f8ccf0aa2337abcdc5630aca5e6603a80730b955e5e31493ceaf2b15942b19785045644b4bc9c07505155e469fb8f04af1f05bc1a0578d86be2b7abc5c64b19015e26346825f04b60bfabc3c5630ad253c2bc2c67f0d795e0e33f86beaf03158c2b49718a2030a4434c823303a6239488082b2aeff0024a79577d8ac6159433f82210d7e5dee1f685ca98f3322463c837518892ef62628bbcaef33c3c7a882451a895dde87090b10b215dd67528d0b048a3ac2bb9c81514015dc63708b70aedf1a9c33d576d9dd63fb42a18fe6aed7297c5c78a01172654d45c457699e963c2c1228d3caecf1adc84554d38bca534abb2c5410a7e3f8abb1c34b0dc95d861648320906355d434847b590621ed4463575f8b8e172403e575d9fca36b421e8fd8aeb736c472f819f1dd55d667f48fdd087a36d29eec48127b95d06240974088b3101c22c519fa1a21c448d9866b233d5d5e0338063099d5d5631c804f00925d4e1fe8452aea30ebc56f574f8c7a56328dfc69b237d) (ReplayFast.packedGroup 6 0x4faca9f541d8c3216fc99350998026012c84c4fa39f5634c420b8fa2a3d700d420b83d723d50f0e29283c2a83720ec3724ce5833e3392a0cc5e50e094fee34b9650a76f4e743c44773a726074c8238772a73f3ce468d82491de94e460ac847b09f230b2995d15126270fd427c9132a5271a6494953018c365b52969d4570d220aec450480d8c2220328e8c6390a3a4eda8e2d143109a5aca8e0c69b238146be1af91ab8c362c3a8d1c83322974024b5950a58c6a5d12750c28f142d332e4198be5a08e4b4a4adc8490fee59ca4a9d143109a204a4a6c27f22ca43aa4a2c6ab069657c2470d16521f122f6315864e912b186cb57486b8c56431a01dd33b1ffe080435c932b0605004e45e803b1996004c44a895b10d63c1c41d8833132e4024870894d29624cecb5b8944917b21ac45e803b1996225400988e1129a23ac99d89530b3e18acaa9928091c300ec665889500264384b9995b911c122f65f28944807b010ca49403b9d42004c01d803d117a25142c0869d12a616142cf886b1ff718ac86390bd21d53ace2da86ba9d4322f47fd88bd1d66211c4228775203a21ac75096bd12b53a868b48ea103a60a3c34c835326013fee40980129d6720cc8048013102622f2750c89511c2468c44a835d11c1386612c83029c1f0d548094d7787ea13f48f74c7b80864712622c955053a43d41008ffa942f157c50b4bfba296206a4b1c6070dc924f630991d0926b068470c492d9b0238740d08e7480d73a841588eb280d3181c34b8291240500567358d771c1d004e4b18c45126a43744708159002a004c0b3806b105a047c45e80692a364e7c496406980d601a40dd8bfb127931aeb7690a52ec5311603580690c8a4eac49e81b30376005441695cb117a047c9c8892c988305ec8124c2da7f6135a60fd39d0fb52fee0d98e7497e314ac06048e58c2a31aa406c55f101a1d8c4724bed878a12ca5f3c69f052a55e25f2c6a12a912f7e02680490bfe17cc13b4bd786ee284c94d4bd1a91610f4ac54bcf84420f9c2c985ca979b0f8cb3f41d583aa1cfc1294bc5815e064a029c59f2e4100de651868b0d1a014c01b8c1502fa05ac0808bc317ce00dc0658c1e806f014c651803702fa2f1462580cb179a2faa5e2c053006e328c0be8bc6806f014c01b85f70d1617e434685630ad2159c33f8bc529e22f3c5e8810117ae06140c197a120ba13cc1a08bdf17ca2fec5f98bed056222645168a5514ba00b41a884fd0156276a5efc053178a2f3c5e880cb034230d25ebcca30e1e30b25e8cca302d62fac0658c4a979f014c651868b0d1a2f0c080816b179b097c6224bc599462f145e3cc4101ae312a5e2c0530d161a340b5810117862f1406580c918f52f16a0e8bf0978700dc2b48567235d2f060a7941880a7014c0688cc88b2b107458f4053978a014c5eb8bdf01862f640658bc1284a2f1c0d08bd517822f6406b825f179d014e8d58cb507062f146518bc900a62f7cb918bc117b2035c5e7825b179a2f0cbb0853b0a9e15445ee8bdb082a123c2ca4bc397862f14346867f029a5e1c5e8931317960b64157941aaec3328ca0c8bc8ae47032c5ec51ab978a328c5e491ab091e2f7c5ed855119462f240a39419818606ea8d5ccb507062f645ef8ca31792051c02980c3196a06045ee84bb23562f6a651c0d52e46506412f8ca287630e0c1d8572381a6035463d4cdf99be30a4a218c3aae171c9c39c977f01455c1e963946cad470f4488c568387aa4462a48d4910e3159be6368c511839596e075871eaca719241455639845a44728d4c04b235145be1ee847122de12e2610c13b025a3082636c047008a31b2af2c9e11676290c59b953516714f3688a8ba499734f3465c541981aa5062a9ecae1222a2dd2843c22d210d32d665a94ed196a5794490549382565a8aa01c1410375314617a8c50a79b33342478c2294a328ac528835113614c16306869521c94bde671978b199132ee662843d19754aa634a860d2d054a2e0a09286966b2cd40ac8ac6a4e31a2c925c04b009e12ba4f3c9e72cde27828f2d2f7171946be0249270a35303bc86151a78bee179c217510181de50c201cc049007132b62b48567006e5c2a64ec083019e0282648c081014131e620c80a694eb034438c4a71808a083438c49bb8dd6061c37649ab801602824d0c2492551264e10582e103dd22c63cd90e0915b179c33f953c900319fcbbe86bc8e1f31e40cd819d17cd0b5e024804d04ed017e33f86bd0d7e052cbaf401780be2aa416b88b1002e2004bc3870f0d1a19fc1b182d902e6062408597070ac632b4456825f12ed005e40082d7116226ac00b8063235e264a00bc9a10bce005cbc4867f0e1e1af435f868b0d1a1a142b1856726f222940a5947b2f7652d44158d49031e336a4d5c8b110022684387867f0d7e1af411585e7002e5e244b388b293431c3cbca48f5829e451a456c9a1135623d444286952b21200602f8c9d115a0db416b8c9d192220042f785630bce15941ad89bb14ea29c434a97970cc229e264ec59f220131e660a81a117d520064588c9114f617e42f782d700be15941ad8c7920b2200263cc2d71162324453d835b0e1e017c64e836d18f14406387978499575c8c3704c918e1e0c2c6464039807215a42b3809301e200b2456c5ef0bf209bc4568caa9913056427d924a98d7))))) (q (q (q (ReplayFast.packedGroup 6 0x4684920822520b61aec459865b003a18640f255ff96da280434a835723915696009869f2b4a5d7c18f97beab4b4b0c31d85bf003a006400d806303765c648d0836d2756059a83ec3d105c241f2aaacd2f048a3c0a856c695215942c68589090aaa713142aa551d8abe1a641478822aa074834b8f4da7808e369aa73c6152e39538e066970aa11b1a3c846475580661d5281ec0272079525634b96548657117419552358daa48d2a43c60d2a05412e293904a8f7318c43dc50618d3e4182003c12b000d52160758cb287630f3c1d853f58812554a622c36518894ebe103948487f311f41fc53998ace5c4a22cc52b08b14e3e15095a4862b1a7c18a52418d3e4902916c69f24594cfe34f938ea65f1a7c9cc42d58d3e0b5296fc0431cc14a962949740a51b1a7c99752058cfa19fc34082cea3d71b34a8e507f8d3e555283ec20f2d39417630e96969fb31aa49024fbf891a4cfa771d40b20f93b8634f905c9dbf0a44b404edb8c32538a76cc60b275d3b462fb94949d7f0d249fa4e4780260fb41159166800f03a40834003882e001c39480a3000600348f54e1781e204fc090926502ea05cc81394a702cd372617a91d89b4f0354b514da1882e3efa2eac711203a0a449c385d50649342635494e699970d74a534bf78c4641fa0f9c1f3009e01242288bf70a66101ca674bf783e62fdc813893897ef25045fb8ccb09f223fa665c1f317ee2504031806111fe06ec00f80670742332c2468049009e10ec0258d0903663b7c42d8ed91c2e05c4a438dc90f521ce49994d09999606cc76f84171a1133fe20b8cfe9b3b397c0d08db09ab706746ad4d9b8336397a6c2c159254a44ca5fbc1f3009e01244d3c3fd299d243e1af93f8919b24e427d895e8f6717942f5845283e7259c3d981f311fd1ece4879789080252b40b18153134e257c4a4886f2272238a3b0d7b11cad106e07483b582564da20f9c941122e18cc48786c9009e013400f804900ce104422d83f30746367472388cd1b4e36846c28bf71b361ecc3db853708360e0c1e7880f109212340e0926721c20ed43b081f29c8f116c0258e472f1606cc7094e4788b63674208806300c2067c72a8e47083a06ec7674e5580c200640574e4780c601840dd8d069b4b1a042574d9d8092012c6d24ccb8092012c7688d9d033e39224d3d789003e019c20086232519243e4d38ccb121e224472388450e223c1c4334e47809e204c87089251ffe22e2487cccb1282269cbc48edb121e226472a85411d7e018c03085371c8d3956487894100c6018477185371caa06ec7704ee3934e5e246658edb11323afe24088ff20723afc0a9834f20353afe81c816311c5243e76d89411996269cbc4804900965d7429b8da51132118c02786971d7e243cb27890b21c24b7c4224ebf8902012402586212b5e40e40b1817702d63afc1ac834f10c53b6e4a089a70092012c27f845b1b4b394c6d2806300c2013c7ec4ccb934e3b8c309894109fe3b6c0318061009e01240258ccb08b6394c6d28fd983765d2a665c8dd10ce0d4466586e49dc7245c4a08edb134e5e2403180612f42120447f903902a6238c771886e9db72504bc497ab1fb223dc76d806300c25e727ecc2971282269c2b19789009e012c27f95ff2f5e14dc48c8fd91cb61aa42479232af5f1a7cabc55ff934e250427f97892eba3b6e29b84812bfd269ebc489a72b563b6abd5d7890802058ca564edb9282269c22f85632f1224a40318061009e01240dd81b31db621dc29b8be706d95e8e027804b2f55269e4a097a300c60184024804b23ce5ebc4d384631cae36a40dd97b1833e3b92bd7c01d00ca078ca0e57ab890212babd4c28b11dd5e8e8f38928af4314dcbced75d1caa391e0dd8eda88bf187c99c444187e6117c059844099ef33dc20c8e46af1314d4bc48940af17018c03081ba9cab01240258e54af13018c03081bb122e0124025975d1db639562a08da7033e395276dc04f00923b846bf843d1db55d7602780492eb95c7611983512e3a01ba972d6a9220a0ff431c85670aca32d4a3c8393089e114c8d3825f1856144c972488b80265aa4882822b0c720ff4445844f2bc20374837867f0d16132445284acaf0b18ec4e8902283ab06fc0ea444d889a112430042d98d3e0b62bbfc49f24915df606d905aaec3050ca16932527e55d1630e919c993b091c64e5491805e52421ccc383079e0e62b91c02f01a21c6a9ecc22505964f649af56ed87ae00d406a81390e315af60a5810f0d3e4d7c1f486b9096e0e2416756b7829e15442679481092e0b3ab3fc53509554b860d992e12d65541612480a49f7f0334a364ced87ae0f7c7df443f806200bc676432b87e618b421f42b39712244c1a682331712074c308859f06560acc3bb8767049a541413c8b930c3659ce31d865c85670a445c486990566454e184913486572e243088b9506462594bdc8251869a08cc14881d30d32184441d88391066265c3b38775208e406412682512f460adc19583db042a04d4b2d510380261a248a99102aca33b341ba8f60a3db050c8f693f2abe30bcc16e869f27e54986019926085b71a7c14d82daab1705bc0b6814101ee047c945809301b6529c060902702cd554e11d80bf01392b3e234845d159d55262cf86baaa7f0cc407b8306a2c3004c03e916104561af2a49c6412a96) (ReplayFast.packedGroup 6 0x1e7e2b783db0f3d5636b8c82d4a5cb0d7c8e046d98ba619ac36c84d49117222c97295e0a9cf18e49f854b38bb243648d9546b82b24312a0dc29903c94b8623492e0a717395c96a8ee4a6234b54722530b8d3e0c5c35e52d182da40b295fc3670e0d4af614a831725325ca496152a785220d1c19252118816566a41ac549106a1b9287ac16f1d6142de038832090470a3c365847b0232208c3bd92c4a14f0a5418b82d8a097168494045838c5608cc13f83490df2170498888170b05373e355834b052642ac98588332ec5373628e9514988b190411c8365040225546229531012609da65fccf3082e37aa659cd0b1daa105c7724be3844e08b416c4ba1851202f4598c7b30cc12b4e30484692d112af630b90b695770d548e44a978522285a4cec5b12c5d254627980f5021d252e30d86370cb5250e0748cb2926700bc0679118923f036ca1244bf82620f4c24784be91f318243fb85831011237e068946c9177429c40945d5869e175208ec481204a149c08e904a912751ac09047a5a8e6105c3d248758ac61a74348485fa422176242ac5d90df643e486c92d0906f0864b7a47f5829651d23ccc22305a9176642586fb1096176487c46c78b661a9634e86bc8bb31aa4355867310965acc3fa879921c22e2c3c685db0c66176427c8b4d154a311487a86c717422cc4192869b068a463a2ecc6330bb61aac339884b2d661fd43cc853b0dea1a943c684d10bb22a5c29a88371f6a0d9456945d990965acc3fa87990d562a942ec884b21c25acc3fa8799171618cc35486ab188a361436347f5909620f427d92be8f331e6442a884b0fe91e6642f8855109643843cc8adf0df643e440986710bb22aeca53895506ca0a741a28153036613741bd87e106121d449c547f5a1e61bec40986a90fe9217e425878d254d215644a86a590aa1a9442f86e9068a212c870878d25d64674bc648559096215242fc6a5109646ac42ad0e12d662e2c87986fb10262d343548aa521ea2da2427ca3713a64a04581476b8cf20c9a352c4f710965acc41e86a50ed6207c87986fb21f2199c2e686df0fea2d7c5d090f51579207e425921a8ed7212c40946a59096204c42590f909ee212c41e85cd0d4a4af437d46a590961bec42590e10bb61e3433988370d4a1daa3fac5b52dde23544758a988f630d7c28c476ba1c22b7cb598813161a23ac54346c795a62a1487a8aec8d4b2c2455d45c1846618ac13f960d049d12ae5e691632b6612aa2dcc5e50e05102604780ae83f307e42dc8be283ff18fcac690df03fe04744ca84092029047631f958d0239163e81984528aeb1b2cb50442b805e00cc01a80311b9e33bc2158dcc88430fd48f742b988420ae42ba4423898a239a15cc2b90846250c4348357197d134e31790c08847108c34e88f909a621544a885c10b7e471c33188290d85134e4a8941d0b7e215426584cd0a26198c8898223269602b403e42b9929618a421180330062134c34b8355268232fc41d8839128645043ba869d05720adcb1f930306120a3433988df11761af42cf858f03da0d9417f424b805e00cc13f824a89a723e442a86070c5200bc01988930d3e21a41ab87f504fe250c12586210ec61d9c3b5883b103e1b9486384f70b3e477c352842d0216134c46f835b02b64cfc79c88290329134e82386070d8e08cca7384d32965108e211835710d11d9611283208aeb10842ba893312961d9446f87b10d4e18bc8708845203a213c3368325046621a2427d5e710d11ec64b087698a3e46d23b2c855272a058c019886911261a5c78388390eea255498188ba8aeb0d141ab834b10ea213ca7c885e8847184c27e941b084510864a5895910d24ed498097132d222544017803304fe092c3b287630ed21f943d885750842402448f915921c22672b89c27511f14ed61a291c08feb15d43fa93b48aeb18142ba4421805e00d41f9860908ba1082858d0b1118d43a608c90e9209d599eb3394ceae17424ca9d56a38afe3a92a19c5bf2865108e017803507ea13f4211563f806600c41a7963e8aeb00cc01a85a10ae932fe30686e1197e5a8aa0dc7af28355a8e01980350d2a15dab4ec355069628a2b4bc2252be3050caf85421a8420ac43ac805f8e7a001a009c01300bd46a600991a8a96b004ca5a49a5802626924cfc013133d5a060099790acab004cbaf55a180265682acdc0132b35520e00994829063004c418511b8026446a08ec01302394e560099394ab9b004cae65575802655d2a88c0132a2158ae009962aaaf7004cabd5635802658d2ae3c0132b8d5676009959caa2b004ca8a5539802654e2216c01308590596009816492d3004c4b455138026544a867c013219d53e600994f8a9d3004ca7454c1802653029fbc01327ed4f4e00993d2a19b004c8665277802649da4cac013132908fe009823e9a93004c6a44977802625da460c0131181221e00988869167004c45951678026459a414c013105140060099000a1cf004c87350c38026430a83dc01320f541be009906e805b004c016407d802601f2623c131188d4b5e0b492d6ac9f1ee44ef55a5882e33ea96bc16d258618ecad280e301b601cc33186610b6a17b4b27906105324b5ab27c63b0cc217b4bc28270a63703a498d55a58d3e05b4ad2964f21461af435d855120b5593e009816d258618ecad2869f06da)) (q (ReplayFast.packedGroup 6 0x5c4e0249712af97513c05753538c8a56ea6a9c21926a5005600a8d529d573ae476a8eab1cea3b9409a8cb6af933ac479c97c786e23ccaa62d07929895f1617083129fbf3f7c7f583d51fa93f7e1ef83d11fbd3466997969299d333a406680d51a3133a668080d11d5d339e0638ce901a2032c6734ce99a0e03146bd40c7819a03540638ce8af8736a40cf8e569b7704e40968dbaae53012406c807ca76f031c6d451eb844608a416c4b978d6247aa55ad2ed156a2bec1498afb156a2e5cb948327276e480a32ac1b7037201f2329c6550b9a194abe0c5411e9538de6858dcb1c6e3872bdfc4fb10695ef62f485fb08694bb6370869525d95eee05e80e4af730db4b2857b184f25ec2bdace951dca066c72b57b192da5ebe1b9836f1d715eae7b783751dc95e862bc862499632b4c658881a812f08ec04b8270af3b38c41ba8e12837b06f40f757918c4a1022bc6c04f07c601f26ffc19f1bfd5e26ba5905920c55bb61078c8ea8eb0134a3a5683905a4922b24c24513f1355e0208d56ab2f03a408d4c478086311a996c24726595556731819f1b6d541e1238c90a9ab020471b5475a98200b40e190629ddf3bbc1b98fa0a7db011cb41535387b600f275ec36f1d794d1e39c96ec8133026413852d18c3a447a81dc69d207547c67348728a1d3053ca3a475b882a1d6a65bc3d7196d42361eb83830f4941ae2f385f708653da649a811e9e63427c34f89349e2f1a7c16286909d57011c0228eaa9e2741acaf84f119e263c4410b82091e2d3c467898f11041a3cc2789c20b043208547894f199e3208247994f0b85e65922747c60109d656ea739d347073139ae020843d07a25352734c2192b2d37ee14e823e9aff1aa48744d65854a42326aecd751cd206847064d539bf639ac0cf8d64802b00540ce819b1aa524d624d945c801f003c49a819b1ab9003e73989351afd00264bd8009001e1e9273ed05b2f7e06ea711c209042a388a71bd1f1014136f609a871e9b17362c0d08e7c8b2b10742ca4d378cb20a2a4ddc69b2c160a2a3cec79d0a2a36f22cac59502322a2a401c9bb1006350c20a8d369b7b1a6c3ce86eb0bca1c0c2a886bf0d7608b40a6968f1b79200e20b84191fa11e763ce814d100606ecb9280731b7b20b41904cbf9b1239ec0d08e2e93773f2469e841d1fcd200e6de879d029a26ec34d86cf03764bf428b8181030a143c0c3807500e6018406d86ed20a246ac2f285e70bd617b43818705013a5d8471b86bb10063da41759457253a0bc40f5859d1a2241c41c6848b01ce276c65f8f0b1bd6395c7c994211e4d32fe69f8e8f197e25ec23495069d1f367c74781a11c9534fe69f84171f993da634d86ed0bda17ac2f29051280209c481193ed20ca1a3c77cc391298138de03080732092422c24b849d05d60e44a6083209a73362421e8f468f3b26ec3ce8d391b7b1a6c28b818720a240d269cc69b0d7e1bac8f386232b6526ee34d816f25a11e7634d879d0e0a17944dd4cf399d610f469c479d8d361afc0a7879d0dd6479c8168623228e06ec0c1836102fe01cc0f58cf31f9234f47858deb2ed23dbc7f382af083a26ba679c79d23ce1a6c37586bf029e06ec039902d06c207ac06d80c302fe1b3c35e85e726fa060c8a38cf31b7a4d4c7998ef91c6e083c7b45353a6a64e7e10882151de94d4e09a8f691c9647761eb80029ed300f499983d70e7a3f446cf872b291d33ce67e8cf31a36349469b821507ae00f23cec69b0d7e053c35e91dd0d9e06ec8a381870302061403980610186036c376905123564c342f285e70bd617b42468703013a422c24b849d07224dbca6093eb1b7e34449a98f690f3a34bc1b78d249ed336341b78d928f3b020405087290f3a1cec7c58f691bd2521474853539a3636247a38e7b0f3a507a688d39f1a2255526dfd3531e9536f66a58dbf034236f23c2c233069245a43c28ed8ac070d4411986152c060c92921c15921f6411c921900cad0f1ac423d84fd09b559e640986ab2a3a2112669c4c519a5582630487f70f5e107cb43864ca2071a7c2b2939693571a3488147598d3e58220eec6cb08d20fd4328881921a259e440741db800e1cf4395875903ba076c02a89aa800310541eb80d108e21ef43dd87a10e4e0004a265785838a078abafc5f70bde114a996c031265954be06d9429089654baac1c3d72b0611c2abec3df08e554fe2bf9022a637123c98d530d829e133a449d4a712aa0a7411c836b0c8a0bfc183826f04ee54fc0a180dd112646ea899d13302b255f2684c291068e1a5c68447ed8fda15228add30d0c9642c2733c6412a9537de8ad837b025a04ec2494935833a24d26b0cd611cce067c6fb575da03e4302278c50709e15a8601196a0ae9707241015729956a04645cb4d6d8222216c0cd819f1ad957866bc95e1078d27be22d89ee955b1aac35386a915595c762a18e94a56b11a495a571381ba01f2b7aceb91ee2150c7b751cf8d4e473ab77c3fd0c7e114ab50c021054d5a7e2d08b38ad130134110807cac5f5784aa383a12c5d58fe0e381e88ee70a441a68772865b08cc196535ba6b63fa295ac45d13d92b3e124856f13f12b0e55f92b515f92afe5678ac308c62afa74fce7b1d2a192c74f42b394be28041598ae485af17b42f282d6ac5f071c2c351cb8c22472ab06c5b32d3d5786014802b054d) (q (ReplayFast.packedGroup 6 0xa443a82c3021d2c5e04a945902961b443fa93572092133cbf8948323fa0fb46a78e9f17f205fc0c48c5d20da14ac58b8b2f16731a7c16486bc965f3d2cbf8970b0d6e5eaa58bcbf91006150458b8b2f1672066c1d78e2b0c96393a6aacc5d17f32fe47f34d4f8d360d84b854bf99e9e192c7fa4095812a14942a8854d17f21a6cb5785e7289e353a430c8611ace06740cd8d549ac31a6c61ac0e11caa45825fcc095099a132c2a685510c922fe40c992f901c2556400c91610d3e5f4a5fcc0950a9a154429286d10326022c6a794311ac2388c9bb8bf91896067461a4d618996154436886491ac238143258de11af938166b086491b163786a0493769b17378474f4d61a0da314c9bb4d4f832630fe045892d925a35846b7819f1c090256324935720920a2c82480952bae57549ab97f1187e14643d881870d361ba4a288e091a9e20b4b1b869b26ae227435c8d7b1b163d2a704c6d1089220b4a624d4fa6ae412404a95d7187e146434d9451030e353a6d7d6fb1ea530fe82480952bae57543218daf0f3a1a6cb57836106be064c2f585ed178a4be4229802500425b3c2458c3f0b2609c26d7c0952bae31749ab90492fe257549aa819325f23f9c368885b26fa41b474f8f4f0c9606746d74095a0924d5c324828b1c12061c04a882d24925ed2711d06d2f223a7a04ace09030e19240c78ce90a62143c9ab97f109c2137c82486d12d06353c06090dd105a191401280950e0a516cab2860104d22044bfa83ed0d724dbc68a857b1cde366c7118e051cfe3a4473c907d1ced388e176819b1c4633f465b8e4aafeb5fc4bf9869f06c55fce34886bd057622726a7cd4f0c9624b4aaa8d610d720dd473f57f18c9215942b1977b25ed5146a188145289e51441f692f69c1319248249357051614c4aad8f051c121a6ca2797f10326022cbf986b9276d5fce8368d611d3d5fc6b57860323ce1a6c58c819306c20d7c0458a3d157e216c3b9892d0a824ad44f04e098a62556c7828e090d721acca27819301165fbe6a7892d06ea5c0a704d55b209241b474f8e0903255e460ce8da89c13022c2988f050da206746cc87011ac2513c78286490d3a5e426b9c04505da346c7a28f331cf6082c65b4d61833a066c6af4d4f9ac235cc0ce819b1a9d35ce6b981a11c115fb606e91609adb35b47754e6f9d7239d4bba8ead1d4a07546e54d7b9c2635ec0d08e6ea76f5eac7a54e019b960dd46eb4d9ba76e39ea6b6cd9b1d35356e1c8869128ae0bdcaba86bd00ca4dba42dce011ada356c42d57eb8b7a01f2836d06d1d613a6674c819b1cb50b061609208a7e34fc476884549e7f192c79f57e9880e0ff428c438588724d841fe83e91dc60e14227409984e202642fc9334af3b02340574d8baf3a0dd46c5525ba9da496abf3d4ed234d52a621c8025080652a277cd68109d63be2bf2c4e30a315f8e0b18530afc3424c16281e50d2200ac24557dfa34e062c83557dd84fe4deabedd68904d20392bafc8fb09e9506e82c974b05b13ad60218e4c886f179c2fb843685a7420ca0d82d29a0b1a343458eb49a075304841412381de048a514ca2908d228ca680cd051a020dbc6814ef982c213a477c8690adfb5bf4271935503215bf69aa81989aaf010c6ab567187d25512700cd6d1c01596e1f48389096d55aea878eceaab741249aa544f828a513a757c22b2e2534761ba8d1c9c4b501cbaf4b559d5e389258ccb1916aa2c6422e8b36a89f1b44a2f4dbb85fa080a68acdbb1a29461e1f283c8a1870fa41d14f3d9e7a0dd47655069845654a25aec62b16b93e06a28944f02cd3db63228270956f439c2294a99956e118c54c4f559dfe3e442b78f809e7f3b1479d83751eb53cde303860b2ce13cbe099965a9daf1a5cb8f4dc3a60e088c904869099e3008c79742ed806200d40178cf084e70bb434885f904e536e610f8d0785da5d2a674cce91a0d355e0238d569a2b34546dc812f1b8526fe95a89be947b19245258463147938d679f83751ebd38c629481669c5338c409681391c52192c71a4ce981a633a2683cce901ae033c6834cef806200cc0178cee9d9f0094aad4c3faad641a4153c1c905ee0a9a4c4c989187e27e26e3c49d0b3933b61e88cec876b3b5c6e38ecf076a384a797c02702cd3af62f696fc9c6304b409c8e309d4f08541048ea69d6b04048614dfd8ace461a035c17702e201aa6a6c0431a99359e6b3819f1bf937567b68dd49d5f3cdc7aa83731e5d38967578ebd1d69101622a8451080a0f1a408c0431c4901ae0358810afb3066c7444dbb826636eabebc7910a0558feb1f81e90ad21a42beac56f048627e27b6cf631c623db41ed821700793cde1b883751e6d5a7e1b583049c4b011c0228e249a9b01140208d4ca9375a7c59b4ce583363392751c62929353706026821d00f901ae03582ad055e3a8a408c8111b860aac6e057d38ff60d8c322821d04720da413b57d181b6500abe7d2871cf5505e7588d89033e38ba9dbceb1033638ba04cc09902cd1e866cc8ecd033e39121cdc3eb179a4dba001c41728e6000c39485a90f420e6a7a4c0d1018a36a27a1c031282d38b606880d51a15374606a93b68f4b0f5c3d24d15826a04cc0958e0a9a27344c1b88d149aa737447a48f431e5e354c7164c919a7a32446d457cd998e02840408d9e9c6f360468580811c6d) (ReplayFast.packedGroup 6 0x13ac9ba91bb19ce2f3c380833704ca4654ad784390862180c310908107265534bd28ff90b120e0417b9023033233bc1a28d57156a59f49cf8d37276e118c236966c9a6f3d1c1ba8edc956b2ad450789bf84fe505a132c095121a138c45b83ed261a066404a88b70da219241f684cf27fe2434274937528861ae43599049261a2f3c19b87010a5646ec27584e3266a34dc7fc82650dd617b41b082a7854e3db2132c6d10c9218941b18601265e09944df4d37812a22dc368864907da133c9ff890d09d24dd4a2186b926ae41249868bcf066e14ac8dd84e323ce16cc7fc8363252e506c4dfd3b72e06505c1ba827f1d5a26fa5e7c52b16ab46ec3d0490d916e1acc04a86d10c920fb426793ff266a4c3435c94430a625754321890d16aa05ec86e96c11ff225b25aac3ed08724d845aa8ecf1dc5243645b86b3012a1b4432483ed099e4ffc99a930d20924d5c35c9443121a05ec28c86ed1a6e4374b60896d92da5ebca0b490dabaa14c432188b70d660254368864907da133c9ff9335261a2d54768890d2b765b0422985ed179e3fe41384d4798ba5d6a5aac3310331243635985630b664cd4b6085311d9e56ecb6787b2916f0254486817926ae351c7b38095121a0234aad86d10c925f9c6df919509d222dc34f86b702ee1fec5fc8b551af6382245bd3572eae1af499a8e2902a200b445b84ce9b7f41249ab890d2ab6025432485312baa36fc34f869b0d6e1fec0bb8bf926f609fc704d06d2f8226d44b64dbf8c861b44b414dafa66a37d497b4d47812a2434824979c921b556c04a94430da253142088f67121a1c049ab90492dfa0664271853121ba3b3ca27867f0d3e1a7435b8d151b5e097ca1282691c1233a46a3842903d636fc788881119da34446474daf8d6e1a7434f845307ca3b0ca228259212e36fc68889f91af636bab7ec17b066210d421c97e70c46202c1b1869f25a55bee15d8362a98b4124a6296fd298a41249ab923b0e02556c04a86d10a62066428c869b2d074374a2754c5a476025419894c509d2138ca2893572eae1b44b4092d3a5a61af2a62d23b012a0cc482493570e021b44298944f28a31a7c34d8362a89f1af476881512906114c12f936dad824bdc99a5247af863b9291dc6450e0938a635e869102a24db2486d5d50e0a138c9a54095812a38a428f85250aa2153448686d109965f9ca27808b248e1acc91d970aa48f5f9c83e9246a89f51644964ead9d7238741708eaca48f10e40cb83a5167200a4a9d523ba12610e40cb82c30d220e24245507d8d3a1884993909326be1af2486ce29099a132c04a82750a9a1544368907d28624924a16802901f221d41d291a7265e243283ece290aa2149461f907ca3fb10e431191e7086a0ffc1d2507d9c5215342a881929ecf10049234e29a0924d5c3249355105a49241458e290d723782714d04926ae192404a8e29051602ac32297570da23d9c295922f2b8e022c3408487091217b431086bd005a3db41f681fd0b953d9e9ab90490c92025414597f10c8a1c14416924921ba4d54298892d089609a470486212f4a3782714c0950c8a1c14416924920924d549ab91fd0a1a14c471486b902a2520c4d3825f1bc138a604a904926aa47f428685310c8a1c14416924921ba4d5c208864905165fc4674892d089609a470488110c425e948368e9f1a8e3c447148fdf29213a9e0a5953b099e1a7c1f686bc9cff40e421c95af090e0fa491d4d73a0fa3d4a692cea7050335cc14083751a4a3d9c65b8e7e9ae735cc78a4ea79daa342c7588e751d4e32da755ceab1a1547f621c87f503252436a2c9249121a47e25f4c67f0d1a1a2c6a4470f8e1e2fa28fcc3630329453e4b697b12f8d41f678a858b1e8d39e63258fba9bff062421c4d7b8c963bba6b5c2e11ec135666bd8d59033a37fa6accd6b03363562731ccbf0c96398c0d08db6930308ac73c40959302154404a854d032a51642928c3f032d39e607084cd09965f2a4c0c64926ae412414589809cef1af484982ce930341249aa9357012a2604817869b0a1e51442988e7907da133c0a5819125f239da73cd04926aa37824c0d04926aa26040a59459099e0fb46f04981812a2604295904926aa4d5cb7e808b1cf21acca28892c9cf341249aa8095130214acb7e808b1cf21adc83697b11b1539e6824935526ae51446f04981a0924d5428c8c5d1301355628c8d549cef3894a27892c931f0dc47b9498197f21ae47ce97af1e9d25e6481891109f22602481c903131e13f44bc4e4f80ca4582725cda91d2a068472b4d9d9b3a3a6a715c3712e213816bd897c89beb03848b04de1a0da3a7c0cd97b51b36192c7314d6799ca3b326a3cd1b1a8e192c69e4ce5a3f23a2a597d14f04d2167258bcdd31bea192c6f549bb833a366204ac6d1012a26ec70280950c921b440c68b17137606242658b2f28b21544292851f1ace1a7c08582c305922ce4bca859f20d219143488705091609641c6859d10b621846728d7c937702540c68b1702964d5c82484cf13760fb459c8d6699cb10546bd8415083a339467c4b17812a2c5c28f85250aa2132c3688de11c0b47d46a74de18da251640c48b2f0c92359c34f810b05862ce42cf8de128121a426f0c92d1006122c1c686450e0a09a42ce8d7d96422c4c58f87b9164d359e86e8362965f052cab283a9243e)))) (q (q (ReplayFast.packedGroup 6 0x192434d89772c2625d4b5791351b66479c74c81f3266a17942f584ed093a0e446ce816d05ed36768dd809300e600b40e4936e85ef5abc2f685e505ed25de01d848109e617acb57403b866a00ec62e8d9d18ba33746aa86b3099219244bb8193093606eca33979b26e24df4991826c9b3b05b4af149778326519c6ce403b8d9e25d4b57869b0bca17ac01d89771d86113ca338e7f8932388e711819292ef00ec34d96af12ea1b3c24b849d0f6625dc711d3351c465b024bbd6af007612743d982a7a8ce064a01dd1352d5e17b42f2869b12ea1b3c26484c7054e00ec99a835f02da059c04982f781ca5a24138403bad5e179438191e7099219241af81930376519cbcc88970bda17941b68271271e0bdc01d42a7ad5e17b42f2869b12ea1b3c29a908b0f3a1c141978193266a0d84b6082a6926b0db49fa883086730db49c7897712690cd6bf383351cfe56bcb0f8623270205b41b18be706da5ee47a0433588725ef4bf384c9237e0cd424f849b06720d8c6f586b31b7d37ae95693f286731a7c19c93f2866b0cd40b691bf28ce3674bee8cbe866b10e49b097bd26965f9c2638f63070a3b8c24b81931d9e0cc419a937520da37ac7a04f6388724d2c0c98f630d3a1accaa68ecf06621c147b5c5351b7d3d8ebf384c729525ef40c9933502ce0cc471a4f3f8a6a3ee276ec4c91db93cf62c591e49dbb012c9f9849b10613b4e8e283268ebb3b743ae8ed4978b125c845945728965a845e24eb599ba0b424b7c0471d690b463598ed28587427c24d869f05a20b0c3488cdd12de4dea769d37505865c2a768c69d0b8a1af2466c8cd12813b0ea6996ae9d4f3174af14e998d9e44d4b5785e726e938d6b288f408837106c7a24e2b88a24624714c5f70bde1152711c6d524fd38262d2871c9bd73cfc71a4385aaba4d2c2f483849baf475c1b14dd581a25c1a6dfcfe9268a3d426d9d1e707d247f4ad94dafac7655ea6a0ce611d3a06846da4d359a6a3f946a084171f9d362e79e8f5c9af70e4c65a826b04ce109a45ed0b9217a22f269dc5670aca17dc2f796d09a3f347c20c841d1ec534d66bd8d35082a34ea6bdc419083a3f12137c5e50bda09ba6bac1630a65355e19b836c8b1f5bbc2c74bb784462eda6a9cd5306ea3752696d3850ca13496302860b13f12ede16981ea8b1f0ff49a5858f08712d0674c8ee8956b45547764a519dd6342c20e8ed493c72ce483e953b00520e924eecd11283d0b168368e9f1c46362c32582c4937f05dc70249818196035c6c448b78d7238123acc17b1c091a9606780d11e95190e7c384171a590ce618b90a70eb20e2419c4467916e3c921c7c607217e5c7a19cd54d263e1a92162c19d1b65099609981391bad02564018f6f1bd63f547e4813526d100e601c91b480d72044692400f801e3a7201cc09500d605c401c809500d605d4078814b021e09943fa843884cb147c265843929525f9c405922d02cd0236368870104c900e604a806b02e2025403580f1011a00e429590dd2d8100e601c80f10da2278c86e851f2d810236035809501e2052c087869f0da20234321852b0a4a4d5c82484cf29060fb47128453071e39da046c2c50ad21594035809501e2052c08781730ac61a3419c831d011a4d7c35c940729da05d423343398d3e563435e42c5812a01ac07886d1058a0b3c86e846c858b01ac04a86d1137e278c28f870101e2052c087869f02e626040ba86490d7a167c16282d50d1e0994bd086250b66147c4ee42c58d3e03c416282270d225f841c7846d0af60ce24f1c0f11d4e5f8c23682ce937f01ac04a816913c526060ba8173205d2006b888ec088cf200c4c88bb716810ed641687c884cb1a4419b95ba84070b14113933081332f34a238452811b20b4101406b812a510c36882650a3e14942a8854d099613344df808d01164374767816702ee516c01380e701fe03f481788752a9a200499f809908225f9c05693751f0207a4102806b02ee022c66f406ba5ce34546ab81771da6372c03583b5020e1cf488c8467019629446ba40998da2132c266808d02ce0264400c01b0d721adc6d740998da202340b380fd01fe022c3248ab50d664dd44c085ef1002026255ac177156934de8369555282e192c9234ab592d22ad266fce2b2e052ad68a7906c937f0994265854d0a3e025436889bf0d6e437455a97e729523daa55ac2650a4a025428f90dd137e1adc35c84cd0da248ec3808bff156a5a3c8fa8bcf266a11b4a2b4bffa37a4db255ac265012a15442a689bf0d721adc86e851f03323b3cab28ab502a61b44324862526a62ffc66f819f18a52f3e44e87c9043e026255ac585058e0d8a4f1d4430f4126fe32282650aa215340cc80950e0a0cc4a2882650a9a15440cc82650aa219244df9795199d26fe13280950a3e1c141988ecf09961534368933502ce52a4ab286bd0a4a516c2cf89bf04b216744eec8031af926fe13280950a3e3b3c265854d02ce52a4ab285512d820064292859f2886039445985bd100626fc4f189d92c9e27724b6c151099d24368818362916f0b847284603866a5bea132c265012a05dc45b864907da133c9ff930d0d72510c7fc86030a56022c4b646038d661b4499a808d21ba059a236c4e92a55099645b80950da219241f684cf27fe1ae4a21930d1a2a41249ab859f02a62434274852b09c6) (q (ReplayFast.packedGroup 6 0x43f2486c25504c21802380c25b21bd10fe7748e5b033e36b20eac607217e258a035d6ff0a3100ee03592f7007605ec324803b00d64ffc1f6979b2d12158c2f794550d7206340c78c8d18e6319c61d8c0f2f3e0752035c03b030e01aa215c4690c0510a691486e4884b366472281a11d150bb66ff892c81773aac6e5406b807605ec6d986b300d600ec24f849b01761ae426482ed0a321b3c6d78d8a873b439c69042ed80961b4cabc8e6327e501ae035803b031e02ec6d986b30d7213241f68649156a366c496849d2ca2012403e839d0d9e1ba4287835f06c2422c05e853505da5f6cb4f962e873b36cc35c803b01762ad46cd96510d661464abc8529065e0a061b68be706c501ae05d8db3007606340c7822719de17149d382210d7234549db8ab5093a01aa05dc0bb1b661acc1f6803b0c92145c14085cb073a127c670849b099237ac48693f285db0bb42e5439d807636cc140818f0a1a05ec05d8649125a0fb4264804900fa2ad424e85cb2f7614d4176c63d165d0a066d9803b0502127c359849b0442145c2648ce11b5e37ac9f9933d06c50a0601d817b125a36cc11082270076063c0bd818d01761ae49db8ab5093a39bc55a84f7044e10ac110807319ca0a04214947b004a03041338c3d08990a064088d15050102ee01d850d02f6063c0c68db30b8a1acc26483ed01760bb4025849b093e128403e8bd701ca338405c8edc85db104435c839d05da24b21cecd15087e3b947588dcb1d72342c73a8e1d11be08540218729196e1cec76a82532d450bb635c8d150c4216cc26483ed073a0bb4219838b2f6a3394bed881105010e762128ce5156a099c29a86d10e02496a05dc03b031e18846d985c50d6613241f683fd08660e7473c804b093e128403e844f08a202ec2f88edc9cf300ec0bd892d1b6600ec0c784c907da0124bdd807c9bff127c6708dfe9b6700ec0c38db29883310428c4c118266099460882f69b6700ec0bd8db29cc75894b154e2992ea36766ce8cda9c4b46ec711d6bb1dd937fe6d78fb89bc3120481c4db39bc2127c6df4dafa6e23da26ced68118b935ee06891dc9ad318aca814d65a9da5af258bc3d1162d31e60688c789ab71b2cad34d558c1a4bb26a9c29d1ac9353e1798f129a6f13eca354cdd8c3646725d0c63b1741160e3048582987f0d6c81e4bff8696545a5fcce251c512fb6095959697af0ffcb144bd18c725c125e7c141228d2f1695295a096ab01e4b58416586ca059259fc0cd29212c5e0688bd0957f0d1c5eb49e38da655ea4bbc6d32b8d1e9e2ff94e88c072d6422e8b3e858b36c4775819d1d350b0e017871d0e52028ca4580830f4e35a2153d3f321521a74014954c80771324263803b0d721adc16192f717f20b148138d55119a0a9c0c18177015a221c4f193f31bc10a9e161803b0d720b148138d5507fa4bdc26383852f7a25dcaae84312ece1ecc30182a6858b00ec35c92f70d6e132416286d30902584cabc82f703e62c5c55f808b1a6d2c5e24086d3037605b403984f32fe610342058830957f1ae435b92f70da639dc0c981611a6e0304a2588079e8239e47d642c580761ae497b82c3100e060c04581771ed60b14368976721ba5bea403c03b0d720b0c6aa92f70d6e1324263934b08725ef455f87030e0a125cbb39457100e0aec1978dfd096d2afe01d86b91ed5278e36a8cdd119a01f40c48177063a47e219acc5d19b50bde35b84c92d5a0bbc9f942d18a6a3382161c03b0d6e1ae436791bf12ea5abc8f385eb206a0b4424090272c2613b4abc84f303e65d8424e816d07220584161883100e6355c5aa42d180761adc8df91e7206a5abc2f585e5066a25d436786b9098e0b440c192f902ee0b14bb08497093a5d9c1c885970f660aec17b835f178a1c12168c03b0d725abc2f2833512ea1b3c35b84c905a23dac1b0835f0f3a1c0c3828193092e515c5ff8bce85a300ecb5785eb0bca0b44a3387b3093a1152168d6af0bd6179419a89750d9e1adc168844f1cfe1152168c3352d5e25d436786b7092e127471187b2858720c4bf9403b807605cc0bf82c30da612048428f05093e0b446f042c38076062401d817f199e00ec0bf817305862ad44bbc335098e125c4bb8c5d1d6a35524bbcdff2f7a0b444f142c380760b0c19ac6cf12ea353a17bc53517d900ee01d817705ee00ec0c19085066a3a9c19a803b03061b3c4ba96af226a4be4496937d112d0cd617b90850076060c8df95e326f609fc7a842f78076060c24f82f7204e022c0bb97ee85ef00ec0bb849f0076060c17b8ea70076125c24e849f030613242638335286e30fa19ad7e705ee060c32481f30a6a378405580ad00fa3b4449694db1b3625dc19a965092ef1b543448be323f10cd635983fd26ea35ec6ad91f685ef060c8df8095a5f224b201dc03b09020bdc04a84ed2e82543cacd84ef02c60d8a04ac2f70076409c24086d3066a13242638529093a127c0f9897728ce05b4b4084f30bd617ccb38840d081602543599375106247dc6d74095962e3a7c0758e63012925de0c981630c924edc4bb819302a61b4c1a28d53016246ecbcd9375051a2afc193878d22861d3c42681a52d6606cc5c14d5392ee1acc0c981f30da6039403e8ed1206a3be41b1497799d21af45fc906d0d3a56cc4018d530a822c8a17bc03b204e120436984c9098e) (ReplayFast.packedGroup 6 0x2e04a708a570d2e01bc872883316fa402446a90f316952926240922d0dd30d149c086e9163a06cc69b8d47149227ac5898f0709fe48a26a3c1b321e630444228a3f2c4e276a69bc1b3169e2cac879845b20612c765ca8b2d163a2d42140c7b3050220765c18adb170234dc40e8b4a9a6f5384319930913ed0a063d9881d0f6606cc14083b50f663b340c3816d119a52b23f4c7e916a22076b6986e88fd306cc5ca8ae509020d146088b2d0c3a4dfc3f48153208e20745004c118c2613fc22d88348fd3100425a87e90a8e13dcaf59038977f40245f290f315a923362f585f30cc11ece1da87b318220d7c25a88cd16de06cc5df881319db438454e8c4516e52efe5b78b77108a212c388871319da151a466c8cd170231045a588d5220a2df45df8b2298832e041a2893521e621141ad871126f63c1c52b48cd8992131c25a85d90e2644fc27b88cd1881304625a8b8316f2304427d913f14022f5e3f5871110291ece1da83450f662f5c30d91971a8e2b6c5b78d3716f9351e30d9197112a13dc25a8d4715322dca6a3c61b232e225427b8345096a44545afcb5f24652f5e5eb8adb1a2b44545b74bd78992131c25a8bd715b224e40d98be50fd2151c27b8c419a2a31725ebd11515c631045eb4d378c5e473a68ac61d070a59ca3d9c3b5098e0d1425a8ae517062de464487b31729322627d8c890cda48aa36cc6e50db21b8a677c69714ad33b61ad937b1e0e2952620c4fb126930f6355867a98230d7c5ca48e98b7e23a23d9c89506c2145c3d982b297af2b6456588d5220a2b7c5608bbfa17643821c2c61d0b7e5954056838496bf1a9c56f4b598c3a469253bc31d00f924d686990370dc5151618588ba876b005425a83b5126a0d7c1ad8a770dd22e445bf8b2914b62d3434b8544926b0ed400a89350d9e1a6c5ac84810a1e55e437591e70bd656cc0f98dad09e612740ae8161072200b441881c906da09ba5acc015068a54f45c94935868a24d43748b9116fe2ca45a68b1d8c2613fc22d81b310692a663539232876b005425a91d7076a4e0453bcb9117262dfc5ba81b309f6151c38985d8876b475c00a834515325b4c9bf815302da29dc1da8b9294ef2efc5d78b0d16be06cc8798ecd108a0db480e8be7253629da54cd1d7002a24d65c88b9316fe2b8469b8b7491f7211442a47b38d8a1a7430c82c1284e3b423a4c60d13f11c06308877284a320ec12897208cdf18cc30b823327264c3c8a1866f22511ba662090268583507434e85810582488233ec5bf298e59521dad01b15c100ee7fc83b52f29005601d80152f0e17dc2f38cb507265bfc6648cb50726158c2b2867f0c92131c26484a1225a2fe44c88b188b3b452c40b446787fa098caca43ffaab2064a1dec0dd11f6098a1c2c3ff08690236b968e88802b192401d808d0d9e1a6c2638ff906c20d7c8eb8d61070a12842338647286e0ef424b849f093a149c6e187b308a656ecb388587054e00521dec647098e12842288e2b27e21154027849907820ef49fa85ff22c224d4aba80732e9609da250c0492fd9119e324803b011a131c34d838523ae1b3c2338497093e127484580bb23ce0a9c3d044678c9200ec04684c70d360e147fc8dff1c450e167fc80e31c9e5b1a153c69b0d9e1674896913504524b4a05dc36106be1b3c374850f0a6a191441687051bfa2434b50840e811b023405d8527093a127c01d88f5091a0a9c3808257017e096c1c2817302f605dc408804908761924a9b952920d233bc10282291da21af47ef8c3d1a2a19f4341869f1c5a017488c844d039a0d8c3d687490c4a056c208802d2a860e04b3e946908ce37a45f68e50870b00ec1538a9901ba095c024803b0c923fe42638e6f22c10a9e05d849f153200ec47a87a081770234153817702f60e1481380ba854f00ec47a8ab5011a40942508647089e0ff41534a99807623d40468a99093e1274293825f134e14646a34a99811a00ec47a825f08a212847114a959dda36d40ce8e9c85ef037488791bd1d5e37040129663078a0d8c6a9882a858736b49088362811b0b0c01d88f5011a127c29482d1237a058c14087a085a324b412f8d66811b023416184810da600ec47a96251b5a443c2f995cb1c463ee402581451b5e4844349803b11ea388c2508fb90b3a2d74bac8279068a3fa42158a3d286a0d8c1b28f371532439454a42c3811a00ec161849f0a6a317428c88f50c8a1c1412f975a85870234153c519017731747f9408d807623d405d808d0902587c200938127ba13cc24f8363237a2f9c1b687a0811b02ec01d88f5068a0a9c24b849f0a6a4374322870504be24b45eb8ecf2a9a188434e808c854f23d48da8d8b05a23ee48da825f1c4605142508daf2eb21a4c5ac8d6916ad02ee0bd803b030e02ec8da8645093e1c1412f892c817700ec05d804904be037472d40bb8a1a14d47dc818702f606340c7850d0a6a388c0a28fe9082237fc34f803b04b2388c0a28ce106c60bdc34e8365017644f415392e68177377c33e84a12eb2339c35982a72e9a33b410680bb09420bec2468c1105863512301c49f125910ae215860308c62c72737c6830d3e5eb272dc4c9098e45846d9c6830d3e5eda1ffc3ff2ae1167613082590b3936b624096069b173fcc7f485411dd930f67f38fd51e4e3cf47f54bd782ee05ec21c4b2f8c0e))) (q (ReplayFast.packedGroup 6 0x1a63d9911b00d102562cf93ce80d32d8404a80688653181c315930880d30ca49788bb11efe0db494e806886534bc45cc8aff1766283c354823317621bec80f83289763351c7604a6b88562ec2034cd4916022ec40348a6a9a93406c57e8a330d2e35a26a3c15303360654a2c8e3e96c31ecc88d8b611a6f3104644c35706962722620c9ff06922b8a5b0cb611f392d165a28ff2812b1ecc88d809497b318549844baf846e5ba204ac8ef012a2b6a5d2d01d0e22580a04ac8ef174a1ecc5c08b832036054c0cb819528b258d404a4ba591de4bc253bc31f14ed23be477976c96af1a0435d49b5acaa1aea3cfc2130f3d23bebb28ee70a7a3b923d9c8d50f662d5c4778bd917322ecc5d7862b218221243fb8bb3141e26d4435869f2a9123be4778b5786ae4dea477cbd918ba2e645d986a9174a11ec47789b518822d5c1fb9621108a4344b7884dc988318741fe92348fb30fdc3ec9620983b0d5c4fa4bd98a662d16776853f1fdd23be46a88ef168a2b8a5afd0d909b92d165af8b4516c119f62e3867c968b0d249bd48ef96be2d147ce88ef06ae2722477cb45069623ba5a2c4fb15b213ec5bc84fb168a2d8a5b0cf970a7e3b025afd2f111de01ae9788b5f00d62bfa5afcb8316be2b6a1c2c5c707092d7e5b28b45a216211480e87112c064dea477c5331f3123562998ff2903b0db47dc47b38a663e7a3d8cb9109fe2ca21dac639076a44123b9cb4508b62d82374c2af048a26ba301ccb5083a10545ec43399fba3fdc2c58f2c85ef3b24720819b1d0d0bb61e883d71f7908fe1f68662817717543ca903e80d74f345d9403b80d602ec4ba80bb00760124025818702f61c3a01dc06b017625d403580bb0bde1a2c34686850bce19fc27b818d030e05ec28b818f00760bb426484c7047e428a176c4f7031a061c035817b0a2e063c01d80bb0d161a1433f835f0d1a132426382ed0942352424f83391f710bb62f785e70cba0a0635c8cce807700545bf80bb0d1601ac2b186850cfe0d84b1f835f196a00d4263940b0bde15942b38015096a0a0400b94370e0600ec1e2849f19d2307466786b9131206be6338ce3042606bc3cf428196be27f452d8b8529ee1dca11fc49f1a920bdc757866080d708fc26380bb0bee1324035960f1b5a127c176828085ef197c143971285db17bc2f3867f030e05ec38782c189421982153d0e125d62b7a11fc01516fe08fc25a806b2bb20d6c374406b8176131c035940b0bee179cb7f833480d702ec263940b0bee179c035423f802a2dfc05d85f7047e005425a82a70a5236b2153c0170aca2e2c870884b0e2656d4140c1f32d0108fe00a82ed16fd02ee11f80bb235a0a9a05dc4c7050202ec11f82a72c1e0bdc369834527020b04301849d214a2e0c5c08b7b260a2df2301c23f2e8208fc153960f05ee058c24086d3219a36b49ba84538bd617cc32d42c1a83a088c16042f78176207411fc2f706be0bdc05d82a7047e43745c1423f970253845b7834518822d2c46a8b7d21ca438434990bb047e2c8a1dac26308a50cce0e9930285ef0ccc24f82a7076a22540bd82810992131c34d84a105ed0ed615380bb05021324263894106c61a7c1449160866702ec15390a3068a2dbc5c1911515b50b0e024804f08a10a9e47780bb854e0d7c05d42a781760b0c15342f791ea24b2153c2a701760a0447a82f71856428c198825f0c0508fe36a94bd2eaa0ccc11f42f7850202ec15382f7076a125c24e87b30f6231747db86d5065e0cc49ba882b17af5d24a6747b38daa52f4b54833326e90ed615382f701760a0436a91ff0f620ed217bc281054e0bdc1dac4c9098e0a1c14481f300f90bde14080bb06b6131c264853505ee0a9c0bd8f3f0f62187429a88f50daa18ec32d937d001d0b0e240922d096a576437442a78176437405d8281002a0d1447a835b054e2a940d99120854f2e4c52d81b30a890a6e22d8d5881770b0c05d8c2b050213248519147093e18dc12f95cb098e0a1c1448f81125902ee161829b0d3650dc3688281098e475c32291b50e0a125c24e908b054e02ec8f3429b85860bb429492a505350bb600a8345096a1eca161c3b5058622540bd8281030e1324263869b09420bb25dfc6392ea51fa61fa901085870a043f488f504f20d141b182c317ce0db40d9837d1d961e543c985270e2240248108bbe858709e41a284b519120b0c56c89c909f62f5c89f4c89868a2ddc88a8ae28fd30ed43f48345096a2e545728c8916f12c76143828900f90ed61408279002a0d141da4a49a7d259721dacb9315c20b0e0d98be521fd0a6e24082c285030a04368829b163a0ed214dc281076a18dc524828105360ed61da88ef802a2dfa1dac3b506be0ed414086d111de2c7661590a3065e125c9ba866291df0ed41408015068a12d4aec8b9116ea13ec89f87eb21a21c4436c43b585020ed447786371493186c33048ef85020ed400a968d286e2d34570834516ea0fdc0ac882d154a49341b0878d14b64364899931309ee46fc59443b5850200541a284b5076a1ecc14dc637053619823d9cb9115c232245ba43b5850214a4b088dac8537428c24e90a5092e18dca3086d1099217ac2f6861d2b660d8c1c8869f265e422c15d829b053223bc35e8883005a595405c827085030ed43d991ad0f6612041da8345096a0a049168a491706) (q (ReplayFast.packedGroup 6 0x2c4c58f05032e0b2484f8c2318ba180c44a95e480172c3ca028c150bce19fc3768975282a002a60ac18d12e92c3e4ba82f1196a0e4c2f3818b234e3c14b57833492f732041b98c9e92eb0bc465a839317d22c3c8d3898b12ea25ec8538603164525ee65a89412d02179c0bb8cad0de2039c62e897b199925d65878f05196a0e4c8d382f11f8e25d462e4b0fa80a2c3c0bc8cbc97e712a40924beb8bf21a341ad82dd06852f6ea789062979332d41c985e70ad233025e3cca3178d2c3e2b1867f0d7650142fc868d0bce15a45e48341186e2c3cb8c8c60979350147a14b17996a0e4c6258bc914a2312458b8bea915b32d41c98905192e2f4c5f98b1719290bc633f86bf18620bc40ba855c85e3425c6d088ad1862505429d800b8aca15a4005831727de49946108c1705e2334401b867f0d762fa465a80350aca159c88c8bdb0fa21234a3c8c1506e61c3c672825f190130566268c15097e3122005c67f0d7650540a48be9213e3084005940085e3310c619819b1831002e2fc868d0682002c1788c411d01002e16f8cd1006e002c6394da1986232d41c997df02e2368418b810b178649943874da1a13e4be43874cd198ce081c6394c318a7630c465e400997d232d464c8c9717a600246034cc1844a49d24bdc97b181531863468c51a0c631069368c40986315740bc853b196a30c46684c37996a32646039413186509ce178827297b72fa465a803517b53086610908e97eb52d41b14041808e01045fa4bdbab262f6c6264be9996a0f5c1ec8cc097971a14026825b18a22fa2005c045196a00d438c871b0e4e1d7c0f793af00163184a398bca97b732d401a87192b261c9c6608c371b422f6a853ccb5199a330c605800917b9425e2ae818d0aba14ec7a1c18f197b32d466883d9196a33446648c0f00122f8265dcb77169e2e343dc8b6a98af33446648c81181e04dc06b8c571e8530a68f183cd19a232f4607931b1851313e113977a9873089c16a4c23989e30e40cd8c2297fb32ec5fe508f989a04c460a4c17808a010c60b508181161c3a62bc20f0412315a689c6472ccd34066898d00a0fb2644bcf89f8a0ef37a4252908ea0db2334b3d4449889218e413186609e333eb42a18fb29de3195cb724ec98432082c1088ef09d2f1b4c83b4e759d923c626b5c5351bc214da1d9c3d10766485c23a4d599cea3a5a430cf231ad6391242dc85b10c210546ac4eb78cae1964a614df99f3a3e5c29e8f929ac737e40cf8d629d033aec71c819b1d013a7e85a91c303c600ac1d04e0b9d3e3eca6e1c4170dd1354e7058d531b863ada00ac015007141ae133844c8c97192c7f1503d841a4fb281dc4c5253d40e634d8b0f00761afa325c64b1fe140de46284aea06317b48b6501f8c72534c330501187a60f647e04fe1895a3f2c34792769bb304f409a8dd89f971a042564fc7996a302c61c941319993f0e7e58fc71fc20f6c7e14fcb87ba3f2a705c13b1c153f2e1eb83df1f95292e52585989f8f0f641f08fc69fd71324263807c961716cc81d4a6b8d562c2c8274a4b8b765faa215c42b14d528f6525853b147a4a227f2c073216d2c5658a8ee497f711a45fd4b159fca2c542348b529fcb118c95b4fcf8d3a170c8ef4bb388f62eca7e4c7c108ed3f163588ea08fe31fc48634fbd8c3a10d27d7c815259a276a7d4d04321e53e669d2809f07e210d26a3c2371a8d3e4634f8f908b7b0a5416c43b98c7e0ee42dd859683ef07dc2de85989f2329dc35f4f8782864dca7bac8b30d750806100933c9edf1a5456e47c78d5a4cf43e393889edb0fc422a4f6b98ea1b0a7b4d0d9107a4b327b1c69712793d76206840b17be00b27abc59f21613cfe370806f0c2a27e279ec69d27453cde229842e9e43450c41f89629dfb04cc3cf42a3a6161af418e97f2847b08f415181cc9a1b343420b8efc9c873d7472182e11e41190e3218f909e271a7c35e4ee98d021af276ec8972221380e7018eca9da300c491e94849d93082c10a8f149d8f031c0628d80838b07149464ec3996a0e4c835446da7a613ca07fc0ff08d93a1e10a82171ead390611281e29b2b365472081a11d0d3ad656084ff15c539d6b8e8e749d574d6c7764ea7838a53c2044c083011233aa744c04b0286221c0924c9d9d3a3d446a28df31f3e3dd4a4292c7193937fe9f58dfe9b2f365c74481a11c85386670c83009d3f3eb429e8fb69d331afc34183029cff0facb444e6f9f3a5b147a74e039cde5f647014e798d6a1a4217cc0f905f2049a68ed73b1e81344e68983731a3939be0cd8e429aa306740cd8d509cb7365c721819f1d95393e86790829c671a5c9124e2d93c24ad45064e2b8d861afc34e93a69c2b527c0d14e0b826204f47054d53827204b471946538b3e194a4adcbcd2b9240ca3b9c0e92d311bce4ad96b2885710ac3b9453f9aa61bcc29e853f1d8937febc28270810b021c04288089bd31a7c9cb4ddf853e0c0a6e1c12f1c2936be55686fa9ac31a5434b8a588e9318543a44d538de63ea42a08ec69a9318544ed4d4783fa09c2379cfaf1f56150c764406b8bda09c2034c069134a351c6a480690cfe179c37992f100d6326a6a4c98b00d1351eb408068976718acb2284dc80d340bc0344a978d9a2a5a413c62b104d2ec67658fb10a7e3ed25b0c36d052a0c5cb2092988f6713cc27784070a6d) (ReplayFast.packedGroup 6 0x2a009c00b001249c4027804b0a9e309c49840098012005cb408013196a0e4c8d385e70de20cd2004c0170026179c37889a5001600240a7868d0cfe132c0dc9161007e0bc416a81ae807f17bc0058009099606e42a8870300262694443836d194d005e00989a5001600240a78553228e002c0c08185006e15a42f385630d1a420c0f480170cfe1bb462040378d722f243d8400980125e0a00bc68d21063b0c65a839318ee301c62d8bd3120a1ba46434009996a0e4c00b91a70026179c3788d9d0cfe1aec005899f0b8e08b4b63800b002e5a0400989a50a7619fc35d899f23c608b42cf8cb50726469c2f386f117d21a2c2b185650ad200fc0f28009006e4a7493284af013a456466d86031af9027665a836d194a2f542ca8c1a806f32d401a8c41213e3ce464c8c951832316c01b820f188d00263468c51001100fe0058013002e19fc35d822d0ac615a40f2817d196a0e4c8d38685029a17bc34585f90d1a19fc83292f904e609c200bc67f0d76002c4cf807520b619fc35d822d0026179c376800b0d1a158c2b4853b030226940c2800903ca3142009c67f00261af4009800b0bde179c62f865b0306074411496c68027004c01d800b196a0e4c34685650b3e1ae41f68e4705e201048d3817f03065a0416c803f261a180c2a88d3b1af9004e33f86bf001605fc009800b0cfe038c0a689b529de4bf429d8cbc80272484005817f002e004c346978105b101060c3800a802f004c2cf800b281e061c0bf8cb50726469c0058563002e00fc3018b25147e276c3fc891302da2a2c4aa8ac0807f32d41c991a718fa322c6318cc317ba370c60540178306002a009cbe9001615942b4899f23c659bc00982a905924a7416393ef18ad004e116800b133e179c0b6817f030e5abc1b18beb1851002e00b809d0ac615a421b868d001653c416a400b8026002c00d953b013a4c1c21b800b002601245fc8017196a0e4c60188910082227c160888f234e32d41c985f70bce10cc01f82808583116c66440418026002c0248bf911221594453804f098a44c444d4013813a10dc00b88ad0082004c65a8393234e179c33f86ed1b390106346978705a9004e04e867f086e1af4bca80170bce1bb40058cb5072617dc02093e30866004c9bc8145015605e46824041813a4c1c456867f086e005c2f386ed001615942b48567008213240a585192d9e4fdc4c54041813a22b433f84370d7a002c1f69795002e179c37685ef058237d40208175213e1c3a456c09d0cfe10dc35e800b07da5e5400b85e70dda17bc34685650ace14ec26284cd2d9e0b04bc38df505aa22b44d28c40886f25d400586b912f6261c00586b9086e505400b867f02a202744be800b0bce1ae42f7865b013a08a4bc9498798a617bc2f3865b19c6332466d8541130d25f66fa87b092f7002c35c8437282a005c33f8151013a131426584a112f60c5c09187b102e21c3a4bdc00b099625d421b8151013a005c33f953b282203c46fa819692eb10dc00580170d7250540c587b0886f005c04e85630ad21a345ed84368f6332d42b18c9f19c62f845678c668cbf0384be54437813a002c0a887c9260e005c35c94a70bce19fc3768cb50726158c64f8c0f18ce26444be82b114dd0bc62f785630bce159433f8661189e1af2140c179131106be6208c9e813b005c4bd8c52808315a42b3851927ee064200bccb5072606bc00b8437008206bc2f396af002e0bc466d4041802e002c0b9814b0cfe0a0426584a10bf2197c2fb809d23521c3a00bc1af00165f9c0d7800b0076005cbab8e28802f17bc2f380170cb6002c140865f035e064c2f396af0d725e1c34682d917ea336c30188fe802f0a04bca83090ac6002c2658565225a197c0d784cd0cfe128429d856700765b3c020978704f20d142ac8b1717f2339c3d8895700722d7447080168f635a0429c803912ea32d401a8c6318163bf466b465f8996133433f8c34886f062421b42f182e63022140c5e70bde0bc432f81af196a0e4c8d382812d5e4bdc66d87b116fd0bc6140800b007617bc2f383ed0cc24ffc26742818cfe0bc414086bd031250540e849758c062ca2140c28100150bc60d7800b007617bc33f82f10d7a317c4ba91590e0a4b8c5879081032525d6178867f0d7a317c4ba8b0f82ee07424bac1af001617bc2f3866105e24bdc4ab96810cfe1af42ac84cb0076064c345868d0a722fe406c8bc31d120402178c5ef0bce198400584cb281106be0c681ae8077131401d41af835e19fc35e800b12ea05ec17849758bde158c2f385652f0e089c330977a85e306bc00589750aca159c178803b2d9e262e0208989996a314c6648c67181e30ec6468211268e094a4bacccf035f05ec0d741d1996a0e4c2b1907c835f002c35c8c5f196a0e4c2fb85e70aca159c178803b2d9e59bc0c796ff035e2f2c6328cb5006a314c6648c0f18762f840998cb6835f59bc00586b90bde179c32d8cb5006a0e4c2b18bc725ee26240d78cb5072631c42b18a0d16762eac6178bef0ade07447978c0c85e35ecc00540418082096c636400baf0625d4a0a814905e232d41c985e70aca15a42b3800b02e603c4ab482a9062e4fbc58791a713161bc40b889412d0200b462e807f1986318c5ee8c9b18de105ca824b0f92ea05d4005c97505e232d41c985f70ac6179c2b28b0f0866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c92387c4f709b63584387919314a51c3e27b84db21ba184c6b0926d23921b9c4f98ad7125e09445b344db96c629545b88a9d06aa4a148d890ac83ab14540ea8b9503aa1424289851509ee2ddc5958aa707ea1aac38784db251e054cb8444db83aa14542848b7709ee144c59583f5154e055452e8b7709b62d3ca198cd3170e2dac411c55f0cdf1a640b244db96ee1aac3199267187a2124423884508f24bcc3db8a7321a22dac962926909b10e762af8164866712140fe839c83ab142427b833303aa136c5bc41d582aa0ccc289851509ee19bc1b684f703aa184c1fa863b13a21b144118eb30b6a07dc349869f1b661b0c9368ebb17d238e40cd893c9047208c56f89c91ede0d5c872482382b239c426c9263138119be572927915510cce2ad81550a120ccc31d89d10cde2de44fa835710450cce0aa83330cdf3acc2da806d0d06198c12c92ae8667055431d89d10a2613dc5a3866f0666184c86a90bb10262a4a199c61315522e24500869506ae1b9c49e883902a61dd4947833314bd2d1e0aa863b13a2144c290866f168e42ec6d74b47abfe2e22337cb2d13b60d5c00b434d869a19ba26dca9d1b9e2b620eaca8b1b9e2b020aac4db02aa14542848b7682ab055441684db03aa14245ba41d582aa136c2898b470a12456427b8b21153a2d8c5a4845d023218b486e8ad90696395c0ea93c92f55136e0aa8c37105a145427b8aa722b22d1c5a78b6b2d4e11ec35881190fb64e7426d90dd15c5310e1ad9240986f05545a38c370a2620b46214c4986960d5451b4c43954a2da4594918102321f6c9ce9192986f144c27b882d168e43748ac8c37158249e45454c37986e2a6c93c8ad6986f181c8c091930fba1a4c33687f70d76494c2cf956f15952d1e291855a901f2b2c5499687168d055628a850902aa2ddc0aa850916ea203c0aa850909ee30dcb594c3b953a43ac61bc8450e2220544fa480f8a1205545bc4157961231220aac5130a2a13dc0aa8157101e2cac1fa8c42901f203c61d8b28901f30dc4074c439b0a2b8a387cae30e1e2a9a61dcac102b22cba61bc61307ea0bc4570815920ae0d3c94e8c36901f0fd41788aa515c21c3e0ac950082af144c5968515172a055427b861318d62b920aacb090e1e144c28a84f702aa2cac61d8b29251e054c59741558e1e142428a88db0a7613dc1fa8c4917222a9c4ac895d0c565acc30486ab23de211c4229709188629cc868815302aa055cace9171186e19d423e9177258a203c08881c127621c343e6805898930bc485d88131549311e4528bc2932b26544c5470f96122e4c28a8513165a2e5455484f7188e297c3878355268620e44198f63033629cc87d92c50ce245c2623c3f509ee4a3c0a984d921b220f4bb94c4396d60bc45b44c3b965628fc5948e33151530de52d82f114b9286e3048617143530d6292855a98671a7c35f82bb178d30c60ac90568013002474b4c2f801241aa224c009089130a60049076984f00247784c2380123ada610c0091f0d0a8e00482a29837002473c4c198012517260bc0091e2d30560049572975f00245d743b580120ed2607c0091bd1119e0048466921b00244864c0d801237aa605c00928bd30260048e76980f00249b94c0580123cc2601c00926a52ff60048d1897f700247474bf98012353a04bc009012d2fd600495f097df0024b4b4409801210225f5c0092e152fa600491ec97cf0024bb044278012109a226c00908992f86004923497bb0024b6f4bdb80124c925eac00920cd2f4e00496b6979700245f34bc980125d9a418c00910612f1e004957896ab00245aa4bc380124fca5aec0092b752cee00495e8962f0024b1e4b0f8012530a4d2c0092bb5267e004907493230024a5e498b801248b24c4c0092741023e004808e84c700241314987801251224bec009266925ee0049452859b002416649798012515a167c009059d25d60049480924300249b8490580124cba481c00926ed2396004937c915b00249ba48a380124ab244fc0092125226e004909a9113002483848598012422a300c0090c011a46004869090472dc49828b728f63414c572479fa3464fec52a470fa7f6297a374c3af22891a362f685f50cb51a2e0938125004201c40604685880e3482153c8332012411c153467f852a0c0a301d0950f4117e6315920d12c50ef600483bc8bef4cec56f42218442506a046c08d1d9517be34186be87cf0f9c87645e780121ad4bb0403787ae00da2e0c4f917f511b623691088b2b1a3c731439d85860e722b4d03b2071159e04f8ec68acb0d2c80d403f825e00fa2b1c3490b8110de3208d46866b1a04b2d41f78c8207da178c4fd217642e433383f50ce257dc26a42c18da63be2001c3d700050a0612c97da84e71b2cb3c41dd8c1207720e8c0cb1cd506be0188cb682cb1ac4411409d80661e7a020c48902c900fe10597c4806f105c068947322f211da00bcb25260a2c9a009c0ef2931002e481897922d613fc4804009802e00dc65a8393234e0024024801317f2013c005855119aa33145fe841511ed00de0058009030213dc2fc868d0ac6179c33f80410dda05bc1a088e3006e3014841887d1806228c44488a910b20a4c34a835111c900de020800b030a00dc009c013196a0e4c8d380090096013c9388931197223fc20a8cc88027004c00bc0092f16) (ReplayFast.packedGroup 6 0x1db41a5888d1a291db60488a572e362e022f1c3612e2902464fb82a901222e0c50f8b8119de56444168a9e812308cc0488b7f068e538431585830fae2c8c8eb8b8081231b34a708091143e186c5c189f7272608cc8a196af19ba2df42b0862f23ae143c2f18b2307ea2dba048cb81055233bc3248347052253849c38839106620fc3ba90470e2a1db454f830b2b2240fc9269303056a02441bc476d905a20945c14091841e034c142876d0121287e1a38291143e1e3486c8a43169650dcaeb8b6516de11ec0ac84dd185a0fd427b91bf1645290e8eb8b23148a2dfc66e8b7d0c62290a522c62d1487287c3c690d90f1229cc3c583f3105a46d454f928516ca14a45b7815909ba19d4b2389f6943f4e4c4fb490fa9ca14346b5488da9c22094419976309ee22348a1884d21e6442c5a5902716c920961a5900921564384879910b153e20945be488dac0627da3b5d04702b21dac921482786ae2532412cfff16ca0f045a5480d8d3a16cc909849d0d751cfe34a971e8baf0d1c366823304fe20322b6c6092add122e13f89da851b175c1af91c109160a342eb95b91519122e1468b1f0e7e175c1af856d091611e423d8827104a542443295cd13bd209e14b9601164115b61af890f09ee1454287888d1666542441396f11485122e1468b1f0d521cfc85c884710921fdc2eb835f0ada209461f888d10d6167c1af91c12c0a526c4c5848b071a482a446d1c113c115b6147856c904b4704521456d8d92285ca8489f8851b2c7c39f86a92172211c4468c490a761bd42eb96050a66187c2f6847b10961d3c42487f706be06cc146815320560be6adc8a8a851b29cc58f86a90d924dac3fe833f068207a4146829d05f2287c9428119135e29146128e2110d615b44124a1f943e285c5474c4ba50a28fa624c88d0bae2c7c39f862b06be574427b882723de5ae40a983f1225e2c4a446c5d72c0a2c8239fc5d706be22322ebcac10e7e175c520c361111b46ac594473f95822c7c35490b91092211442687670fee407438a873f11fa215e32889da8e7f2c7c35490b910921fdc43589da8baf2c7c35485d70e7e291c85c88490fee215c43589ae90af175c58f873f148e1aa485c884d0e2a211480e88490fee1d9c44689af0ca318ac30583490466158c13f92371db20de4328837d04220f7c09c8b3e8e7f175c44a91ab0a1e0d1488a8a408baf2c7c1a386a90522215c2eb847b1642143c44a89db0e7e2ca4a858b2490af1a64592873f93b6524c9c98857164d0e262c0887511ce0e24ab241d78d561a5c147835506163124859913b0dc201bc2e686f714d6211c42681170eea29cc38a9303056a45dc81f820f037e075c39f94f298930c2c1aa8697286a0de42e693c30f2930f60aa8556901f049c07c880e98770d3c5f285d5106621148104c3786922aea61ad6b320162aea5b6d0e117152aee0d9956295471aa4919496b825a02723cfc61500dd19be35490c108f6413232fd58f15bd11561ab913b04fe43c2178d03104e107e61f684532e8d062e31c845482af055c58481f902aa153426284cb099a055c2898509105a062c33782f11352197c7cf42f1831613dc32f879f1f3e0bc4b4e466f8cbe31247cf465f8dae0d8a0c5d30b03164b0c0c78ce10cbd062e18b82950316516455193888cbf0c5c14a869f1576302c55146358d6635e20abc50903f2055426281570072153425a84f72492197c2898635221a2db231acc3b0c6a0bc458f465f8a262aa4315865e8c6b18ac912866b1afd055e31a81f902aa14242a68513236a2dd45c981571651197e5458a9d1aee2a6a31ac1f902aa15348da81f902aa153440e46018c2618345a141f9952616d4337919d0bda180414e81f90d864ba493941f98cde2a4c2da919d0cc618d498581f922264294a3b86490a76153426284cb099a5c4c32f94d328b600a4090896b17d236446958f8f1f0a00de040803692d705ec0074601952616d4337930b0c021b0c974926d0dae0d8c7bf46018a122a4c2da866f0cc6467431a89d1261607e488990a50dae153426284cb099a5c4c32f94d30c02516c014810f1d9e0642337ca930b6a19bc26584cd0caf2c7433146018d8a06341b18295062e4c2c60782d90cae19644b58ea70c012fa61aa835713652d1e31c840495771a7c605938895470a041814a93952613342658b1d1526198c35c854d11912a4e1ce882d073a142428984f7253a239c6b08a2115262cb452f861306aa1b9c4198b090f612a4e27b8b09054f358493682a70dc528865bc8b731642295431786a70dd3184c707439d82aa0e7434f8eb30cde05540ea8c352d0a142428a84f716ee2a9c5b58b4f171a046435892f30dd25a9a337c39d0d3e0554759866e925f243433048c797ce1e82407d2652792420a337c1d502aa0e7434f8c352d0a142428984f72dae1afc35d83090b3e35f4337880f13e639c486e8ad6901f13dc33790dd101e2a4c3dc8aa2901f46043ed87c514e611ec358811905ca4e7424a82932ea2203a337c74916e62dc44fa8b631692231c34a8357278d0e761ce815503aa30ac33788cf8b6a01b4387c2590cc519beb6b96850a1214544678b77154e2dac52e866f170d136e8e4893d02b22b5a1cec15503aa5a14284851309ee5b5c6b084db073a2a2c54d8abb14410e7627b84db1ac21c3c58f8a3f073a)) (q (ReplayFast.packedGroup 6 0x103c3ff80110d8605343d4869f0d062ef4211848d0942192429d8fcb0956198c2aa8fc304521f2416e82df05ea06140b78187067a4f6c62086431f1207040ea82130b5e20143df87230fa24ebc02c8f1a83ab343477f41c18c863d542b78d0c816b131420787ff177a1b0c008869f0cc61a049258829077609e40d5830914ba2e34870884d0e2a0ddc1a989fe8023131420786c30ffe1a0492596850aba075418d82df0cc61eb40ab8bbd09ee195c28d8cd30f52108c25086c511b61a04925869316ee25745c38b4f07ea183c3198b1d079a0eec0088b8d0dda0e4c1d383e30d4e212401280291b4a19ec4cb87b7221e0b3ca4b847f0ae2110443d88770b465a62008c6330abe25744ac83bb07de2e3437683ab09521a9c37f85a3109219ec3db9141101211f423f84430b2202d40e08010920329540eb8a9c8f5b13142ad4657898a103c3ff8681249624043d680710cad2406262840f0ffe1a049258bbd2d0a0eec2ae8a9317291eb628d87a9098a103c3ff868124961b0c184869f177a108cb428887172a2de452f8aa9171213f4147949514011ea6b4284a1165a1ea420787ff0d0213149258bbd094215740ab8b2a8f53131420787ff0d02492c3618bbd084612843d480e30d3e05343e482290d0601f41dd87ad11ef08e444cc3650f7121c651f8355002d1ee61a1816d27591eb6595969d002d1ea6331840fa60213142e4840f0b8e1954b4287a903aa4a742da8a930b3e108c5ca8b8d21c2212452e8b87132e4a044ff47a98b92103c2e38655098a1572373c6131ac21b9a376cb9521c22e32351c51516ed103e25084c52f461a8cb4289670096013c25784790a4216d4207855d09ee1bb447b890b2ede2402376c4c5081e157427b96852f46259c025804f095e11e42da893922e24364425867da1c2253a207c4a108461314bd186a30096013c257868f0032007c290840f074e018402680490d8a06ac2a7863b05e202bc13c8659121a200c59d887110ca236475f88b489431eb437684a10b8e17242df87b90cfa471c32a81b7009600740279037095e5c64a00868f1dc119f628987b90f521eb425085c70b9218742ae855501be19540db97550a7219f428247b98f5a128430e84cd0f721414056867c8f731eb425085c90f7202b445947b98f521eb425085c90b8e1334b9484c52eaa14e448b804f2eb11ea63d684a10b92187436286372dc24564b52808b01c21ee43d491c70d6643746018843809624b23dcd1592dc25a1425085c70b92167cba28655122e24e449887b9129d1bb637687ad894216fc289905c8ddb12842df861d04ea1b1437687ad0096007c00d804d0a26471cb2f86b90d665534181842f053a0a545f5836310851eb637684a10b9202b43d4c51311811bb625085c70b9216fc0b5865502fa060c4aa92c30b3e21bc44c89491226238a250c61d0c76196a1d8caad20250bb624d84990906121424084970d0e131c26484a100761314246843b089e17ac2ff83fd0dda3b8c62e85191fce3d3c7ed8fd11cbe25bc17680d7076200d43d487ad0e4e287c102805d025604bc6f88f73063a54ea50fc4c90076131cb948e6f198e350a4fbc6b712f1250682c81c3214118f601d9051226a08acbbd82590c7924fe6c382e11abd24ee2f984e10e052346760951f1d0a425440048a5924242a2446c4c5007118f690e863d1b8d0f0e28f8ecf0a460f0a421d61b09d60652385c8a518151abe1ce8556849b18543cf94eb04991a8e02588d0856b248409340918d46295c048835313ed02463518a5701222b6c4468b812b722a7c185882517061aac147823910862dbc1af82b50d261a648c78b7b164646ac9fc83f516fe13dc31588bb2e12066c53542b58d46295c0488adb111a2e04adc8a9f104a2e0c15a8b7d13ee542466e8b7e856b1a8c52b809115b622345c095b9153e0c2c4128b830d560a3c11c884316de1b24a70893b127e158431786af21c211f423f8849108e1dd45399303056a45dc17281bf26661cdc38583fb101208d44fb488d904a2e0c351809115b65384677888d153e529c622834521ca2df2446c82517061a8c0eb8a56904b024486e8ada8d47024456d829704721a8c86e835d199646ac5c18341153e2dfc0a990eb108a4344ad594b716de2c8c1fa84dd0edb11e44c546a393ee024456d823929c225045c083570d462e0c1ad95ab0ffa529c5b7815302be056c54f86ab29f6204c92e8695109231745bd87f7085a167c2df886b16fd1a8e04895c315b502464128a9f01222e0c3b68b7f21d622344224091904a2a7c149876d16fe024452b869f0d462d9401c86b102321afc18482e50ef6223680e916913ed1a8e4128a9f0526290c44683270f1a436450f86d10122295c34f94370d461afc6198b4b05762dbc34883f72e1d290e1a489f6943f1db45bf80150d4522360488a5702a605645e28b6e8d47209454f82930eda2dfc0488a57064650dcb498b4b0a522dbc0ac876b07ee0c9c419878d21b25c3426e84f70cd61a8cb8f8b80904b20945c1876d16fe24fcb59888d1092211442687670fee407438a89f70ca3160c328488d8eda2dfcb5988490fee21ac4fb48258eda2dfc0488a57120a1c2494e849700711f5e98592c3253a171c9c1476d8eda1f5c5c1888d104a2a7cac889f6911b1a54b6b8b7a904b1f5c4168b828faf) (q (ReplayFast.packedGroup 6 0x108c290847082073ccc08194cb1cf6111c1204471a94a2602223c109055a05b479c4423800638bc945848d028203dc1f18f4f0a7652642908f4b294a34e48b784190835040e1208103000638bc0a08f33081e346c1f1853b0e821f541ca8f530e7a1eac01884b5190a3d2c2aa83dd0972123494593d5024a39ec014842305f6446473a939f05fa15f444d442387c63d3c29d808b28fe060c21d8f471e7211c4023875b1da210447a29441273d040e799840f1a36037c0018e2f02820f8c7a7853b0e821f541ca8f530e6e1c8c08184b500ae12e4246928b1cf63d2c2aa898128fe3d1c9ea812503061d6c01382df25463d14a668e7f1dea4ebc78a440f8e821f5439e872b096a0f8c7a780031c5e14ec7a5855d07ba10640a084b911be1234be743e3837a15c4758400d990a5614a4282b11e662fbc77a4003848215c42078dd300061a9421140038a760f8c7a785911e9a103c6e98f4b1cf6000c7a3800d02fa346c04180a30e5227c425f400d8832108a001c53b07c63d3c2c88f4d0aaa103c6e98003001a3d1473d807f088d00367a583dd0262044425d84b9001a0e0c65f87cd1e8e51fc3938d1b0d4a5132001cf4b07ba04c473d848d091e3d1c0be8d1b0d4a020c20c80a30e5e1f04223847108ee3d1421d87a500060e04a7e8f52884705f468d440f87c639ec7a7812b01da3d2c29d81050e7a1cac2c88f4d0aaa0f748bf848d091e3d1c2238f45082a237c68d80df28fe2604211840e888f508c0d08d8887c70f8c218c1691ba50f8e2b88f4f1e960f8c6c4812b01d211f21f1cf4b0a7605aca528d1b087605a43528dd3025603a41f18f4707a210c40b78f4e88631064238882102090f8e0b594a5088e12ac7a283e302de10c4a3b45af9e9a16462a88f50895705a46e980e902563d2c29d84ab02d6346c0008f4f0ae3153c7a844ab887652946c48f510a9e3d3c23ec41b08874c84a47441b82d6346a03fcf4d190a01fc7179265213e303c2528f5080ff06f475881691cf6051c7a7848d022204c40768cbf1ea23d04291852104ce585c0458f4b004201fc68d810f0d4a10643fe80a306da1ca416f874684833ac40dec41b1a3615c40d581bd1b36505c7178f511e9611f425580431e82110c12080f102ea05cc7a784190b2203c49af86428b23323c9af8d108483374c0de8e2f1ea206aca0b84ab1e9611f40218773037a38bc6e980e90366106c68d81ab282e3d446cd8f4b08fa12ac7a08c8318fe16447a7817b1e7216bc7a994f30e7a090430786439dea081c2d142418e561eac053847108ee028c120862d010e5492307c411082e4bec7a245af841a168e1348f148b2306f47178dd301d206cc20d8d1b0ae20c240d594171ea23d2c23e84ab190631fc27b8199068a0de43cb841929c653cc3dd873d08e211dc395862d18f2028c3058084883706f47178f510356505c7a08d9b190a0364a6d8171284a099c6e98f472f3a1044213841a8ae306f47178f510356505c6cd8e051e8205cc6e980e91e9611f425580432d3209a473a447d87ba0f441eb8f4d1e8e3d14177c44b093a481a0decf51036611f47a681bd091a12942548f470b22374c01884ab07a6011c221909d08fa0bbc7998e7504324e7c7a9857d0d7d0bbe0de84a50ae232148ec8dc905de3c541068c1b1ea51646642926504a7303c84f41bd9e9651642b881210286049c23e8f4d088606ac1ee81bd004a00ac2c882fb1b12067473d8f4105fa39d412945919e9a150c06a814328b2374c018807100ee110c0d580c10876112c7ff85911b7638d22c8cf47008e3ffc7a683dd05be3c5473a871b11861d7c32481f1275e35cc77a93fd0afe15ec94e93e4837b3d0423e8f4d07ba03542b8812102863ccca2c8dd3006201dc09382df0096110c0d582fd1e2a39d4022871b22321d7c39e81bd1b12067473d8253937e03546e980310e3a1ca40d58d1b291e1d647a741bd9ba6110c0de8023012639ec12995851dea0aa40f141bd837a00b22b8c47d1e9a039c07780f71cf606746c48f41095615c42258f4b1e8e150c023859125c6374c7a682691cea50fa2c8cf4d07ba03bc6e980e70b2115c607b8e7b033a36240d580ef1ba6039c010847d1e9a03040388f4b0a860f742b88591891a45fa2b8c125105a14dc29c85090ab911f62218c85028a11f47a88f411e66510ca18849f2efe50b473d8029004e03e407782fd181e06746e98f151cea362402285710116516c68d882d1e8e3d2c29b83d10a9a2cfc20c8f4e8ae300c4642844b1e963d1c6d3873d04a63bd443a81e8895703547a5447d9e824b8c24f8f508887321409d8139025a04cc7a68f331c5e374c93280ef28b20bbc902849b0d2111065b884fd170d108e031807700f21952207c12b01d200f408282050e825e343ea917d1e890eee116906e87133d246488f492f990dde29e8fee854f06ac66f41c18c32507434e84a10d8a23a41c4887f2411016626296850846103c5de87ff0d861a0c349869f0f52004402c81c11f96198c2298555045213dc16e90db02de061c19e8b9513521b9c41981d58f622de20e0d6850a36198c0e08b9516f2304c05a41c1829a23dc3e440b596f2297c1aa893c80b3131420787ff0d02492c00886c3029a1ea434f86930d06108cb4284a1016a016428d866310521f241dd88f7144213f41534059898a) (ReplayFast.packedGroup 6 0x357c052817f02da352c6b78db52f16046e29d85511b5236ac1e8848f285d02960258d5f1b0204b419180891b2600fc6c6806300c201940338c01125a388c3d081b103663e040b984e91a9600c40528321014f1a7c15d8690814b00fc6c6804f1b4601346c3804b1abe300417d82eb12f2306c35b8db71b560834247959e8113046c1a5811b06ae02940538d81011205ac94788628237029c6c08089014a0614b92816b02364a3c478411b8692029c6c08089014a0614b928880814b029c6c0808902fa352c0268d870096357c00e8065014a508420740a5814e3604044817d1a960d1401f8d8d00c6018400e806500ce3904be58d83231a0ac41ab88a88113046ca088ceb014e360408d81811b6202946cf841d02d235bc044803f1b1a01346c382a9059654146c140a5814e360408d81691ade0224675803f1b1a01346c3801f00ce076415482cb1b060e84124841101490766a08811b99d60d140278da3009a361c0258d5f003a352c0ec8d83023607c443e94cd20a236dc2c5859b114e0d544d141f1803e019c1d28d4b0096357c15480070e7a1efc0268d8703b2360c09580a71b02013c6d1806505f615ac2bf8db7041a162c1ea89330b56000c0edc6492d8d046e0258d5f009a361c67581d91b06018400e806502360aa40ed824703ca000c2c0828a8237012c6af804d1b0e07646c1811b10f9076e0258d5f19d6001c39e872b0711076612494208237012c6af801d00ca15ac0ed840e818f39cc08240a7803a0194053840f014e012c6af812d009e368c0268d870066081ca088d4b03e2031c39e40a79ba20aa40258d5f014e352c003873d0f4600c4096804f1b4601346c3801f207a36dc08d8d83263e367c0ec856b0731076600e8c9282370aa40258d5f014e352c003873d006204b40278da3009a361c10380c79b4e36a2053c2a90096357c096803f1b1a013c6d1804d1b0e007c03382cb1b06031c08d8ceb049226843aa8757079e1ca46cf947d014d046e02581ab0235031e0d5804b018e046e0b8892c807f01340258d5f127e00fc20d811b07c6352a08dc42319d600bc01f804f1b46007c08d8d810ace0dbc1ea83cf1b6e367c98f947b1b0615ac0ec436f807e01340258d871abe04bc17a80ed06e235bc0b98d92823733ac01f804d009624fc6c3820b1abe04bc03182fb02fe05a46c98d6f01da36d408d874306de000c8a385511b5236ac1ee9362884705f40c484231b0110c61b7800288470dc46c9403f807e106e154801d00ca50446a582af081f078c6c1403f881e012c6af804d1b0e106c3bf803e8837013c6d18da907a20134025893f10a6357c6da848f1b56361c105812f05f6369c88c8d810aa2232c232846f08d622e44698bbf1169103e6d4804f1b46012c02683091abe36d42478dab1b0e082c097803f06061dfc14a88511b4e36042a8978a83b301346c381bf0096357c49f840f1a96504415481d90ea61c8c4c9440f855e0f8e3a28bec85eb082c1708c7a83e30ac400341db84920ac40ed405580764122006c4532ded000e02a8003037a3ac40f8800d197e09be06d8241828e06ea0f8c003037a3ac40068055197e38bc73d8f412efa3ccc7a88dd303e2346c0c1947f1e723d1c13489431e2a1cdc170874329be519c7a641f19ba606f4758800d00aa39ec65f80db000607c40c393551e9e3d34a65873d0e5651bc7a541f19ba6000c0de8eb1001a015465f8e2f2efa3ccc79c89430e6e1d0c0f88bed091a06f4758800d1c5e015473d8f51197e036c001946703763d3403c94df2a5e3d1a0f8c003037a3ac40068055197e38bc7a0977d1e660b842d140559ea209047a7805503e23d1c0de8eb1001a38bc00181691ba63d2c1e8826f1b12519c7a6848f0a7a45fa137c2411e9e06f4758800d1c5e05a46e9816b1a363d2c095844300ab06f402a8eb083e306f4758824100aa07c2120c1bd21e907c60de8eb108363d3c0de8eb1123e36240b48dd3037a3ac40068e2f0256110c7a541c581be4d52099d45924ca427c094c49b181d040e0a1946280ff00ec9ab4055801a38bc07680e9086239ea006c0551ba600c40a08003190a5f4417d8d891e82500ca4680c301be2fd47a58d1b1e6604d40068e7b02de438c7a782fd291e39d4394807f1cd23d344728f52801b050400197d1280601d47a581031b12037c68d931700aa374c6428f41000652345fa8f33026a500c06f8d1b1e965f446c487350e661cec393800d291e3ce40c38f4e820710ec69c8f51293212a4ba1405580aa3ccc64280ef1e824f54932817d180a060417e8d1b1e9a3d3c78a8e75027a0114081407f818a00bc03f4103805e000ca0180c301b63d2c6c4807fa2be523a02acc8501de05040814003800638bc02a807f1e9a04dc6e980ef027a3ccc0948c850207043c34f8be71ea101fe02a80031c5e32142c88eb1027204cc7998dd301de01fc02a85911d6204e479980031c5e04cc6e980ef1e16427c1648d1c80ff126c1674055848216bc0018e2f00aa374c25a83e300fe516202ac2411ea2000c7178103028600c429d8c8517ce3d2c1ee84231cf6532c075942f0e6e1ce4207848d0e46346c97193d5024a009c16f82f51e2a011402a871f14e2081c7a9928d1de9015678a8c8500aa2604137808b28fe4ebc0f8844d1dea07146b944239e96000c71781032e6a)))) (q (q (ReplayFast.packedGroup 6 0x2c4da479f801629da034c00b00d11dfe0058b1c870b002c1c24595801616523acc00b21951d4e0058d028e8f002c6fa42c180160b0232ac00b0ca91d160058dcc8e6f002cb1c4733801626aa395c00b1c8d1c8e00591608e0f002c84346ff80165952373c00b24211a9600588308cff002c88d467d80164e5232bc00b2ae9115e00584568ca3002ca88464f8016278a321c00b1bf518fe00596348bf7002c4bb45af8016567228fc00b2a2910b6005842c8083002c020445d8016544a22cc00b29f1114600587a68837002ca6043a3801650ea1d0c00b27ed0bd600593d285af002c88e42c38016230214dc00b110d09b600588b283e7002c8b34167801620a203ec00b200100b6005802c80cf002c03e4065852e56da031ce591c3a150c72b4061a81a13641fa8b1e809f0a4c192404d8c5634b2025d64316d9012630296ea807f188c211401f912a061c8d5401b912a05ec8d54019825e0bd2005c0190016255c0248061009e0134032828b000609fc689845110cd0066005801b12ae0184027804d0092019401f80190516059c001827f0916344c43390d710f2142400f80670742200c024804b122e11742d7816b1c9500664ab80610032007c0328067051602bc001827f0916220428a91e70746200a01fc00b12ae018400f806500ce144c01f828b000609fc03195cf110100fe005801b12ae00fc0b3c06100ca0a2c442827f0005018e03080651d7a5544bd4403f8016255c0318049009e269c48b893907ee190c14d8049007e013c20d803711c60d9445f82e10c7d018e024803f00c20134032915d00c60a2c001827f04da219c439829b0232068442e856506ca218a031c51d0585006e005851f03e60b5c0318061009e006c00c80490096019403381bb02ce388c4968f810c9e38c422c803911de24720b3c06300c207cc0dd82d700360064024804b124e0b0c295816712591146bc585ae83e711440f982d70a3e20b42fd891911ba006c00c804b117241e408c93ab02ce4f0448d45fb809e012c29194d08a3f0b5c33e91b488a30b5c00d80190092012c383851f02ce109216bc36917be0b5c4d241f38a4a0b0a005c00b185607cc4b3429b809200fc027804b2d7e394201bcfad087a3e9a00ec4fd1861002e0f9800b0536259c00e89290c3658dc4a584511122167c49191af11ba244c433401d83e60a6c4b3863713a25d3c324806300c2013c00f806500ce0074250805926020e8cbe589731222268c1d780371fa900760f989670c6e018c00e861d0bf6198200ec1f30536259c31b89d1003a244448488650c3658dc8d7869b111e1c0446c401d80c6018403380652f96007c1d1801d03ca192401b886f00c617ecbb44037809200fc027843d08b633cc01b8fc08537002c0f9804900c60184027801f00ca019c328892b2eb216bc0dd854f0c7612844e8829b1229194600590a30ca2195c191867d809200fc0318061009e012c03280670b5e06ec28f8f811c9610f472881a11d21195e31b89d1009a01241b482f111da218c13c85af0d2a0d5c3cf81ab21e1194632890dd11b9194631b89d11246012401f806300c2012c1a586e110661dac48d96e1037624744969247100206cc0a980cb02e605dc89c8e368c87012401f804f009a3c9421e8f268c1f18ec17845fba28e16be024804f23e600fc0259247033e10f4728400b83e6259cbaa8049009e17ec36b967b080e18e459882c300c6012c292800b228e16bcbf2975a8bf717ec4af4451ac6e007400f91e70d42145caa3429b87465f2c40141f3809e01240f997590092013c228891683e70a6c37a84a103e50a6e02790a500920a6cb3d84070bf6257c47f8939217619f22fdc049009646ac44a817b030e24b214dc04f214a1bd414d895f235e225428786428537013c852829b10961c4c42287110dea17ec02c85390a12007c03383a11caa200c47f45fb8dea183c37a86d70ca2488c29b801f00ce5e8c1d084b50b0202444849017124507cebc581f30cad0a6e87090f3124907ce2fd860f009e4294024804b012207cc27184e12cf614dcbd184b50cfe24ac14d89148cff2a644a74657aeaa14d2328c51903e5193e00d80192315190e4b388ff129e238c43787e9127118fe45f882710dd18f637c881710d5183e27b81f28bf714340f945b7862e19fa2d7c049108516ae3198bd88b470bcc49091d88b2318b4b3b45718c921e7494f8705111a00e400a863d1c09159e24086d310e90bb60cb85b7033107fe31f92ab05da46dc0a281ff0d66113c2fd8bc285db18fc34082ed08a112ee34f94c10d210c9611983511e420c92255c637133d126e0a6832088fb14ac8514477a30e4d3435d44718e2a4ac2237d18109fa3da2232c4fb02b2110a223c3f70835110e82a876b10663712211c60b04660d247cc856288370d2c0ac876b10663714b8f878d0cd62d7a196c15926264544196440fa44e0db21f1c2150432193a1ead01d2cb90e6678c8ecc87133b344dd8e8a811f023c9fa436f81be06ea04bc09701810aeea0c86ea840f00ec6194201924248fa0f8c69f13121b020ecc62b0ca2431a08dc36b0401029698187752b45022607b923e807f00fc05280891b26012c49687a10662238a01fc03f1b1a018482d804f1b4602246c9816d1ade012c6af817f1a96046c6da40a58112364c0278da30096) (q (ReplayFast.packedGroup 6 0x276c9c982330f165b5cb079437164a046c58994f71ab5005e51f8b290a222a2c0eb8b2b235e2a2c5608499002e2c943fc89da8a23165c5938b290c761ea404881b321c22114425901d0e9e1a8c2888ac08d47529c4aa834502a622c40d28279016223ca2cbc5971651194e0b2811a8b2f16d40368597165a1c3c615463da14a16d434f8eb30d7a12749ab9049063e520a318d0dd1659165e47585968b574024885459799ba2cac8528a8b28ee1604592869513b61aac93d913a8653165c42290e1164e0ca459484990b562c922cbd01d0e22165a2ebc01713b61756315863c802f23f42eb8b270d4e005c59486312171005e4ed85d70932005c59591ab068a2c942ea8b270c5e167c11986530f1e2a2a329d30b0e0228fa00bc34b002d175e2eb8b250ca62ca466e8b2b0b57521c2d546538b3e23f499d8a8b21d618c64248845109a1d9c3fb901d0e2a215a2ebc59f0d3a175c595861f2c99175e24c8b2906530ca44ed45d58d361a7c3498499165621c44a285ab91d62a2a24cc499108a4384593869d1db5126680e871109322cac2cbd60313b5126624c8a3f0a234e4c4ed449999ba2c9c8708845203a434430f93390a1e13dc08d95df0cf24962192d6e702350b8e79e89fa83c317140f093268237094408d8b7900220b8a0e1c1b306f617543ca411b84a2070c008836305c202441288b7700222b6424c8b7513ea09fc288866d0d2a2dc408d8a9d22d21e1475f83250f16073c2a08c5d0fee194c994411b8932070c1708b7513ea005434f86d1052a0c5c360836b0e12046c17f859f18522dcc0f68b630c521fc4bd34511893209445bb81c305c2004456c8b7513ea005434f9591153a0c5c360811b0b3e5e5c5b9449984a22ddc0088ad92dae2dc434a89f52b2218c2170c01115b2144454e829305c22dd41288b7709322de44fa827f064a3afc27b888d03561572288c499105a2de224cc25116ee0b845ba801115b218ac5ec89f485c30b8441989f504a22ddc0e183450b565dc2170c2e116f227d41288b7703860d140088ad9208e53d424c8a9c85c327d412886a316ed09460088ad904a22de40e1836114aa27d49c99143109a43845b98cdd16ea160c590862304a22de40088ad905c2108a128d1d70d36070c0088ad9164209448ac85151692479cb0583f316e22dd44fa862d0bae0d8452a4251812220b454e801115b2070c1b08a552e0227d20e1c25116ee070c817425184a2165c4fa8511153a1a8c24c8b788d471444318c82d153914460088ad904661b348b4878b0f1229cc02c84a116c62c842d58b710abe521c5bc915916924954aab81ed0c6214422d5c01115b25b5ca198b790b562d222cbcb7500222b644fa832916f209fc128801115b20d2c322870506d63ce4a8d8a9d04be3afc0d588d084a327d42cb8b7500222b6436b87d704a21a8a3ebc01115b20d2c36b86e116e25b5c351459780222b642cb8795203a1c4441845978b2e09fc4fa46a390522de22cbc01115b202441a595bc8a2301b45b941c380222b643518b790fae165c5bb8511164227d42c181c28b2f13dc0088ad902ae373c2a98a9d253a165c52a47d789ee1a8c5bc87d716ea02440088ad910524b8434d918316411f5e3518b7900222b648d5882885c3004456c858305c11a8e27b86a30122210c5bb801115b20d2c42896d716e242b44fa82518122210c5bb96d716e21a54851801115b224dc128959114aa2a7448287d7092e4a72428c01115b20d2c5ba8963106620b48238a9d22d227d2421c01115b246ac8c68b75164227d423483491f251a8e35181570a9e46d2374c6292c110b8628b8b20838746ac5ba40118dd2529c54e82e116ea00448e090dd0d3602445bc918f102618ac590884908d21fdc55e89f48023070c00842e1802246bc0e1cc1d16ed004686e8b790dd2529c54e8239038602449728b7700222dc4306869529f5070e0d988130a8a212c45d8a550e9e0c2414b87fd24820b540a9815f02d252840d18b6305c21fa40e18ea88dd327d41af8b7706b6295434b86e9068a18546228b7321ca2de432292b28dd30d7c5bb835b14aa1a5c4fa8a9d061624045bc90ef06d230ac5ba45b18d2e1ba22cbc3550d2e27d430a90e50b2e2dca24ccc1d09322dc42cb8b7321c2211438885b114aa3c1c4fa45b1a1c221243fb89f52616167c2df886b16e9165e4fa8357093252c45b844998dae1b8441990091085004636b801105c720a456c401192021a7c54e86ab0daa08e44fa8597209e579c423884d0cd619b453987c50e2a0b8c5b9801116c6046489284950b160ebc7fd8b4928662dd2008c35709320c24008837d04f209fcb6c8b74802306ac0d98091002213145ba86c10b3e3fea24cc94d23220dec5ba809103560042171c6412a96484c0f6898b05c644941848b6309323cf22cbc6270c5618bc3198b7516e62d244ce95f50b6225ec2cb48439052204c6768ad890532ddc4148be510664084422901d1063580c4fa482986962dda0ffc52103fd01763c8805c83ff0f040ff4827839e3b62410c35d20a120162a781568977227cad6400b801612ea357c00b0d5d1ffe0058c3c8fd3002c4ca4155801605521cec00b0739055e00581568f7f002c72747bb80163e423d8c00b156d1eb60058a4a8f57002c7f547a780163f823d2c00b1ee911b6005846c8f47) (ReplayFast.packedGroup 6 0x425401080711d2a0304bc8439b83ee104492397b5011609a4271880307361662170c82d0c8a1c0c38281bd15be07dc22d951b0da20b8434e8e670b66484c90082b504d21aec1e1855112590b86381851108b61624349869f15ae0b842af86750b9e2c142208ad127a22bd22c4d2010caa104481a86d1056a1c0c2b48803011624b44be96188ad315341ce45118e06116c36884110d361e7415a851523ce40b481a841110064be40bb892c88b71b44208845b15c61a6c3ce8cdd07762b0c62397c32f6a25f4b60445b8a62203436b8f6f0a2106f62eb81bd0ad2116ca8d8ad68ad3024456584ff20821fac8cf811a837b06f457143bb95863b920dec64508b617042eb85e30f3a1c1438186d1082206f4b0597150c36165c0bd856917ce24b20ded51b0f3a162432287030da22b0c0de861f0ad22d745f397b4837b1914381879d0e0a3b9436883bb0076261c7c98373037a097c92343bb8da21afc35d85e72f324ff41dd84af090a491cb6097b48bc71e7438185310a2a582c57680390ab9175e22d86450822572c9d58acd15d206cc2eb8aef0f3a46b458a45d78c8a572c9d58ae903664bbc60845c188b6191434d869d0b82572c9d58acd15de2bacb648ae88b831a6c349845b15ae546c57185118822317430986df107a1c4c04890411595116e2b08645105a116c28886930d3e1a6c04893ab05c305948c982e082cb2a1c51c816515f11446565848d0b1211dc36882b5075e394426cc11914fd116e41686d109b22b2c34f845b0a211366208853b0b8220b426c845b0bad13662088ad50c2613fc26c45d7891a16243da83af0b3e3f541e491871ed514462468589056a11dc28845c1891a191438185310b1220b4368869b056a11dc8d68ac30a23395c7ea83af0a21165e30d825f0cc1144608c8a7c8a0b49241cc44d9836614ec36b8a2b18821b9441a8839158629cc615928506d629f2269c4fb0db10e7e28985052b5e0e7c0568066896306cc2e0449989b20fd40d44483aabe065a1fbc3f72265115e1fa913287f711a487b904526250f5634f8c0a86ff08b484c42f9913e043a0d4c01705f206a430589da85f302dc595801700c22cb431588170bae4024560904f05f106a605b8b2b002e018459683d5108a212c42690d10e9e1c540d48a8b07f6276c245886b2a12167c51f92cf02a60a34b02811b25ca02444c5859103660dfc23c8b13034a0c2426e8647016207c47b643fb80c22cb41ea884d0e2a211480e88490ece005c47e83fa83530f544268715108a40744248767002e018459688fd03520fee56081d913b50f5600b8061165a18ac8278a8b065206a45604329802e01842eb8b2c835302dcadc8b2a816f005c0308b2d0c56181c1948ac1016e28fc9a083550d2e20ec41987f72012413c545823906ca44dc8728b26816f01845968329158202dc545835b294d02de0308b2d06522b0400b83d5163e0464875884b0e9e211c3e286ab0c564a3cad58153023652ac97f8bb3035211ec88b81ad03620fdc1fd80b7092a1cd41e987ce87ab01845968329158208e400b90eb108a434416f82970dae56ac935835b251e046c0a9815b02be2cbc83f8c5d00c22cb414b80170fd213144c5847909ba0fc41fb8b130a4240542588b2707565ddc96d81ed0b4207340ef8b2480c3005c192803900c22cac94f8309163e4374560882d15161ac408c829305ca1dec80e916913b50186030851086cf055c2ae406180c202448ac8b13002e111c3b4811a80c3005c0308ac113b60bd60d98c3708aa1e5433683d480c301841b38a3f13164a441b482f486cf005c1928b1f268220ec41c914114e64a145458367188a224ca1c8b2703da42bc5894061864a2c7c29d80170c0e1b5c08d8c5d08ae1b9441c883314e643ec030815312aa570c6258a8a88af0d5c4ed43b18a461c0c2f296d4864b0c94a8d8090864b005c0d994371626118c192879d1dc90c96a1b8b13002e118c29d8b2b064a317428c8fe6864b50dc589801708c619140d993cb090214a4b0a836915162b0405d834b147e3e3c3738dac83870d6c33f4017802e070c595848303862cac1928a3f16525b5c86e869b164a2b0438089da83870c9451f8017163e165c5938b2906aa1a5c22b8a8b0932276c30a81c3165a18bc1d841c38c76070c56083691855070e18583551a122cb49d581c3012112661928a3f08ae2a2c34b8017163e165c59385610ca5115e1928a3f0d2e0d542cb8b27002e2c7c356882d165a18bc6a49012864b115c5608a4116560ca4596882d08ae2b045208b2b06522cb419286d30d3e005c58f8597164e2a2c15a95d7162611dc08c93be89070a345964457ab560c9619284572b862cb222bc3250472005c58f811b08f6165c593862f09a6212c1ad87fd0e9e529c40781531516528408c8d7f035606a46548760864b005c5608457165a0c941468b2a88af1a7c59484570bc62caa22bc11b0b2e2c9c00b8b1f0ac22ca41a5882d15162e5c34a96d71649005e59480170f525c6c59584990236317422b8ac1064a2cb4b6b874918d5115e59487a92e362cac04886d5131611e424284830c622ca431d8597164e1a9c33290e10d2a434c3f78b251626054c30c808f08ad1266b8d8b2b0d3e583c5e38b2d052e0ca45604017802e2cb424c8511a1ba2b0224cc017165a28fc5948597164e))) (q (ReplayFast.packedGroup 6 0x3e2c25485d7293251640738ddd1f26089c20b8f89006603b438f405181de3d647cb813d07a600bc023805122321cf409f8e85263a3774a2c848d04a5014609f8e85010603bc02842539f2e0f4c023802f1eb204f4927413f81de3d64002928b288605a424684a91bb23e2c0b58d2f2b1605bc6c980c51f3a3e5c7c98df9083210f48b740519f2603b402840ef800a32845f386831efe2fe497182f3220e5234291840e80a342347c4400580a22614028853b000a0514a21910128625dfca168021094a3d647608191105a14cc1ba922f2ab23ce2028c005027e094c7c580051d82173c7ac81390af23e5c2eb85e30896508c04594591f123e4c69780ef00a235ea2f1c5791f2e175c76080050b9e0beca2c80ee8af3094c7c594431d0a0f940028ec1033a50c42bc8d9284a73b0412994431d0a12947ac819d1b263dfc12f85d986ea000a252c005027d094e00294591f2e0f4c7608047000a173c077813fa5c63dfa077cddd01de3e5a076cf59042203b2077cec100623d641ba8f39027645cc7ac820b0b323c7a076c0ed1e05001609f80ef093e12a47c58ec10b9e26147ac8ddd1f2e0f4c760813b091a001209fc253027e3a12129c25301de377424f8f9709523e2c1e9848d285d094e24f8984827f441c7bf40ef827e03bc2528ca104a6047a2ebc3dd1f2503b67ac820b04323c7ca9f8fa08067011c17d94231f1500660978043042200cc0e7816902fa3a1469780ed096e006438c8f1f0e4e16244ee44b781a23e4a02fc3e90b823b04650811100be052c0cd8e8501e23594087869f0d7a381419aceaf1001017e6ee83e90b823b040968043039e173c650805f0d723e8419a86b724c212dc348873d0336001c7bf8e85055227dc19b8dfc80bf37740e78f5923724cdc02f45cf81aa3e4a2e0c551261916e60b78e84887b10ec21e94a51b2515ee2bd97188b3309647bf457f81aa0f4438e954326ce10f46c94311826e00c41ee8a74844f375498e41f3844e15fca5f931e8213088c0f94005806212e48bf87cd0fa2001439c9119062204222c4c21d03e516168f5828a8af300a4a14457385421a422b4c98b181e0db22afd1e713f114463ce902f002a23ba237c22905b9067e67e8ceb033e342a1fdc4f907f50d76244802c86b308cc1a495fa869f04e4396422f84b2166205ac793186d02962b584d105ce02945728a5f069e1834148869902b2480a052ca5f016a08bc55484d103ba2e54500835903a61a64052422f89a207741178b9306ba16846228b8e86bb2e545008359195508be26881dd172a28041ac81d30d3215ac117859f0ae61f9441c8f3e845f13440ee8b9506b2074c36a8699045e2f749cc823912aa18ec1b2840302b6588c016422f96b2264413c822f04990b9e1288b94816b15ac15980b516590b963cb8aba816b297c34c84d1140207745ca81d306b213f492f88390eea4c0c554895502a602d20f7c1ef0ebe5c8a0ffc52103fe4f12128c2b303bb0a3c9eb828f03ba09441728b9325ca02442ec90d90eda46cc23742e586ba40bc95082e70b710a3e0ee90dd235e2e4c52d82510d364b9404892c90bb243641af918f13fa06a41a991b30a8a11e44518aa483bb43740ee828f05ca27e45c48a592a1256e455042e586be41420eec82104a20a3c14b835d13f22e2413f862b25ca02441728153068208bc0ee846fa96e06a2172c09105ca13dc4c5847910bd0b96048835d0de2188c0d485d905ca436424c428f88de4374adc82390a22280413f86050ad619243678aa90abe5dac52f869906a6074c185828f2606466c3bb85db0fee1644b3a8b5117ee2cb22afc23904a214ec1ae8297068252dc0a981a905ca11a438b84988a23094423785112ba606a2288c53b09b30b9497044d587fa2f82237d2e50121116e240962500150f0e071855c877705342ae42f18a9e15a2170c5b511060bc20ded61b12fa06520b2c1bd286e2b5c3228703037a14ac08d882d0c8a1c0c0de91590a56059417084b101210b9627c809082cb104434d816518ba3362170c2e1037a50dc8ac882d0da20ad41e1845b07761b4415a847b0d963acc35d86bf15be171ca0083090d5a57840a691e108de046426a828f05ca1dec868951d23662bea26ac1b3146511be0d98a8288b706f4a1b882d0c8a0eec35d86bf0b8e0c7c22d43bb896a0eea22dc77f0cc6110637f80bd1742403c17843bb88f606f48ac882d14fe445c3e190d1236620921cdc7bb00f21e8a0b2c6930d3e1a6c8c9816485c3191438181bd0a5650dc8ac8705105a1b4420896d70d3a0b841dd86bb0b660fac2bc9033185e5514a6742e185c2167c1cd8adf0da21a7415a96d708822b9c5768ae9036613e423487ed15a51106b6b844115022bcc57b811908d2395a220d6d7078632c4220847b07ea460426a952715fd110631487dd0fee431c4e743c395fa2a1440d811903661f6c70e939d0f3a464c58643bb896a00e457e8a8515da2bdc88b91d510350b8634e96d705c10e6e34e96d70b660b8635d91c300722bb45868af713a60d5c23741bd905a191436881bd15be07dc17095cb07361a7436385b32426480444e920721da0b342c2439b8c8a0b849d595cb037a2b7c382882d08220e6c0d588cf15864e2c26c8ad68737191417093ab2b9606f456f87050e0620b4467841115860eec1cd8127024a) (q (ReplayFast.packedGroup 6 0x35c0678d3c866b170c32a42ef8726447a169c6a908f6485441986e50b9a174c8f740cb85e220b440282d30a9e15340aa85090a2a0bc494e88e701950b4e284811b0a9e1454169852102ae0bbc3548b6a85df0b4c290854f02ae14545b582ef09ee11ec90c917085df0b4c290854f0a9a055c28485150a260bc458f929d09ee2c246208b350fbe2b1a169c6f50a9e15340aa850900b214e2160d2c121b206a48b886130cd619c493e427b8c6e1c0c4a586c3045209ec17883bb064109ee959826f86c6310400c4253a0223f341e78fd684831bb452e8ae32e6627fa113c4870721007630983f50039086e77b8ec91ebd011602380451e49082e34186bc84031a7c1cd41c58da6116a0d7c621073d023e587808e827f086c4a041358da20802097c6070c01048e11586ff0515047e34f82c0822b262c5fe41058daa3032077c2d30b7e3c4a076c1912fca0662065cbbb014a2ea2063c61d085d020e2f786830e561af202fc11f024a121407c8bd480b7535c3de405780761afa01ac3ed2d11006602d80190b9e3b0200cc0351f2e001471f80191f3e123c7c580571b2651fc02f4057818e016a00cc05b003205ac065401980b6015c01a8f9700323774742805f030a37e4a17405f8196016e01a805b1bf2261402f8d93000a38fc0d085b880bf00d47cb85d700b600d47c989851bf205bc06d8e85030a34bc041805f003237740028e3f007a0814076814d00cd020e06d935100b5017e0028e3f003237740958f89082e089a02dc0351f2e001471f80191bba03a4021805b287e3e4a02dc0051c7e00646ee80e9025604143a087d5006a3e5c02d84c0806b00d476085cf000a38fc00c8ddd008620047bf825f0006017c3b98035000a3e4c7cf880107a20f5c7c582ef1f11017e10482691e3d00d612980339f3e00d4019808300be519c6c980191bba001471f88f526aa000c06f827b29aa34ba041c0051001017e7c980d517823b0201ac03517823e4c0028e3f00323774074812b00861c7c1e88e6d1f1500d67c98ec101aa001471f80191bba03a4021969907a20f7c1eb8f8b1f423e2424e931880333e4c02f80051c7e0714742801901b606846c940198032364c0e28e85000a068471f4019806a0714742801900be06047cf855102fa1fd46978f890872200c04180d107ae51cc58f872700be15440be8d2f005e051c0028e3f0086045438c8205228e5df4033800307da3a1a01ac05f0302048c7cb83dd1a5e03447ce8419038a3a14a3680051c7e010c01781310e521c7474280051c7e06846c980339efe097c13480330005006602f81691f3e3a1409f8f8900323e5c1ec80051c7e04c4246805f006a14ec25c81230f9a34bc3938134806b06bc74240198032130c03a824100bd006602f81691d0a04fc7c48035091a001471f8043194206047ce817d1a5e10747cf8bd301de12dc7ac801928da04bc78187290e3a042410a8002827f017c09f820b04a715447cf420b9942017c09f81811f3a05a48178f9f02fa125c1058029070e54ec279869f182e30243958d1126f5082e0be83e903025534ab2869d17d652a4005413f827e3e7a0e2c16900bd06be02f8147000a38fc0d094651b2504fe02f81691d0a048c697802f000a38fc7cb8131008606846c98f7f0bae04fc09a8f9304be1ca40688269000600cc38e413f84de017a09ac0830a9e3e4ca388f9c824705f402f40ef87b20f3c7cb849d1f15017e0028e3f1d82048c02f8f97000a38fc760812d008603c40ba8f9d02e234bc06688011efe097c7c9800307ba10641ba8f5926be3c0c68896ec80bf3b040028e3f024604d47c48f9f01de3e4c2a6817110160bb409f869f000a38fc6508c09182e4c647818f8b07a2017a09fcf9f01e2001428d898b2d82200209acec1000a38fc0d78f9f01de3e4c2a68f9d082a0f5c76085cf000a38fc09680431a5e065c07888011efe097c00183751eb2260c9af8fa11a22085c64740ef800a38fc760813502963e7c0028e3f1d8204b40218ca11f3a3e4c06a813f0d02125c26787f5079a0f941f68f891f163e8435e8035070610540778f03042647a41cb413f994204fc0e28f58827f3e4c7ce813f0296001471f8ec1025a010c650820b099e1fd41f283ed1f123e2c7d08c09006a105410c869f0afe0bb2105cec10296001471f8ca1098e066c742817105da1a7c1ba8c09066a3ce209fcec1027e3e742a08f92838b25d416741af82e2048a09fcec1000a38fc09ac1750247066c74240ef92ea4d7a073c123253a427a028c6b717b62292019c2091e3d00167cf800501de3d6409f8e850066154424f91011bba04d47368f8b008e3e4c0738051038a34ba073cf590416085478f85991e7101460d790e91f1100ce0198051019712dc69740518066032c0288f8a819751fc6c980c781963e4a028c0511f1200140778f59027e06140be8e851bba3e5c7ce813d0eb63e4a028c00501de3d6409f8033030a05f47428ddd1f2e014479c94cb0e821f540a08f931bf2032c1ca8d931f420fac757405181ae3e4a019cf97000a00cc697817d027e3a146ee80eb01de3d6409e80511f16011c1e9871f042a08440768f391e063e245db856b018d014609f8e8501d6001406f80ef1eb204f40a0947f0bae0bec38f8205043241bc7d0403381de3d647cb813d027e3a14002814100a2) (ReplayFast.packedGroup 6 0x316477809080cb0a5c91380c5021a01940aac2890dfd019603280c502aa058c0ba829704f64f5c229828917ba0b0c62e88d482ab04340aa84c70efd0e7612f952083170e742ae40c580ca0a5c913829720c6031483985f513a23a9a062c0c502ab0a2410040c5852e420c06286d50d3e097c42c91071c45031614b9083220e097c0628e2301960552062c29721060e7c0a8815f03160664aac80c50efd062e14b908327ae1a7c36a86b90d22114c5ee818a873f0a5c84183971aea441c12f8e228637006400183731dde3a94bea8ed4860f0324a8343018a32032c85142a182d24184112908285370c7c086924084f708a43cc42779bca0ac478442418dfe198a10fc4390019010602088a2800b001436141ef853e58b2035c5e500d5079e0a68764837f13f408d418b89ca14620aac22905120b0a084c1492ad1039ebad825f1f6d031630e83e907da3cda04ece0d19ea384470d8acf1c0d016e30e8432803f05542ae400d900606a2003c39f000b00141cb814d03721bfc100827b0cc50016003800d11d60e5c0a681b90dfe001c006868d0cc61aec341801f0152001412c81310f720d8c7bd80cb1ef90016003800d0632239c02c84a1072e05340dc86ff000a0a6c062802b03ce00a49ea80252c2e114c33183cd05be007c04e80a91a9a016c284810902c605ac0b68c411f36376c7c68f951e3a34a47808137041a06fc0f7405b872e05340dc86ff0cc6001c002801f00b214e42aa816f030e016a062c3cb2c39016e062825f026238f46c881a11d0500361cb814d03721bfc3e48662800f0e5c0dc8200800b0e5c0a681b90dfe027405484a100b214ec324843b2866198c2298167079a0014b3d800d07de4be412d825f01960e9c014838127aa087c0628c75055234c47d580d108ea1ef439d89f1000e37b425f8de6800b0e5c0a681b90dfe198c346801f00b2016c9ea92d525c60a8418b87b906c604c4002405b872e05340dc86ff16ae198c114816707720ae41e686390d1a455c8ac94330876007c05484a100b214ec32481a90236062c065844b01ce09dc02d82810d76080434984db0481016e324816b02da4b5c0f5805a84ef09dc6ca902302d605b402d418b872e05340dc86ff0cc6059c1e68453013a14ec0c5825b04be03146f18fb118ea04dc1548a1485031ff41b287c881cf08a400f814d01ce04c498592d70ffa0db2098c3450f92529c62040e7868a09dc6ca8d07204641848e98c40818b1aec3418306813b0e5c0b484a102fa0164073814901521b14324801f030247ec0bf86ff16ae1aec47382cf04021a0c9ec802900420e9c1409227188238ec0218f011f363e546948f831b1e04c4062809c850347ec06085550896198c114848e843f33ec7268e531cba389c068858b0765016e7808f8d1f363e5471d8d2901a211d4109805a815313dc25081a9015201b485285b528ee087c36184cd0996198c21e8dc0843f13dc0548281051201b410f826d058608040b388eb18e90a0605485b50cc502a627b889500b202a45b5828106022e54b7096d722b2046c4168b8719762a9c2cf88230d7a1a7c52e4301850210bc27b889500b202a45b5830107d64bcc5c6862f0b3e171c2e48655072e0b0c25a900307562e82180c4f7112a02a45c6805916d62d3c7ab842f05030a0408d84f7112a02a402c8b6b06022a9c18d8b952dae45645c38cbb1046167c52e86630d3e0c7414487a4863712840d4828102360fd427b889500b202a45b586f506022a9c376884521a24f840a9901d108e21245c6862f0d964bcc35685610c7627444ff8b870c2e45a4750857515c65bcc52e430189ee2254054831906360c5c18082c304da1bfc3d1868d105a1a0c44c8240860313dc1e8428189ee2254054828106320c6c18b8a5d06020f468fd86b90512198a180c4f7112a0c24161826d0dfe06ac5ab84530cc613cc13c815302c62afc5714281815213dc44a96e1172a0fac5a78b8d00b22dac1d79091109245042c6859f08b500260ae81632d6a0022054c0a909ee12840d484fd02360facb7086c500b20a042e385c90b7e4e9c9a6865505860e5c2ac80710d721acc603863b05122334818822707a613a471a84fd023613dc1b695ab17d6064c06c892c8503198c20784f7090a02a631d89d109ee12840d484fd02360facb7088950d8a01641e885c70b924e9c9a68655072e0b0c26686b90d660a2438588cd2062089c1e9868f09120c0c18081fb050202a401643d1a61657b41b1926d003104262798b57099604241e8448f8aba0fbc32a4485894206a427e811b08b7198c114868d08a60fac31d8289058609b432a8b5718ea13cc96b816102da05a4bc49530887b0384401442f8cc6103e36184cd09961dfa1f5c0590c7214748e885552a1e07e41e343d389e61a440b086571aae5d2ca98410989961544084872b0b12059c041851f0d1a07321e8c4f312a21a043a38192879f0cc449643bb86e200621cfc6c30b8e172432a4037806e36621cad3010aa6055c2a690a3172a14242a981570a9a132c26684b500b20e545b592f30776167c2da8b47073e2e321ddc77f0cc50e7e757862f20062334b7c43958236154c0ab84f700b20e545a7439b9dd213d21cbc55d0196156a1cac3950ce23ea489543958cf611ec5b5438780e213dc62e80ad070a18749a5865a8707))))) (q (q (q (ReplayFast.packedGroup 6 0x407442487f7132e054cb0283532032473456f862f15c2143c34796cd052a101c276829f0d06409c13a827f10d60214470859f0c3e15e4a9683090d824d5c74f42e9a1c25acc5c5424d8366123a125c4ff002d08c63598986836b1b4c34f8bcb0e164e2209cc27f0c1618ac11985630baa160c98a93a50f1e542c04385a906f206d41be40a3868a30d204ac14518150216042827f0c1618ac04a82330ac6175437c858306924c549d2837d06f2205c04380cd027257bc34d802f231e028c48391f0812b2b7404a8ccb098609d451a8afb04270d4c61a4095810a18ac55090eb10921fdcaf7809504ea11a404840958d36463c0d440858c560d14042809504262a84a84964b14de0d7c51a4213884602541b1808513362664118834504fe182c315895502c631145d38c350a162ed445e85a70b4a22c4afc83b9009a23840d8813907ea550a04ac095154243ac4268715108a407442487f70ece02141b0835b133607645824095852a1a7c0428231068a18ac211899b06b62c1488a86f9262a2e9c3b18817178e0764bae8b9e810b08c41a2827f0c1618ac04a82a9010a092c1c793cf049a0f7c10990ef21ca11542d681390fce1e0c189424b868a08c404a82a90cd2199c042827f0c1618ac36486f7117a212442687670fee202438a824f1db257bc043841306f20df40688213069d021613f860b0c561b247fd894d21d61aac1878849108e404c3b387f714e619a4336824b049e57bc17480d111f202141fcce69269d02561a28095046b1a4c6b44095846a0c2431586bd1ac2025211acd6121dd08c62118233068a182c3158231160a3dbc872920f279e2b7cac78aa08463108c11882350bc20d141ad827f0c1618ac28586f7117a21342cf871506f20c241fc8aa1061629bc80986930d790fe6315850b0dee21243fb860b04fe213438a837907c60df40d881ad117a57bc1ef87670496211438890d122820b7c4aa8c4502a6058c2d996e30e321c6c3c083131dae2e9c26e83f908fe1c322d9cbb5268229b2285c6670d561a9c5508c451ad22ed2211c34506be27e413a8c3515f6160c88a8b370236188c2858422893359745098c3685771a6c15482bb1bae463a15dc2b3057612648f39051030e16cc0d4846926b116ce1548b932726450c42690e129262e2a2b0c5610e41126615d82b306a61264001827f17722d0c9c9835922862d6c426911502361bec28790270d522e7224cc2bb05220d4c13c81b314910aee159835315c209fc00c8003057630d458342bb9ff21a6c36791e7030e05ec15d892d071212dc5e142bbaa6e41a485a42b38576475c15984990ae205945624571855215c224cd6d715b90ace1a982b285770aa419182bb1bae463215dc233057613dc953850f0f1a436408d8159093115c613f80030c8a20b47fc87c90ae10aee119879d0d36225481791e705764a9c3c48a730b6623bc01d8b9d250a0dac55245b99036046a2d9c2750a21162e30f858b28ee2c2a2cdc9972b1e4a022ccc6a72096210485c457f912a145c2bf458d8d361b3c2d9858b216a222424e81c71c823cf22c5c5b30b364fac85a457f84ea46ac2df858111ce00ec9ab83e91d3d15e6abb85790a6e305432383a10bf515e65e38de102c2195a029c053109115d64a994f48ab70774572454f851a2b2228ac275269110be4e289c70c46447a1d8cc1508b90a3e365842e84eb0a3c1d8854f0072145413a869b2d2240d4972902f112a5a3c2a6857f2d1e0a3cb48869b04ea145444a92e50a9a1b3c2a78beb206a0ec4385879d03264be442d454f851e1e741cb454d948e2b145a1870113c913064fe8b850e022b8224fc145093e1302159c35f00310a3e159968f2d22134436b82e7276a4454b4796910566134436b82e7051e28b44e48add26022b84b5995092a6a212453f80530bed141e06d842489e318ec49742b382360acc2ad84f10a36141a278c4f102da1bba283c5070a9a05b4817454d8a9e0a34b4885070a9a060c2ba86eb0bd613cc8b188028aeb1a042ba84f28ab70accb48854f0a0e1b3c2ad85792afe4ee42788193051a022c1cb95b310b61a6c4c34579ad22141c159854f0af2146c14683972b6615fc81745899a3e348c7b2457f82ee200a2bcc5070ab1156e2ad84f102e61bba2adc5072e4a5a442a7851b051a156cab4854d12a206242bad54f1005156e0a5855c8a9f141c8df454da05a595c37842b38a0e5c94b02969105651506317862b171616ccb2644e5a05219dc40c44dba772146c07e8bc6898f0d1488a403f8b0600fc14644c3ac0a0772260d287097f51640c944b983f60c0a25bc5a30e161df460c44a5a2ca1bea02fc7030bea154c0db818702de0d043d3868300bd125e5e5847481fb1a3c14f80fd0ca1123e149847b02b249bc3a6902a88eb11d4acc448581b65294baf44758a12146c9dc80892856155a22dc4fd18d510f631695ee885f0a4c23d85dd2db611ecab3440f87ba535a1f7d52907d7095c045899125f10f560b7956a876f5584a3b41fd8b7601e403a864124161eb41db81fd00590f4e9d4913d0cb90f4607882ce87972f2c1ea43b99ab6212487043b388d227ba1a5c5f10bf9023e323808e803b0d2c00e433b868605dc19d439f80f601cc5f180670e0e30e2032c0650cc622dc032863b0cc2187414b90310682058c1cb93d70a32) (ReplayFast.packedGroup 6 0xacc4e442bb84a20aa405282ee84a30aa4128857f13f10ace148856084a30acc154857f1711018614682a90626012401f806104a20d34350856b230641444f4835f05750d3617783f509f2286c40d87dd17261d9c3d782a908d2582420f85db0c4e18a41c9960d143256c41a9882680c30a34154831305de1a6c8c180610ad6479c15984f70352162c4fe881b07ea27ec23486e90fb9018618982ef051a130c23d86cb06b201841c7881b0fba1f6c4cb87751f8a0eac2cf913506120d3434c81d31dbe05921d5d28106990e3e18982ef0962018634d918300c10d6615989f8851b0c4c02491d705de06a440d87e122860a341b0835907f609cc8d589fc86b300fc2ad803f03ba0592146c81b0fc2450c01f81dd136628b4139c3492b0102d63b580b4809715fc15d40498626012413982ef091a15fca5c858b051a012c821881a84e7012422f84f7091a52dc14683610d42187c01f91ab0236150421040a38f361bea024c31300921234ae982730519012602483130d520d6437d848d007e211486880a3296e16e414640a3908a434434d848d007e26b4518847b23660a3428b918f112a028c51b43598d360c4c354848d0df6211486882ef08f646cc14684c7231d0bbe01f811a80931aa4364803f00920d1c14885df0df6211480e939313f2285c23d811a80930c4c0248273807e046c23d91b321b2207a024c313091a0a341ac85170c46574c44a86f107660e3c0248ae108f609cc311862b2c8619bc42483ab132e0bbc56f80a31ffe26f2177c6991d4616649c682ef138d012623d8895076609cc29e83b9218221243fb83bf1a4a57bc024864d0cbe26f21dfc89515c10ee644a862b15c10e3e189848d051a0d6423d95d30a2e22541d982730c461bc415486a9242a1fcc551838f0c5618bc4278a852b1e2e2a1c7c6f523de0fc41c743b393f20214581438f896a145c3118313091a00fc13a8435030614cc5a243598a2e188c01f95d3112a1bc44e680a315ed0d3e9408aa0808f011c0218494861714cc77642e98756167c905835913f5072e366862d0466139201fd1950a1e225418997272c0a072c174869b04ea06cc01f834f06da3b14a4696c71e7609fc245860914025acc379884b0b3e1c4c2a584b5071e1b0201fc2e92c0a5c9c01f830b14f2293c4db8a3706b2291a185c1b32e4e58140e582e9069e09d41b68aa51d8a0c2c7ad838f9fca416a1a7c1b3007e143c0e582e90d3609d4367838f1d8a0d3ca4694ad2d8e05b4a5288970de10e3eb9381cb05d206cc772869b04ea00fc28786cf291a14541c783b303d6172ca8c8fff08ba0f9c29b8573077e54e41d0840d29590ece13a948d2d8e145434d850f007e187c9fc96ab02da585ca5685f32a8a37fc2c3438f8a2a09d4a46838f1d3e07aa1c7c69b0a1e00fc13a86cf2a32117429b848112f244d2174c1cb04ea143cb0297270d9e1a6cb09870b05d2144404842e9a3ce1a6c2a6816523ce1e7413a82e9141a28140d98e1302320d3641689c285d31e7413a82e914ce29840d98e13105a046451242e98d3609d438082b31755072e28796052e4e00fc13a8a3d15860e3c1d982912726411c34d81cb23ce472c1598b191755072e13a803f071e5c9c51e960515864e4c8a1884d0d360ecc28786cf08560d342408bc703960ba4b59858d2c7e0ee4a56816108260db432b83bf1ffd104e9c99143109a104c77d81d321e62d6a209c275007605b429f80908773120434d86cf081a102c352914d1549072e13a803f2e4e28f434d960515860e3c215834d178e120428786cf08ba543c01180270d4a13b4253836d039617cca98434da726450c426828d2d660d3490d8b5287672b0c1a4838f9c5a0ecc4ec846313c90d3e2ff85f3081a102cb1186571eba1224348403f8a1e00fa172c4070c8e193a01fd5d7007e581481382e52e4a28bc4d68a3b0d52225413a8a33147628dc13f860b186a01341a29185145100feb92803f05ca26ca01fd5d7112a0d24b02902705ca09d41c7827f007e297c22f8361069e0db440783b915724ecc5cd43b984ea06cc79a91491d750e3e1729027069258141c78a791746117c1b0834f154a0db440793b2871f0d248138575154a0e3c22f834e871f0b9452d434f86c24af2172c50f05ca581444a91e70d361302172d5d7080e143c81382e50c8e0d3c13a838f1422542c8f38bac871f101c287902705ca191c1a78291093228021a7c291068e143c01f96b31da6211c0a984f30c9e11e430f89f9152e1aa44f9431384ea0242172c3132c0a0d3c17295d713ad0d3e13a95d716010b961a986470a1e409c20382e50fee265cb02864905521b3c34d857115e20d3c56f960d03ee07ac58381d30b360ad4544836d0232387a189c62b06260d4c13f838f11c2167c8a943138c8e143c8139605087609d44e589cf2c86212442387f714e64a144de83b915be0c4c2d0855e86271a6c323850f204e581420386cf15a64b6c14683ab0c460c4c3278c150d2203fc22e43b9855209d499d859f071e272c4e7960d2c8627e469286f310921a642348997277a10ba1c7c59d10d50d3eb0289d704fe09d4580850f209618a458396750c3e4fe42a795af02ee193a189c50f0d1e3ffc20384f3053e0e841c88393112a054cb0282e9108a4074189929b13910c4e287868f080e13cc44a82e9108a)) (q (ReplayFast.packedGroup 6 0x548411c92d70ff900ae1aa8357136600ac09c84f7091a4a3c0e78c4302d215620e7c31d0ab206e41369004805704e41a2928f02a608e434f80a90db61b7427b8357005649048d0831d091a073c0b580ad0585073e0e78199269610e40d586552d8e0e4c0f994c923be09c44fc80b10aee1fcc3a581a4805704e405484f700561234947817102d2056c36a84391aca007a015c139068a529c947817102d2056c0af86d50d3e0a6c5e18239052e13dc237835705aa123401582231c0900ae208829705aa1b549a5843903e610b40f881e52046251c29c858f00562044771839d2a9a0f346808ce91e22354c64744bb82b65432258c0ad0eb112362378139002213f405b446f97d204e41a295f2889b263c77543cb8da60c541e543db89f6046a1dcc4a103510e960b1834c873f198c2bd866085df36ac2a18da881835b0c06042cd80f201c426487ba80bf131402f85230ffd0ade34e84a10d8a1604a0e85bf11ce0fa435e81c1243e0b3210cc48d02324c420e9c1d30fca1dd4940901925260adc10c83db1b790b3e868871109a5094e34f81108407180c1c4413b87124b54212410386b6019203dcbcb120a14da022c36524ca0da411c86d51fca11bc63a93c923b2476c5fa81430206168c35b837f005200841528341040a07dc11286930d3a09041a2807b074a4b9c00182030952011413886272ed643e442287111e7e0acc069c27f04e901161298045091a030421d844d05de1044167875d01a604ec92742cf9fe23ca43258b8a84070d94357817f9d56024208ac61d09a903ce1ad801881a33fcc6a28fe90832091c21740499ca656947244035806a06e4824403582fa4d5413684cb028e05fc01a86810d0e1a3c17c879f073e3ba201ad35528b205fc13684cb0aa2051c06886830d1203cc3918c0905f20b3c01a85c50406045460785690092390c4e040d1a6aa05a40bf83b90aa214ec2588fe91a8a338474e841901a222b4a368ff70e5e0f7c7e444b18aa209b4258827b244e0442258cdbf19c222b21dcd3550aa615447f9433d853a0cf2121c243077112b61f6815100cd129e35a84ba8933090437f87c90d85125e163966086bb1b4c1ae800a85931b4cad481970592029c27481928917139c3734489849609d21c3ca43139e0d5c1dc401b80360e1a098c01b02610c0600d830081db006c076446d80365fa222fc01b1d69115e00d8b3c886b006c620442f8036279a215c01b2fc9108e00d8b108843006c8f2441f803652ba209c01b18b9100e00d897e87f7006c4ae43f780362a1a1f8c01b15650f9e00d8aae87a7006c4b843d1803626321e0c01b17290efe00d8a688773006c57f43b380362e621d5c01b14390d8e00d8362871f006c5134377803629ea1b0c01b14c50d7e00d8a6486b3006c4dc434d8036146219dc01b16350cce00d8a90864b006c50443238036281a189c01b141d0bce00d89d485df006c31242e780362a9a15dc01b170d0ace00d8b90853f006c5b5428d8036297213ac01b13fd09be00d8ae284a3033c8bd424980fa5c5c236834308161034152802c848b14bc7f9424380365772082c29f2b11017e08284c50a464afc02f8554820b13142918555030e03ee09c801880f72fe403d818705e6525c01480fb020a1a741d282138306087a082c141026a04141b64197832e066407f83d083ff3a4c67f8e8c83bb18cc2d841a183fe437c1e08521066504e600d8d36816b1284968863b0c3a08e43998b3b0806196c21c8661015a02d419d80c104b204e41a0845102d607340328581275104e6968899f0a6a10e41988183152904be94e8111803609ba05ac63b0c3a1ccc1b4833a810b07ec6ef406180c218cc262851b0a1242140a98481095a04442ab81ab1c2a43e2030c05900361b4c240847522ba125cac391570a36142484280fd1882054c26d869300a621d4097806f1066411c56591cd17fe2932029c01b169d012e00d937a809301240258d170486343a025c249048e3bca024cefb1e6a0914693403f9fe60ddc7f44015802a1afa00dd1d700a601244fe804b003650dc024803f112a46bcb8d84f7136601844ef89d907ee2712030c049007e046c22b89c880a7012c261827523ae006c024803f0122046c19283fb1391006e024801b13e5012e01f811b0092012c1898053296e0182029c0490096014c030c03f03ba2724b9789b280a700fcb8d81dd139206a41fd89fc80972804024c05300c2012c042803f04ea024408d80492e362e4a025c05300c20214191803f04ea1b5c048811b05ce02940258a5e810b00fc2ad4061803600fc0ee806115ae1a6c0428b692dae5c6c5b3870114a5021601f81dd15ae046c13a80490121018601f81dd00c21a6c8c181650649018601f811b069208cc13a809123ae0c94995900c80a7006c030803f02360214b6e803f03ba2b8456b8a2d19ba1a6c8d5857f15be00ec56e90e100a61aea042c06106c246ac01f811b03ba5b74570406184ea024401f827500c252dc0d484d902350186030803f03ba084c516406180c20d2409c808480c308cc31583490df217543b1859f104e42d2024c3490169006e367848d0626012414682a900c2186c128856b057618dc1e9869b0f3a006c61582b303a6165c38581b31c0e39940d08d70856701848d78cdd06260124177828d04a2475c34c81a913f6) (q (ReplayFast.packedGroup 6 0x5a4c1b6413f80620c64061c4cb0ca900ce01885511f7100c6aad86b9029e451c331803106de06eca3380c3027e1a7c00182fb069601540198317114a3eb47dd8d331c8a0f7c10b802f048e201c089caa502264d7209fc14f037600c47f286b70076044432193ac825736e434840d199ee107420a8cf8806300c4019803b2ab500c60a78031037501967968db51cc237cc7fb83391fd23f74106812b03a100c601883170d72019407180df0d3e0d14bbe836d0daa262cad5928f052e08e40b4816f12fa057c83080d104e204fc1c6947481a3000c323934b0a6a0342018c6b9029e4d5403a8fe50d6e0bac21a86d52ab62f2417c81672efa0bec0018df31fee36d40dd8217006201cc06f8bf91fd2351473083df0102091c095825083e700444e0834907ed07c607180db203d07762ff96588387060c07341c181523dcc00183751dd606dc0dc8240835f02a47f9413d84ee006208ac1630491032611b823b06b902de7f485511dc9028e00882cf11f502266ae8d511ac500f61a684131fe5001e04480e903e6001c0d9809100c200444f9803d0a121aa488589eb094a212442388450f6e1fdc3e287110dc227e40f884a10c4227f46b48ed70cd626cc0e181e1044606bc18f80a28113001c18480e903e606cc04880610022022423c89f32216211c42287c50e221b844fc803d13d6028c111867d136607049a089fc81471aa40cd8fd9092a12d41d782e2807b001c0d9809101d214240f9973f007a55fa044c08901d207cc00381b3012201848ab80a3247227cc4f589b303521aa40ee40a383e6272461d89b2811303a40f98007036602444c586e70a1213cc01ec1530445001e008803d000e0dea01ec1f300221e543c9871120124082003c00703e603a40088309007a27e43709305107620cc41f899720121d2c38a883721e6442c1be81152d66204c044813d014612f43e987cb0ede1d0c14280c9034a53740d340a387c20f646aa40898dc220f438981fd0a96035c14287710f8211ccabe83d71aa900f604484b50079022634e86be807b004401e803b003100f60038091007a07cc074808913e61aa491984f704da1eca01ec00703e603a40088479090202444f986a92216028c4238845109a1f1438887150dc20dec4fc8309042a231425a81fd092202dc7e789f308f21a0435e86c7118a16fc4fd84b52ab6133c4fe83ad0926052c141803d1c01001e07481f3000e09b60a98163044715944e4400781d214240f980610a761344008957f000e11e4434886d13e627ac354910b014621244238845109a1edc3fb87c50e221c54370837b1bee27e410a81f108221004250862113fa193c2fc82830c8214044fd87e31c1242c20f8c6330d52142400881a91f5e16c41f980a9136627f40e1832b0ada456c17489c8800f07cc07480610a121b4c00884f309de122c00c8111044609242a8832f000e07c2111c011003203a40f980610da63b34775832f015207c643a81f113f107f630984ff085107ce07480891401045650189ed023a282a074c11b01d2045450041f180221a543708d69106616ac5024115802244544e4811513fa35a434b80f31365045602580a9002244544e48935058204544f5404b812203a408d804b00220b3c4228855140103a60f8804b012203a441689c081d303a4008810502660b3c38a87eb232244fc18484b5250626ca0f8c0e903e243748ac89fd1392111c4f541f181d243744e4801d0771073e41f884d204104d636890a3185618747b384f082671f8441f84d2820b004408241078c6e449c3304105820a495a074c11b01130224b0a81070222041c4e48089120a04cc274852b090e11e407481b3002227cc4f58c1106520daca7f863f13f627f41d786290f8d04ce384808981d204cc46b81ab0266270408380e90a7604d424096332c4a12140e7815d01120f5401692f509660f9447a84370789073e240963100222f1484284f71f5e20fc38a9731136230444d7413582662704074801125aa27cc08c8e3d02da061ca7293df09fe02da099c10702221a7c09981350a5203a429d80110032061caad89f30356270408c8fbf1cbe14f49c541338d3e14a44e080e90da20ad429481b31c3a04644f94107820e56ac4d94107905a1a5c0748011138206ccb9893430f2a1c4479f96d713f9041641f87152e6103a632293ab0121039e0088018805703cc008cbe902720d1401580e901ce0042074c29b0daa0c5c9619299253a4c2c09983ed020a133c2d7815f0fd1039e09c83452a4204e40738345251e057c1ab835508de00ac20886d505361a7c5e18297009603a43f482390ad211e4083817502d205c42268eeb092e0dcc0e682590005041e09c80e7068a4a3c0af835706aa11bc01584110daa0a6c34f8bc302a6012c07487e92342077c4fc9223106643ec26b811a81d314cc7f98e6102de05e40ba830b1a8a37cc096929501d24b1c08340118272039c947815306ae27045008139005611bc1ab86ab039e004427e925c839f277c4f0842f2189039e1aa835713660196ae18138805704e486e834502722fa4015835500ca055c25d844d1dd60c5c8ec837301ce000a032c34500ca0a6c14b869f0daa06e411c94a70ffa2f0c0af815b02de05a40b582a11cbe37c42c28d4300ce010c0958003079a07f4067932d2f120824795406580ca) (ReplayFast.packedGroup 6 0x5a170c2e1002d0c4631e801680b3016400b430ba0da005a183c4f1002d0c0e307801681eb03d400b42fb9f7a005a17cc449002d0bbe613801685d7308c00b42e9a03e005a171d031002d0b6e5eb801685a7114c00b42cb9dba005a161d4e7002d0b06b3d8016856b256c00b42b3975e005a154c8cd002d019e0338016854b192422b42a18efe005a14dc385002d08fe11f80168517192483442898c9254da143d2d1002d0a1632487fa85071924a94427793a2005a138d6d9002d09b65e8801684a32e8400b4249a866005a123d41d002d090e37f8016847b429400b423ba732005a113d69b002d0896b54801684475b5c00b4219adc2005a10bd685002d08562508016841f18fc00b420d9116005a104d68b002d0816ae280168407267c00b41fb9322005a0fcc82f002d07dea30801683eb19249b741ed98d2005a0f3c8e7002d078e2c0801683c330ac00b41dda332005a036c06d002d075e882801683a31b1400b41a7a146005a0d0c5bf002d06662da801682fb0a2400b41678cb2005a0aec63b002d055e31c8016827f18dc00b413d8c3a005a09bc619002d04b62e48016823f171c00b411d8c923fe2089c287002d042e33080168213198c00b40fd8022119200dc0a9003503d631c81f880cf0ff403340eb81fa1652074c0110e7d03460088962817708b425640b18816089a056cce71c6d028e1e1828a812f0ef404b40678c3a0ed2020c4e3023d005e00b8b9321ba005c5c980eb00820acc570815908ca02440338aa52d2a49345b487890ba204649ce40678212005e056804109a20acc008911515c21b5414e80b1002e028c27b80e90176211438886e11e0e2e1452d86211f9e078443a835b062a4a64961806701ea077c25840bb815a43846228b8a81470acc0208011014624d496082d301222d3486c8b690db2068441993bb171502c620884fd058102b655286ab00820acc00881d71026445452d884521762b841ad928f0e220b3c00b815302b6057c37080910a262e143b6829b085a18847e785c50fb2019c5a680ad2ab901ae27d80a2808301ac08d804102162da415980b1012219f486e8a5b03ae2e4a058c2b3002200641ad8a5b250a1de4b98406b95c2010416f811302361b4c08582b316d21ac400881190c8a4eac04892c90176296c34f82b5003203441198ba51d7e45d43a6827903da4ae40d38e1d02a602c40c381dd00d6193a089c10b16d2010416f836d0226046c08582b302320b7c10c8e450406055c84a957f0d15044e02082df06da0244085804116d20b7c08c82190a0a3912085c11b00820acc16f84750122044c08e8a5b0216041208ec2b3002212045e286e71316054ca518ae1249a13dc8a1883f25ba27f2089c2b300222e4c0eb8019040e296a020c2b30082046c5528bcb14b60044b0a8b9318762b8458b869d170a1b8498288331716402408e90f31699042e27b961f0495010608d8aa5008204264168b9280832da415989fd221621143888ba522762b84349804081ef3b340c38fb681d7004415940d797b2001a068c007056500de14a869f0da600dc9858c0f062e4a74472848706060fb40fa81fb04d219541d0892c819f022c04440cd9efa05ec0b6803b1761030e4a38ffd086502de0a59482814305e4adf834c81030bbc6c0404382da004c00c4037a7124a74094870a8027004c6578345008602dc76683711ec202040bc8171006e0284b0d80f705b652241f587a0814308a4657815d01420fbc3d040a187964762040c345016e02040cc80371d9a00440d98fb90196090a040c0b71d9a34cc06683711ec2010c34f82a90026042c1658f092a46030c03a83cd0142058404091bb04b63c8c70b8755025a3912050c0430216028493596c08143010c05b8ecd06e23d8469982cb2a463c2408580cd055202066cc808101421ca43ab89a11e4637243d040c3829208a46579713118e3ee205bc169006e04e2021c0b702d2010a05bcecd06e23d840848043886a00de6f2834527ce548401b8f6106e20ab4766816b00260044844952306b100de1a280132a424f9c008822903c604f41ac952301c25e743fd861d08a22cea009c003008634cc123801100263ee429d80cb1f6e3eb420c8c792fae1cba009c003008634cc067802f016e0d1468e8ecd00623ecc0a6905b01b63eb417d8d99060e1ca439287270e623ee498b843b006e030c188840f1bca004c72240c3995e083c10b82091e123eec791857d0b264d346dc8888808702dc1a28d1d1d9a05341b780c30d3e0aa41a28d1d1d9a02dc00180110a76037c0188fb3029a32bc0be8de5030a05ac09b8fb71d16561407587410f22140c7dc8be71c8a3eb402180d7082a50fc7d282170e6e3eea061c011051a02dc1a28d1d1d9a00441a3817d027a05ac0f3833d04dd02de2188f60815f1d2436f40ab88d2118c19d408f80761b0a024c7a128860e22019c0d1009100c60188033044a030a019c031098a04fc01980310aa2074409f803125aa053c26581b920f6195435c8167006a15440d586d503ee0ae4089818302d602ac97c80af00d6023c10240aba44e0a9415c8239047a1b5429d8411015600b41c082050876191c21380031fa63fdc05b8f0f01ae15bcac142058116461c03241138caa081496a86630aa206ac00183831fee02dc96f8e611b7e5de41ef811283a3)))) (q (q (ReplayFast.packedGroup 6 0x5ac945868f01360db40448d2121060edc21a8f791ef63ddc0008d26813714742848745013612e4044c0310aa9005e0838089002e027401c803b01cd027634f809d002e1afc94e80ad25fa02e2056c017253a0224073869f0d7e1b4491d85a3015a05ec16880b9800609fc4e040ad818a027600b8089111a0274083869f0d761afc184822d06ce00440d5837b0f2a1c4407483351541027644690dd025d026e075816f0b29022641682e680df0d342098fe6802f20b41738011044620b4550806f0012002c0d385310dc220fc38a801900761a5404881b3002e0dec09e83090602104c71582131dd5005e00483db00221b8c41f8715002d01be41695d722b20244173806f21ba45640448a8105ea012a044c011059e1e5455d89c080df026c1118aa1138218440f081a70a5a0104004915900221a54044836903660444037869f107a20fc389871506f60c2435f84b50496151a04dc04103c2002419983f1003a0da40b2409383320422044ca8d155647245584041834e14b48ac8134803b007402086b101121a4c1474041a2b250dc09a801d20be10ec0498041083e0ccc14883472721024e1118aa102b21a54049893d088613ec546409386a2270200ed159286e04d458f801d07ce0ecc196832280834564020869f01120b9a045c1550629022623d8159052649bc3bd87c325764e6c88b4041877e09341c7400ba1ba002c0dc81a70aa208aa005c6d1034e032c00580410a4a064c0458195042e0d8c34f8397012a24b2020c1a7042e516400580cb015235b2005c1a70196157402081a7019600243688215001606f44b486b30211002e10b80ff099a00246788ecf027e1b441b1869f120a002c151809302aa0b82020c1a701960024678817102e6120c04d82fb1d9e1b4409f8b0f026e430c07896c1042e50f40a5804105d653c408780ff032e24140448a5107761622044cb1f054e027408c81f30031010608480e501763812004c2190011003622f83490911002602081a7001a138c27584e90a5614a400486d102c202b4111808906c502b602086d10012069c294852b001a13a427584e302c2088c09180898d3e0c44100800b0d7611dc0388391053640d2020c163001b4374006800904a61afa00bc1b3002d0036416820f21ba069c294852b0012088c067869f040240d40be80892efa037c181804109be0032044c009034e14a429581e1019e1a7c3688223206a0c4423b80b10402022405680c925f209a405c819106ba106c16381cc81131a7c35d831d2792316415f8c1b09be23bc164838701b20222067d3c91fca416c1a58149019d02b60488009015a4a740fc8110815b24b400488ef034e14a40938009004e0784971893b0d86078409f86d105c2059c18340418da21a7c188812b0d7d002609f81e100820cec0048255044d002609f95cb26ae41249aa8041034e1b4411880bb0d66090c0a5832b0446078409f86d106d20accb8c80090d220b64b9580ce8013078419d8255056620b4133813d0d1e48bc1119719027e069c00480ef02ee02b2020c13f2b960cac82486d1105a010408482212e5646ec456830303920b82110c13f2b9641241958041021209040a5823f12da069c0f08261105a5dfc1b49355019e0884181808b17e2008c19e825c84cb06cc048425d812206cc12e40cf886a0d8c0678190808304fcae581e120920da49aa81a70da20954020816704861acc1778bfb0296103427083fe808304fcae581a704460cac82493552b6607841308369105a5dfc9ab825f04b209548c380b104ca25b463a804105a1099610586bd0d3e10d41b181eb011207341d04261833201b412c810884bb3ab4bba89c0815b5c0c2ec9775015908be819844f04da511a115c1b70486001210dc683053a22920fac00f1c060db413485b683df09ec0ed418b8a66396a0bfc53308260d3421f41298d3e04a4452415b800e09d2091c43500310486813841281bb0d342098b4080cb0db417e8338806b044413f90dd000604740098365053a2554584815b02c605b401a822905063ee43d08fb7009250b4a4c8121014659fc4d38412806b047401a82ff03de097412d8fb90092007ca4c87b10a6900d6182825b0f41004e13f80030222437408e87c9006a438c009923102ee05cc0b68ecd1a6609943d08fb9036200bc06e828b04b60a24a12821b1e4621847848fdf26c9004e088827f000600d408e90e302a643743e480e700320d4c009838f06ee096412f862b069e0a9c2cf8ead29421b0c8a384c506c100d60888239023a1f2436a835706860964130882b0682048c361822f0076049449691470aa200d426582b9080a0f240324123823a048c115807501c624b44728bc303161a740fa8bf302fd0d5e08e86830416020c5e1828b12590d3e86490f883f70d3c4e0407d82c61b4c286890f00fa07ea1aac8590a6508be130822e820f43740884017820e005a0f8c1f1002d06be0d780168383070400b415582aa005a09ac135002d0d2e24c8016867b0e7c00b40c7818e005a081c103002d0ade15b801680bf192402f40b5816a005a00dc01b002d02a60548016867712ac00b405b80b6005a19cd669002d007e324801e8483090400b4005800a005a195c47d002d0ca61ca801686030c0400b43198d1a005a077c0ef002d080610080168147192405143158882) (q (ReplayFast.packedGroup 6 0x3f447758f0d1cbe25bc06a896a801b00341c34041aada533ca5680408057013c00980310d720b4c026817502f205ec194805b01da00ac0d4404f802605441f484cf042a0adcad9404d80261ae408482d3018e06a440180e12f3901062098244803b20b4009800921ba002c0d38531008206a400e8164808f022c361401d803a046a01cc0130016024201ac013001e00d401b81bb00f2416c11c80130d8617bc0b38039030e5e3a01cc01302ba09dc36a8039035210241d48d348073004c11d947b016900de0dc822a806b003c1cb809111ae003c00985310a66010418088ee80670044146835304e9003e009800f0066556c10a8329049215440d480472b6634d2019c033001e004c01a943d006e08540548329049206a4ae095b325f23e8a01bc1e10daa14cc10683a508263ed201ac033001e1b540098035043654cc1a189030bda07b201ac1e11c0614cc054832905ed00ce01a8013001e055c36a82770066083407a81a9006e00e4023834d1a69011e0ab92f92cd60ba201cc157179a08f4117403786521562019c013001e055c13b8035020600dc10a80a9000a0ca426681a92b6600e424f8a5100660bb40cd833103fd00e60ab82772b661b5497c803902be0cdcaac8093061618d4084403983521b5442d821b2a665164a16802107fe02fa01bd0dd0a6500d601a85512ab500d6009800f03e24d5419480b8801f004c00781e10a7200dc824955b006a50f40a280c1011900de0f0853901520ca47da400f8026003c00580a9065214e47f9400f801e0d94924400f802614c4aad90490daa389406e800f027a09ac1348096806b380c8dd818a805f34d40d4402b9fa6351420b8fe8803f004c1244005823e132c002401584b24bf447a8bcf1d31004e0178275002a09fc01b80130c560d3c2cf80030d86007c11481da802700e413f802b002a1bd40018035023a032c1a294a7024a004cad5839d0a66388a01bc02b008e00dc1a294a6808f00ac01a80150c5600e4017804721f2211c3e284b500560d141a98459009a0d7c1c7911706c10136023803924921334015829708b2005431586f5007243e442487f72bde09fc001839d03de09ec711828505e214e404e80bb033e10640d4404780de00e613f802b0daa00dc1a28039098a000ca5380cb002626241ce81291c4500e613f8037002a18ac1a7859f0056000c3618b57023a262c0984037805600d60798034805f001c0088035002203cc015c0150c5600bc06b8015005600dc030802f04ea18ac87c884d0e2a211480e88470f8a21243fb87672cba076433c8673008e0f4a01bc015005e18ac87c8849108a21343b387f7203a1c5409c803703660c4c1e881d8806f18ac87c884d0e2a034c1be402f84de00bc0088235002900be00880a30c1609fc01586d3002a18ac088802f007201840008089099602542e090f91ad2073c0018037108e19ac333875105a22b2c53f87c5009a2b5c0a992d880730064001807f00aa594a017c015002209fc315834f11c2167c18486c08057005401580a304fe18ac87c834f109a167c38a802f002235a41bc86930df900be00a826f0057056c315827f0c162f642ea86f90ac6160c1a482330f26205c0179115274a0df41bc95ef0806021c0d681b107f1005601590dd002e00543b480390352017c0b281bf009e001a01cc02b002e0b7c86e80152d2a00e406c8513013e0172051c00705e5027e289869f0d7e1aec18e831f003e06e40c180e480bb00ac86e801705be0054b4a80390ed2036434f80e700321afc18e80a3000609fc1b982f30646123c1924015802a00ac86e826f000e099413f80110c0e437422a837d1ede1e5c3ca80910fee1c442c880d1159613dc1ed845f0a5618841d84015805603640ad801705261a7c13f965d0692411c3c983790612005400c402b81b20f04008802b00320d6c003809105ea2b92015c3c101b200ac07584110782001c13f80110c0e0174372883b106620fc3b387f7208e1c54572896503aa08cc91b800106f20df476c824f16a206b4108843d08c22cfa02ec0eb0a2610441e0800704fe14ec0088ae512c22594119805d16a2000408d815904e644e43c58b890ece1884127809f2ab9017613f8011174a1e541be81b1035a0de440c86070c5a111c21e846107c6017428040eb8782001c008860701b206a401580eb00022b945a883f3039503ae1e086070236116c57240d981b20442074c1b309fe3baa06cc0d9002200d400340d9a1ba0eac06c8035806a0062072c2d7087102ae5848955294e05b4775406f84fe4d5c82496530005017e3b4811b00be06a40b2801703520fd414f86b102320a3c60f96da80bf017ca1b91b50a5202ac03740d980220ddc1a983aa817f22b408440498092003a016c32f04ce09a405f8101039a00b2055c0ab0549033e169839a819752340ed40c9a596359a05dc3fd2ac2163a05cc551035d01261e78048815b3bac1628e9b03364be425f8e5e813b5d6c94382c48137553c8b184f281131424044800b00be00e42aa40898136147c01385090112554c9ea40898a3e027422c809b015a10d414c80010046585c284950f01121d4c16a816903be2d846cb40ad8032027604d80010a3e008cb0b802702da55049ea8d40813714242ac4001acca4564203851d087614ecb9f973d0a12455c86d816d02d2) (ReplayFast.packedGroup 6 0x4c7f78eed03e24d52012c01303a2009408180170d3e09947768ecd00520a5402a929c804b005c00d80251f72009c0098031179e12a4be8830a806306ac02084250896036ca33905b206d009600d8025002606ec8a381f101b6077418580270bd2128c0264025821a05340a78c43253a00a200dc0250029005e00980910da6006c00a802f0366120400b80310d3e2f2c166804d1786090c02085071d9900c600b801b002a00bc0198031008605b40c3818326fe026c10f4043802604b40cc8015005e12043698019086a014c33f8043009e004c041829d2e9617bc17194670671010e009812d09360a7460d4031802e024400d8015005e00cc0d986d3006200649d48ea5051a0aac1588eb9094e372a018c363002602440d98ecd002e006c00a802f006612043698053065e4ea40d493a718363a9475c828d055e372c0c6818914a1005e0098091003600540178033090206cc018811102c6014caf68239002e010c02f8069011e0114168810880d304449b5922703d2082c45082290635017ea46849b1142023c913404382c604549288ecc80631b4c34f804d0d7a1aec0188ecc8067004c123869d0342159c35e81c7057a390200dc091004606cc00d95ab051a00cc2a295ed05cd006e00980910366010ca4696332ab6017c02080690276036c705905b0302061c00d4069836a044202fd55b025e00a2021c013012206cc7668eed0052149c0888001253901060218ecc807f06c413e837c8073004c14381850411007e009813d0122074403381e711de0be42548947014224b2007c09100be00fc4778013003e01a4048807903a2066400781a900be17bc01f80390752063c0d98cb28073010402780390031013e11c83a5068100fe462802300220064048818702da00fc0278026801f004c09e84d503ae0ff4233803904c6269c00780c3088a06144c2405f802601a4038807901220dfc383831f029a017c09e84d506c600e44c2405f80261ad40cc81d100be1a3c6bc80c5069a137c342405f802607440488c1b11de024402f92f91d5610ac0768d67065e0d8a02fc05f1c4501a60098091044a1b0c0a68143021223bc755842b05a101960fd8a2280c313dc090405f885624b2007c3fd001e269a02dcd61015d00e6008803880af01245504009801207d202ac00906a9014e004807c80a30024032404f80121eca026c0090ad1012600480a48083002403440398012108a01ac009295900be0048536805b0024457402b801222aa014c00906d9009e0048532804b002429a402380120f0200ec009160d006e0778110802b005400e816f0036350400e8015030e06040b781851f72097cbbe8c9c8037024400d88d7002604f45e7815d0215006e00a8013003605bc5e7814105520d3401284f4803700541a680151f720244755801303a20514012805111ca033c0bd943d1f3e00241a683a5090215a421a40158122362ca468015002602440848271007e053c35983a3053640d401740158036008c0718bcf25fa39f400a949c8047362c048401b8122006c22e8023004e443c014812700123ee49228d4080530024a879085038a058c21a836d0199006e014801301223fcc00d81b31dda500c47a8fcb1cf900a600480131fe6006c01a881c804b1b4c34084811815007646b8090802f56cc1d383a9128e448c257400fa0665bfa005d4bb249d002600b8013001e004c004811b004a09bc09c81590526004c0d3801d044600e4012800b00120c9c3c587890f1a43643a782750576014c1fd81b30c2208ccb8681a3034a401c6ad8117016619ac21081d306220a32012c01300160094048401d8026069c296801c804b004c00483db003a041c34f82230e9200440d986e5003220fc2388056801f0da40f0400182ae00940fb81d72b6608fc010800d003a00040079357099e052c014802b02c656ac97c81eb03260644020844b09be02c4016404180422ad2015c15703ee00aa014c0250002003c00e800d0a662322007c4cd017a0902000c157004a07dc0eb95b30352008401480010652003c084830b10b6024c7679478805300740ab802503ee075c11f8021001a4d5c0bf84cf029600a40b1802b809a3812014c02112590096014802b04be0092015c1d100560832014c4cd09960a82012c01d004200349ab904902fe098420382c3058202dc1f283c7004a00a40b3955904163864076836d24620122014c1d1060d0086a9980290026074448181090042097c12c806d2d9e0b6a010c0132a660744481810901f2492400682ff043a0084020955a80434924006953301f20bfc00981d1120608940109459287a05141ff821d065211b4824948304b60b02026c36d06c602140f285bc8057004c0eb801d0a66092401540418aa203d432a402b87fa004c09e81570da6143413182872e725532006c02b0026054435c831902120034020803102a2004c01586b906320424006832900ba0b4c02786b700b60d3402a804c80bb040c1408343053a1f2202ac01d0452074402a8317022101561908c21014e137c0fa404d80260ca44b6801d03a21adc01886b903222d5460483170206137c61081f48083063c07d8281067d003600986b90212007411482d3009e078c0e886b70056054401880c70352200c070874729b21e94a41804116aa2ce418b8103003230840068fe71fea))) (q (ReplayFast.packedGroup 5 0x5043618683206e06641c58035030e006402784348013004c0058001002e038c154801f0069000e0008015005e002c24086d30d3e01ec166804d1cfa2f0c28340018026002c00180010222003c00e8009030207c40c3905b0f7d0026005800f003a00043698111003600a434f84b700110076000801b0052002c36981110006137c607401b8016003c81280910036359c01083988037000c00f8016801f000400581110006006c0bd817508564b0c01940018026002cad595fd0006024400b801d080e2c245f0813700b620cc80480011026442c54d40018026002c0018091002e0074ad5840717c204dc02d883f0e2a08e458481632bfa055c00881b30032061c064800106f6003c1848046803f061c07340038016007c0b081630006006c0488017003a004c10f955925f205ac17182cb00a25d6a00fc00b0006409c00d8091002e007405681c3043d000e009800b0036000c17281370135000e009800b0036000c0be801f026e02441d495b300f206ec477401f8026101c0ab86d3182a098cb9b83a08007004c005801b204e058400f83930122005c00e81570212042c2cf92fb026e000c6a192a92c923c3200fc0132f3a556415a82508037004c0ab813d0a1a006a00ec01302ae13dc27f81a9027a006e10181d7050e095c11b973907420b92005c0130016024400b80110032006c0d98157003e046c27d80fd059e1fac89f84b504ee0074011802901ed008e94e8048803f004c0d9801100d6073c38a837d04f2075c0d484ff259a07f441984b520122f944098111253a2a02005c0130122005c008801906b6006c0d98157001601ac0e7871506fa09e40eb81a909fe4b3441d8833132e40240858109102604dc2cf80ab00c9002e00980170096006c0ab843b012206cc008801906b6046c27d8277001602ac02b400b802600440d986152f7e13ec16787eb227e0f7440a883321f620ec3d781330e2a04148c8830d007e00ac016830f0f0e206c00540178026074401884b5002e006c0118225041a019c0d08027003e251c01c40238026005c00d8157007a09dc0d480250122018408d81b300462154b6594b3108e152414683fb057619ac33c847f08d609d41a981d2807b005c013803c806700a47dc4031802e006c0128091036600c40198ee70086010414640438026055c03a80e301b6037c7f181f703ae026469f81a88083004c00d905b03763dc40a38def055a00640c381831fda081420940338026009c04881b30036127401993551d9a315403380410222004c11f836503ba04dc02186b902a21d9401d83a90635010e01d8e048083004c08987aa8067004c128801a8063) (q (ReplayFast.packedGroup 3 0x4c01b8396800700042668001036e0e5a000c00b0006058c088800b0006058c0008015005e005c1038c890031000e0008015005e002c24086d30006001c34f807b059a01345e18d66800f004c0008015005e024400b800b090248bc00880190076079c0048075035201c40398003000e07ac15080e90366063cbba400980260004004824300060054017808f0026090c120831900ba0442004c01300060244000800b002e00540178481245e06a403c80770992356447781e70752004400c818f1966066c0ce839900c6020416e825f0bb25bd2001c0130016000400a802f090248bc00180090376416c73e935500f2) (ReplayFast.packedGroup 0 0x1300020164000801300060014003800d06520a840e040078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36883 : (runProg 6 (evenMask 217) (s36883,get4 s36883 0) p36883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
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
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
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
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h104 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36883 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z961 87),(R (R (R Z5156 u42 42) u86 86) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1905 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4184 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),Z5423,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z7353 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,Z4484,Z436,Z436⟩,⟨(R Z1390 u123 123),Z5571,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6781,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3257,Z7527,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z691 78),Z4644,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1659,(R (R Z5772 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2607,(R (R Z6945 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3586,(R Z7742 u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5317 u42 42) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1947,Z6214,Z1947,Z1947⟩,⟨(R u117 Z2785 117),(R Z7212 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4290,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5467 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R (R Z6568 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7400,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4530,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1441 u96 96),(R (R Z5664 u42 42) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2432,(R Z6833 u104 104),Z2432,Z2432⟩,⟨Z3357,(R (R Z7602 u31 31) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z716 15),Z4692,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1760 u106 106),Z5812,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,(R Z7016 u104 104),Z2667,Z2667⟩,⟨Z3635,(R (R Z7768 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,Z5355,Z1084,Z1084⟩,⟨(R Z2001 u47 47),Z6302,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7261 u31 31),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4334,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1319,(R (R Z5522 u42 42) u106 106),Z1319,Z1319⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6654 u104 104),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7452 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4564 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z5693,Z1498,Z1498⟩,⟨Z2469,(R Z6878 u47 47),Z2469,Z2469⟩,⟨Z3420,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5092 u42 42) u86 86) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z5954,Z1808,Z1808⟩,⟨Z2704,Z7068,Z2704,Z2704⟩,⟨Z3696,(R (R Z7802 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4134 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1164 87),Z5386,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2036,(R Z6378 u104 104),Z2036,Z2036⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4382 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,(R (R Z5547 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2323,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2323,Z2323⟩,⟨(R Z3180 u64 64),(R (R Z7476 u47 47) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4585 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1545 78),Z5749,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6920,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3506,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z905,(R Z5131 u86 86),Z905,Z905⟩,⟨(R u4 Z1838 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R (R Z7139 u31 31) u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R Z7835 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5170 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z6138,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2756 53),Z7190,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4256,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1218 87),Z5430,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u121 Z2128 121),(R Z6498 u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R (R Z7367 u31 31) u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4492,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1394,Z5577,Z1394,Z1394⟩,⟨(R u78 Z2378 78),Z6789,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3263 u123 123),(R (R (R Z7538 u31 31) u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z695 78),Z4656,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1694 65),(R (R Z5778 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z6981 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3593,(R (R Z7747 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z5328,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1967,(R (R Z6230 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u53 Z2807 53),Z7227,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4308,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1288,(R (R Z5472 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2233,(R (R Z6592 u31 31) u47 47),Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7413,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,Z4548,Z546,Z546⟩,⟨(R Z1471 u31 31),(R (R Z5668 u42 42) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2439,Z6844,Z2439,Z2439⟩,⟨Z3375,(R (R Z7626 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4730,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),Z5837,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2679,Z2679⟩,⟨Z3644,(R (R Z7782 u31 31) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z5363 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2018,Z6322,Z2018,Z2018⟩,⟨Z2859,Z7268,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),Z4342,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,Z5531,Z1326,Z1326⟩,⟨(R u124 Z2278 124),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7457 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4568 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1502 32),(R (R Z5709 u42 42) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6892 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3427,(R Z7676 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5105 u42 42) u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5970,Z1816,Z1816⟩,⟨(R u124 Z2710 124),Z7078,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3722,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4149 u42 42) u86 86) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1172 87),Z5401,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2044,(R (R Z6400 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z7297,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4394,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1367 u31 31),Z5552,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2334,(R Z6725 u104 104),Z2334,Z2334⟩,⟨Z3204,(R Z7483 u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u78 Z679 78),Z4590,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u87 Z1594 87),(R (R Z5757 u42 42) u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6925,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3533,(R (R Z7717 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R Z915 u86 86),(R Z5137 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1859 68),Z6038,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3758,(R (R (R (R Z7841 u47 47) u64 64) u104 104) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z5177 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R (R Z6168 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z7194,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4272,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5452,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u47 47),(R Z6534 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7382 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨(R u32 Z1405 32),Z5586,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2388,(R (R Z6805 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3331,Z7567,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z699 78),Z4670,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1706,(R (R Z5784 u42 42) u106 106),Z1706,Z1706⟩,⟨Z2639,(R Z6998 u47 47),Z2639,Z2639⟩,⟨Z3613,(R Z7757 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),Z5332,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1972 u104 104),Z6246,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2818 53),(R Z7242 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,Z4312,Z281,Z281⟩,⟨Z1305,Z5481,Z1305,Z1305⟩,⟨(R Z2240 u123 123),(R Z6606 u104 104),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3015 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4556 u42 42) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z5676,Z1476,Z1476⟩,⟨(R Z2449 u79 79),(R Z6852 u31 31),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3382,Z7641,Z3382,Z3382⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5077 u86 86),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨Z2693,(R (R Z7033 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3677,(R (R Z7788 u31 31) u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3910,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1101,Z5371,Z1101,Z1101⟩,⟨(R Z2025 u104 104),Z6342,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2883 u64 64),(R (R Z7277 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4352,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,Z5536,Z1331,Z1331⟩,⟨Z2295,(R (R Z6686 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7464,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4573 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1509,(R (R Z5716 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2487,Z6907,Z2487,Z2487⟩,⟨Z3467,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z877,(R Z5109 u86 86),Z877,Z877⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2723 53),(R Z7112 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3729,(R (R Z7814 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4154 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1178 87),Z5407,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z6442,Z2052,Z2052⟩,⟨(R u57 Z2921 57),Z7303,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5558,Z1372,Z1372⟩,⟨Z2345,Z6740,Z2345,Z2345⟩,⟨(R Z3208 u128 128),Z7499,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),Z4615,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1618 32),(R (R Z5762 u42 42) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,Z6932,Z2581,Z2581⟩,⟨Z3551,(R (R Z7726 u64 64) u128 128),Z3551,Z3551⟩⟩,⟨⟨(R Z942 u23 23),(R Z5146 u86 86),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3763,(R (R Z7848 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5186 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,Z6194,Z1939,Z1939⟩,⟨(R u117 Z2780 117),(R Z7199 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4276 u42 42) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),Z5462,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨(R u57 Z2955 57),(R Z7392 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4520,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 Z1429 124),Z5657,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2395 u106 106),(R Z6823 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3351,(R (R Z7587 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z704 78),Z4685,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1736 u42 42),Z5800,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u123 123),(R (R (R Z7008 u31 31) u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3618,(R Z7763 u47 47),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5338,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1976 u104 104),Z6278,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2835 117),(R Z7248 u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u87 Z310 87),Z4328,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1314,Z5493,Z1314,Z1314⟩,⟨(R Z2264 u42 42),Z6638,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3098 124),(R (R Z7443 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4560 u42 42) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1487,Z5688,Z1487,Z1487⟩,⟨(R Z2453 u79 79),(R (R Z6868 u64 64) u128 128),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3413,(R (R Z7651 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z799 78),(R Z5086 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1797,Z5859,Z1797,Z1797⟩,⟨Z2699,Z7038,Z2699,Z2699⟩,⟨Z3686,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4128 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1160 87),(R (R Z5376 u42 42) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2029,Z6358,Z2029,Z2029⟩,⟨Z2898,(R (R Z7286 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),Z4376,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z5543 u42 42) u106 106),Z1338,Z1338⟩,⟨(R Z2319 u47 47),(R (R Z6697 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3175,Z7470,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4581 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,Z5737,Z1518,Z1518⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6911 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3493,(R (R Z7696 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z888,(R Z5127 u86 86),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z6006 u104 104),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z7132,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R Z7827 u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4160 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z5414,Z1182,Z1182⟩,⟨Z2083,(R Z6458 u31 31),Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R (R Z7331 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4473 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5564,Z1379,Z1379⟩,⟨Z2350,(R Z6758 u104 104),Z2350,Z2350⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7521 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4624,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5767 u42 42) u106 106),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2598,Z6938,Z2598,Z2598⟩,⟨Z3572,(R (R Z7735 u31 31) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z952,(R (R (R Z5151 u42 42) u86 86) u106 106),Z952,Z952⟩,⟨(R u53 Z1888 53),(R Z6078 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z7178,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3791,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R Z5158 u86 86),Z967,Z967⟩,⟨(R u117 Z1907 117),Z6114,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R Z7185 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z180 1),(R Z4186 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),Z5424,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),(R (R Z6491 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),(R Z7359 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4488,Z440,Z440⟩,⟨(R Z1391 u123 123),Z5573,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6782,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4646,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),(R (R Z5773 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R Z6958 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3587,Z7744,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z5319,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z6218,Z1949,Z1949⟩,⟨(R u117 Z2787 117),Z7216,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4292,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5468 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,(R (R Z6578 u31 31) u104 104),Z2226,Z2226⟩,⟨(R u121 Z2979 121),Z7401,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨Z1447,(R (R Z5665 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2433,Z6835,Z2433,Z2433⟩,⟨Z3359,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4704,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1761,Z5813,Z1761,Z1761⟩,⟨Z2670,(R (R Z7021 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3637,(R Z7772 u31 31),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z5356,Z1087,Z1087⟩,⟨(R Z2003 u47 47),Z6310,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),(R (R Z7262 u31 31) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨Z1320,Z5525,Z1320,Z1320⟩,⟨Z2273,(R Z6658 u104 104),Z2273,Z2273⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7454 u31 31),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4565 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z5694,Z1499,Z1499⟩,⟨Z2472,(R (R Z6880 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3422,(R Z7661 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R Z5098 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z5958,Z1813,Z1813⟩,⟨(R u124 Z2706 124),Z7071,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3718,(R Z7803 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4136 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1165 87),Z5388,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2038,Z6386,Z2038,Z2038⟩,⟨(R (R Z2910 u104 104) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4384 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1363 u31 31),(R (R Z5549 u42 42) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2325,(R (R Z6710 u64 64) u128 128),Z2325,Z2325⟩,⟨(R Z3181 u64 64),(R Z7477 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4586 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5753 u42 42) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6922,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3527,(R Z7706 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z911 u86 86),(R Z5133 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z6028 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),(R (R Z7142 u31 31) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3745,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5173 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z6154,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),Z7191,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4258,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5444 u42 42) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2131 u106 106),Z6518,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4496,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1395 32),Z5579,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2382,(R (R Z6792 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3317,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z696 78),Z4660,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1698 65),(R (R Z5779 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6986 u104 104),Z2623,Z2623⟩,⟨Z3594,(R (R Z7753 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z5329,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R (R Z6232 u64 64) u128 128),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z7231,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4309,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1299,Z5474,Z1299,Z1299⟩,⟨(R Z2236 u123 123),(R Z6594 u31 31),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3012 57),Z7416,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R (R Z5670 u42 42) u106 106),Z1472,Z1472⟩,⟨Z2441,(R Z6845 u47 47),Z2441,Z2441⟩,⟨Z3376,(R (R Z7629 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4732,Z758,Z758⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨Z2689,(R (R Z7030 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3645,(R (R Z7783 u31 31) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1097,Z5366,Z1097,Z1097⟩,⟨Z2021,(R Z6326 u104 104),Z2021,Z2021⟩,⟨Z2878,(R (R Z7271 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z341 4),Z4344,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1328,(R (R Z5532 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u124 Z2285 124),(R (R (R Z6672 u64 64) u104 104) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7458 u31 31) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4569 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),(R (R Z5710 u42 42) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3460,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z854 65),(R Z5106 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5974,Z1817,Z1817⟩,⟨Z2715,(R (R Z7081 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3725,Z7810,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1175 87),Z5402,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2045,Z6410,Z2045,Z2045⟩,⟨(R u57 Z2917 57),(R Z7298 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5553,Z1368,Z1368⟩,⟨Z2336,(R (R Z6730 u64 64) u128 128),Z2336,Z2336⟩,⟨(R Z3205 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4594,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u87 Z1597 87),(R (R Z5759 u42 42) u106 106),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2560,(R Z6926 u104 104),Z2560,Z2560⟩,⟨Z3534,(R Z7719 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5138 u42 42) u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1860 68),Z6042,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3759,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z5181 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1928,Z6170,Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R Z7196 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4273 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R (R Z5454 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),Z6538,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,(R Z7384 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z499 15),Z4510,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1418 u60 60),(R (R Z5653 u42 42) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u78 Z2389 78),Z6818,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3337,Z7576,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z700 78),Z4672,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1712,(R (R Z5785 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2649,(R (R Z7000 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3614,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),Z5333,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1973 u104 104),Z6254,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2820 53),Z7243,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4314,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1310,Z5486,Z1310,Z1310⟩,⟨(R Z2241 u123 123),Z6622,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3092 124),Z7434,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4557 u42 42) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1478,Z5680,Z1478,Z1478⟩,⟨(R Z2450 u79 79),(R (R (R Z6855 u31 31) u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3384,(R (R Z7642 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨(R u124 Z2694 124),(R Z7034 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3682,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3914,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,(R (R Z5373 u42 42) u106 106),Z1102,Z1102⟩,⟨(R Z2026 u104 104),(R (R Z6346 u64 64) u128 128),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2884 u64 64),(R Z7279 u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4356,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,Z5538,Z1335,Z1335⟩,⟨Z2304,(R (R Z6688 u64 64) u128 128),Z2304,Z2304⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z599,(R (R Z4574 u42 42) u106 106),Z599,Z599⟩,⟨(R u32 Z1511 32),Z5721,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2493,(R Z6908 u31 31),Z2493,Z2493⟩,⟨Z3488,(R (R Z7687 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z882,(R Z5111 u86 86),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5990,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4156 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1179 87),Z5410,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,(R (R Z6446 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z7304 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4418,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5559,Z1373,Z1373⟩,⟨Z2346,(R (R Z6747 u64 64) u128 128),Z2346,Z2346⟩,⟨Z3209,(R Z7503 u31 31),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z684 78),Z4616,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1620 32),(R (R Z5763 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2582,Z6934,Z2582,Z2582⟩,⟨Z3563,(R (R Z7729 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨(R Z943 u23 23),(R (R (R Z5148 u42 42) u86 86) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u53 Z1874 53),Z6062,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5189 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1941,(R Z6198 u31 31),Z1941,Z1941⟩,⟨(R u117 Z2781 117),Z7200,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4280,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R (R Z5464 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7394 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z517,Z4524,Z517,Z517⟩,⟨(R u124 Z1430 124),Z5661,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2428,(R (R Z6828 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3352,Z7592,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z706 15),Z4687,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1738 u42 42),Z5801,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2663 u123 123),(R Z7010 u104 104),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3619,Z7764,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5339,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1977,(R (R Z6290 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7253,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z311,(R (R Z4329 u42 42) u106 106),Z311,Z311⟩,⟨Z1315,Z5501,Z1315,Z1315⟩,⟨(R (R Z2265 u42 42) u60 60),(R Z6642 u47 47),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7444 u31 31),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4561 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,Z5689,Z1495,Z1495⟩,⟨Z2454,(R (R Z6871 u47 47) u104 104),Z2454,Z2454⟩,⟨Z3415,(R (R Z7654 u31 31) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5087 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1799,Z5862,Z1799,Z1799⟩,⟨(R u124 Z2700 124),Z7042,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3690,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4130 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1161 87),(R (R Z5378 u42 42) u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2032,Z6362,Z2032,Z2032⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7287 u47 47),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4378,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R (R Z5544 u42 42) u106 106),Z1339,Z1339⟩,⟨Z2320,(R (R Z6698 u64 64) u128 128),Z2320,Z2320⟩,⟨Z3177,(R Z7471 u47 47),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4582 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1532 78),Z5739,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6913,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3495,(R (R Z7699 u31 31) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z889,(R (R (R Z5128 u42 42) u86 86) u106 106),Z889,Z889⟩,⟨(R u4 Z1834 4),Z6010,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7133,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R (R Z7829 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4162 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),Z5417,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2095 57),(R Z6470 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4474 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5566,Z1381,Z1381⟩,⟨Z2351,Z6760,Z2351,Z2351⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7522 u31 31),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4626,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5768 u42 42) u106 106),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2599,(R Z6940 u104 104),Z2599,Z2599⟩,⟨Z3574,(R Z7737 u31 31),Z3574,Z3574⟩⟩,⟨⟨(R u87 Z954 87),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1891 53),Z6086,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R Z7179 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z5161 u86 86),Z970,Z970⟩,⟨(R u117 Z1909 117),Z6126,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2754 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4188 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1205 u23 23),Z5427,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2125 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4490,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1392 u123 123),Z5575,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2376,Z6783,Z2376,Z2376⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7531 u31 31),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z693 78),Z4650,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),(R (R Z5775 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6965 u104 104),Z2610,Z2610⟩,⟨Z3589,(R Z7745 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z5323,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1955,(R Z6221 u47 47),Z1955,Z1955⟩,⟨(R Z2805 u86 86),Z7220,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z253 u14 14),Z4294,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5469 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6586 u31 31),Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4536,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1469 u31 31),(R (R Z5666 u42 42) u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2435,(R (R Z6838 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3372,(R (R Z7617 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4708,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),Z5821,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,(R Z7023 u104 104),Z2672,Z2672⟩,⟨Z3641,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5357,Z1088,Z1088⟩,⟨Z2014,(R Z6314 u31 31),Z2014,Z2014⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4338,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1322,Z5528,Z1322,Z1322⟩,⟨(R u124 Z2274 124),(R (R Z6662 u47 47) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3105,(R (R Z7455 u31 31) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4566 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3424,(R (R Z7666 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z5103 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨(R u124 Z2707 124),Z7072,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3719,(R (R Z7805 u47 47) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4144 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1166 87),Z5395,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2039,Z6394,Z2039,Z2039⟩,⟨(R (R Z2911 u104 104) u128 128),Z7293,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R Z384 u104 104),Z4386,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R Z1364 u31 31),(R (R Z5550 u42 42) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2328,Z6715,Z2328,Z2328⟩,⟨(R Z3182 u64 64),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z645,(R (R Z4587 u42 42) u106 106),Z645,Z645⟩,⟨(R u87 Z1590 87),(R (R Z5754 u42 42) u106 106),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,Z7708,Z3530,Z3530⟩⟩,⟨⟨(R Z913 u86 86),(R Z5134 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1853 68),Z6030,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3749,(R (R Z7837 u47 47) u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z5174 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z6162,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),Z7192,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4267,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,Z5447,Z1235,Z1235⟩,⟨Z2189,(R (R Z6530 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2943 121),Z7373,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4498,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1399 32),Z5582,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u78 Z2383 78),Z6796,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3319,(R (R Z7563 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z697 78),Z4667,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1700 65),(R (R Z5781 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R (R Z6991 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3595,(R Z7755 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5330 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,Z6234,Z1969,Z1969⟩,⟨(R u53 Z2809 53),(R Z7232 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4310,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1300,Z5476,Z1300,Z1300⟩,⟨(R Z2238 u123 123),(R (R (R Z6598 u31 31) u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3013 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4554 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1473 u31 31),(R (R Z5671 u42 42) u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2444,Z6846,Z2444,Z2444⟩,⟨Z3378,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5074 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,Z5842,Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z7031 u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3651,(R (R (R (R Z7786 u31 31) u64 64) u104 104) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5367,Z1098,Z1098⟩,⟨Z2023,Z6330,Z2023,Z2023⟩,⟨(R Z2880 u64 64),Z7274,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z4346,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1329,Z5533,Z1329,Z1329⟩,⟨(R u124 Z2287 124),Z6674,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4570 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1505,(R (R Z5713 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2481,Z6904,Z2481,Z2481⟩,⟨Z3462,(R (R Z7681 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z859,(R Z5107 u86 86),Z859,Z859⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z7087,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R (R Z7811 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4151 u42 42) u86 86) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1176 87),Z5403,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2047,Z6422,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z7299,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨Z2342,Z6733,Z2342,Z2342⟩,⟨(R Z3206 u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),Z4598,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5760 u42 42) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2575,Z6928,Z2575,Z2575⟩,⟨Z3547,(R Z7721 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z5141 u86 86),Z917,Z917⟩,⟨(R u68 Z1864 68),Z6046,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z7163,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3761,(R (R Z7845 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z5182 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,Z6174,Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z7197,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4274 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1265 121),Z5459,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2215 u47 47),Z6542,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4512,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1423,Z5654,Z1423,Z1423⟩,⟨(R u78 Z2390 78),Z6819,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3339,(R (R Z7577 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z701 78),Z4674,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1734 u42 42),(R (R Z5788 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z7005 u31 31),Z2658,Z2658⟩,⟨Z3615,Z7759,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),Z5334,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1974 u104 104),(R Z6270 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2833 117),Z7246,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4324,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1311,Z5488,Z1311,Z1311⟩,⟨Z2242,(R (R Z6626 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u124 Z3093 124),(R Z7438 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4558 u42 42) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z5685,Z1479,Z1479⟩,⟨(R Z2451 u79 79),(R Z6860 u47 47),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3385,(R Z7643 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z777 32),(R Z5081 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨(R u124 Z2697 124),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3683,(R (R Z7791 u31 31) u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3934 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1157 87),(R (R Z5374 u42 42) u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2027 u104 104),(R (R Z6348 u64 64) u128 128),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2885 u64 64),(R (R Z7280 u47 47) u104 104),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4366,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,Z5540,Z1336,Z1336⟩,⟨(R Z2316 u47 47),(R Z6690 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7467 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4575 u42 42) u106 106),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1513 32),Z5732,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6909,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3489,(R Z7691 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z5113 u86 86),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z5994 u31 31),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7122 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4157 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1180 87),Z5411,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,(R (R Z6448 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u57 Z2926 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5560,Z1375,Z1375⟩,⟨Z2347,Z6749,Z2347,Z2347⟩,⟨Z3211,(R (R Z7511 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z685 78),Z4620,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1623 32),(R (R Z5764 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2583,Z6936,Z2583,Z2583⟩,⟨Z3566,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R u87 Z948 87),(R (R (R Z5149 u42 42) u86 86) u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u53 Z1879 53),Z6074,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R (R Z7851 u64 64) u128 128),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5192 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,Z6206,Z1942,Z1942⟩,⟨(R u117 Z2782 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z225,Z4282,Z225,Z225⟩,⟨(R u121 Z1274 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6562,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z535,Z4528,Z535,Z535⟩,⟨(R u124 Z1435 124),Z5662,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2429,Z6829,Z2429,Z2429⟩,⟨Z3353,Z7593,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z707 15),Z4689,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1744,Z5803,Z1744,Z1744⟩,⟨(R Z2665 u123 123),Z7012,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3620,(R (R Z7765 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z5352,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R Z6292 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R Z7254 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4330 u42 42) u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1316,Z5504,Z1316,Z1316⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6650 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R Z7447 u104 104),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4562 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1496,Z5691,Z1496,Z1496⟩,⟨Z2465,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2465,Z2465⟩,⟨Z3417,(R (R Z7657 u31 31) u47 47),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z5088 u86 86),Z811,Z811⟩,⟨Z1802,Z5864,Z1802,Z1802⟩,⟨(R u124 Z2701 124),(R (R Z7052 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3691,Z7799,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4132 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1162 87),(R (R Z5380 u42 42) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2033,Z6364,Z2033,Z2033⟩,⟨(R Z2907 u128 128),Z7288,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4380,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,(R (R Z5545 u42 42) u106 106),Z1340,Z1340⟩,⟨(R Z2321 u47 47),(R (R Z6700 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3178,(R (R Z7473 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4583 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6914 u47 47),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3498,(R (R Z7702 u31 31) u47 47),Z3498,Z3498⟩⟩,⟨⟨Z890,(R Z5129 u86 86),Z890,Z890⟩,⟨(R u4 Z1836 4),Z6014,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4166 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1196 32),Z5420,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2100 57),Z6478,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z7347 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4475 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5568,Z1384,Z1384⟩,⟨Z2356,(R (R Z6763 u64 64) u128 128),Z2356,Z2356⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7523,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4628,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5769 u42 42) u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2601,Z6942,Z2601,Z2601⟩,⟨Z3575,(R (R Z7738 u31 31) u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u87 Z956 87),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 Z1900 117),(R Z6090 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3797,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z5163 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),Z6130,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2755 53),Z7188,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4254,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1215 87),Z5429,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u121 Z2126 121),Z6494,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z7366 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4491,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1393 u123 123),Z5576,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2377,(R Z6787 u104 104),Z2377,Z2377⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7535 u31 31),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4652,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1692 65),(R (R Z5777 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R (R Z6970 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3591,Z7746,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5325,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,(R Z6222 u47 47),Z1957,Z1957⟩,⟨Z2806,Z7223,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z4296,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1282,(R (R Z5471 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2230,(R (R Z6590 u31 31) u47 47),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7412,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4540,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1470 u31 31),(R (R Z5667 u42 42) u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2438,(R Z6839 u31 31),Z2438,Z2438⟩,⟨Z3373,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4716,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),Z5826,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2673,(R (R Z7024 u47 47) u104 104),Z2673,Z2673⟩,⟨Z3642,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5359,Z1090,Z1090⟩,⟨Z2016,Z6318,Z2016,Z2016⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7266 u104 104),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4340,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,Z5530,Z1325,Z1325⟩,⟨(R u124 Z2276 124),(R Z6666 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7456 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4567 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1501 32),(R (R Z5708 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6883 u64 64) u128 128),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3425,(R (R Z7672 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z5104 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z5966,Z1815,Z1815⟩,⟨(R u124 Z2709 124),(R Z7076 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3721,(R Z7806 u104 104),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4148 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1169 87),Z5399,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2040,(R (R Z6398 u64 64) u128 128),Z2040,Z2040⟩,⟨(R u57 Z2914 57),Z7295,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,Z4390,Z387,Z387⟩,⟨(R Z1366 u31 31),Z5551,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2332,Z6716,Z2332,Z2332⟩,⟨Z3183,(R (R Z7482 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4588 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1592,(R (R Z5755 u42 42) u106 106),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6924,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R (R Z7711 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z914,(R Z5136 u86 86),Z914,Z914⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z7154,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z5176 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,(R (R Z6166 u64 64) u128 128),Z1919,Z1919⟩,⟨(R u53 Z2759 53),(R Z7193 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4268,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1239 57),Z5448,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z6532 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R (R Z7376 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4500,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1400 32),Z5583,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u78 Z2384 78),(R Z6797 u31 31),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z698 78),Z4668,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1703 65),(R (R Z5782 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6997,Z2635,Z2635⟩,⟨Z3596,(R (R Z7756 u47 47) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5331,Z1023,Z1023⟩,⟨(R Z1971 u104 104),Z6238,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2817 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4311,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1302,Z5479,Z1302,Z1302⟩,⟨(R Z2239 u123 123),(R (R (R Z6600 u31 31) u64 64) u128 128),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),(R Z7428 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4555 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,Z5673,Z1474,Z1474⟩,⟨Z2448,(R (R Z6847 u64 64) u128 128),Z2448,Z2448⟩,⟨Z3380,(R Z7637 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z765 15),(R Z5076 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,Z5848,Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z7032,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3675,(R Z7787 u31 31),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3902 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5369,Z1100,Z1100⟩,⟨(R Z2024 u104 104),Z6334,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u64 64),Z7276,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4350,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,Z5535,Z1330,Z1330⟩,⟨(R Z2290 u106 106),(R Z6678 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7462 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4572 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,(R (R Z5715 u42 42) u106 106),Z1507,Z1507⟩,⟨Z2484,Z6905,Z2484,Z2484⟩,⟨Z3465,(R (R Z7684 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z864,(R Z5108 u86 86),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z7091,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3727,(R Z7812 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4152 u42 42) u86 86) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1177 87),Z5406,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2050,Z6434,Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R Z7301 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4402,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5557,Z1370,Z1370⟩,⟨Z2344,Z6734,Z2344,Z2344⟩,⟨(R Z3207 u128 128),(R (R Z7488 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),Z4600,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1617 32),(R (R Z5761 u42 42) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2576,(R (R Z6931 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3550,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z938 u23 23),(R Z5144 u86 86),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1865 u104 104),Z6050,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2742 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3762,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5185 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z7198,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4275 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5460,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z6546 u104 104),Z2216,Z2216⟩,⟨(R u57 Z2953 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4516 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u124 Z1424 124),Z5656,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u78 Z2394 78),(R Z6820 u31 31),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z702 78),Z4676,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1735,Z5796,Z1735,Z1735⟩,⟨(R Z2660 u123 123),(R (R Z7006 u31 31) u47 47),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3617,(R (R Z7762 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5336,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1975,Z6274,Z1975,Z1975⟩,⟨(R u117 Z2834 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4326,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1313,Z5492,Z1313,Z1313⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6628 u64 64) u128 128),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3094 124),Z7439,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4559 u42 42) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,Z5687,Z1485,Z1485⟩,⟨(R Z2452 u79 79),(R (R Z6862 u64 64) u128 128),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3412,(R Z7646 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z797 78),(R Z5084 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1794,Z5856,Z1794,Z1794⟩,⟨Z2698,(R (R Z7036 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3684,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4126 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1158 87),(R (R Z5375 u42 42) u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2028 u104 104),Z6350,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2892,(R (R (R Z7282 u64 64) u104 104) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z353 4),Z4368,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,(R (R Z5542 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2318 u47 47),Z6694,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3158,(R Z7468 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4576 u42 42) u106 106),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1515 32),Z5736,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2502 u104 104),Z6910,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3491,Z7695,Z3491,Z3491⟩⟩,⟨⟨Z887,(R Z5114 u86 86),Z887,Z887⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R (R Z7826 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4158 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1181 87),Z5413,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,Z6454,Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4472,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5562,Z1378,Z1378⟩,⟨Z2348,Z6756,Z2348,Z2348⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7513 u31 31),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4622,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5766 u42 42) u106 106),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2585,(R Z6937 u31 31),Z2585,Z2585⟩,⟨Z3568,(R Z7733 u31 31),Z3568,Z3568⟩⟩,⟨⟨(R u87 Z950 87),(R (R (R Z5150 u42 42) u86 86) u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 Z1885 53),(R Z6077 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z7176,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3778,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z5315,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1945,(R Z6210 u104 104),Z1945,Z1945⟩,⟨(R u117 Z2784 117),(R Z7206 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z228,Z4288,Z228,Z228⟩,⟨(R u121 Z1276 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,(R (R Z6566 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7397 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z540 u79 79),Z4529,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 Z1436 124),(R (R Z5663 u42 42) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2430,Z6831,Z2430,Z2430⟩,⟨Z3355,(R (R Z7596 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z710 15),Z4690,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1750,Z5805,Z1750,Z1750⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3633,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨(R u117 Z1069 117),(R (R Z5353 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z6294,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4332 u42 42) u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨(R Z2267 u60 60),(R (R Z6652 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7449,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4563 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,Z5692,Z1497,Z1497⟩,⟨Z2467,(R (R Z6877 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3418,(R Z7658 u31 31),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z814 1),(R Z5090 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5871,Z1805,Z1805⟩,⟨(R u124 Z2703 124),(R (R Z7067 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3692,Z7801,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4133 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1163 87),(R (R Z5381 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2034,Z6370,Z2034,Z2034⟩,⟨(R Z2908 u104 104),(R (R Z7289 u64 64) u128 128),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4381 u42 42) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1341,(R (R Z5546 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2322,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2322,Z2322⟩,⟨(R Z3179 u64 64),(R Z7475 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4584 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1536 78),Z5748,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R Z7703 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z899,(R Z5130 u86 86),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z6018 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7138 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3739,(R (R Z7832 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z175,(R Z4170 u86 86),Z175,Z175⟩,⟨(R u32 Z1197 32),(R (R Z5421 u42 42) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2102 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4476 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u123 123),Z5570,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2362,Z6775,Z2362,Z2362⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7525 u104 104),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z690 78),Z4643,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5770 u42 42) u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2602,(R Z6943 u47 47),Z2602,Z2602⟩,⟨Z3585,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z958,(R (R (R Z5155 u42 42) u86 86) u106 106),Z958,Z958⟩,⟨(R u117 Z1903 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z7182 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36883 ok36883)
