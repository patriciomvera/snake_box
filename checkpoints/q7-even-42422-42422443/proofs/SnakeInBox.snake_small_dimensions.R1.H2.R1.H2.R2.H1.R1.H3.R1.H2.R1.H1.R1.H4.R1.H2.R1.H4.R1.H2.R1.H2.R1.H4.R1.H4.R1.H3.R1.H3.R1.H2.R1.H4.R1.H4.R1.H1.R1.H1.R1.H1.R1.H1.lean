import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227961) (lf 8560081975002093977638) (lf 90117)) (node (lf 1035923583082487942) (lf 1026943869269082208) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 136353804124246) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 6125057700878335901710) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1253509) (lf 3482023) (lf 1556540) (lf 1253509)) (node (lf 1062944631225090188) (lf 11543347244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1522263958621798418) (lf 1022431474152505358) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 62129454063665) (lf 999895880608120852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812111379) (lf 95666571755566) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8855464071760653877294) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1044959920468590648) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612431) (lf 138547391594550) (lf 6375612431) (lf 6375612431)) (node (lf 12819325103) (lf 14362001462) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 7231862344203410636812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 96767761055776) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335429) (lf 3162439) (lf 8560262118987189125158) (lf 1335429)) (node (lf 15637749927) (lf 1135032459483644004) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 138553766936676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958115) (lf 999877188910546958) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3473789) (lf 15570813032) (lf 11476770955)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 134154915823812) (lf 1022418280549646358) (lf 134154915823812) (lf 134154915823812)) (node (lf 1085497268139327664) (lf 114361960628244) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3691192343) (lf 1080959577141149742) (lf 3691192343) (lf 3691192343)) (node (lf 134152768102578) (lf 102266661453876) (lf 134152768102578) (lf 134152768102578)) (node (lf 2072797) (lf 1044959921408114758) (lf 2072797) (lf 2072797)) (node (lf 113643491687329514818043960) (lf 1044939577221775382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1843361) (lf 1144016568389681157) (lf 1843361) (lf 1843361)) (node (lf 4765294659) (lf 12482871354) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 8117396131735627300876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162383) (lf 7674728328156437577760) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3227993) (lf 7674728336952530599984) (lf 303109)) (node (lf 12550774955) (lf 1144050653250650119) (lf 12550774955) (lf 12550774955)) (node (lf 16040845511) (lf 8855473106447699329120) (lf 16040845511) (lf 16040845511)) (node (lf 7315693645) (lf 127552879132686) (lf 7315693645) (lf 7315693645))) (node (node (lf 774698310208405636) (lf 783720902222528556) (lf 118761215164496) (lf 774698310208405636)) (node (lf 62125695672361) (lf 9297969756748374245422) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 1022413883174158368) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 5903651740395191353366) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 1008905281503756340) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289750364184) (lf 9371909858729212428340) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690018337) (lf 16846143582) (lf 53332690018337) (lf 53332690018337)) (node (lf 1007675) (lf 8560009910810986151962) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 8412724206189379584058) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 792711602964168718) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277089) (lf 6789149506826970382372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335879) (lf 3359079) (lf 12348522552) (lf 335879)) (node (lf 59927477723173) (lf 8855247897879028072492) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 1022408384273760268) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 1044923081459761172) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 1026915279751708679) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 117659421818926) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 1022425978204897318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 6789140491931134230550) (lf 2040053) (lf 2040053))) (node (node (lf 102264984453258) (lf 8926101558) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 9298185932829023305780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961617) (lf 936825693675880460) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544902529118) (lf 118757591285786) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113556504708) (lf 15436144742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 16643981388) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 6493947546356924235790) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 936838887815741476) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 8117396146029278461990) (lf 155655)) (node (lf 3288670247) (lf 1035951068658057312) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 9150621006130030886998) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 855775198195269646) (lf 892971) (lf 892971))) (node (node (lf 1384593) (lf 3252619) (lf 14496235580) (lf 1384593)) (node (lf 26941189316623) (lf 1144008871808434220) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 124805710135316) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 936849882931986452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 95666571935790) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 9150620984139798331438) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 124808529051708) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 7674674279463350894614) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375530511) (lf 12483338298) (lf 6375530511) (lf 6375530511)) (node (lf 139650796044462) (lf 1144031961552699446) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132933) (lf 747674507984289804) (lf 130307766132933) (lf 130307766132933)) (node (lf 3383707) (lf 7969822190140798730272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3342663) (lf 127554489745446) (lf 1335431)) (node (lf 12416589993) (lf 1080990363466727526) (lf 12416589993) (lf 12416589993)) (node (lf 14027415751) (lf 138553901154406) (lf 14027415751) (lf 14027415751)) (node (lf 1859787) (lf 999903580411117582) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 3383707) (lf 114362363281476) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 9298194935630231552044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587207) (lf 15234940950) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 13153894420) (lf 974947) (lf 974947))) (node (node (lf 84023517546404981246148614) (lf 1144009971790233646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 9150422829054728552500) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523620447) (lf 1022439175163199568) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238745) (lf 114359276273686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2617548835) (lf 1089612) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 8265105217603160948794) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 936853185493598220) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227925) (lf 8560181050895361425440) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3342685) (lf 8560262124484747264048) (lf 1613957)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159878) (lf 9298194966416557129828) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315497005) (lf 82467398795284) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 94566925910060) (lf 127557308317776) (lf 9961448974183116652550)) (node (lf 11216124826914795094032) (lf 11677384750) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 15235022880) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8559982887014198624278) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 131953475846196) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 6051171644292049518604) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 855780696558796826) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 1035945570965700694) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027736542807803314182) (lf 8855464078357723643962) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 9529622542) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 91270471270436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335889) (lf 3178857) (lf 8117450199120411656248) (lf 335889)) (node (lf 90673421238057828838834188) (lf 837764092583657516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078722576) (lf 1022425976460066828) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 936838887815544852) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715087) (lf 1080958477629521964) (lf 10805715087) (lf 10805715087)) (node (lf 8855234388183685070992) (lf 123156980039726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348761) (lf 15235072038) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549813) (lf 6494001593950499291158) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832377997) (lf 1105974) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998078634) (lf 9150666023434607001652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8302034753247350751392) (lf 6789077436038792790028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902529118) (lf 127553684439066) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30239724199971) (lf 16107233392) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 1035951066443415628) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 84671925010446) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260721) (lf 1044925280483246116) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3244349) (lf 882796790993616934) (lf 286731)) (node (lf 3825541157) (lf 1144037459715145824) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 125359358771296) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 7674638246268285353998) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3449251) (lf 15570108476) (lf 1646761)) (node (lf 11142328842320922066958) (lf 8855401020266358947884) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14832787653) (lf 124808529051668) (lf 14832787653) (lf 14832787653)) (node (lf 132507057856689) (lf 12348489748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 11678031918) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 837768490630168628) (lf 33538661720085) (lf 33538661720085)) (node (lf 136904298930377) (lf 2056252) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 101165136543766) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1026922978548154426) (lf 1318945) (lf 1318945)) (node (lf 12416589985) (lf 16107044918) (lf 12416589985) (lf 12416589985)) (node (lf 128108474179749) (lf 6789194529629104635916) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 104464342548512) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3260753) (lf 8117396151526836600880) (lf 1597579)) (node (lf 1400875) (lf 1135033558861054054) (lf 1400875) (lf 1400875)) (node (lf 16040730823) (lf 139654083887216) (lf 16040730823) (lf 16040730823)) (node (lf 1663147) (lf 108861181181966) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 3506559) (lf 122058944790596) (lf 1155085)) (node (lf 8781505959783715618958) (lf 9372080991117006307372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 1022418280818081818) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 999913472794427412) (lf 2056437) (lf 2056437))) (node (node (lf 117657945956486) (lf 837768490630152199) (lf 117657945956486) (lf 117657945956486)) (node (lf 11437512780695877238806) (lf 1008905279020564532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114603743) (lf 16846028880) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933528) (lf 120956346138646) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 125353251864652) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 9371909862027747311674) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 114358605185036) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 114359947362336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3473761) (lf 122057602613296) (lf 319495)) (node (lf 1417261) (lf 810742494550982700) (lf 1417261) (lf 1417261)) (node (lf 1071978771065127054) (lf 9298276032309361573990) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484325) (lf 10066509844) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 94567060308012) (lf 127557845188696) (lf 1187857)) (node (lf 132503030849709) (lf 7896044228741662457902) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 124805576097828) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 855771900197208086) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 1116991671687872519) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280857) (lf 8412724202890844700724) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738600452128) (lf 639588116927201292) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14020088513050138345532) (lf 104463939895322) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229436579) (lf 1144031961552699397) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430052551) (lf 9298276008120105762874) (lf 14430052551) (lf 14430052551)) (node (lf 66527500738601) (lf 675618013457858574) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260711) (lf 96768029491236) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598057) (lf 3391851) (lf 8117504242315940200504) (lf 598057)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1044959917515800588) (lf 15101206673) (lf 15101206673)) (node (lf 1958119) (lf 11006148628) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 1144008872278605868) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 136351119769646) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769369) (lf 1044959919931719728) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 120957017735308) (lf 125353386082358) (lf 120957017735308) (lf 120957017735308)) (node (lf 9224227823600260169882) (lf 102259682132022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 6789122472035066576908) (lf 827491) (lf 827491)) (node (lf 1148555360443678910) (lf 90170691190816) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 1135032458745249868) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 720654009731645454) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473717) (lf 114360215797796) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 12752044070) (lf 548899)) (node (lf 7046897705) (lf 1080989263955099748) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 138553498501216) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 7674674275065304383502) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 3375485) (lf 999917877283504216) (lf 1812045835)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443482309) (lf 2056212) (lf 16443482309) (lf 16443482309)) (node (lf 1085498367919587504) (lf 120952453562388) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10182836929063844724740) (lf 1008901983103090734) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1008905279020384308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725987057741) (lf 15235317828) (lf 68725987057741) (lf 68725987057741)) (node (lf 66527500640313) (lf 10066821142) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319065) (lf 1080966174076698682) (lf 1319065) (lf 1319065)) (node (lf 12752126112) (lf 1026943867054456886) (lf 12752126112) (lf 12752126112)) (node (lf 8707908163813707907236) (lf 96766418878476) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 10737909792) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 999895880608219184) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 1135039056553410672) (lf 3959775267) (lf 3959775267)) (node (lf 16040730767) (lf 8486529217773582450784) (lf 16040730767) (lf 16040730767)) (node (lf 8389533805) (lf 8191345238716696985614) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797121270329483268) (lf 1105925) (lf 120959567364166) (lf 9887797121270329483268)) (node (lf 26941189365777) (lf 98967723868206) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511432038389123694614) (lf 1044959918455324698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 14764703764) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 12080021509) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690051161) (lf 16846094424) (lf 53332690051161) (lf 53332690051161)) (node (lf 1121531562716496056) (lf 6789122479731647971354) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 138547391594572) (lf 1351717) (lf 1351717)) (node (lf 13490495683) (lf 131953878499386) (lf 13490495683) (lf 13490495683)) (node (lf 9076843046387410583718) (lf 127552744914956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490079) (lf 120957017227296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3391845) (lf 936849882932019256) (lf 1368199)) (node (lf 33538393350181) (lf 98967589650476) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 1022399588180606988) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 828750296124751892) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 11543085063) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849681) (lf 8855274920576303972398) (lf 132503030849681) (lf 132503030849681)) (node (lf 8191327264458147414166) (lf 15235055652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 8191075027137100775446) (lf 8389566517) (lf 8389566517))) (node (node (lf 3959644179) (lf 1135006071204577332) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 720652908340871180) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105000128732) (lf 999903581216423962) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 125906229502117) (lf 15033171975) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 15033172044) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 8191029986742780477454) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522861) (lf 7674674287159932289060) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3375473) (lf 118759604551736) (lf 1253511)) (node (lf 792728653582860428) (lf 8855274919476792344620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 1022401787338113038) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1958063) (lf 11140382740) (lf 1958063) (lf 1958063))) (node (node (lf 14027202705) (lf 810743599498428462) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 8855446057362144362542) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 124806918275128) (lf 15101272279) (lf 15101272279)) (node (lf 8121147447) (lf 91269531746326) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813711) (lf 131950455947318) (lf 2214813711) (lf 2214813711)) (node (lf 68723570810925) (lf 1135009369000722486) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 8560009903114404757516) (lf 1892579) (lf 1892579)) (node (lf 3162371) (lf 91270202834976) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270279) (lf 123159664394326) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 8117288046444081840142) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 127554355527716) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3277113) (lf 96768163708966) (lf 155653)) (node (lf 1035923583015338118) (lf 1026943869403299936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335817) (lf 138552827412566) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 6493992582353198022670) (lf 909421) (lf 909421))) (node (node (lf 1384581) (lf 3359091) (lf 13153894460) (lf 1384581)) (node (lf 1062946280693858444) (lf 1008900880974053420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761491) (lf 15234875406) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992464) (lf 11811553300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 837765197128482862) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286643) (lf 9150611976940543574062) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043081) (lf 15235219512) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127759) (lf 138547525812278) (lf 1812127759) (lf 1812127759)) (node (lf 17114325179) (lf 1035945568885194806) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 7305649320498383061004) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 828750296393383968) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 3211591) (lf 118758396592166) (lf 1597573)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 139653278580836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056431) (lf 9529950222) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3506557) (lf 108864805060676) (lf 13624254603)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184259268) (lf 1022431474689376278) (lf 134155184259268) (lf 134155184259268)) (node (lf 974965) (lf 1556500) (lf 974965) (lf 974965))) (node (node (lf 5838675991) (lf 1116988374025961518) (lf 5838675991) (lf 5838675991)) (node (lf 1098979476296319140) (lf 8264979113515059462196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 15235334214) (lf 1826911) (lf 1826911)) (node (lf 136905775456473) (lf 12751912982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813465) (lf 1144016568860000314) (lf 15100813465) (lf 15100813465)) (node (lf 5570601027) (lf 1116994970222952506) (lf 5570601027) (lf 5570601027)) (node (lf 108203214782563847118798918) (lf 101164465455116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244303) (lf 8560172043696106668064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 565253) (lf 3277145) (lf 107763951239216) (lf 565253)) (node (lf 11611234443) (lf 1144052852743716988) (lf 11611234443) (lf 11611234443)) (node (lf 14966907023) (lf 9298194964217533874272) (lf 14966907023) (lf 14966907023)) (node (lf 7315693613) (lf 720658405899026452) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 810742499852582956) (lf 8560280156475442823248) (lf 1171471)) (node (lf 62125695672337) (lf 9371756733043346669614) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 1022424878290599968) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 6789095455934860443670) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 1026919680013271092) (lf 3825475609) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 123157382692916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332689952801) (lf 15571116136) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072827) (lf 87971265249306) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 1008923973201428566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 8855446063959214129210) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 78069352267790) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391779) (lf 747687702123823140) (lf 3391779) (lf 3391779)))) (node (node (node (lf 598023) (lf 3424615) (lf 999903583229689912) (lf 598023)) (node (lf 90673421238059478307651620) (lf 9150395803058917769260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192721) (lf 1022413881831981068) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 10737680404) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 1035922481221517356) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 9150548926545760272430) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1022431475763118118) (lf 1777753) (lf 1777753)) (node (lf 16712114357) (lf 738672806287671318) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805797005) (lf 9060319286) (lf 10805797005) (lf 10805797005)) (node (lf 11585104749883086422042) (lf 8855473082258443518004) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961569) (lf 9395404812) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884832141422) (lf 120956614574106) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526040113757855876) (lf 16107044869) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 16912449612) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 6789095451536813932558) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522863) (lf 972867685371576356) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 8560118003799113007142) (lf 286727)) (node (lf 3825541159) (lf 1080987064797626464) (lf 3825541159) (lf 3825541159)) (node (lf 5167996939) (lf 9298194958719975735382) (lf 5167996939) (lf 5167996939)) (node (lf 909411) (lf 91268994875406) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3375481) (lf 999920069864292412) (lf 1646737)) (node (lf 11142328842871013457958) (lf 117659287601196) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14430134419) (lf 124806918242324) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 972878680487821332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 963865986695086126) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 9372026949020989390894) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272217) (lf 127558583386172) (lf 15101272217) (lf 15101272217)) (node (lf 16712130775) (lf 7969822184643240591382) (lf 16712130775) (lf 16712130775))) (node (node (lf 1288081172622163990) (lf 12483354682) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 12819308721) (lf 15033172022) (lf 12819308721) (lf 12819308721)) (node (lf 130307766132901) (lf 855775198061051916) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178761) (lf 8191183119025716002848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3457357) (lf 828759092486406192) (lf 1597575)) (node (lf 15637815465) (lf 1117019160351539302) (lf 15637815465) (lf 15637815465)) (node (lf 14966989003) (lf 139653412798566) (lf 14966989003) (lf 14966989003)) (node (lf 1859755) (lf 1044939576684904462) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 3408255) (lf 8560262135479863541828) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 9298239971626505338924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587159) (lf 16845553686) (lf 48934106587159) (lf 48934106587159)) (node (lf 974899) (lf 972886377069330452) (lf 974899) (lf 974899))) (node (node (lf 118207768879251) (lf 98964972421172) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 9297996781644673400884) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604055) (lf 1044959922079203408) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 8560262110191096102934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87650737709102135901454371) (lf 1105996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8338874188302428700867) (lf 8855401027962940342330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 12751831052) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 108862389141536) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3318163) (lf 118759067680816) (lf 1105927)) (node (lf 12550758563) (lf 8264925065921484406828) (lf 12550758563) (lf 12550758563)) (node (lf 999913480043151502) (lf 9298240002412830916708) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175177957) (lf 104463671148564) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387275) (lf 94567060127788) (lf 8560280160873489334360) (lf 96216999387275)) (node (lf 11216124826914660876304) (lf 1008901980485500974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631447) (lf 16845635616) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 84672461881366) (lf 1728691) (lf 1728691))) (node (node (lf 12416393367) (lf 1035926879402246196) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 136351522422836) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 6124958620587021942796) (lf 53332287299617) (lf 53332287299617)) (node (lf 68726792364093) (lf 96767358402586) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 95119098552483) (lf 1035945571099918422) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 9150611983537613340730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 5903633721598635327502) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598033) (lf 3211625) (lf 107764488110136) (lf 598033)) (node (lf 97318390292645) (lf 11543167020) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206729) (lf 1022431474018287628) (lf 15101206729) (lf 15101206729)) (node (lf 1974511) (lf 990882084149297172) (lf 1974511) (lf 1974511))) (node (node (lf 11879456911) (lf 1116987274514333740) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 125356003328046) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 16845684774) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 747680005542428694) (lf 2007269) (lf 2007269))) (node (node (lf 10738679948) (lf 123154228576310) (lf 10738679948) (lf 10738679948)) (node (lf 1126004372998078618) (lf 9298239976024551850036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764448) (lf 7674521151578461880332) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140204310257855) (lf 6125057710773940551712) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 56628540137507) (lf 16644087928) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286981) (lf 1135030259721961548) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 6125039686479826386958) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309873) (lf 11006345252) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3309885) (lf 11140562982) (lf 548875)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 126458870415456) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 96766553096206) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3473785) (lf 13154893892) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 9150548925446248644652) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832836805) (lf 124809065988116) (lf 14832836805) (lf 14832836805)) (node (lf 132507057660081) (lf 12751175700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 945853788618670227) (lf 11677319175) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93091568025198314593337380) (lf 98961147215924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930329) (lf 124809469476958) (lf 136904298930329) (lf 136904298930329)) (node (lf 1144050661371723990) (lf 104463671459862) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 6509830169) (lf 1026922978682372154) (lf 6509830169) (lf 6509830169)) (node (lf 104465954111648) (lf 16643981366) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307497435301) (lf 792710504258076684) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293449) (lf 972865486348320800) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3342673) (lf 8191183127821809025072) (lf 1335443)) (node (lf 3154485291) (lf 1135033558995271782) (lf 3154485291) (lf 3154485291)) (node (lf 14027382927) (lf 138555109113976) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023323630321834) (lf 114358739402766) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 42334217707533) (lf 3539327) (lf 127556503011396) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 810743594062610478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 124807321698330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 13959299092) (lf 2007267) (lf 2007267))) (node (node (lf 117657878806662) (lf 98964972601396) (lf 117657878806662) (lf 117657878806662)) (node (lf 1515577) (lf 1026919677798481972) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1022439175700070488) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933496) (lf 8560289131788860375062) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11476983971) (lf 126452763508812) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 123157785346106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 118756651761676) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 8560262115688654241824) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3490145) (lf 127555160834096) (lf 581639)) (node (lf 26941055131661) (lf 6862999537914772619308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770662473870) (lf 9298276037806919712880) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906676909) (lf 84666422083604) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 963864887183458348) (lf 122060555403356) (lf 1140973581)) (node (lf 11879702697) (lf 102266258800686) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 1022431475628900388) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 7674566193072293806102) (lf 8121131109) (lf 8121131109))) (node (node (lf 14564139161) (lf 1116991672695062580) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 8486511179185817124916) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738332016672) (lf 855762003921321996) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 114852565098911132447113276) (lf 10335256602) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413531813) (lf 1144031961552699399) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 9372062984415078187066) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 855766402102116366) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 828752495416639524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 8191291218610912624696) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 102266124582956) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 15234859020) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 828753594659684372) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1144008871808172039) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 138550143057966) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 15235153968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523817079) (lf 7674593214670058078230) (lf 8523817079) (lf 8523817079))) (node (node (lf 14765211788) (lf 126452763508790) (lf 14765211788) (lf 14765211788)) (node (lf 33539064504365) (lf 12482723894) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 7674566187574735667212) (lf 843875) (lf 843875)) (node (lf 1148555360443547838) (lf 6494001599448057430048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88859811120685952419553286) (lf 16912449543) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 1117019159478976588) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 855771899660337166) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359031) (lf 118758262374436) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1117018060839911524) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 139653010145376) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 8117396132835138928654) (lf 2056429) (lf 2056429))) (node (node (lf 5033385995) (lf 3391869) (lf 14497071192) (lf 5033385995)) (node (lf 97318524477583) (lf 126455380754476) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269854691524) (lf 1022401787874983958) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8892402629997261095088) (lf 122052099407892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243022085866012676) (lf 1026916381478387758) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 1135006070465806388) (lf 101716973740197) (lf 101716973740197)) (node (lf 191321466445900) (lf 16845930564) (lf 191321466445900) (lf 191321466445900)) (node (lf 13872496543863466164312) (lf 936853186164686870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 1080966174210916410) (lf 15100813465) (lf 15100813465)) (node (lf 104465954111648) (lf 1135030259721961526) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 828739301277106188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 999903581619077152) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1044931877553012784) (lf 1089541)) (node (lf 3959775243) (lf 1144046255808168048) (lf 3959775243) (lf 3959775243)) (node (lf 14966939847) (lf 8855464099248444571744) (lf 14966939847) (lf 14966939847)) (node (lf 7584194637) (lf 120955809267726) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731940491) (lf 1089543) (lf 122059079008326) (lf 9731940491)) (node (lf 62125695688749) (lf 8264952088618760306734) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 15234973722) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 1044957166320730132) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 12080685108) (lf 5972893719) (lf 5972893719)) (node (lf 66524279119913) (lf 8486466143189543338036) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690051153) (lf 14764761180) (lf 53332690051153) (lf 53332690051153)) (node (lf 1121530463204868280) (lf 855771900465643546) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29140078338083) (lf 138547525812300) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907571876035) (lf 136351925076026) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 675618010907705358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 8560289137286418513952) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1630343) (lf 3424613) (lf 972878680487854136) (lf 1630343)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 1022401787203895308) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 936836688792256532) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 1008900883457245228) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 9150422825756193669166) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 16845668388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 8560009908611962896406) (lf 7852564533) (lf 7852564533))) (node (node (lf 3959644171) (lf 1144013270325116980) (lf 3959644171) (lf 3959644171)) (node (lf 11585104750433446281258) (lf 8486529193584326639668) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025179345) (lf 738667307118788620) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000063196) (lf 1044939577490210842) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 15301640268) (lf 15503909063) (lf 15503909063)) (node (lf 136904835916005) (lf 8559964868217642598414) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359023) (lf 8117396144929766834212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384583) (lf 3408241) (lf 120958627840056) (lf 1384583)) (node (lf 1062946280693907620) (lf 9150422824656682041388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1022405085873045518) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 936845484885409812) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 95661135872005) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 9298167915131978907694) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1022425979412856888) (lf 14564384969) (lf 14564384969)) (node (lf 8523800679) (lf 855780696290361366) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612443) (lf 136348368306230) (lf 6375612443) (lf 6375612443)) (node (lf 1423171021246464044) (lf 1144016568389681206) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1859779) (lf 87970325725196) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 792721499374354464) (lf 3195139) (lf 3195139))) (node (node (lf 783718705347707014) (lf 17046683655) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012103) (lf 125358687682646) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 8191075022739054264334) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522871) (lf 6789194543922755797030) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3309881) (lf 828753594928267302) (lf 548869)) (node (lf 1384489) (lf 1035951066443415557) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 139652339056726) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 738668408241160206) (lf 893027) (lf 893027))) (node (node (lf 1646725) (lf 3391859) (lf 13288128572) (lf 1646725)) (node (lf 1433647) (lf 1080958476085723180) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 16845488142) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 101159096746004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5570224147) (lf 837765197262700590) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834789) (lf 9298185929530488422446) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043033) (lf 16845832248) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986667575) (lf 828744798835245078) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375563287) (lf 139646903238710) (lf 6375563287) (lf 6375563287)) (node (lf 17114325167) (lf 1117010363385823286) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 8191093036038052151308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 855785095008026656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 3260743) (lf 120957419880486) (lf 1138823)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 131956831289446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 936853185627815950) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3539325) (lf 7969930296323065118788) (lf 10403045515)) (node (lf 105015105904783) (lf 9298167914032467279916) (lf 105015105904783) (lf 105015105904783)) (node (lf 134155184308420) (lf 1022435872735952918) (lf 134155184308420) (lf 134155184308420)) (node (lf 958547) (lf 891820483057057812) (lf 958547) (lf 958547))) (node (node (lf 3691175955) (lf 1135002772535476270) (lf 3691175955) (lf 3691175955)) (node (lf 134152566751396) (lf 8412553066105004310580) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701911) (lf 16845946950) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456441) (lf 107762206408726) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813457) (lf 1144016568389681159) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1135009369000869946) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 999876089398919180) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 107762877497376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3342681) (lf 108863462883376) (lf 1155205)) (node (lf 11745452195) (lf 6641611587432091074604) (lf 11745452195) (lf 11745452195)) (node (lf 16040648847) (lf 9372081019704308629600) (lf 16040648847) (lf 16040648847)) (node (lf 8389501005) (lf 747680004065902612) (lf 8389501005) (lf 8389501005))) (node (node (lf 3154255887) (lf 810742494416699399) (lf 120960238452816) (lf 3154255887)) (node (lf 11215841098488869093392) (lf 95662612332590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 1022431475360464928) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 855768601662275606) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 1026919677798285319) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 125356405981236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555800657) (lf 16846225512) (lf 53332555800657) (lf 53332555800657)) (node (lf 2089211) (lf 90170288537626) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 1008923973335646294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9298167921729048674362) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 104463134261262) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 855775199671664676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335877) (lf 3457383) (lf 12752191544) (lf 335877)) (node (lf 90673421184014633310388236) (lf 9297969755648862617644) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396644407632368042000) (lf 1022418279878557708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523735087) (lf 828752495148040212) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 1035922481355735084) (lf 5436219409) (lf 5436219409)) (node (lf 16174686377) (lf 9298122879135705120814) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348809) (lf 1022435873809694758) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 8560027923010472411158) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832378011) (lf 117656670355510) (lf 14832378011) (lf 14832378011)) (node (lf 105015911276699) (lf 9150620987438333214772) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 6051207673089068548108) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884832141406) (lf 8560289133987883630618) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1368103) (lf 16107217008) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 17046683724) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 855768601125404686) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211569) (lf 990882084149493796) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 101166210285606) (lf 548871)) (node (lf 7046766631) (lf 1135030259721961477) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 9298239994716249522262) (lf 1663171) (lf 1663171)) (node (lf 909387) (lf 792711603769704462) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3408249) (lf 14764703804) (lf 1384601)) (node (lf 11142328842871013457934) (lf 8412679162496524402732) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14832836819) (lf 15234203668) (lf 14832836819) (lf 14832836819)) (node (lf 132507191877809) (lf 990893079265738772) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 963865986829303854) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 9372062977818008420398) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711885001) (lf 811068) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 8117396137233185439766) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081172622131214) (lf 1008908577555300357) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 12819308705) (lf 15301640246) (lf 12819308705) (lf 12819308705)) (node (lf 134705812644037) (lf 7231871351402665394188) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211529) (lf 8560118000500578123808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3211601) (lf 7231952435987167510576) (lf 1204363)) (node (lf 15637881001) (lf 1117019159478976519) (lf 15637881001) (lf 15637881001)) (node (lf 14027415695) (lf 136355548954736) (lf 14027415695) (lf 14027415695)) (node (lf 2056395) (lf 12751847438) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 3441023) (lf 118760409858116) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 9298276000423524368428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 1022405086678351898) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 13288128532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83573018345606) (lf 98965106638900) (lf 83573018345606) (lf 83573018345606)) (node (lf 11437512781245968695334) (lf 9371783757939645825076) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101321431) (lf 13959454800) (lf 15101321431) (lf 15101321431)) (node (lf 136905641107641) (lf 118757322850326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 123154228576332) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9150548933142830039098) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 107761535320076) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 7969930276531855818784) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3375457) (lf 120958090969136) (lf 122887)) (node (lf 12550758539) (lf 9150368781461153497132) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074081079438) (lf 9298276031209849946212) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980517101) (lf 972859988789870612) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 837764097616855084) (lf 120960775323736) (lf 11745239183)) (node (lf 11879702701) (lf 1116988373153005614) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 1022408385884373028) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 6789122477532624715798) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14563877015) (lf 1080962875541815348) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 138550545711156) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517712) (lf 6493893502061884063756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 7674674281662374150170) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499043) (lf 1080981567239487574) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504451858438) (lf 9371972912422530613306) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 62129454227497) (lf 6124994650483552600078) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 8191147092427720228900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335897) (lf 3260777) (lf 108863999754296) (lf 335897)) (node (lf 97318390292621) (lf 1008900880973873196) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 1022435872064864268) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 999889283538255892) (lf 16175194287) (lf 16175194287))) (node (node (lf 14026940559) (lf 1116987274648551468) (lf 14026940559) (lf 14026940559)) (node (lf 3691421747) (lf 126455514972206) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 1022431476434206768) (lf 66526426882073) (lf 66526426882073)) (node (lf 16443547829) (lf 855775198732140566) (lf 16443547829) (lf 16443547829))) (node (node (lf 120957017735308) (lf 123154362794038) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126004372998013082) (lf 9298276004821570879540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714698912) (lf 82472767504396) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140203773386943) (lf 6493992592248802672672) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 56628540203047) (lf 16644104312) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 1035953265466703948) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 6493974567954688507918) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375413) (lf 999903581887512612) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 882809991709884454) (lf 286739)) (node (lf 3825606697) (lf 1035953267681312868) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 131956428636256) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 828740400788733966) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3187075) (lf 13289111622) (lf 1138699)) (node (lf 105015240155307) (lf 9298122878036193493036) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443482329) (lf 127558583386132) (lf 16443482329) (lf 16443482329)) (node (lf 132506789224625) (lf 114354578489364) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182836929063844724740) (lf 11678048302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 963869282075590708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9150593986187843141784) (lf 1859774) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 936831191234347030) (lf 2039929) (lf 2039929))) (node (node (lf 6509830161) (lf 1035930177802911802) (lf 6509830161) (lf 6509830161)) (node (lf 12752191664) (lf 16912449590) (lf 12752191664) (lf 12752191664)) (node (lf 9003074085041039229124) (lf 8191147079233580695564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326217) (lf 999887084515196960) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3227987) (lf 8560118009296671146032) (lf 1597587)) (node (lf 3959791659) (lf 1144040758115811430) (lf 3959791659) (lf 3959791659)) (node (lf 16040845521) (lf 139654620758136) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 8560262105793049591822) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 9060139013) (lf 114362497499206) (lf 9887652990688889487364)) (node (lf 1450033) (lf 810743595539005486) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1022431474957811738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 999917870841004052) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 98961147199495) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 1080962874132234292) (lf 66524279136309) (lf 66524279136309)) (node (lf 139653010940118) (lf 1044959922616074328) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121531563521802424) (lf 122055857782806) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013854883) (lf 131950321729612) (lf 12013854883) (lf 12013854883)) (node (lf 11953940559313576148996) (lf 125356808634426) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 120955675049996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359007) (lf 118757993938976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3514795) (lf 104465953161272) (lf 1171591)) (node (lf 33538124898341) (lf 810742496027377708) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 10334978068) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 11543085061) (lf 127558113624156) (lf 2214731791)) (node (lf 11879702673) (lf 8264979110216524578862) (lf 11879702673) (lf 11879702673)) (node (lf 135804116066455) (lf 1022435873675477028) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 7969714098252183502870) (lf 8121131061) (lf 8121131061))) (node (node (lf 972878685320454294) (lf 1135006071070359604) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622809) (lf 8855446060660679245876) (lf 16711622809) (lf 16711622809)) (node (lf 12986944727638820388896) (lf 7674485122781442850828) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1139548161054703836) (lf 936853186433122330) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 15033171973) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036163) (lf 9372080998813587701818) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642281) (lf 7674521152677973508110) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375405) (lf 855785095276462116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1106053) (lf 3539307) (lf 114361557975096) (lf 1106053)) (node (lf 130304007577741) (lf 8264979109117012951084) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 16845471756) (lf 132506252353737) (lf 132506252353737)) (node (lf 2089199) (lf 104464745021460) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 810743599364210734) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 139649654702126) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 16845766704) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 14765260940) (lf 126452897726518) (lf 14765260940) (lf 14765260940)) (node (lf 68723570860085) (lf 1008908577555300406) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 7969714092754625363980) (lf 811043) (lf 811043)) (node (lf 1148555359906676926) (lf 6789149504627947126816) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127004935774371) (lf 16912539772) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490512069) (lf 1135033558256894028) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 7674566188674247294990) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408183) (lf 120957285662756) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 108862791794726) (lf 1138821)) (node (lf 11879653543) (lf 1117018060974129252) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 131956697071716) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 8191183109130111352846) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3416479) (lf 14765506652) (lf 9597722763)) (node (lf 131403519221927) (lf 131952938975276) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960776290500) (lf 1022405086409916438) (lf 120960776290500) (lf 120960776290500)) (node (lf 1085498367919390896) (lf 127550328635412) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1243022086067363844) (lf 1035923580733145134) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702591025317) (lf 1144013269854765108) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980386013) (lf 1022431477910601798) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 972881983183716374) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319057) (lf 1116994971095728186) (lf 1319057) (lf 1319057)) (node (lf 12349472928) (lf 1144037459110920246) (lf 12349472928) (lf 12349472928)) (node (lf 9003074083391570215076) (lf 7231952416195958210572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 12751994912) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106501) (lf 3178841) (lf 11811651632) (lf 106501)) (node (lf 11745468587) (lf 1135043454465704056) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 9298185957018279116896) (lf 13624729743) (lf 13624729743)) (node (lf 7584194605) (lf 8560289127390813863950) (lf 7584194605) (lf 7584194605))) (node (node (lf 11610988683) (lf 123154228576263) (lf 127556637229126) (lf 11610988683)) (node (lf 62125695688745) (lf 8486313017503677579310) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 16845586458) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 14898937876) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 12080021511) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119897) (lf 8855401024664405458996) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690051105) (lf 15235514460) (lf 53332690051105) (lf 53332690051105)) (node (lf 1024123) (lf 7674566195271317061658) (lf 1024123) (lf 1024123))) (node (node (lf 55528357404707) (lf 139647037456460) (lf 55528357404707) (lf 55528357404707)) (node (lf 15369543875) (lf 138550948364346) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 720654007852498958) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 122056528871456) (lf 3211553) (lf 3211553)))) (node (node (node (lf 139271) (lf 3457381) (lf 990893079265771576) (lf 139271)) (node (lf 33538393350157) (lf 8412526040109193527340) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395921) (lf 1022405085738827788) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523751535) (lf 972865486348091412) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 1026915279751708677) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 9297996778346138517550) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 1022413883576811558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582645) (lf 87970996813846) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 102263507337270) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281242) (lf 8855464075059188760628) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123710025179297) (lf 792710503452540940) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703836) (lf 12751945754) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 15435874380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 82472901722126) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408175) (lf 101166076067876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646727) (lf 3441009) (lf 122058139484216) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9297996777246626889772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 1022413881966198798) (lf 5839151171) (lf 5839151171)) (node (lf 62129856913457) (lf 972874282441244692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 95666437537838) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 9371954891426951331886) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 1022431476971077688) (lf 16711885015) (lf 16711885015)) (node (lf 8523800663) (lf 7969786155846221561878) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214780943) (lf 136347495350279) (lf 2214780943) (lf 2214780943)) (node (lf 1423205656064114740) (lf 622646) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1859747) (lf 6125057699778824273932) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))) (node (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 126458199326806) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 8560009904213916385294) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178809) (lf 7969786164642314584102) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 855785095410679846) (lf 90119)) (node (lf 2751782949) (lf 1035951068523839584) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 9298185951520720978006) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 90169483231246) (lf 893003) (lf 893003))) (node (node (lf 1253521) (lf 3424627) (lf 13959299132) (lf 1253521)) (node (lf 26941189349391) (lf 1116987273641558060) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728659) (lf 124805575901204) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 104465953128468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5570256915) (lf 95666437718062) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834773) (lf 8855473078959908634670) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272265) (lf 124807723647036) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 855785094336938006) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375563279) (lf 102263507484730) (lf 6375563279) (lf 6375563279)) (node (lf 140200551866543) (lf 1135024762163740726) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 90169349013516) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 7674674284960909033504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3293511) (lf 122056931524646) (lf 1204359)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114897932) (lf 136354877866086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 972881982646845454) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 3359103) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 105015105872015) (lf 9371954890327439704108) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 1044959918186889238) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 1044942872669356052) (lf 958515) (lf 958515))) (node (node (lf 5838921751) (lf 1135002772669693998) (lf 5838921751) (lf 5838921751)) (node (lf 134152768102564) (lf 8855274923874838855732) (lf 134152768102564) (lf 134152768102564)) (node (lf 6510338135) (lf 1022435876628267088) (lf 6510338135) (lf 6510338135)) (node (lf 136905775325369) (lf 108861718052886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1335331) (lf 117656670355532) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 117660227125306) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 9395732492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 7674737335355692335136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3277149) (lf 114361021104176) (lf 1351813)) (node (lf 12550791339) (lf 7895990184446622285868) (lf 12550791339) (lf 12550791339)) (node (lf 16040845455) (lf 9150621013826612281444) (lf 16040845455) (lf 16040845455)) (node (lf 8389500973) (lf 828744798566531092) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154239499) (lf 810742499986800684) (lf 122059750096976) (lf 3154239499)) (node (lf 91882494582086001678942224) (lf 963865983540707374) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 1044959918857977888) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7674539171474529533974) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 1026919680147488820) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 126455917625396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332555800609) (lf 5903597691702104670220) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056379) (lf 91269800181786) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 9371954898024021098554) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500754985) (lf 999877188910219278) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204817) (lf 3539303) (lf 7674728341350577111096) (lf 204817)) (node (lf 90673421238059478307651596) (lf 9371756731943835041836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226405969936) (lf 124803965485068) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194343) (lf 104464610787348) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 1080958477495304236) (lf 9731956877) (lf 9731956877)) (node (lf 16174686353) (lf 9371909855430677545006) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 1044959919260631078) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072821) (lf 90170020102166) (lf 2072821) (lf 2072821))) (node (node (lf 14832328845) (lf 1089590) (lf 14832328845) (lf 14832328845)) (node (lf 105015911211163) (lf 9371981916323250487348) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976714764496) (lf 6124994649384040972300) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1720444884832075870) (lf 122056126218266) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 56628540153895) (lf 16107044871) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 1026943867054456908) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 7674539167076483022862) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244337) (lf 999889283538452516) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 104464745201702) (lf 155659)) (node (lf 3288670245) (lf 1135030260326170720) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 9298276023513268551766) (lf 1663115) (lf 1663115)) (node (lf 909355) (lf 855780695753490446) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3424633) (lf 14898937916) (lf 1646745)) (node (lf 11142328842871013425166) (lf 8486466138791496826924) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14564352197) (lf 124807857881108) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 1044936275599491092) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 11677319173) (lf 12013756563) (lf 12013756563)) (node (lf 31339638464533) (lf 9372080992216517935150) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711884953) (lf 1859644) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 8191183113528157863958) (lf 17114783959) (lf 17114783959))) (node (node (lf 1288081172219478030) (lf 1008908580038639674) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 12819243169) (lf 15435874358) (lf 12819243169) (lf 12819243169)) (node (lf 134705812644005) (lf 91268860657676) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 101165807632416) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3244369) (lf 7969822198936891752496) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1117019160485757030) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966988999) (lf 138554572243056) (lf 14966988999) (lf 14966988999)) (node (lf 2056363) (lf 107761669537806) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 120959433146436) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 9372062976718496792620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1022413882771505178) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 972891874627551252) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 837768495663366196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512781245968695318) (lf 12080218164) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202833862871) (lf 15235416144) (lf 140202833862871) (lf 140202833862871)) (node (lf 136904835801273) (lf 8191345243114743496726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 123154362794060) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150531) (lf 9298122885732774887482) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 108861046964236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 8560226086891635212320) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3408225) (lf 8560289146082511536176) (lf 188423)) (node (lf 6862972516324592599178) (lf 9371729710346070769708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978771065159822) (lf 9298240003512342544486) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177901) (lf 999881586956746772) (lf 16175177901) (lf 16175177901))) (node (node (lf 783705509597364358) (lf 94566926090284) (lf 122060286967896) (lf 783705509597364358)) (node (lf 97318524526737) (lf 1144009971319881774) (lf 97318524526737) (lf 97318524526737)) (node (lf 135804653068487) (lf 1022418281489170468) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 720658407778156566) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 1116991672560844852) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (node (lf 12986944728738600517664) (lf 6789041407241773760524) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020088513050675347516) (lf 101165404979226) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 1117010364258517078) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512067) (lf 9298239979323086733370) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 6789077437138304417806) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227943) (lf 8560081973902582349860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598041) (lf 3359083) (lf 7969930289725995352120) (lf 598041)) (node (lf 95119232770189) (lf 1135001672419295276) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1022439170599796748) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 1044925280483049492) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 1135001673023848492) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 131953073193006) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769417) (lf 1022439173015715888) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007221) (lf 7231871356900223533078) (lf 2007221) (lf 2007221))) (node (node (lf 14765260954) (lf 125353251864630) (lf 14765260954) (lf 14765260954)) (node (lf 1126002723126591642) (lf 9372080995515052818484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013430876934635680) (lf 84671790792716) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555360443678942) (lf 6789140497428692369440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88858040197222780681601030) (lf 16912449541) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 1117018059967332428) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 6789122473134578204686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 12752027684) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 999903582021730342) (lf 548883)) (node (lf 7046832169) (lf 1080989263820882020) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 136354475212896) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 855785093800067086) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3219847) (lf 13960200272) (lf 1006739467)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 1859604) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919587536) (lf 118753161871380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1243006692703223812) (lf 1008901982968873006) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 12080037940) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 2056382) (lf 1810525) (lf 1810525)) (node (lf 66528440295481) (lf 999881586957058070) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1297089471455625232) (lf 1035930177937129530) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12752191648) (lf 17046683702) (lf 12752191648) (lf 12752191648)) (node (lf 9003074085041039229092) (lf 8560081960708442816524) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 1044923081459990560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342675) (lf 101166881374256) (lf 1597603)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 14966988943) (lf 139654889193596) (lf 14966988943) (lf 14966988943)) (node (lf 7584194661) (lf 118756785979406) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 8925921287) (lf 118760544075846) (lf 9887797105876965343236)) (node (lf 26941189365801) (lf 7896017207143898185774) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215052822) (lf 1022435873004388378) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 14496235540) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 98965106819124) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136297) (lf 1135006070465986612) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 15235481688) (lf 1843297) (lf 1843297)) (node (lf 9187586568371679461560) (lf 127553416003606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8338730055520019054755) (lf 136348368306252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 126456320278586) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8781695141208057757862) (lf 122055186694156) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440927) (lf 8191345248612301635616) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237127) (lf 3375461) (lf 882806686598266936) (lf 1237127)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 124803965157388) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366828) (lf 747685501624123412) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3288473615) (lf 11543814188) (lf 127558247841886) (lf 3288473615)) (node (lf 16174686383) (lf 8412553062806469427246) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 1044959919126413348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 8117288050842128351254) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1135006070465789959) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 9298167918430513791028) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025212121) (lf 78074720927756) (lf 123710025212121) (lf 123710025212121)) (node (lf 139105000128748) (lf 972881983452151834) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 125906229469349) (lf 15033475168) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777987) (lf 14362001484) (lf 15503777987) (lf 15503777987)) (node (lf 108807751456828358694338600) (lf 8117243010447808053262) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 7231952429390097743908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3285391) (lf 8191327247407931654200) (lf 1187975)) (node (lf 130303739076749) (lf 8412553061706957799468) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 1022399588314824718) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 882796790993436692) (lf 17114718383) (lf 17114718383))) (node (node (lf 14027071633) (lf 810743593928343559) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 8412724199592309817390) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 101161714024504) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147479) (lf 8191102048734865047574) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813719) (lf 131950321729590) (lf 2214813719) (lf 2214813719)) (node (lf 68723570860077) (lf 1116994970222805046) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 8191075021639542636556) (lf 1876195) (lf 1876195)) (node (lf 9408965512754617893054) (lf 8560036935707285307424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338443943) (lf 17046683653) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399367) (lf 1135043453861691468) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 7969714093854136991758) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424567) (lf 122056797306916) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 114360350015526) (lf 1204357)) (node (lf 12416524455) (lf 1135032459349426276) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 136354743648356) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 101164599672846) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3441021) (lf 14899724382) (lf 10403029131)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184308434) (lf 1022413882503069718) (lf 134155184308434) (lf 134155184308434)) (node (lf 1085498367650955440) (lf 491540) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1237015) (lf 1080959577006932014) (lf 1237015) (lf 1237015)) (node (lf 101167217918116) (lf 837768491838160948) (lf 101167217918116) (lf 101167217918116)) (node (lf 1843421) (lf 1022435875957178438) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466033208) (lf 999903580947988502) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 1144052852273938486) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 7305793446681575456800) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3211609) (lf 12752126000) (lf 172037)) (node (lf 11611234467) (lf 1144050653720461432) (lf 11611234467) (lf 11611234467)) (node (lf 14966939791) (lf 9371972933313251541088) (lf 14966939791) (lf 14966939791)) (node (lf 8389501029) (lf 122055320911886) (lf 8389501029) (lf 8389501029))) (node (node (lf 11611021453) (lf 783720902088310828) (lf 8560262142076933308496) (lf 11611021453)) (node (lf 62125695688721) (lf 8855247898978539700270) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 1022407286104293408) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 15570108436) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 12080701492) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 9298122882434240004148) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 15235530846) (lf 53332690018385) (lf 53332690018385)) (node (lf 1040507) (lf 8191075029336124031002) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 14362386518) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576645) (lf 139650460008506) (lf 15369576645) (lf 15369576645)) (node (lf 62129454243941) (lf 747675606019375118) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 127554087092256) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204807) (lf 3539301) (lf 1044936275599523896) (lf 204807)) (node (lf 33538124849165) (lf 8486313016404165951532) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1022407284762116108) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 999887084514967572) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 11677564974) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 1022418281623388198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 6125057705276382412822) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 102263641554998) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 9150611980239078457396) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 123710025113761) (lf 882782497342128140) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 114359544709146) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 16107044940) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 5903651735997144842254) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440943) (lf 104464610983972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187973) (lf 3457393) (lf 127555697705016) (lf 1187973)) (node (lf 1062946280693907596) (lf 9371783753541599313964) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151123) (lf 1022425976594284558) (lf 5839151123) (lf 5839151123)) (node (lf 62129722499121) (lf 990888681219162132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1543675923) (lf 95661135872007) (lf 1543675923) (lf 1543675923)) (node (lf 837768498751226002) (lf 8486529190285791756334) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384921) (lf 1022435875017654328) (lf 14564384921) (lf 14564384921)) (node (lf 8523800631) (lf 8191147084731138834454) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612439) (lf 136348502523958) (lf 6375612439) (lf 6375612439)) (node (lf 1423205656064065580) (lf 138546787221558) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1876069) (lf 6789140486433576091660) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8191147090228696973344) (lf 3293443) (lf 3293443))) (node (node (lf 1035920284480454790) (lf 1026943867054456837) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 131955757547606) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 87970459942926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211577) (lf 8191147093527231856678) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p37826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf74229520588ee024a901c8ad240322443fb51ff8db647f644891fb910e1ab28fcc88910811e8644a87a0a3ef470440651f58c5a188c5b051f3912e1e5a8f7c15123db03d40494b6180aa016c2264a779326288436086b90c461ac434c86970e6647b411480f914ee47bc049913100b616d45b08a3294ef29dc8f7c0470092351466d85811a3547961bb8375118529de07c86b10d721ccc11491ed0d82188c3a38093226200a402d85b5069a0b841c58a7716c2265c4a588e503820dd47ef4b619a8a33ac2d08d249327288436086b90c461ac48f789930bd21a6434b85950e66165c11480f90092024c0148a7784520d3417081da9327288431191e5132608a42fa869894431ae431186b10be61a5c2018730932747948f78a2123e61d1c68882e7132528868f291ef0c5e188c3a3869d144234444c980f304fe0d345b08a7716492d861ba8b6093270d344c9910f13220dd44a1499393260dd44a34a21943e28842398092a3cb47bc35c86b10e6617d42f991e4a3e7287c51091d4a3cb341468891e523ea0c3464c51e58c461d1c4c9899123ca47cc04951f58d8a18bc358832116c147ce34e80f707392d864a38b6112860ddc04991d514ba47c605f827ea3df1b1435c87470d6247b42f48d1106aa1cd46828151064232641868b61164a0e741bb82e114b947b635c86b10e62054c3994a7786f229da8f5c50f0e6947a6239869c93bf277c4ee8092a3cf28045018092a3cb264c4c891d4a3c71f143c651e1a1de1fd23c8c791022e21dc3d545a980e616a442151dda3ba1e3a8efc84123bb222441747c791121f1a512ca23144a024a8edc0ed012547660a98092a3af140426d51d585ce0b9404951d385a2474633682ae894b083c0e1449d893a1ad425251cf8e8a1c343378770a39b1d0442951b98e0a46e23aec7430dce1d728d2d1a50ee120e64488838a397054c11491c981f2024a407c817101d471e16682aaa38b0b3415751c38ff247064408864a2a31d048a84763914e201c39f87630d560d6a8dfd107113146f644e884ea3771bec3308760a373049c19851b78cf218ca3abc64d0ead46d60d091b38a2e05ba8d8c401012546be2d48072a35b1efc400c889100146ae11385fe900b212c40251a98342469e27c856aa34b1afc1b451a38cba1d82439c8730c294686334876ea33f19b4155519d8e1e1dba3c1c78311351e263c488990e9d466e3a3824707020db28ccc2470c65465e35b86cb093d4656271849e8ecf1cfc3b351938cd61a5a3acc6e70eb14646334877490a71bfc3b247858f0a214a8a0c07322820d1a8c7c10902654636373849ea3170ccc15a8392a2ef191c8bb87609ddb1214243803889bf049c0f68eec89b3137c35e84d8a31319948c3c73f0dfe1d8a8c2c66b0c65460e207840d0071460639f874d22ff1f8c8bec73f0df619843b1517b8ae6169a8bcc5790ce20f6c38885baa2ef1f8c3a851758442086c2cb51738af215f40fe486f8f1221bc30a51718c2a2264454886ea2df142c049516d90c622b28b5c57b0afa00e2415c881105545a634291679136227443d5165a1b221e23edc63d22aa1a143ed88a910f1458e32e91618e7e1d8a8afc1b5040545762bb8653226d1f8e8a688a68f0f1e1c3f1515b8b4a45663ef88639122218a8abc2370515455611982bb0515454e313862306d145263b4914905154546179835aa29f08dc17983628ec31cfc3b0514d915222628a5c8810fc145263f08881115d451e0fd867303fd451602c81fb0ce644728a1c34500e6450640185a990ee1e4214ec0590b520a740fe4327808e086c0d681de863f0c7c35b8326a27f016410e829903f544f63d388970f7901960348065013202d27d9c2f506d13ebe35f86cb09ad12ee25d84c10d993eb67d78fb307e23eb27d7c3f307de3eba89dc5ad07f644a22d7c5790b5e18ca89cc1ad03b93ea637783209f47087410d827a9f433e847d183e91f5d3e7e7cf8fa907c23e8a7cfc3e707da3e7a7d0c3f107da3e8289bc747048218ca89ac153080e44c2000c01300020ec27b5c209041e3daa899c209042e3dda894c059225144c602c821f012544be10a833ea25b00440008211038544ae44b87e4a25307fc01b83dca24f016c1fd8092a24b3efc3408fb0a2470e2c7c05121871a0e4481f47c5912e1f1288cc0592231447610d911ca23f0e3480c511d80b206b40ff511b8532445a88cc1ff0042024a88bc059043a0802410c895104144563a28707222719dc1c28770a2231d0c32886e50ead443e1a983550125443639f86ff0ed1442e2028092a21314242b551079152201a882c73f05e61bfc1b190f10ec5440e87c854ca1c31d1c87050e78ae21b6c32190e6a2030bd419250ff8aee165287ec15702dd1d662908758a1f70ffc39846dd8a421b7287cd0d9109943de17a8320a1eb049c0c546dd8dba43ce3a18758a1db1b6432383790e9d202639f90f286bf1cfc876878911320d7c4048783115643ce3b287670d46180c3a7435f86ba1a9c1af50f1915643be44e8808a1db1cfc40388a706ba1aac3b250eb85de0d6a3aec5210eb943a63a18756a1cf07042c3435f86be18243a750e58e8e0da2871c4010bfd4386120836ca1bf0cd438f48718c2a22ac44e8870a1bb1b44322874ea1b70bec0ff50d99152229a2fcc34d064117de2fb80910bf1) (ReplayFast.packedGroup 6 0x7b411b922a8fc31b5c11b87d48ed3145c3fb45a7a37a226a18cc9f10d62169c3c4873d009229dc03a802101060c640fd92430ed223d44a1892f129215c411b82f30fc20d6a3b4c0750106008435889f10b4e1e2418c81fb24861cf40248a770ed2201c48d8991142608cc87585730fc307b43818663101a22043f088650cd60a2c92785a4900f27c435885a70f120c643b4864705da1b6403a8083004207ec921873d009215c445b8903123a08d41ad8703100e202c45488911132221c6a548b78d6227c42d3878906321da40e080210c8e1b6403a808303f61cf411988b721d6201c454866b24a122de0e09243008e48bc4ca47ed83da16923c4c045008e48d48f2892f06f2233218cc5a70f120c6449547d58cca1d8e39e87628633191c39e804914ee00ec38a86d912ba25bc45b88fd046e0bbc87585710382201c45488570faa1fb42c2858704c60c4c18c821707da0ae409f91428fef01249244789808a011c3b4923511851da62d38045008e48d436c873d009229dc45f88cd11be43ac31f87888b4f491403a8083004207ec9218047008a495c0248a770b4e49543fb876913920de447a894903da3f1412f8d8a9393011c45f88c311c607b47e283111ce91da603a8083004207ec02280470092272450386ff0ed223d44a189490cca08cc2b881ed202a3f146c5858104b61694453d15905151da603a8083004207ec3b4891b114e284a6a5c7530d5a145c23d86e10945281e023892912b6288c92c8a34939322fc47188a783da403a3fbc047008a495c4b7892b11921da60e080471fdd169e03a8083004202040fd9243008e011492b873d009229dc03f801f003a0e0c067812d24ba259c37f85a70ed20de447a89490cca08cc0f687f71dbe38046be818904ba45223fbc2330cca096412f91491ace06246a54769803a01fc03a80cf008e22fc46188e303da3f2418583111ce636fc722838d02fa395a2d3c04914ee020c0108075008e011492b81fb24860e0c92e873d0b4e246c4a188df142608cc17681ed21da199437f88a1113e2264440889111521f843fb88a70522497c19845a7809229dc041802100ea0204023804524ae07ec921838324ba1bfc00f812d0e7a18fc36b85a70ed223d44a4866503da3f0c4e4888111421d3a4e4c2330ae2011402487e110ca0a2c2d2825b0b0236323b4c6ff008e0bb40e08fc31cee247433287690e16499c4e447698dae18fc2b8873d0dc249944548883114e1ab43b4847b0a4614ac29489c923ae281a73bc2ed0dfe011c33081ed1cee1c2c4859267824e3b8a73bc6d70c7e15c439e86e124ca22a444188a70d5a1da423d85230a5639da932c57110ae1fb42c283130b7a0ccc3994e778a52242c8eb89168b4f1b5c31f86ff24861cf402388bf1186238c33281ed1f861d3c17685711142227c440889110ca1fdc2d385a5065a0f0c2de8581061e39da931c6d70c7e498639e874ea4bf06243b4525d80ea020c01081fb008e24a44ad8a23130a23c451a925b86f249660e081ed1f85490e2bc9242a4af0b84120827ca4ab1c1c75252538e0a049c44887f7065d49462b888570faa1614131924f8b7a0ad434c524d9fa63b8c1958fc28faf22043eb524b9fd63a7c1879060a493142424e524786660c7a922c0470dc64402875c23721d5490e2ef87092429490615a828aa47f07047f5523d8cd611bc34e514d8cce1a623b1c74f229a1d8a91dc045003e00740b0816a8f131e2440344bd897a1b3290ec047243948e617f86cca46f1d0411b835aa46b0b841415233808e48b242ec04722011fc6189885d11021fc2918c045008e0b4411e827ca45f07b47e4522d869a0c7a915c5a523ee0d6a914c6270d39489e8a5880ca3f7224423d91faa2b7198c38181ed22b60a3a907c20719cd3a9e90780729d4b19a43b84e77809239dc75285a11d4d4896454880706b5488e335846f0d2d48863358698a42b199c2da51dd8cda0b5c34c4a778aee1b7c2f485948d631ac4022804714ee18bc8ee869504fa485290ec34d0645485634a9214a43713f426b521591ae01140239214a433220442e521599ea336c12d8c74a3bb1ac44d48045009247728fac509094147766988d1b083631d2510c6610b451e3e444878f00e5264e2348901a3ba01ca358c6b10d72288453b85f50c46240434e899323ea48542ef857f0d8a1b04317867b0e2a34c466580e324321cbc17380930a0a053464c803f243a34941f1832105c20b5c0f1921b222e06da8f1c07323c6070a90fc85b1122227a90ecc99007e038c1ee8037074a346c1f482d7243732ac0278d05028607f4675832b0416450a90ccd310d621ae490a8ccb01c61c5469c83ef028a152c234882f1083222442084f6a42f052c0495215a3de47b439a47b1912a1ec2289c513012547b60a791ec910b227444286ac932f32ac1958cea920329dc5108473120124364cb83751295240635c86b112021cd434a890d221d1e463c88072921b34e467a86c30d7218bc311805700aa016402d8cab190a33ac1568d2509ba0a24257890ca25720fc3d3c8970f4d1e5e3cb912b0595484e1ba8a7494ff299c1ba8a7ea42301cc05a920fa3e61e32906c8411112482e3df8196920311cc39786950bea143c049862300aa18bc02c82ad00ae341467a8cab190a33ac1958289120148260a6812ca40f)) (q (ReplayFast.packedGroup 6 0x4a2e424888aa5133ed47d584af1db916562f78594a50f1c2c28186e109060da4942c40109414a0e1828584a5030294067527f8dc2143439a527d8f06223293dc10924f3052c0965277834a443a93ac22d0bf549ce36985c10e3949c6120836ea4df08b42ff4245855e0ac412281fea4db1f4c3c6526b8f1a1f4c16452699e4612bc84d5267848e4392932c1290f621e0292fc6eb21fd43ae385808d0a0a1ce48758734a4bb142439c525785aa0b4c049519d8cee467292ac3850cee1dd2928c2ef06c5493e28c92458c8a1d3291ac70f222548c625f8514a45f1e142a6522b8e0e489633a85310edd47b63878533112d469611181e2a2ef08ac2fd515b85be0b6c0495155821204b28a4c78d0fa60b2a891c6450a324602245c4d909ae122c09650eb8dbe17ea722c4e70e35288611b8362939308ac2ff48a98e0e225a225c6250895227681185a1216d226e1d283dc912f19d43b748958db64992448c73f2291223e39e91768153015405448898aee2722441c02511351f6e15d87da8b2b15dc2ca48818ae6456a43fc745234921de2b98e4490eb1d0487548738ae62882436c64f24692186327925690b708a48f644a58082129242cc65f22a9214e39f885290ab0e3489145838ae2160a2d1c5730b45071602081c4838f01040e341c38082070a1d9c04307650ec602183b0876b010c1da40b5807a02d205bc03d016d02e601e80b88253013c0944119807e0462064c04d019107c602881f083df01440f7411d807e04721dbc043076d072602081c883e701440f9411b807e046a08bc03f022d0f2602983c88797014c1e543c780a60f1a1e6c05307991d9639f87648b4b15cc2d241ab913a06aa425c89d10b11ab645486ac909322a443047f391521fca3dac8a90f69207643b881c8fa321dc3e847c990ee1f223cdc8770f3520c643b886c8fd321dc3f4482590ee20c240dc87710491e4e44487928efb22243be48179112206a3e7c8890f9d1ea644487a88ff7205c3fd47d9902e1f623dcc8550f7121164408872906f220443f48359122223a3f7c8910fdd2056448885a890320542404833902a212240fc815103d20a640a8844903320544194813902a20a23f5c84b10251f4e42587ea8f9b212c3e947cb90961f2a3bdc8970ef51f0e44b88188ef322543bc4795912a1f32356c8830d59185643a8614890320dc2404793906a12020d5c7c3035501ce3ca80728f1b1e4c039478b8f1a01ca3c0c78b00e5006e3c0801a8eff1dfc00d477d8efa006a3bdc77b00350d6e3a0835a86c71d041b1435d8e820d721b0c74106c11d3639e874c8ea71cf43a947518e7a1d4286ec73d21b916162b885848b0f15c42c342e38c9e0b8a432c57b10c9482602b9208a43b1d1492a4ea58e8a3a9290ac6e324391d0e2bc92148d631d0c35851d3847a474a8c8c74523211d5e3a18756a3431d148d0519d8e8a46728afc05922bd0a7610e829ca28b086c8a2514780b2451a3acc7430eb145d62bb9174a31f015c8c74fb38e8e3eca89cc21b227144ee110913aa2271d1488941fb80b207ea0fec05903f907fe02c81fe8407016410143dd80b60f723b9c7450ee51dc63a287708eeb1d143ba476f8e8a1dba3bbc7450eed080602c820083bb011c0ee43718e8e0dc20dbc57d036d0eae2bd83aa8b7715e42dd412f80ae04ba099c057026504c602b8130819f015406740c1808a0302096c0570259165e2bb85968b3715dc2cd45b98af216e22dbc5790b6d16d62bc85b48b6715e42d941db808e076a0f1c04703c5077e02381de83c3011c0f043c180920f021b5c74706d50db63a3836c86df1d1c1b750ed8e7a43b22ccc5770b3116762bb859c8eb71d0c3ad47558e861d52511c73d14451d3e023874e94ef192c53b52078c9e48c28b9c05922e547d612e82591b0d1de63bc801aa3d71c1c8f4c6e10e65475e0bc8e12a37b41fc1958f368153033c05380a90c65045603981150f4e1e328bfcf471ef205e47055143a0521a0480f50fb9c8205e47b450db89ce3cb280ad05320961c6481b4edf87ba15ec1d486cc9cef1b3408980ae9ceb122424580389ce73e64843854b211102be3158629015e45aa72bc17502de027c0604e458cc21692700c6b30d761cc26dfc05500b20ab26c6c6df0bd21cc26bec6430382098a6a5c5291831288e39f8c36940f016c26c49c98afa18ac0ef827c932b1b848f542e385c60c624a4ce2d051240622cac6df21f6165247ac70b09b61ad439a48b78e161b8427e8734913700c420792068e771b848fa47398e721abc39d48878a2615ba432c3f907fe0eaa289c5110a251e260a6814b0e691d3e03d802903bd0da6370850d0e610c6633591e880eb1ac4041804700ea27c418c91dd0bbe0da43a7922d0f111d3e023922d0d62020c03a831923ba177c1b4911513e2012453b874f0c8e21944c889431426288c11a86d9110d219604191dd0bbe01d41b486d70c8e47742ef85bd05ae19b434e91150e7a219423786d70ae2191c49789951346263c0e085290b0a46ec86c885690cb08d4432895b1292221e330876290cb08d40e082ef244a49423a7c31923ba177c91889f1009229dc47188df0c7e230c36c911511e21cf48bf874e86d30b5c336824707020aac86d83688633011c91683188fdb15cc33187030fd9201e47188c9117e23342b986630e06) (q (ReplayFast.packedGroup 6 0x3e41cc4da59b4a3f9c12d9038a8e303a4940546f8d261a3431952fda5fa22b2a36c69f07221ce2a35d10f012617d439c546985c21a62a33c22503c5519628b874ca69715e4388848326951a868ea869f8d42185c34f5463829204baa30c3830ee149f63a6927d0e35517e1ed934528a613842dd9209044200cc0fd545d829604c2a2dc8491131516645088370d05515e043812ca8ab138c26d545387b61c4426b520b8f1e482aa28c65304fd513e22a85bd0d0551362e4871aa89722b441a871aa71708fc121938aa893203c4599160a88f212c2c2544581ba0b1405a91f30fc9510e17c8324a8834584307835aa87f1c74a1ec83510f950ee38885b2a87317643338696a86f4dc48b054358a621dbaa19c22703c550c620083c0a85f1a9c35186a50d9e480441c832f096a0ccc2718734a85b197431d845b0d0550ae11a835aa85316f415a8684a84f06b40fd54118cba1bcc2e4941122c14ade3659401256e0dbaa0dd41b115d50960ec865304f54df69be88aca847120c28a54218b92160a425c84b1119507e86c9160a83b0be4190541b906e1a12a0cc6d906ea4982a0bd1650ec150562d090d4a827116c28c854ca623194c9885411a2ca1a0aa07c7ed03da219c3fd8330a81b11e407684528e471ca439186cca8170c3c0e1540982961cb43939407825e0436086810b0d99501607f8118a80717ec98f8600a8030bec125836ea7ff046419f93fd900a1eb29fdc3e10742045c9e583b0a7f316840f853f7839e4fd63298596a7e7001c05b53f18296087c1ab53ef81b600f402780ff0f214fb60a780e923611a2634786890c654fae038806d00d2483690684f2a7d310049da53e78e5e4f149f2c64b0bf94f8e376859c88a30e841d8444b889611429f0c66f0eed4f7e3c687d3058d4f762a590cea7b70ec440fc81f0f3d4f662ff93d7811a14529eac48d0d994f4e07c8478a7a3021c28a489d913a43429e7c01503dd4f3635786bd093d4f2e40f87aea793054428a53c78d02435a9e2c72f0bfd45a631c9168a7870f9c3c753c1824e4d8c79653bf8c3a18c413d53bd842201040278139235d4eee11684070e5e18029dcc5150dc21c2436653b7891e125c36653b58b120f029bfc0e726fd4ece2c883c0a763043c36653af81fe045a9d6c7230c0217f4388851508ee0f0401591b0a75706c40ef53a98b1e077a9d3c5910c014e96037806b00e2070c3e587ad0f3a4e8e08c800f01694e66037806b002200549cc53a1898e04ba9cfc08908e617ea9cec72f06ad4e6e3cc80b4a73302d49cbd35b022d4e560808116a7270434099538da71a11e29c8c7a7022d4e3e3e587aca71b17641e0538b85f200e29c4c09701914e1e8b09385a1e20d6a9c1c22303bd45a68b4874ca6c3460c9b053818dde0c84192822503b946c602491b093270fbc2a580e313254dfe04e80c0a6fb20d438e537b8dde3bb425053798c064582355c6ab06b53df606b80d51ef937b607180d91bd94dde1f78d2aa6eb347c67285a11a694dce37d917d22da21ca44dc3f511354dc641a88aca6df06a40e1536d84e207729b5c6d723014da687c8550a6cf1adc1b75365888616ea9b1c14902611ece08c87a70f654d863388632a6bf060c6f9535d87060dac1b686bf0c4e1dc29adc79b0f554d5e8d79356a6b31bcc3b25357908613d29aac6fd0ec94d4e084812ea6a30bb4197534f824e0cba9a6c6f325554d2e37786cca6931954874534790a62e42448c66511214d16338871107b616ca9a1c4070c014d060e086db0b094cfe17691fca67b0dd443a52e58cca1d9a8a9d15325ca43a299dc6f523f91ba637490e8a67308f413f533781b602e299ac677070e1dda999c1d906494cc60f6900ca65f19bc2dd532d8cea1dd284ccf1f25d24262995c1ed23714ca68c18632a64f1f9c4008346a5574aac3a653258dda43fa985c6d90c8e4c2a991c09d00714b3633b92cca643191c3a6531f8e1216ea980c38126014c761c082cd07314c6e0ec831ea6331c1c371c6e3069a1cd298bc2f506dd4c563689313a49e2f7a988c1d90b2d4c3e8b687eca61b1c0c0f687ed2387470c196530b86f21d4a984c6e3069a43da983c2f506d54c1637784a0a60709341b65301848e3eca97fc23506ee454297ec8350e3d4bee099918f02160daa356c6ad11314be617991b8a5ef07b480c52f58e0e4bce33a8770a5e31b645a452ef8da2493a2fcc6e30bf14bb6318827ea5d70bcc1ae52e9829a04c2973c21f04014b9630b861f10fd454e35786b722a61dc2971c08b07814b86377849ea5bf1bac96ec3f507814b6e24f849d25b31bac1e052d78906127a96ac24b21c94b4e0d0816ea5a3021c23c52cf829204b2966c3850eed4b2e3d3878aa5930764963c6530b394b1627183330e3d4b0e12090e4a5830bd436649019202119a95fc8ab0f061d3295ec63f0dae1d3295dc2411f654ae612592b7849a3bb295ac1cd04f54ace38883db090613e426b52b1829e024a3b7c70d0cde1dba957c38124cd4ab61a68732a5572264954d0d90ec94a9e2de84e30e354a963f19260a54719cc2d952a18362076a917d22f11454a7e337870d07f2101c2d9529d8cde1c342dd85b3253708843005299833e15ba94bc48309354a560bb8f22a527083c9355291844207ea947c3b1103e01ca3aac6510dca1d52946c0a90899) (ReplayFast.packedGroup 6 0x2e6a459c8b30ecd43d629590f4aa6b468c87c8552a1eb214c87a87b91161474616b91d0aa6718e4a0c5531846e4412a97c6bd0d6a1cc29d7c135275d54b6268812eaa57192c2cb552984a207829c8d39110454ec6a6883dc822304449d85527883a549604b95249b27034c6c9552581a602daa91c26f0c65548602183e9235d547e1fc8092987730ec612481980a6482a3cfc79f10321192a8ec10902d54f6e20d93db29fd546e20286530d1e1802a8cc30f068d545e3d68283900a0d1a13cc2790c3e0a0aa8ac0530f21544e0b4849ca6f700b4013801f00664dea9d9c4012765544641083c6aa1f0544a5e550d85f23ea2a85c4f5272220faa84c5910bf94e760a9939caa0f07fc8a385b2aa0b16b40ff550387420f1aa80c1db145a077aa7fc0df083602daa7ec099016d53ee38785330ee553e61f183c6a9ef08b404954f588364feaa79c04907fe024aa78c5e90c961a62a77c7bd032d53b620c83b0a9d7089c89354e9845a0e72a73c7a90239539620185650a294f0e02993c2a9c7007c0138092a9c306c417f54df803a0094049431d863a0c6c36653a3a3e64e8a897c13f061a44bc9fed3fd0239537620f80b6874f0e9c1e054db8e161c241ee54d980a60e84947539980e2096c9cc81c50f8e1f243cc87ab016a003c08b54d78636077aa6ac22d0bf9534e44d94d18ce216d2a67c13d2729533605080a30c65532e26194c0a99300fc0cb87bd0f7e1e9c3c78009022d51e610d9478a98f02340984791807e1e42a62c03f02820fbc3c854c3874216841e450f38a3a1b9c87954c1829a4d4aa5fc48309c152f602280ef012552ee21684390c65523633c948ca66b1b4493044458a664cd221ec43d088a18ca14bc297054618caa5cc10127f552de07980a3018152d6080830f023152ce046808f0b5a17fa9d3c401274d52c60a684c3025d52be3c68805067d52b6080912b8282045c89584f2a907132ca4154ab82124822a54c1fd294f00bc06754a5840e06a40e354a3890613f440dc6e10941001640d91af000a0f1a885c0f92215528602183eb235d323e64485a1191d329e2578ca6a93f02948b54cb5996e152c65a4cf98c56527a643cc87199e33e41888c8a99030354640549f85022da413f549d8caa1acc874549b8836037c05c5499861a04fc08c549788064f4a5f9c5bf17e5483e2bb857916bf2d6c5af85c316b93336666920f19ad005600a81c2a92b0c449b75493828a04f464954918c5615e42be8fa39f4607faa47c0e7291b0274067548b808e01141405383a35e1c64401834699a3026405a4b698aee15f49c14b6596d22d92643ccd1191a0c2c6434cd1861a0c3c6684ccd8426083466651e38352478aa1ed43d0f1531ae06d80e318d552263c7878b0f324e8e3d393a2a87b1e9c08e53a19a56152c69a4cf1a87a1a1266eccdd19e208246734cdd842e083466e4d3387f24e82694cd331a4e15046944d338a96150c69954879926152c64854118c6e50425b4c5bf16d152065ae85c116c551fe06991aea8f715dc2be897c988330ec61c85c9188130ee2e085c31875330e2c08cc2a813101c2fe53a18af215ec25f83dca62334dc697854b1991480e1fe83c085bb0b741168698a2770ff4894c0f308f1290693682c492fb08940ef43af8c820ebc204842492a3023c04685fa928b1974379916090631bb498844cd809e13346ee45a98b5213ca2d8c6170c3e0aba266cc851906014c0288e311c1613342d685b1128a20c43988733098e5022418cc83190a014470580531c6213342d88945021a20c45208e36906325442bf897d00a2382c9f88e1f190632140298e31099a16c44a2810d0b5a39042cf806300c21c642eb883110865224a3d812e92a325f40288e0b27e2387c0298e31099a16b472083271c0e44a44a88e36a25301447058c83190a014c71884cd0b6225140868a40928b014c71880511c1613342d68e410b6225f46428c830d6e1b8437593f1064e387c703913b1c6e4edc71789451b9128b632990fe899b014470580531c6232146418a2d03fe00cc0da9203099a44a4097520380a638c40288e0b145a07fc0198a411c6e4474703897d0dc21bac9f88e1f227639041fd85fca2771b844a8c71912a129060a693a0945b0144705911d1c0e014c7188091011a28b471b84c707ba00d40974a2d80a2382c10f8e1f044239044be84e30e321ce44a8c951061e37224bec0511c16014c718811f190a320c377913b28fe134426384cd1c6e0bac0da948103fe080c110821f233a390470f871912fa290451686ff0662480c8be548180a638c41ed947f80a2382c0298e3128fe52040a5814d2252387c71b85ad0e323902a3fc3010012017ca40947b1b9251fc41f5481a90e1bbc0288e0b00a638c46428c83290151ee02f8063029205346ff8e3728f613da89dd4870dde0c040288e0b00a638c4004805f190a320c38a8dc902321ebc4149489227652040a5814d0e7152260298e3100be018c25384c709ea38daa43c0531c620fe41fa808f0dde1284a42c4832907121c0974945861e16044a25481825e00d408685b107b9133626684d50d9951fe3d38118a253023c0469128a8fb087c0ff547b80a638c42a585411c6610bc71f5479835a076a96ac2fb25a951de2dd92910b6551d62ce822721fd50863699420a8c31c1ca30547381ee)))) (q (q (ReplayFast.packedGroup 6 0x191c3ea4c398b9230e2b20c10127fd58fe323933cac7b05bc0ba809f02c158eeaa8816aac7308741745637a112424438c9060ac6b03b49405633808e0c92b18c3db0e2258be33894768eef1afc3bb562d8bb24d12b15c52b17f158a63329160ac4f43644a256259f6a3cb40bb8f60ac47197431c92a4a83f507c44c56219c4606047cc55af8cda56bab0fc3fb09b15876a258764a3331d1433b9198ac37423c71181891e312f9e3a692bd0c8a2f9ab0cc38724cd585e33785b2ac2b0124023859cac274dfc0b5533b8ae64ceab08c7a9105d4d3e382934eac1f0f5cb06c7090b650a3e028804d051d582e35b86bf0e6d582602c805b0b75313e32d8c4e90b307b442c5607835a07f2b02c65b0b861bd42d2560382020462b00c5c30dea1c7291cc035006e48e2124c249007157fe33c8448abfb367c20c8d9cabf7023c0468600abf3087c1544cf18c6e172467895ac8f971f2c3bf533385ee4ccaafbc66f0e1a16d2afac1cf04f557ce05e8170ab8b14c43b9533f9f7637f40c48edaa66708fcae250718c3a18c41404fb7808e011413c441188221a1a5f8c63b0c6e2fc27cac03502c13c3e08881608ddb1bb49994ed7a0e2106c6d04ecf8df24cfa3a1c7110e85388607880c09be337c476781891f2937e66fc8ed703123eda6e8cdd102fe05f47104e1d9c3a3e2c76681891bdd387670e8f0f0302373a6dece431cbe06246de4c5383da4a2a627c5c30d09312e6298c4b0b82313a628c5c918a157c641b8686abdf06e418b55ed8fe6222aaf5c65f0d0957a638485b4abcf05d40788e56abcb16f40dc859687b3016c1ec80389093212443c528d8c4e18ac318928cabc7053409755e19f5e4824270528b8dea196c2e185a525161c728bad1750b2e438c2ce54758b3a51d40ed55df90de21e2aeec2e12bb7193c34e55d9846e0bcc0f695d7865a0a2c3fcd14b0ff157567f7825f1b554ad611f92b4aba7486441b858504b21a12ae8c5bd0d09573e053836eab9b05e471155cba8ba0c82ae4c63f0dae1612ae3c03900b6564aae2c1cd036d570e17a9270ab8318dc2e49219106e508420c8682ab7f4984aded1bf22a156ee32795b9848209eaadbc5c92b6b4df44a248a783da229cad155b3845a1802a0dc65d0c6e25142e4941aa38707b48e195b18b821fb2ac5c8990c1e562aad7c23d0c9e18ca972d0ed0fc64b92ad6c6db0b92567aa1fd43f0d0956ae2e49371ab3e4dc44a24d7d86f208cc15d90ed1afa56a63ec88a4a54b4a948b0520588ea4812ad3c6390db21bcc4a285c9115e22b44559219106a1e0c2c2871d06164982ad2c70303da470cad1533da83246fc99e55a38b7e1fb2a15c2ef06e650aaad0c2b506660e52acfc3350df21c72a64c13d29914ee62bc93b8a6c315e49b048718e7e21c2056c62d01594afe31c92beab2318e4ac852df89064b7aa85c1412a1553661f094d8800b014c00254918c3252429ffc13f27fd4e361fe938ca75b0ffc9d64993828a264a76fc05b1dbd512637f9448903f0fa440f53ef826e4fba9ecc40727b1503e381940ea1d7023c87548898c3222223edc65f0fb55676179942aab2719bcac9559b8cba461aabac22b2ae9205e1f98816aacb04fcab2555d87fa55729e8c22927a152d609f94b4a9870fb4a615495840e525216ec64f05b9566609e8116a7db08b49f6445187ca1142acbc13b28094fe610693f8a8170844a0553e7880e4f9a9e2c22d278949ce29488528aeb1bd493941ab8aea06aaabec14d2af954261139508aae3089cab853b5880a4ed278bc4051e2d551e1fe9546a753089c9d454e582a25392a6bc22529ad4e9e11393a6a73b08b49ce550584425412222c70f08894dbe103936ea84318dca104cf98c3233e2acac10b241150e63259438a713034c9c4536d84464db27bec0d91ef937b60728dec90ef1bec43b48738df621ca8a7c741229d5236073948ca84f086ca1344cd809a13329f0c70d27c14b2637692c88d63186c3585145835a451289cc04722715126a249150ab271c34a3b48718ae621c48be40ad822202b40b04e1d82fa05fc70e52bfa57e461aaa4c2f92a9156469529186ab1f0b4499c558d8e0e4682ac5d10706b521fe1c1887eab13180c3049386a3b308a48ec55878ce616daac2c3c100620302ac1c22303b5560620286952aff08ac300557d899204baabdc6eb0b3554262009508903f037c20d83b7103e02e2abcc091011609c49b6802f018116e638885b8a64b076c99281dcaaef1b7c2cb55758d2209cc17443b380e201a405c881f0765032600980c8aae719e422655718b22077aab7c1010282045aab6c1470f1d55ae327869a902f051c38c84f68763010c40b878f001a0ec2ab4c0eb2501559e34a93d2aacb0c3c08e556387be11e2ab0d29d0bed557e30b862704f54e66037806b2731557602480f30126556e01583c0aab31fa43e0555782a203dc8d855558f524e52aa9c0f30181442e115910aaaa302b40558632aa9f10a4319554d81f208ac34a82e8aa9703dc23c4f178d2a27226e8cf1703023742aa4c2f70071551e2c983c0aa8b00dc0ee52dfa79a127c24e92df09b94786179833123c20d6aaa1c70f1d494b063a392c0aa830bdc17c9182aa7f057c0ae916aaa7b0a5ca9dc0eb015154e635a86bd0e694f4611282788563022c9e842a98562189c15455378a62) (q (ReplayFast.packedGroup 6 0x34422f84ab08f234b47674611820a1d6460c8611020a48f2308c759020a306424086d105e61be44a288ad240208e408288470df22d0c608847f906207642de831f066656d211dc0410f96529211cc051009e0cc2082c1a10a3e43f411d84810342041411c8639128a22ac3c194190da243bc45686f905e61d04a988363046218448fe847b0cba2514457883717ce1bac32996150a3e24fc55c82cd04f609fc0ea80bf08fb1bac251849f077e45ba11dc1a10a3e43f424081a1020a08e431c894511561e0ca0c86d10a3e43bc45688350df20bcc3a083630c2247f423d823b0dde4b840ba8dbf09c6141c2858045017e00ac38f80930666074c18f423b8da24afc4a288af0cba2d1442395c1126908e631c894511561e0ca0c96d10da2147c11c90fd0dd6147c4a288ab21de22b441a86f905e61d041b1861123fa11ec52c92e102de05d425184e3008a027c1de871f01820ccc03b9549064108e631c894511561e0ca0c96d10da2147c4569201115e486437c82f30e82231437796b323f62a340b788dd11c246e40ab8945115643bc45688350df20bcc3a0953106c6184411d823923fa11ec97084e308fe11f438f871b0efe0cdc2e187cd03e1231652e88c5108d041628f81a121fa1204a108b050ca61bac3ac8945115643bc456883524021fbc45788370cba1be4179874106c608c43048611180e0cd436a959f1d9e0cbc38f85bd0ba612ac0828597225657ba603cbe716992c1628f81a121fa147c4a288af243222b43ac86f905e61d045828b4d0dde47ec6104b0585e6251445590ef06c61844a9888ad106a480437c8741066a1b54ad6959f1d9e5804197832d0e3e2c142de8c4909560794b508c06a843147c0d0875921fa251445590ef05e60d8c11a8aa097cf20c4a149424908f1b4495f8945115a20d445792190cba1be4a0d95b728225084a2695c101ca0ce419b94a1108e146a240cbe7182a2f9c24096670a3e06841ac96690dde05bc0ab953115de08f416694252d1b58f401a84871b7d59a6b5683751691599e2408be72da22a726dfc49f0946141c1e04be789025ab41ba86d10df20d646df968d05c2193c7db8b4313b6599cb6b823d2cd22f6413d827f182206e40e981cd017e02f477696d90a2e4aac8c08be70a56304c4508bf924325af49a256d98dde4b8425183ff01260f040cc80352c795b5eb3386ef13b60b847db875f06b20e2457496292a6251944558157033a06643c1874d0a2e05cc05e80cf2da6074c0e680931dda5b1497056d385c20c9418f82f705ba44840fd8948a8cb58a4a9888ab02ae1e0ca32816ead1b120491ed6d1152d36feb6896910ebe0d646df851f034248f452444818eb21204617523da1fa54c26dfc2d71b7d12063ac968d247a306200dc481003548f63ac96d30c9648f455056d38eb21be4179874103425b4c4569201106a308455085710da60b848fe839d06660cb419785750e3e1c740f28c29095616f43a18c02adab147c0b7568d8eb2306411a82f30342147cb6988ab21de5a32b69c51f03424734291846f0ad948f6170923cada30ddcb5651fb906a47eaae9c6d3128a22ac87788af0cba18f4ae956cf906207642de92470e395b363a08665046e2112b64c6d305e60cd40e0942b06e659dc40551fb8ae21b4c8fd96c8ad971b54acf55d3aba6567286fc4e721bd5b26a10944d075a138c24d544d8da65132b63c45b0a995b161ff84a2ad87024c1ab80bf03b209e2b46d0fd06c548eea0f911c9b7f0684237851f247615bc283968d02a619ac1cc923d0d3e0e2430e861f045a36fc049963d019a00ccab9950505595b06550942b16995afe0938c02a7cf08b49f351a78a3e469ab5ec5bd2d771b4c32085848acf13e429685668dd3195437456b98dce1d5ab5bc23d04f55ad62958c02ad67147c24184f925c15ac633682acad5f18c415656ad8df21b44b3f545389f2514ab55d1950e3d5aa622d941089c30f6c27056a7abba1a642f19204acff0bccac492612cfe5a02b52c23d05595a8e21f8632ad431c4433985b4ad3f02240438356ad3b06841cb569b83420e62b4cc26b04e618cab4bc1a107395a561ce913f072d5a461709690ad27199c2db56918c9e48f2b47c34b02a95a361ce83972d170b5c1c455318cca54c2b44c5bd0b865a1e9a28c28ad0b18bc157545184825142b41c33526a15a06ac492a4acff2264307910722a11f6e2e181ed0fb559f611b8752a87719cca1d567b85e60d8ab3cc10b0265598632786988ea71d4c1ad564f86ee4bfc3a9d1bf0ea5507e333964e8c0b5984302860b283e1d32ac8c65d2b21574e2e495d2acef1fbc18951c58cee4712b3ac6390e9959ce04382e88d5b15c435692bcace30f541d5566f859a59a2b28d651128947de11a944885bb0894aaf82dca3bb453c8fb87ec848b19b48ee82a904420912b36c3792549593e325964ea57f197495f566ba23a0aaab34c23d2849599e3228bd8a2b34564148566584420802b31c1ed2c09598639e888523fa22ac44f9378acbf1bcc8d1565d87b61362b2dc5790bee350a9c3c665046e4e1ab2cc2bb0d09595e15d941aacab209423256538c9a1d6ab28c8ab21de50aab27c5d90d315936553837916b1592e1708398ac93194c19356478c4e09fab22c64b21fd4de69bc874cac87193c13f517b8cc245ea3eac377046a) (ReplayFast.packedGroup 6 0xd8a132c6512c2909262ec85988477073c9df42398cb61a0a0f5c1ed22b256c20f3d2bd28b656c20dec7870521056e179923682b31c44270412b90965aea092d21f0e99041e1d283c0820b1bac516409b8f524eba00dc759020a14dc21287cd05e622ac87784ab046a0d8c3a088ad02561b4c37c857123fa041c32195d3024a480411c88af084a041429b87590ebe0d645798be3185e5b3404d840902b627bc2538159003506ae335844c8257049421281050a6e1d643af8359184204ac0adcc030a4a139c09383890a6a4262095c4ab0eb210945f18649024a2bcc33282f3115643bc11a8363115a480445788372296041437c874b2c5a30a40f6829103060cc2092c2f3115643bc255823506c61d04456812b0ae21be436991fd020e190cae982852b3a480411c88b10f0a20d44578125084a041429b87590ebe27bcb608be3185e11fc16b85170356056c601852509ce1c6c38f854d0ba2173c19c845d0a6a1e449358e8082b727bc3a082f3115a15c437c86d323fa041c11a84a702b2056c00d41ab8c8620ac90c83a3075e097c2c34159915e486445581bd03565aec0f281eb0b7a1d0c614412b884a1d645f182f3115643bc255823506c6055c4588785115a20d441c8125084a04143ac86f90256129c29284e713e227d4b608c2102b230bc0f386a52d7e12d20f3c64b0aee1bbc38f871b066616f4a0e831f064243fc0e886c5077a0924462415988b654d42a68191236504ae2128759180610943ac8c21084a041429b87591a960bcc45590ef095608d41b181570cf21924142942b0df222b4900823911621e1445791c10fae049421281050eb21dfc33d82d72c5a27d44f796c11852056c0ac866110e2102409585bd0b4a21cc0f581e70efa1dec11d87e710460f1ca7c806b09de0b242a6841704c904ae375864b2c2a15dc2cb90ff0d36075c0e883bf077a11cc0498199069613fc0aa812b02d60c8401c86c529991dfe45788370e9730bc32e845b2d121a0a255c125084a12063ac8aa08817116c31d868686ff197434141e984ba5112092c4250eb21c5409286d30daa27c44fa8c21169a20c40ec92c9063e10041a4834b22b65b0a092c425020a1d6437c82f303d204943a588ad240220d457996cf169a0cd4acf832d0e3e16f40f684e70f9630a2092c425020a14dc3ac87cd03d2194c11e82cd04f606e4b378481084a041429b87590df20bcc45688b10fde480441a87850472352c5f18b4d066a567c197832d0e3e0c5c09d8125041a13bc3c8819508ba15420f4c251084a1d6437c82f30e8227bc4f98c2117c615c4320877f0e962bcc45788ad270e54c4b6691c1240220d48fe81070812102cad88c2909560dfc40887930efa07a48dc477f884a041429b87590f9a0b3421287590902041429b8c210ae22f8c37c82f30e8222bc45688b12432480441a91fd0f0a1dfc6a58b4d108e0cbc196871d0aea5afc0f285bd2d4230a2423c333063e06e4b5d85bd0e3217042e4854d185230bc22a86732ad512ae37c83352b3e0cbc38f85bd09561f2e9a28c028eff1be419a959f065e0cb438f85750b7a12ac0f28c292d42300a240c425020a1d6437c851709021bac423874b115a20d43bf8b4d03b21f2c36583248eff20d437586f9066a1c7c2738c0309061dfa423c759084a041429b848113ea194c37596150a2e1be411e82cd2cde09fc13d8b4d017a073c19a8eed0efe22b43e6cd4b23991dfe41a96aa89031d6428b84250df20bcc3a08c2117c61904240874b15e622bc456847f2382480441a8b4d2b62567c19a8c290b7a0cbc9a296be890310943ac86f9020a30842408c2f0c9e0b845f189f513e214dc28b82f306b208f4470827b169a06e419a8d4b239a22bc4569219240220d4b5d832f0aea16f4b4396be8e9758a457944258df21b44b688425020a180c3bf86118c8a2a02302c0311f29180e28c8a8088ff1bbc2b888af115a486441a91fd08f64b8425184e3075a2972212c6d1020a1be4212847f0a2e180cb6788dd0c21180e446888b0f0643649bc447f8da2041437c87cd084a5ab41ba86d10df20bcc23f86030e96458430288ad08f620d459787cb90624a9c970447f884a194c37596152d5a0dd436886f90e2a11fc597883103b24b24200831f28ca26ac42d834906965b0a23fcb2f2cde2b7a212c6d1020a1be4212863f0f961be408286d1084a18fc23f85170efd11fe42386f90da2109431f857108fe24d252ec5870e3e06e492349358dde1d7c179874106b226a44d58bdf05c2193c4708adf2c5254c4a3288ad02ae06748fe8173071211ec05e96d9019e074cb6948e1847a09fc13d80bf017a074c0e68eed2db1109636881050df2109428b8bdb11bb19143bf48c58cd64ca2212c8470dde1b4408286f905e62f6c3228519249e1814450889908f620ac86c9107094645841d6860f0c1a10941b180b102ae05ca423d6ad06ea1b4408286f9108e18fc3e58b2e908f2ccc3e6c6450f9714643bfc529255511fe37c81050da24afc24085190efe11fc5ed477f820a1b4495f85190c235ab41ba8b2e89032514456883528221514a2641058eb21be41798741090219ec4a288ad11561fbc90088350f0608e40828611066a1b54ad696512b3e0cbc38f85bd0baa174c09d9533154a30f432986eb0b2e43fc5f581b9077e0c5c07f87912256))) (q (ReplayFast.packedGroup 6 0x188431486c70d9215e402d889b015e113c2688112824b1b5c31f8124aeab34bc69f853f1a6d5d4e0a49352ad03015c0849680aea318a4310844e8fa31f4460b532380aa4c8a620c4030a291f462bb8579188107be09c832b03de0d143e88802adb715e42bd96daad0315f42bd80452d0145ce10e829b22e55d3e04c80dd01695d3604b80b4ae8b0a7c94053f982025d1208cc311023100669fc85a100320f2ab80c22d0e5e5c02ba5c3fb08915d26028820d0f155d1e36486b306422da2ba2c13d02315d0e12f936e83df082c19581ee98fb03540708c7c98f717042df8c2c98ef31ec0bb817918ed5d0602a805905655cfe34291672dad5c2635d85770af21accb848732ae7b047464ec05307ce4b2a63dcc9d030631eab9dc09928892f5611a875294ff03f4096465194fe2f543288b6ea6eb0e241ca4c8fa6ea13dc41f87a70232323c64a5377a6ee0fcc1f88d26a6ef4ddc69a57398aee15ec9015735ae6a350ab9bc5790afa51f2b9acce90b42348aa9fcd431a32160466c4cc39986331a5cfc62b0d9254fa58ecb9f163a0dd45bd4b618c4218a45b057338a3e15bab98c7d904d15cbe2038d06ae5b08b4b804d0784565a2265fc5770afa5c3253fca7f06f20ddc5964c6798ce341c20d8d08995b5c6c6224c5d98ba330412d8cbe99370a240c64c79993631e40be8cac83fb08840fe572b87c61e42b94c69507395c9e32285190ea15c9627184a0aa7f54fc1b74cc3998632fab91d3fd067d5c8618793feae3f1b243598320ae3b0104108920aae37306c28c8be4ae33089ca758407280504960928582ae2f0514905571599b233cc12d8c72ae27022c04485faae23116c553570f8d0233cab86c22303b95c2e1ff849eae131cd42039176a93f0424a4f57078e6a5c1620385faa73f15dc2bc939e9fcb0c341878fe4ae070bb41965701880a5a228edc61f0c4e1a628b6c40323b529768dd916d14b95bfe7dc90c50a86434ab7ecfb9219a152c86256fba08e3fc412d8db0adf315242a390c0adef13f439845f58be617d404955358da254d2b7ac5bd2c895bce337870d2c115bc687d8fbeaddf19ac30e842b0d2d5bb61fc840308915bae2ef960cadd3478c5df54eb808e53aab73c21f03f5578635f95e0852f0a5c054554f8862553aa8fc05b2a3d1e8e2948c3487932fac983838d02dd0326039878f10261e8c06483c8adcb0e0cb71c53126595af60e696bca44f198c91356e186ee08d43328762adbf08a417456dd8c8e59b2981c0cf25024c0a1cdd3630735568617991572b420cb28bed17d22da21dab6dc3f707b95b6609391e0abeb191cafa51718ae218fc8b892628c0f22643a8442781aa482a210c4270c0e1082b44c5790aee17f29c2d68911311d8e3b196d90d4e4e12b6cd1610d461d8ab6bc63924c1510637f9440ada70bbca2043618d4e0d82913c15b03da489c14551c7847a471ab68c22d06ad5b3e11381dc84970bec1258370ad9b3c640be8e22ad8f38540be8f04ad870ef4251487f8cd221fa8e3c677238d5a0604f8038a6d718fc9b5558bab125a04ac59260ad831bbc0238322ad7b074489c959f8b76567c2da477d94d60ddc5b9405f8f521df402f8118ad770e0ca7d56b79c3e3c440be8f8ea133014484c4e458dee3912ac7c64f2b1d5ab60d7824ea8d3193ca3456aba68a3012b53c1fb06925a52b50cbbd00362e52b44d0d923115a1e3358448aad70b5cab5567f89c611542b751ad8286065c8d6833eacef06841c48398acdf199c3278fb72d4d59a63f482c4accf139c25b565ba68a2eda3b3c7e30ecd593e1bb967e8d571d9c3b2860f0d5558b61c18ea4ac2f193caaf869c8f6703fc09a87b288bf0afc22f8686ac0b19743b355f5846a0ddcadf55ef8b7e08e2ae9c6ff2cfd57261c28ea4ab3f0fec1138600a8bf19c4a2f46918d2218caab5c46f0d3d54d637a86390b8649f2a2dc6392c0a516c3a654f781d2033a9b9c3c30b864dca9bec6f326fa597a626c5c30b7e3132a6bc50928cb1b8439a45958dbe1652a14c5e90d3d165633487070b295096b2f845b2205508633a8448a83b08fcafa541188924fb61fc83dca78b1c2c39b538b85c2590a8e5c6452555165632585e929e236342ca869723961cca9bcc5a70aa14d06aa88f0ea6534d6c9d752b3821258f2953c0a502c148f62849318a43f1014a7b51fb9c7e05f479a51e38a4a46de37e91a2a36714242b745978dd6165a8bdc3fd281945be24184fd09b5456629a8448a1ef08740d9829303f5426610391e29f2b04c4096870b02193b3e17e8370822b05040808114980f227c93043258dde0c925f8d30b06f20704b3b889e97d71bbc87b4be7848e46da5aed5c9243e4af23e9c7d30589211e96488470dda0ef49c54b0581fe1e42558c5772cb52a3629692b294bb1bec8bd4a2d8c722fc249ac6432681238602a93ec91bb101c9e248718362535a3a5c3490e95216e166839c908f194c96481d905021bb41de80bd2a91208e16696b68257170409585748fe3190c9a081c10fe11f36290877e8f9704f43c84793873a0b8472b47878c2e187c159477f8caa1d6a3bdc70d2c2d1d2e113831e8e87055c0b546618c8e593a16ec2e105b919461b98ab08b33049c79144e18f0a5b1a255c1b3040511fe1eb9476884b19a4aee440984460e721d7c5c30b822d72148c2f302ee) (q (ReplayFast.packedGroup 6 0x4d7c7684cb7824e50ba65ac1431d1532ce9779321119d32c612f88c2995f2644132899e994f25bc1328980994b18fc32388de993f259c49d833513d5324e0d0817497ab191c5ea4c918a2e28fc37c804714861b443a6889f106a491c38f4c8f8a3e1fda640c2cd1f6d1b9631c918084cb1b941324c71a1ba26a2637c05900aa18c431282b298db03acb1c410787ea041a635c03d009a51fa634d40b271e52d2631c2890589318634083f124d5317e28f93cc98b70c3c74e4c5980060eb436386b309453156022857d0af64c8a08cd28102d5019e06d80d500ce31ac62a811918b210dc0bf8c6e8233036c0338c6318d631f463880d518aa45cc630843318d2168408c8055293e316a08cc0030aee15e402381191425316e03380db01aa31546358c5b086e05ec63741198b02317a033cc6301c603446368c81013a45cc6848ce300ce15f42bb936d19a63244a4a82510181019e0718c6d0afa318c2bb936d19a6320402a8045013a45ac07e80670f921eac68481191921323600183ad0d8e1acc2504c6d81aa320c63686b302ce322600183ad0d8e128a636cc63013a10dc63680d102f6204c6594c6d98c603446364c7d880a5d62636c0cf053e344a631c0e118c631f40718ced18da05fc21b8cee98db327cb408437195e05ec6774c659a7e32a4a658cba98af03840cb40039a3234dc0014b9fa6b653f2506c073275d28161f191ae90330f9c8d74813853e033a057c11d00e71e9ca7740039a325d5c057800300e634d4106973719c901ce00180af1026000c039820d015e3464b9c8d23140a338c2a58818940b5cdc057481980da01a410285770afa5cdc6448c61199a51ec0ee830104a22812039c00300da01a410280af1a325ce469185770afa4e8464a807328f607741808251103231c4502d3a329dd27fe0759744903302bc001881380e615dc2be936d2e6e3372039d7371999000e0018c651a3e01cc6918d192e72349c0718d352926324c01f93c3194d01ce0018d192e724ddc69185791a52206463680731136134465293ef290d01ce057881918ae000c6368d192e724ddc6508d1f1a463464b9c8d2701c615dc2bd83c1011e524ca43807327de328c4098791194a32d400b9353094e53e240ccd231a3234f4b9c80031a4e038c05793770aee15eca49948707820fd46508ca302ce32d2001cd192e72348c0c893111a7a3464b9c937718ca32c42bb857b078201f405788191a46051402485790a3e14845cf94c9191a32dc0018a0d131a27fc50283750b825cdc6474cb799425c5a658cd192e72348c07180e1190231ac676948f059a4dfa653c7bf032e348a62bc03f007a315a650d73719c13196baf8d18903334642bb857b25ba348c0a28d192e724e8440c8c711a56038c9bb8d2100a600f43c587a7015e16a464a84a7194e56640a580fd025d206669080531a463464b9c8d2b01c64e840a29377192a00fc65040af9a325ce49bb8d230aee15ec9078819015e319469a8d2b18e24e840718c95078200fc1fa8d2100a632862d4878b194e1e9cb4094cf1971319668c8819015e348c907973926ee15dc2bd8cb719fe33f46328c8b0a96038c01f83c107ea33ec02985a90f1612bc3d38ca1299e5a046584cb79a7a346440c80af0d761acc39b8d23241e5ce49bb851f199e33546938c9318da038c0b38791020232da66ac6c90d661c6460b854b290e3424190830d1695333e68c85770af61acc69e83c107ea5ce435d87371a46014c68f8d1d0a963352651c1010f21206631585770c3215e42be820510320864109820d199e337c7d181dc903308142bc857d1a02082c0ff8ce6815f02bc69180db1a325ce49bb88192992325240ccd192e72328c0578d2301b600f490793772ebe206467d4ca3815e1aec35987371a7a328c66a8c92994702bc69186bb0d661cdc9078d191a7a5ce49bb975f1946335638c851f182d328e6518d1e815f348c9078d192e724ddc2bc8d292742521c0578cff0432328c68f889b09a24fbc6524ca38432348c06d803d0aee15f402993c30f161e643d39599023a5594007830119aa54a405a40af9a463464b9c93a1290e34a406d803d241e4ddc024854b19fa086405795151a3a014c3c587a70c4218a49d78ca300ae527c22655159a4634642bc889b09a24fbc65140af9a463464b9c8d2901b602c465a95151a3a110c057551582025452baac22d23615c2e25784f2a3bf0fbc23291df09e555660cb95590589318e07080db18c53386029805119c1483e0a2814319fd32060718c80994f34d46538d209c030274052817296cb15e49078b6518f617245b14d3d8d8e1acc24f4d23aec6332468c8d231a6f124cb854d239a325d5cbb48c832eaa06846914b658af22d949074d23888634f40b281691a4634bc69b8d4318e632ec64b805301be0404a628219042e340c1c88cf29a7b186431086971c0234dc6978d431a7a15143e857558342186431086971c02350cbaa87d0aed35ce468c54458412097414494448fc3190c1bb87e0aecf03fcbb2c32b27fd5d8e68c85770af6480c68c80c30c4218a4baf844caec31e6c05a575f8aee15ec96e575d82924552582c13516095d6e310862908995d662bb85792eb155b61f2956caeb31a548bb57578aee15eca18570b8d8e15dc2bd86b32e160f02b87cd432e1e34ba057d7390092) (ReplayFast.packedGroup 6 0x8c4838045008e4cf443089869a53199cb754a378482522a4d9c7e11366247e022804710da0c7c48f88c893671f840238977063e247e1a68a368fc3247c4da8cff004621743f082c39236240c47e86d705851f8667f87e08ec70ddc3b147e193621f844c3491f8c8e008c4b086ff1366247c4a686650db259b24d9c083004600840fd8047009234a49218a77120e24cc4d8925b136534a601180470092347c4db893321da0bb419a8379113e22643f7883521b20c4cb659189038216f4abd891a9a471bccb144d1f8da21b644a74d1999fe250a124c64b04913206023922d23c909260238049049131c60248a772486284a42ec6ef10b928de3778045008e234c00d9101119a21b44cc48d3808a011c616886d11d5212e1768cfc8fef468c3b4c7e32ce9174672f8eb10a963ad228ec6ef25590e1e477826511bd0b0e37f964e858319743424023810201fc04180850a3a259c011826513bd02ce0f29242804727c428e80230ba202cc3708049008e234a011c0b30092528c28e83870c8e008c16088ab05864bfc1bb91cd101e22943a885170fee282a161c3870ed2182c37f80490166528c39f82c321da0bb436c889f23fa11ec39d8c708ed3461c1c342c3816601244258a7713324c044a642c181660124877878325fe43b451b8a771095008e3238081003e012405994a3025e14741c38023008e021432e8c810ed20ddc425957b0bb616f41ee82c10d0a21e486c8c8f18e10b06022804700920b04161825904ba36046b28d5b1b062c161f0898f809e2c123b4c3870cba191c05986e1010201fc0238049010602148fb884b2af6176c2ce85bd2232185c30f87690d061a1415a82ab0702261c497845b242a0d344c786bf29ad1da602480b3294621ec43c878321b21d443b48c7099030e1c1bc86d92b2114766408d1901661fdc28b851d257a27c268ccc8112ce0e1c37f80b30dc21cfc68c88ab1a3e1b744f84d1f8ae2012436b92bd0a2e128c23d86cb110a58cc176893a9a33012405994a318e128de4cc8a37260243b44a64ced8dae493a640c0b3191e320264fc52b137d32064b380b30092528c44c90d918e30e1c6388a0b941626fa638c853070d282e29289d69403239c92188e29097250c980899084af011402380491fae367412d902c81670e1c4f58257016631c450540b38166147c42589a90c92280436786ef070e27ac6388c81113e20d43798049093a138c64f871e990343b49308377125d31c650086b7255d283e15791470551280612b8a0113e1282e4cf801b1301280642589eb0da228048768c7112760ddc9808988940328041c389eb0de6012444f88350e361c74271833309421b2cb608c9e940302cc4f58047009216f4abd956b13b926e6024848309f21282469c59d0ca6235a425cc8111ad174664088de84af43cc059c9a919da095c4f5884b0b8216f405985d1070e4c044b9801b176d17463778081009202149a2851509421b2cb1940b39096095c4f589d713e24bbc44c90d90ba2481c059893a8ba317241c38d190a4a4d1a059c9eb13ae095c42583870de64bbc44f87ef0b8216f436980b3268a238c4b981c106f20bc619a82ed062502ce041808106ae4bbc44f88350ba2173c369801f025e0bc464f80b285e3232486f88d281670704977889f106a146436980450076011c5f88d7f1cca1c7c77082ed05e202cc09a84e7009e4992425c2570afe212c03f8083010a481c3008479126b01140248db92166106c864484b93d6095c1c388d712ce006c4c49301127624d442596ca91b707045ae48bd8a2e127212bcd23070e1cfc03f8045008e012404288bd182e286c4db86eb0b3a33fc31a8653185a11e412b88ea917b348c1c3807f008a00ec0238049010a1bcc4dc88bd140226b413286eb0b3a33fc5078cef0ca6282c23c86d10a2e236c32e916926420ad416082c3113e2264b7d883521b2116438d871d2cbe051c29585a893730e1c3798d2300fe01140238049010a347c13286eb0b3a33fc67786350ca611e428b8d291372233c4da86d1264219748b4889f11320ad441a90d92df61c6c29f965e9a531cfc0228047009234a46958a3704af197422d8db11fe242a46968683082a095caef4d2b8de6012436892ef113e20d438d8e4509c6128424189be9a5323bc47392ef0cba349e22d94589a4716f402480472af6280450d8d1f9362347c50f8ced8dce33b268fd2ef113243641c38529070e214c4b74d1d8b86284a68cc5bd0b9217044e69345184927764f285c913b933be0408049010a33ba689ce8f0622417a684c45b219133be24e9423094533b60408049010a33bc2418cec99df01246774387870e27e267fc04700921bac325859c99fb15c48ff4cfb84ba3f324b5c08100920214357896a99df14842514ced8a2a148424e4cd38b7a55ea659c6390ea125ae35e870f0a2a12821c3c38719a6444a1c3c045003e0074024851f12d605ac0b0838724ce1adc36584a10102021488a92350a2925ae29089f10a2e147c88a8c8102ca466c4f586d11966263c46d866112d532ce65985230a4e4b3438789be9967145c88a8c8113d632cc45187850322153c2739235137d32ce3688cb299cf061c0c18ed899cb37ec0c28dca99c7011c72c8f6f06223e0a66fc0490dde5b0466ac6cb0945334e0248ccf8d5e1af42514ccd9e76))))) (q (q (q (ReplayFast.packedGroup 6 0x840fd9243009229dc022804710da1d640dd892511de287c92c8a3083770bb40418023004207ec921875900ea185c0248a77008a011c436867b04ae1cf40dd88f1117e280446f946103da201c7e18581202106ee0418023004207ec3ac80750c2e012453b8257010201fc0228047010a06ec5128c71123651840f689911b123f0c12d86148377011c91f403b808a011c43687590046020400f8021010600ec4a788eb147a0de40fd835712f633fc50d81c1025a493201dc045008e21b4040808300760d5c49588c30eb2255412b895b008a011c0dd91e5125e0e0caea41bb8106008c01081fb0102007c8309013065604b478c403b808a011c43687590046020400f802101061b540dd81fb06ae33fc124896b2c5a00ec0968991133e23344ae837903824932124c083010206ec1ab8045003e00740d0839702d60e0c0b041bb808a011c436825711e21d6412b8a4306f2008c494808100fe00840238083010a07ec4c28357066a3f4c80281c103da28941248a348077008c0108045008e21b47528081003e04b404181fb0eb200ec4c088fd2c7e232201dc01d004601fc0678759066a1be401d88ef117e0dd4b6390051c2a338c144838f205500ee1778741008a00ec023804906e650ac9268d9b20ae3a1467b90051c2a3c1440581bb04b647f4028809701fe40ac1d18779071e1e94acc8f828e8711e42274615846e489a132c2651a39104e0118237046a22fa161c4131a2509962e485c1144d095e3ea87cd0faa095c13286dd11d5099620b87d90e860b0c30a87d504ca070442b4615929a0aec46142c38fb21d0c03f802301060ba402280470586230c1c3cfd112223662161c07f0fb2008c04182e9008e3f4474183112079099603f802301060ba41328047142e237c4a182bb1fa2269c81e42578e861f5413287d9082e008c040807f008a011c0418715070e0d5c16182e904ae285c46f894305760cd48158fcb04be364212bc7d9082e1b4c12b8615057656ac46146158106020438a8357008a011c4a688e703820cd47e9825d1afd095e03f87d90046020c1748417231222b441a80810e2a0d5c379941b129a239c19a825685870e1c00d87430faa0b0c32a8fb729160ad41208935283632ba1c3c7d5070e185432a8a368c2b18543ea80830fb2021413287150c021bcc3a184170cca0b0c011807f05d2247c4c38ca6934f011412f83111ab9261e02280470da618dc2e48fcf287e365c81d830b1961247e3ec89768c2b1f644bb82b51f6e105c15d88c8870f020c3ec80850faa099438a86010de61d0c20b82c3008e24d448f82b505763edc1c388cd11861b4c2e486152b6a0c2c1868e6e926b1bcc3ea87d9082e26644a6861506e61f34473491f8faa1d0c3e682c3123e506c1c3491f8faa0994161941b195e59444a147438faa1f6420b86650586011c374885d063e0ccc3a186f3123e25dc65388c90da618dc2e482bb287d247e3ec84170586006c4cc88cd2cae32ba3a1c0470faa0c7c42e87d90dd248cc20b8665008a30b4475897b133a08cc15d910522421d0a488c25f2079233e15d88bb9f6e23ba437c047009258542cd86352ba1218620e904090bf1bbc880485790ae011c7f54857808a011c8fa47e1861a39c23ecd6b90fab0b0c4f8461585de4e1a12bc6d3008e095c7e585810e39105e011891088270c2c62d42c38586008c02484130faa105c44c90d9120e26b48f189a72946348c4db44178faa105c28b82c30c721974b3a92bd0db2185445788370046011c0248907136224ccabd92c90b7a5964467461580921f5416184170a2e59d436889b7294618548f189a68fab105c28b8413058618e433d807f008a011c024808508f21f5422d87e11fe236c43ec88a125de493c67687511a3e286c12f92c911d51f6603f808508260b0c33d84790faa116c3f080492152011c7f8865d0fb218e441b86830b7a1604abd894514351f863ea82c30cba1f648f180230092528c485918912c91f6622d86390046011c02488af115620dc3c186830d0e33b42de82b52af63edc48d82bb11bd1f5620989d68c2b104c4e186fd058614ac8d1441788260b0c33d808100fe020c04289a908f2185467786eb0c0224d43ea8417182d1f5628c845b218918564d48049093a138c20982c32946282c30a91b7137d185645887852826275a20bc5c923cd104e4d484130586011420b96750a2e324a20bc6d1191e27aa209c2c31132436420986a322c5104e29b8c8f082e1bac44f8835114220dc16186390cba19ec011803b122227ac45d841313ba1bcc25386850d061c6c38e82bd057e11640a385a8882f323c4dc84139132436416189eb193e597a161c2c313c909a61bc86450ae2070413490e708264c2c45087d70faa2112209c413083e5cc430a426986f2191442b885f102a21bc3ec889f04d2105c98542c399fe008c488886111ae0b0c02487e11a3243b444c90d92c521bcc37e8a1b2946271a3f0c7e106f224ea3f0c2330cca1f8439f926322e2228444c921921b2462448f841521ce24aa48fd263113243648c488a10fae1f84119864504d2070449547d5882a09a2161c861004633fc42e87d5058622fa3eac8610fc233fc42e86450cca1f5446f899104661d8a3eac85d123e1b5c3ea898890c30114023886c8fc31f844d989b51266233c67f89b10c7e) (ReplayFast.packedGroup 6 0x4ea249ac2e12b751ab639e86ac9267187c946492f8daa4dc2453c65b114d24ae38191c292531bbcae54925894e4f02491c71128bd1fc636d87f0923f1bccada491d8de656da056c6290159246e2029566922f010ca6c4911847a4712485c01d080e08ac8f7402188360ec43cc80b7000e004c010490781c62812481cf9d213e0604716435b8f0643bc17794190c120d6a47ec01d2b861bbc0af9101039a3bb2464d38524891d6e02a805b089614d44ed89fd00aa016c469844b0a4626ac24188c913da23f428c875a91fb23f43adc75b13e923f637986450da24aaa478c6712c1123be8dd885312e923ae7988e3b02fa3ee2473c7112c11238e24184fd04ad237e02d80570e1613f446bc48309b9234e30b861d0899233e07f813527f52336104926d18c5232602d805709fa230e38584dc917f05140a1871e8fc71f8c8f14361846a0ddc1b09260917b0424a2b9280917706a46344895888e5a8a191c6ef064521be26192e890bb052c096813109a6043242bc4472a7520362f1914c900f0974ba747d9803a443a3bcc01d243d1dd61d083e107691d061f4804301c6050c3c54615874253b22ccc03d01a61e02209c0db01c636c21d1c4830e16486a190c74705ea4d2a189c08b011217fa132c01d0d7a1cc4a9c822d2561095e370849e849300fc01e8d58810b1bdc273944c81071c2c37096f681031bbca21407f848e0aaa03ac01d0126476411587328093007402b9216808f1bbc1c5831f0642088c0d881dc808b178434b4023803a579c1cc40218086106c1f4928e803b0074377802105d658ca010c61500ea1b5c31f802304ca104c01088fd046e1d4c12b8021130a099403f861506ee01144644021803a0c4c30a80750c7e1bbc3ac825700920084b1983a30d964c142718c908043099430a802106ee020a010c2490df201fc199801d062601d437780230102008402480852c660e8c3658045117e12848e1851f0a2a58c44714045803a1bbcb1986bf008a011c7db838b0ee2105e30b862705010926209826500fe0ccc189861500ea1b5c31f8257004628fc491897b046e1d4c1bb88eb11a63edcad2838b239e28aa041c26500ea18549318899220e105c44f883500fe0ccc0418023004207ec36b815b0df2092438e44178626008c491815b12f5099613284138a2e0e8e00e86ef00923354b19426584ca185495e807484cb007420b895d0626267437c80231206095c4d1807f0666020c01081fb0c2a01d436b85710e7a1bbc02488a1113e470441a91fd2b6211ec5db95f70b7a5c94390407f803a011c18f4075882e007403a807f2466267203fc417004601d44818049003a264496488cd008e4f8c32589990576197c377859b0b7a18d44ae86150da21be48b4943f0a2e0ccc66f4075803a095c011808100fe011401080470092020c042841300ea4b245128fb703f625bc18f886d056a0ccc1a695b3142e57dc32f83a3142501d62098615003a011c024874104ca4f8c46f837712de056c406880f106e22943ba8a1b00ea285c32f82bb0b311dd699a861484cb235c3a0801d246609922ccc01d242a1afc1a686ef0d0a16f439942658c2a0ddc20980230042020c0fd877510f609943bc815b101e229493086d10b32286a3bcc96f0c9625da132c01d0dde095c040807f0106021433d865f05761a1443785bd144a286cafb82648eeb1854877878302b64984368897a8827007401180470092246c9f192c90c6a241c45f84130c2a0ddc01188fd2b7a18541bb802304ae24a400e875121ba1464491923d122d1d0630a801d008e012431a93e3194916660238049003a1bbc2cd85bd27c6192c30a86a70da248dc616880d0bb647044bb87ed144d105e42e801c80eb1d6403a4313a466007201dc6d906ea59f200fc6d92ce9007612b89f9082e007401d8599056a24ec3ac82bb117618e400f86750eea1d0200fc6390cea007c99e899c803f51847db88ea803b00ec2cc801d056a1d640118806803b1f6449d8599056a008c040801f003a0e0c7db94fb117e04bc485837921da227c3f7893b0daa1c540118081008a020c1ab88fd05da0cd4093831304b635a200ec03b003a008c03f80cf0fb2166415a82bb07063edc38a893b00460204010808303f60d5c46483350ef11f6601d8599056a1d6401187d9100f233c49247d9807618e449d86d50b320ad401187d9100e240c1ba95bf1f6e104a403c639056a011402382bb267a09e446647d9804623f499e895c8fab18e499e47799c2e0a24803403b807627922ccc03b13ca185449d8599082e18e43bad33d070626222ccc6750b3214c43ba45998b321c1c4b545998cea008cae294fb1276185436c803b0102011c02480850e8214542cc89cd139e242c4b2865f19e21de48b48cd3138d1666040801f025e16644b34779809222f23a0c7070ee118563ac89f087471c0caec41c1a856070488388948493095c01189290b7a1704afb891c837710bc3b7403b8eb2095c0228047009221b401d8a7700ea185c0dd895b12aa230c4a189332b1a518436b892b125e14c43308519128106ee3ac80750c2e0114023886d04ae06ec1248a4311de51841b9899e8493095c6408379119a518447841bb8eb2012453b8045008e21b40118021010607ec92181bb130223f4464896f12c225cc39e82330cc609a20ddc0830046)) (q (ReplayFast.packedGroup 6 0xdc17f4d1996420bb45b942a5854a10b43194d1388b64da267ec6d906ea574a350c5292c0914467ef9055061e3a4a0d2c2f703b9068e0d281a319fa17d428885650d4133f60d281a3139e17d423a946c99ef0d34b4e41c58352081c0e2938f275d33c610a920a99df15442d38750951305947c04a3b842e16a240ac3ad0005168e37b8863106a4cec2d184a90e3510260ee8349081116163698815106a161438e81b906660c8a508d711151126f64de8a3b08b62842638c3350df21c7a5c7c1fb043e08843994b83abe222ba447c46f0add1f8e3838ea5239e5c1c3994769811e4b42356cf29083635b2305c227045a0c8a16cc47305b20334290c8d30d3908e631d845b04710c163058521060a120c28f853527262e5c32cc1270a4e3cd2305c3050ae3147c60d4521860a120c60242cf819a0b3cb5244b38d9617e2182c4830fc60c1425986fd167112ce1828571111e1f8c259848d0922120c35e847b0d6a145c5a58b39165e14942908b450dae4af4184889f11322d2441c90d9237631c45a345218c8a29dc5a491e308b622bc41b837f0b7a1cc2183ca5906ee2c82182c571111e12cc24185170db20c1467b8c0117c214948e543058ae2223c2908a230922120c23d8305060e1bfc37e8b80860f1b6428b83070a4a0c2432c924f113e226486c87610c1647f41768b9114ee2e3232ccbdb14ee2f7a184c76923c50c1e36c8bd717f6493c53b889917fe436429491a2860b15c444784830a2e4af444c90d9060a478c67743058ae2223c3f185211446123424186bd08f61ad428f83050dfe1bec37e8bff0e62177c5c143058a2e4af444c90d90afe1ab41768cf119de14948dd87610cb22e3c2da83270a6a0c1c18283091d350c1e73683071fcd33c628b86ad257a228490c889f0c7e1b642de8b5d19e20c2474f488f8fc615c424186cb0a3e223a678d28319f9223e28b8bf916861bf436c8bd9248a226486c91072c522ba444792af1765223e37e83752da51f8e25986cb0a3e1f8c2fc8c168fc715c425986cb0bf2124424186cb0a2e33c4616865d19ee0c943f186d7183e4b240e88c0113da2a7c29289a3111e0ddc5dd815f138d1f8eb3a87e3180133de37e8c0099e32f8424884830d9611ec28b8c0117261bf46788c1f0dae1ab446482f315e24abc5dd4cf193da1b2c7d4834b064a089436386c30d6a192cb2281d10bd6268c049819d017605ac33595508ae31484241851f183233c42b88be299e3149460145718a42147c35a86bd090612342598c190ae2300c6198c2f0dfa18ec22d91a3115e22b441b920106fe16f439b8333069a2d345ca812726a115c62908483144612cc6018c3326aa22ac290849114ee30842418c030dfa11ec5ca8571169a123435e86e28967148428f8cf108f6120c6018d190de6124435e851719ee22b44588839106a1e1460c84e70a9a12cc22a83c31a26139c35a8be3284a30bc68e8e450b7a1704b228c209a3b19ac4fa84870d8e1b0c35a86d30daa30845a6864b0b3a07444d388c51346029c2264d198a4a3062689c6f31832139c25983c317c630a4a1286710b6630bc2de85d90e361b4c6104cf799ee3062678c4830a3e33c437984910d6a147c28b8d130da222b445588350f064af4922967517b22f6c5ef96f51c89344e295876499ff006c5c54cf78de614943b24cf197f22f5c977889921b233be9398b8099c75b1424f405f82025c82005c00d00160024003805f2735337e19182f703f5334e07f9498996300f406e91ae882318ec41b8411108932be06f94fc994f0dbca0086c905fa23121adc37506b53296ae088ae993f15dc36f86cc9923194cabb4c61842e3182647c9dd2bf132061ca822306450abe1238381055d31c63848d290bbe0f0c39884e3096531b610d960698d353340604c63880a11e262dc2f50dd92fc615d95ea97cf0e0c90e4a43833a06642fa4a3f8bd21a5a51ec7070e6928de6b68db3095e36ba51ac477253128c617e89a6945703c41744a27ad5e55ca512c383072d287e3ec88b694371cbc1ce4a17869a5a5a509d49506221f243d5895c94170c349ff401d803a45b22fac01d0be9281600e951e8b2b00742ca46a1803a1a823c9c01d0f25211e00e884688fb007423e48c5803a23121ecc01d07b1280600e95e693f30074ae349f1803a48124f5c01d2a81279600e954893bb00748ec49d7803a442a4e7c01d28d5273600e92b8938f007495b49c3803a4d824dfc01d1ce926e600e9256936f007493b4889803a22224dac01d1cad26ce00e8e76936300748ad4887803a221a289c01d0a2526b600e91ee935300748ea49a7803a460a4d1c01d1dd9267e00e916a933b00748984999803a44d24c8c01d224d00e600e8038812700740494861883e21824c4c03d130f09748a4498584ba09646a446db9b4e096c7f545718ae21b6c176888493031d9cb6b497b803a100c8e4405f807e017a4bbc2e12cdd07ae33181ea920f014c48343618c8e0d824b9c0d718c509a639e826880770bbc01d496f80a655b20f7c20b03dd25ae36595e092cf010484c49338db22fc2356c6d70d5918be317893292cb1d1c5f349618da2516a48ec6d31239257609a940492b70404a4c495587c2540a409c0eb1025253e14d8c6c929b022c9cf4489891259c24a1c385238d24461c2891092831bbc960493b8dde) (q (ReplayFast.packedGroup 6 0x59c89491d907be0fdc20186bd090e0c143bd8897025a10dc08a86cb064a44746b84115842e13347a68e63022a43ee06b8dfe9e9b13340708ec1027a263c6518eca9d8339440be8dc89ae343ec6b84115807e263c76081151da9398699980bd134535c68998dfd01ae39821dac67b076a03dc6b88e9d1deb100c23c4e9d81ee3f7c24e4d7183420ed26b3c4030aca11e21dac67b02ea03cc1da840308f2001c1da815302ea03cc0b785372d664d4c6b3815308062674180834918ae007450291331f7e3eac76e8dff07ce035c4c74d67800e05bc1da81532d664d4c2ad8c5f9cc63af40bf8e50876b05d40b7809f25c21274365848507fa554c37683c0800f1bbc180867b23021a0400383b50a3e317c0b281691f521b2c8fe8e891e9a367c82c8101230e201a62fc00723021a0483a80070cf60ed477a8d7117d60c04a86816b1f1e3a446d19061027a097408e87ab0f3647921dad1810d02001c1da90749033014c40c43b598be19ec1da86ef1f521b2c8fe4d4f81ae03746a743b58cf6317c1da4c57827a047489e8c5698bf001c8c0868120ea5acc29b86ef1912001c8c08d670aca157c6828e9118be41e483e8e9d07e63c4407f84ad225502be09e80ae9ae3038406e8d709acf359c0ba4fa78d020ad46d89087100e34da77ac51f0dde4764779c6cb1f513bbe1f6898e9dd703b47ef4d678dde3ea418f816f0d96027c97084a32aa6142c0e988312ab90ed67d486cb23cd001e8c082170d020ad437783010cf63ea436591ff2306001c28f800d01a20e748e1914523aa359a006c301027e04743d68805068e174c38c85c90f5620743d3803f050646bcba4800d076a0e748e191451dea124c7774007a3020c0410b91ff23063ea43658681056a1bbc33d84a3240e001c0688fdf073a470c8a28d679e520cac80f4007a302472c8ff8fa90d96481c37784a30602085c09f811d0f5a20141a385d30f561e6c3d3803f0d0219ec14191af2e92014c0038ef323ce44ec8e191451ace3bac12e80b49de73ea47d391c3228a3bca7d3d1c71f4d481e15a9696a40b0a9ca1351ffa3021a0415a867b2d2e3ea436586ef073a3acc8fec19d23ab11e47ef91d4a3ef0f7ca5751f587e64e0a8f7ceb31d7a10dc6e44283823a263c3d685d30505472e0c891caa3cf1bbc0ba913b0945479605a809502c14766894913b23ab100c25051c780b6471a8e6c2b50cf6263c1ef91291a6e05dc8925181a302472a8e3c175238e05ba8e5c2b5073947262688132a38f1b2c3778167013e128c1d289e4a30346048a2c059033a06647d4831f223a1afc3659145043616cc0498a0507ea4c128e2c09920a9460683f9181056a3fec1808ebf23060cac81451c3829246dea86812ca30f1e643d4811aa30704fcb915181833254340968f369cc339844c78edaa2e31b7c87f516f87f2131c8b6c14d0a2945ae0ce809299030d24640515b883252e289ac3e907424f6a805c2711c414006028804d1bd53fee8008ffb042e08248054ffba0023fec1069034a003082c10c8215200144c68068209206d3dd610682191ee93e367bb820b1f19449e0d6913ea2330fa404b93da9fab0c341888fd4a21f0c341bd510ba7961dd2881c4cb272544060a1971ca1e3053450250e7940a101c95150df842254622acc5590ed1426635786bd0941417e1389582a0af04cc096852d0ed13cfe01681329e7708740fd4e0385fa25aa6efc71109b9347e19a81ed1a3d28c619c832f02761c7a4b2c381255e259496a8a309a9b3b1479d817d1bc93336666817902ee374a673cce519ce05dc0bd8dd899cb35346738ce49a9b377c76081891e7d26164c28e0d1a9a097c7015055a65202d2820c13f0f2140b681690411b6a10646d6504188361074857502da15236c420f90c4a023084410a8fd0a00f0fa40104387870e1b6e8fa86daa00b372472a81831ca13f9eafb8bb69fbf0ff423c4fd781e25b7a7e6c6d922453f2e0a780f70ef13f0e11e8fb78aee194c3194763846a1d8a7d1d10721b20bcca204f838c8e5b827b7c23506ee51227b4d30f23113c1624184fb0941007602a801c9ddb0ff49e94e59828205140a38e589dc3188c316844c9dbf00b40674ed9829a087c50281ff228e55f42d94eb5807e5222758c5912a8a4eca00cc7951042006214ec1ad053a10042c89139074e5a6274ec10d28c53a6e25780ff2a153a4e5c883351859339e0bc8ce69d1f0234b394e8b806600b41274d91805e3642742c1b503fd347676f8d1d07b939de878959c9ceb20dca164e6daa721282732c54b1ebd36261778d889cbf152c7594d6181d6024a6aecd5d1ac2037473d4d5d81be03946ae4e579dce381c0be8f709c8b4bd429a4e059a6a58ac60d4dfb8c2e16ea6d2cf8f20f2152c83a4d9d8b2250ca6cbc3ad2862000c91c4d91805a0bfa6c4c2ed16e9361687896049a570164110809291eb34ac47a4d83a20658120d8c1b103c1070617783730381360611a967a9aff11c423580929a571c2c26c8d2b0e620f6c93a4cfb9b4a33ec12c825f1b2933ee67d8d849ad34f748634d598c3e185c156838b0565160612f858115313526045809105d134f6385916e9a6f3d2c7af86811ed126164c28e0504b6354269ac5290a4e3012695c70b1a5534b62a18541218134aeb0f87309a47187c30b97409a3f1bfc1964d1d806a) (ReplayFast.packedGroup 6 0x357633990569a9f1afc36286010bfe0ef433991ef299a2792034c00723fe475445b950d2196143c09787150cf60c7c8e38227080e2fac15a86ef06020e748e591e500aa17ec2c884a302d205948fe8e19056a01a46ae8f9f1a9d386638a8055200a245415d82bd1f3e48526cfce891b3e38648998f08a42b3a447888da32266387a907c1391ca1481e10a8f9ea3ff475445b8fa9219619ec003831f238e089c35f8407056a1bbc1ce91152396015402d91ef0bf6164425181690a6a38148fe9118a25f0cac8975119a16242ec71f90c71b6e0e8488c51ef8ce658228eac67b000e432c18f8227080e2fac15a85ff23aa47968e596f326e9475618f867b000e089c86584070bfe3ea435f82b50ce658248e551cd9e223d3c0c18e1e9a133d7c6848fb0a3970e740a8916aa38f1bbc28f850923034e9c25150cb8dde432c39a86bf1f51432e77990caa1f71af4b7996bd1345432e33d8007260a4e9c18f50c380f60ef44f250578d7e1004b0489e5074a0ef494d85ba93f31d14337955113f13e9e3a2822d2eae10049d390e32b660c94b79866f0b120ef4aa889e49e9b04f47a64f9f827e4ff41a34f93a64e0b1278ac08b00ee02ecad981d113453b6605d89e49a8b01dc4da4115a5c2127436580b9a74e0c92005c5ff2de6024a003c2b50602045405c8d37000e002c3408eb30202046c3d5879b1f4d002e1808db91d7e040408d87ab0f36201c84840079a8a1a0408a800b000e0e3484b4d45801603bc0b4811501720ad469b8007029e0c0475f810102361eac3e4881d1a8a3b6486480e521aa3cdc7c98225140a42f41f18615131e42cc10483ff1e293e4e8488ebf0dde0c947fc86cb04b252546718f15933a450a76ccd450602045475f80b9056a34dc080811b0f5620743e4800b01de05a4003814f00ae3c5486a8f931db20894a8790f107fe42f430a90b29db3424475f832501023fe417b8259292a3b648a14f9387be0f8c1f48049133a42f48598225098e534c040957c9e2b04548644d458602045475f80b9056a34dc080811b0f5e20a400580ef02d2001c0a792e1093a1b2c192822514fe351486490d521a242f479b854502820fbcb854d45801605a49708483090e518a62bc65718d129fe02d83f5012502e6003800b029e04540b2816301721a0410b8eb31b62421c06e825d22aa3ca44c7905507be0f9c2e58097216a4e64719805b1fe203a4112809281730c046dc8ebf01ba432486a9091083a097405c87990f52257408d8a7f1e6d002e0058c5702d534260bb8f2898af045489282b5001634dc0038c570d023acc6988d2f042e038437796d5239a05ec794885d218d315e89282b51a6e350c377817702f6351479b885d21ad002e08a91251a123c5462b86811d6604f46d8821701c20c040ba908709260974854800b07da3ad262bc3011b723afc892813d023a1eac3cd80e118ae432422d8f9f21213c5608a91251a120c040b38c571e2a1a0475990c51f2614f485a90c729963ca40be84431c653c56864854921a9315e8928f150d02315c7594f15a24a3bbe62b8ebe9d8f05f47634dcb9d0a35e688e83249ad709645ae4d09822a0c047778dcb224a342434082171d6643041f98d6a9a1344946dc8ebf1af2315c3d58e730f36097468493369ad704f408e87ab007e03844c791af1e2a35ac12e800a9f3f097405c4dcb9dde372a7cbd27b02d52056377937b102a0432777c115000e0ad437783011dde449469b90571f3e3e5a82bc0e10d02085c75990c1007e04f49fc83f30f4e328cba484cd2286523c15390969f3f449475f8d4318ae05ec6b48d4510b93e5e0bb8f369ddf04541808167013e4b849e6849d090a121c2418e3529a63bbc34091251d6642d47c9c03f042e038409e973c9ddf04541808ebf224a315c77785490a96432a777d0c30a8e42fa71ac059230137f608e895d02823cb26d7cd6d1ae236ba6bcc11d12ba05047954d7581fe04a26b8c3e7131d0ea61d484a2876b3e7c6fe4115800e1bbc33d83b50a3e04548fe86bd060a317e33a838d0ee104561da851f0cf6001c180811502d635c4201849308f203440768d7524f6317c71a8d79042e3b747778fa49c6b00fc09e8df7023a085c3d584cd235e0fb48418dad1e4a471c7174d7588aa0c04291842f299635d47318f9f1af2085c6fec98f1db935d66ba803f027a04743d58df7042e13348d7881907da428a6bad1ef02fa39426b8c115076a147c33d83011ae237f476a93051fbe03440768e350492398c6ba933e9dab1af444b83049c6b038476a803f027a04743d58e35042e13348d783f31b66422479691c71c6d38d671a8c569dab44f46e44dfd822a372e0b5927b000d35c608a867b060210dc2178d711b9609247318d7921f635d26bccedb1f2e37f46bc80d7238d37de79b817d1c81372e0708ec1007e04f408e87ab0f36372c6dc90911c820974ba64dcb842e133440c91af07e642da6b8cd7102d535d610b8d751bee372c1f9898e9aeb085c026905707e635d47c98ed5238f0974899c09720a938d68c391331c69461e0c0817d1e6546064f28039035a0c9289ec18102fa393a899c5411c79415e7a6811d0f5646bc65880d71a8d3d360a081351da937167a68dc49c9b04dc0a28e4c9e9b05f47254eab87e60f9c7554d718212415a08ac3b50a3e19ec3b486ef0602)))) (q (q (ReplayFast.packedGroup 6 0x1d026b3c45b015d35763d28d458f424e22010c3ed004102ee21d877a80d3001c33d8069017620c46a292e11ace1b2c241817502e60c947d49753034207341c88d831d3a35726a2c0bb03a601a441880070dde35140cc81a1033a35cc0eb86cb0d7a120c7d48c5f0a6a38148284d73833a06640e988310dde0e446b98beb1f5254340b986cb19c636bea6f81609a8b02ec034883102ea02fc0e98d45039a35cc3778daf1b06338c0648153073936be05d8069106205d405f81d31ae605bc00381d10739074e0e98349063d360e02a8e01134535ce1388d449acf02f4970849d090a121c71a83c100fa39826a2c6ef064a0c7c365815303af128c671955b012502ee05d81d701d23804067930103320154377937f02e635140498ce3090e05826a2c3492a1a05821a1c32b06851e7e3cf90c907ce42d23cfc3f107c642f20ebc0bb0cf606840eb8e9d033a359a0ebc0bb03ae001c33d8d731b5e4b8424193931b0635143cf4daf82e6001ca558d831a8a3a0a6c1c0071b3135ce0ce81a10dde0e446a38fa905d21afc365911325c2338c3ad89ac8f3f355473e8e7b1cfe37041f78545083a1e7ca934d5d9d0635146cc4d5581a6037c7084d459a8a1e643d493af1e05353e9d7811d02823bf26a3c22304520c7a6a2ce13208e549c8264d259b62355c6dc80d91b5d075e05d819901de075c6928007224134963778fa90d96338c68dd4df0181075e3778091033e0d24365831f0946075cac248f191e2346c06f80d91a8d346e6b980d31be923c606d80e301aa355205dc8f1017500661f3801898733d0c6ff81831db923c604489b4817702ec0ba48e79c6605f479444b3828604dc72341d1a4f6032a064c05501ce024a05dd37f0176239c0b7809f03a2001c47880cb02de027c47380bb00d20744478834b069a0c0433d8fd701e20e2c1428a05187203242598f9c9913035471944b3a13a152484b40c9899a305c63a803f09663b746ff8fbf1f623eac09a85d30baa170c06c80c898eb3b047314c399a8a25ea4cccf7d1bda38424b5c5c3187123c61a5834d02de19ec8b793532996120c8f3844a91cf05bc05d80072d66141c28593531a8a024c07880e7019512ce09e811d0f4e1ef40cb80e3212d0746377831f1f521b2c17b84a303ba0ef470c89b4833f0d247d440bba5c21b2c24e817502de0c9404f8d450176022c4da40bb890a268c0e883c080d319ec03480bb033e05d4259872f080e143c98d831f044e17ec0ce8d2b13221bb63389402896712cc970419f8dde02fc0cf872f080e143c98d831f1f52089c3658093094600aca18419fa5c21274365848527660c9205dc0bb00d104560cd819f012502ee377834d0bf20c7c36582f709461644b6740698cf602ec08a80692776237437688470d7e23c240fc4070a290f667c08e831fa204f408e87ab0f92207482194a50eea400c2d690448177239c05d80070cf60d2c08a840707b21b2c2438483064a04bc28a81a12daa05d47eb8f152502032a1ecc11511ba4eec1a5822d0dde128c9d383d90342067440f43d9864a28041ec48e78cf601a2361c549208d162631c86d12e7d032e7098f8102fa3c0a05dc67b022a101c377874b0c0217fc03481530176128c3658483064a14542c581d10342430a05dc115080e1d2c2ff86730c021bbc64493a70b120c946a786c520ae55440b940698dde3ea418f86cb2301001e034834d000d02e66bd8e6320aa3b72003c00700d202e424180bb080e054c28a81a1017202ec247867b000e01a49dd92c9091a1b2c19281751e2a26d205dc0b90d7a01a4065830518be02e406583050cf6001c05d85f70d960c942c5806924de01f40e889a30cea1b0a05dc0b900d2001c15a867b060a19bc35e86cb064a5af405d90fa8d871b1c36194cd2c7502ee3658325060a1dbc35e834b2226564ca758443085e02ec07d40cb800e19ec08a40b9800e01a411686ef0cf6032c0a780b90d7e0c6c0d0819d1322207c47393bb11ba124c4cc8dfb0b39239e03480b9019619ec003814f045a067435f930521c623c48d8481f845a1bbc97084a319c64eec46e83bd271a46c4005875a8173032c03480070dde19ec05c851f02d247f419293a70942101c9dd88dd279215fc9a58d1b18ea3444698825d103d032e0038069045a0ad433d80cb11ce101c9dd88dd02a625ac17b831b07b2147cb18851487b31bbc2518175077a0f624b5c8e700d2001c05c851f0926349205cc67b000e1bbc05c84a291cf032c0038069056a19ec98293a7064a0bd420095b3077a08b487193a707320d2c1ec816b1f4e0e221ecc6bf07b201dc76c43d9880246c4a6f96092abe0302065c00700d208b415a86ef0cf635742718407277623740a986731de6145c28f84930a2a4b2438888e70126349417c82f706361674889861d07b202ec06583871ab203eca82845512d6148c54b8d8315450f6617b82f913ca0f641d54d2582a6101c28a867b277615fc46e83012696346c64c8ccb027a04743d5881d0eea0f6c6924ef3800e01a41168d5d080e5a2433d93bb0dde128c2c48ef31a9e05d26aec00700d208b433d93052eae100487195b30ce6162486586c51aba353cb1d50cba60a3bce003867b017101a67798068a1871b1c35e86c30ce647bc4d194cd2aa205b2784c32b295d386603b89e49abb35742fb90c321c5) (q (ReplayFast.packedGroup 6 0xa8cb4c93410b261022151c2a10eda0e22141c283200238047d681f88507396409f8f8883f300fca1e41d18d8a03c4138936d05d2164c63482a1072d018610c91f48043396465a400180d2147c00386ef0cf61234010800123b2100c8fe847902d603b40e8867b00d2147c000840308f201dc0448021239500060108007208e000402a802100d2124c003830100c207e41a4834b050606740b28093080e37ea141c1f906960d341a4806100020084034851f000e1bbc33d816b014a0a0c20388dd2d12207c190871102c233d4088428380c200840348493000e0c046d641f980d20084000806117d654340fc81650926001c6e041f9a54e05aa030c001004201a4249848d000e0c0433d816902ce4dfc07392c903a601841a593bb140a3a0c69b8f812086411408080e3027a02bc22d93fa80c3027402a971f1f520c7c4f2827704de1b1402a89ea800300840039047004201a4249848d0a3e001c180867b00c20d241a6834b0002101c9dd88dd2d12207c2bf871109665824049819d19ea0c741ec4001804201a42498007060207e46cc8dad1d06059400041f9804201a4003816902ce360a030c1f900d20594003802100c2124c6e041f980420e72030c16907390086034851f0cf6525c010838b212e351c03080eb00420e44034848d06963584141816b09f6101c502834d0a3e07e494086ef26020a8c14d95870e2602b48ac428380aa4dfc04e82710dda0c920fcc02100c203ac1c881f9291e04620fccd4700420e2c8e78dcb069601846b0840707be03ac502839100d2124c18082cd2602444c9bf86bf02d64a9c70c803301fa4e042bf81f905063a8c01f80af027a046c22d87ab0f4e20741db90b32e92406a141ce631f7e3de410683b483f3104c06f8d7a80c300841a5834d1a8e01a428f867b00c2101c46e881f0e2207e4141917889671bbc30b8623063a16720fcd1ef137101866a380610506351c6e5805900420d2c03484930dde0b3416a89b9140a439c0fc86bf2702234c87f40b9a226473c35f8d7880c300841c8806102d60e2c1a5834d00d2124c246851f096602e415884bf22de532c22544bf8b7212fc48145b98b72130422545b99dc25d6c18e8fef1e46420480c8ea32baa284a20bc96b182d02e64788d47060219ec5028e1905d2094496480b9082e0c943f1879f13f2240c2dc85348fc70c048e787e30e1e14541ef89f9899a37dc6e285cd027a3ad469247e38e8a0c743108770882f0c6c8388417089912ce010839100c205ac03484930dde0b349808d5921fe12cc9c08787805e1dce01981608967351c010839100c205ac16a930106961bbc35f84b28ddb279420688648967281405bc0ad2ae50186010834b1a8e03c45028061016e0a0e0fd942704930bdc19240b7859a3884051957280c300841a58d4701e20e2c03481670722147c33d806105d209c404080a1009213ec09740a1999a3532030c0f1059a388468d80a109f60acc33b8e050a6a427a010cd4700d2124c246851f060219ecb8f8fa90d8a1afc010805500c205a41c791c3121626b427d80b7012b381429a8095218d02de88987730ee2185c42b40959c0a14d46d5907d21ae3cd475e80df027e0864141406181d60c7cb8f8d47072e0a7c4ff8e7f05d202f40b540219a8e01a4249867b004206640ce838f140a0184203890b1a5602dc17492c90dda17ea030c0950042470c1c7806902ca05a40ce8fa905ee0c7c6a38493060219ec8a2806105d209446d48ea10492367c09f811d0f561e6c66880b5012e379a124c0d31c49025601081991a8e0674502838f00d205a4249851f0dde19ec04a8407121602dc17492c90c021f8c27e8e451c0a446205bcc6f2ae5025601081991a8e067450291c3071e01a40b281691f520bdc18f84930cf6451403082e904a240141808095007e1e7c623409581be36aa030c2cd0f0e4c92010cfa905ee1afc362806917d60c7ca86971f1a8e124c18083971d3a05ac0108061080e0c7c6a3867b02c20e240188025012a0e2418f86ef132a26c4023858b0cea4d0204ac6010bfe162c4fc4061863e5c7c37782cd0542391c0234021a41223c4b4a8301049201846b184b32d2a3acc7488ebf1d5239e4105802080c348244788e11023a02bc3d5879b02c2025403080b708b6239a124c8f10492398c708811d0f4e39ea74ec3972d2a19ec0b3827126da03c417482a1241231a42c58c39200a322401f8e11023a02bc3d388e71bee45fc23097489913038c6444e7f80aa279407586c505d209cc13589eb93d610f41d54e7d84163e7a73dcfa1200238043c54e478b164d0270cc057029a4d4c27d80929c2304fc09e81351d9938067ba8f8c99e733d467986cc9bf73a0c6cc80019a6e040408d87ab0f36207400090469b8340f4823903720863a0c6cc8f4b12b6037c20d8b9e988f133490a813f023a1eac3cd91af043237022e6c5d50b9a17146234ded9b625d347194dc19b72526c8594d679cc63dc47bc8f9914263b723a0d49b016a025c71740b99bfe35ec04b80b880c304f408e87a708261d046d18db91ace01842e48f9e9ac301546b04dad9d063e0409e811d0f5620743cd8d990003414c82183f108360004a7f4d839a6e475c7c04d73807e0fc44c797491dd1359e09e811d0f5620746d68db107d2359c1db47419b4636c46d68db90432) (ReplayFast.packedGroup 6 0x16ba6fdc1cd007137860a983569bb70c7cba396989b9b02449eb4dc59136333a6d7c22b1ac1335633a8cd49b5b34ccbad4da9828645026cfc02f03bd364630c862b0501360e13682750c6535e630c862b04fd35ce30e92ec9ad3185cb234d5b9346356a5f6c5c90b862fb26afd3e10cee59aa369c6370da6511ca2645aba2ea16ac0da86cc9ab71bacb6180389ab3538c6d74c4d8dd64fd2562c9a708990b0e1618b70891f123c56242c3989a353c6aa82c301ca35625b8cb2f08b62d0a562cb7f08b654da247c48f158a4cf45b84ac588b62e2a247cac508b62b2a13bc2772a4509be247826f078135667e7903b061640d2161c2c31cde263c7724b5b8cf60ebc2e48b5a9aab31242e18375176d353e60b845b17ee0dd45d14c4da07a1a046264d4d955a0dd453d4aa986e60dd45544d2d8072268c1d54d258a322f8266ad40d2841330ea55816e98a331446618e95061e3f82628ccc3061a0c2c7344c4d85863fa2039c073299d31266268c511891328e09e8ca2999b1b64b6b4cc39fb23a241889058996b101c8d54caf807e010c01e8d5e993b101c3009561011a23c2009c41f0025317608892a6988f00fc020803d1ab527e671e817f1bb527ae4f5817702f63cca4f5cec902fe3d922e6c44b07f217324cfccc318ba2a624ccc6eb0aee05d49ea86eb0aee05ac4b5c11105f1240e249817491e30fe491848e182a6145440ac09106ad1f8ea4780a08ee703c4376802f017a560c6a48e8f0762166a376ce2120164b1a371c6b719a9093e3b9824e8d8b121cb1e45d58226267a137c57b2471072e13b826f0396269c3194069809e01a22e6c675089e112c20683dc8b73038c1f8920a8967010c07184b2816f013c05b459381c255621d8c22b0015004e1d885930025166602685988027010c3c78799083e5374009928e8b33025c01e878f02361e6415d80b48b271e649f944bfaaa200e2259c3e924150f66108830f1f3d0ee610a83b7861a3e7a17ccd9102c1046e6a28598816f014c0288ef080d301440268dcc8043016410e8092801b0c341878ee2800f19ec18086ef000e01a40008021016e00341ec84b3060a4c141db816901d205248e183b926c604b41a488e101fa0be4a718a7f1d06414c6cc904b19ea411c08d934b077e411401f85cd01be050464e44b3801a00043a284b3029204c4096870f102912ce00080b70cf61bbc03483d90042001c1dbc30120963a0c8238f8101c60202006c0b700420004034851f000e1bbc180867b07b20edc0b48165001a0c1498284b320963a0c78190471b323d2c1f78d4f01be02644c787ab20aa08143cd8251070e32bc758845b20a6175460b44b38e2a412c7418f03208e0fbc07f8e9b2a164114256844320a1003601080071d0619ec3778069000202dc1ec80070042411c003800100d219ec37780b707b20edc890800700d2008433d86ef000202dc1ec83b702d20ee42598fa9072a0c7c3658385260a509c9d3800c8967037c6cc43d98a3e03b47ef84371daa12821dbc0b700420004003904b1f023a0c781904707de152c07f912b095a12bc828811988864112006c0211ff6000400383011a9e1e9c00683ef0282263c6b98f00801b00840008069000e40bc0069048816f01a428f86ef0cf602dc1db8149023252148fe4119816e0edc0a4806902ca05a40108001000e0c040ce91c3025a0d2401980fd05f24deca7183bf1d0636649c0811b1aaa09443d5879b02310ee62fc86bf0dc50bde17b8f48876f01a405b81650042001c1dace131e96060c78142f783063bea08cccd1016a025c6f040b7804201a428f86ef0cf602dc08c839d24f605ac8ec8483272504660108007019502e67c081771e0502de0108001000e0c044cc904b1f02411c74180818a9602ba010c0010cf60084114834b072202dc124808101d63584174811900aa02747308271260a02e4192408180420e2c00080690dde020425086bd25e60c12040c02107220e2c1a5808102d645541514249a84e0924b5342a39c5a3e740be8f22812b34b46b4408180d2124405b802107160e441a582290002147c180867b02ce03c47eb8a7f04a209c419280810d7e0bdc0fd92f3012902e61dc89e4812b04b426e85351c0a02547de40b780420e441a58229000201a428f867b059a4c0405c93051dda02dc02a937f1ac205ac1dc83bf014a27943b9938081731af48898304816f0b54010838b06960d34114800100d2147c33d80b70d7e1af41929305274e29fc05c844b0cf2113429a8631268a0a8a05cc021069608a416a8001016e1af49828a7f071602e433b82b30c6255ca05bc02107220ed40b582d526020d2c114800100d21bbc8898305260a29fc05b43b585aa0b34010834b0452000468d8e21005e0ed435f86bd27020efc98243b5859a01a471080a3004208a41a582d50002444c182930514fe55ca151cdcb0565025672b8ec11bfa1eac3e4936f22fd008600080690a3e1bbc180867b004205a407a8d471f520c7c35f86cb260a47f40cc838f238629fc39a84dd274e4bcc04a4283827e050483c41d181be034c719402197d60004034851f0dde0c0433d971f1a8e3ea4a86831f0d8a1afc36582f7260a3bb40e8816b254e23c439a93a70506358c731803d0042133475f8eb700c23a42141d695072e0c7c3778301050602bc69680ad1ad2))) (q (ReplayFast.packedGroup 6 0x19ec24780750176101c161809f0e8a002c71089c904da55fc8e7866f0e1a3edc37580ad0dda0d949db400b8cf601d462c848f0176101c74a82c3013e002c06080890626473c38682fe801701d405d84071d2a123c161867b017e027c088850b29d2002a088cc590e8a3a6c64e93d90dd6194c3868111283a356a05dc48f0586059c05d42ff8e8a0e0c1ce963d1bc21bbc08840bb8a620b0c24780750562058c70c867b1d12532c3a282ff01761decafb85af0e510bfe33d80751d12176c3b68745091e0b0c04f8e9b056238643b5848d129a094400081630eb23734a658383070a1e1c47582031bc2077c6b3867f11ce0bfc20c8be8929b0ffc08383a70899123662c86eb022212322edc2c3091e532c0b182a2891b31340e78d5a85f337dc7df42c38a621d6403a82b10bb619ec744848f0e8a25343b58385250236b417c82c3091a125436642c3858605d24ccc6eb0ca64d02161c94d0eda01d40008dcd0bb619ec744848f2996054474a838f103e23c41ef929f07fe0e141c68db928e208047fd844d11a635cc92f81e303a20b0c64f494d80ea00046e6894d1bc20e5a4a6c075091e3a540b283ff17e9176e2ed80751b9a25340008de0929b123c03a867b1d1228940a88165070638f203ac53100e91e7e3cf8c8924151ca67238df701961a0447345db8aae15740ba40758cf601d420191290bb51c8e06a80db1aad176e33d848f0e0e01d4370872908064bcc3b683830bb64454aa686dd0e8a0be43918c5902224d040b0894d0cad25ae1958f26929b009439785f12395222628c8af28e471234391894d18c51ca62ed86e1091e01d421b870702ae148c3a2867b0e661b741a6835325ea1db41c6838b070605d44cc84930cae078c9a0899f190605f463245db80ea100c247867b0bb64f4c39786e10e0e1d141ca876d070609e46bc822702224d040b080010ca6367a2edc6e10e0e123c3a28733069a0d4c979838d07160e0c444827902225384366848d0d890bfe717817d1e4901d624785db0a1e058c62e87290e5e101c38387450cf625ac0b38383073a03c4115807500021b14b7982fe92d7058c397839685f3043c17c45dba5ea0e0c6ea876d18ba1c1c24787450cf6000428787290e5e101c2ed8175091a0e748bb970912d64ee22edc7290aee176c08892a71b810be600082f89bab143c62e84071baa5bcc2f3916a9bab44543838c5d0e52123c3a292f502ca31643b6947128c23706302934127da234a62ec7070dc21ccc62e848f013e1d1497a838307165c3c7874c5d8dc23704383873306a6123c3a292f30cea0e0c1c58dd52e1e317407d4dd58e6602b40a98a05089a27fc953970f0221239e4738fb09b834bd46aac7070dc20e343994d4f9f1e3b741958f7898f31a048544c77836607ea62fc135027e3c425fbcc7718f12dc609b81431e212aa679b8f030d023ca2516c681214126ee19590648ee737d43b981791d8d1dce6f381771ba917567aa8e2503063c6a247c7450cf61d6400089bb0aae12542498c5f1d120ac46e68e9b26ba19d4974848f02d637841ce83971d920e1413680bd04ea523c3b985d50c66327421d80bb145a19fa247c0011376317c2ab8dcd25d24d7433d8e8909261d640a881691d2a207c1ab929f091e0e3c33f9081212e2dc46a785c31aaa2edc0828aa8945b234c92f8ec1145a3b4a33fd0c921223afc83f830d16e1123e1ca8dc11b720e1406e820117ee450c5b886810cfe46f42474c5f98be05ac88a948f25d230e262fc50f0a1a1c1c38a89bb0926123424a855700021d643a2867b02d247f49ae9115033a391462f93630eda0e3c3998ed50be2089c13c8657044e08146e08e010152321c64b8f9f1a0538067608ed301ca38048024ed5a3ca0bfa700c205044e0e1c1db921497ef421c7948db11ebe3acc12e91c4876303c41d849bb937605ba516cb711aaa353a4ddc9bb1d2a0ffc516838f17eb333c9794be997d238045fb85c317e92fa660b85c317d138067008d24945b26ec2ae8151103e19ec744935d1d2a0ffc6e688f100021d649b18357072a0e1476a88d324be28b476083b51da62dc424786811a9e0cd483f49bb82de19ec88a886f033a26ec76a85091dea3b024ddd11513763b56a47817293771d1428685090e0e4bcc3b6850f071e4d74370800118be1ccc88a819d1376179c68e82270be219ec77a87591b5a05cc62b93bf089926ee00087590126262c4ed845b165e26ec3ea89089da7388c78c81831ea53b261c282e89d8338cc7af81831e5101d607880749d43391c69b81771a1202e43408f369d3b3a747ce4db99b3236e43408db09d3b4a547ae4e9b80fa01e428a4e7f9cfe3a0a14bc43f052d3a562ae93c89d13100c2ad8e858ed2145273fcebf0d023aca73dc1791c5939be862904d0d024352734c1791c6530e661c8e611bd205f47654e6182f205dc6ee4e5981d601d26faced31bea060c79e4c9f9e523acc3cf898e817302e47a542ff8126538c2fd802905fe327a72bc5e70125391e8928f809c7b37341588515140a0ffc37190e5255e18ba66ac6750e8a173405480cf0c3a00c4b7693ed19a927e68c389f89c33027c060491781ca04fc48b4e11a23a3a141914e018b862f720d2cfa9034a0c7a2eac6c90d8e17524f2c9e51f5137f676d8fbb030a3d0258fcb1f08b62c8a2d7c26d04ea) (q (ReplayFast.packedGroup 6 0x2547eb4e659cca3d0a04ac0951e653f5e04a8fb49f9f089c2464987842a261a7e3c5ed0bd6024a0d7c1af2e193ee67dc8f669f7710b4349868d2a793a9e7b3908f1b6e414475e90bb21ae201c01e80dd0282014c1f282171d4d3ee68288db71d7a423c7ac907c9f6f09743cb88069eb3256c9ad88069c5338a47ac81831e3d3eb624e83fd25b53e6e6b494f11e813df62008d2a9aa7037406b8d529c9704ec0a08e4a9ecb0a7c1c4472b85ae55a2392c72b0e4a1b3279cc61f0c4e1a6a799cfbd0a7e3ec2769d00b04e200bcac14dc78d1a3df23bfc0f11b0631a23aad13d1b8d0d761ae877f0eaa3b4c8c6435d86ba05ba742c241271537ee1bc8aa6995b38a478f817d1f350e9e1d38e8486bf1d1c1c082cd255e0e4c13c8d731ad23f0c438435d86ba0d7c0ba8535232e4abca47815d1c32021c097872886bf05d41ae80bf232e4abc940918f0a6a1ca21aec16f06ba1bbc79c435d9eca0d7429a8e05154a422c6568bb302ae0d7c60c435d9bf638140ab85351eca3ccc7d6908b182a32b45d9835d16853eb65d98b4306ea3062799c7870c0a0b8479c86b50dd63cccaaf81df01224b6a68cc6431a313e9e00287c08b3b194c2ce4b57880a44a2552cb57154a0de49094b5796ae2c8c1bb8a5a954b2a941b98bc49f4309c45f44f9f828604dc7854f8da19a3cc425790b89efb1a4c1708ed48c07180c5504f758696024a24dc6bd09353d9629a83509e830b84327886d04fe4f4411f81de9e7b0b841ce4f398d8a127a742c1071d093cce32786051dca1272797d69f136929e653c8379164d335666a940280c3051c0304f1b81e6386278ad12902e93c3e6a493d29e03079497c4efd848e0e048e84efb87fa0fdc1d54ef388e611b43ec97290e713bc6368934c855b187c1564ee5a862480c34d4ed9820e45ea769c485093a4b8c4da435d85de0d72764ced32df90d467648ed8869f0d441a74ee38bea1cc276dc23f00713b667dc90cd0a82434a769d6f91f6a15147d84ec99d923b4a76ac0f318d13b4e7de8547219d37ee970816f0d96121c2428175064a027c6fd4ec98a7214f47da4c45988a2f12763c64f2309189630e86250d391f463e88ab09c7b1bcc4484bc19742006c5be4b99987e2f0400d8b98988b38f46224ec3842e083c1048fc6996b32d46a94eb19b920a2473c4ea18cd2576a74dcf271e6e168477c4e99a176435c2d09026897f1e1c3028109097d22264448ade9bc73b0c6f1817d1e713a5620384030d353a266ee82891df13a1633584529b2b038406d8d949cd730ccb508c369cb3101c201869e9a43000c1f683e11a41393637986d524e60cd497e4e3d80362e6a459c80f116538e602a805b0895389685c94152049383e5dc8aef02b62e421a7c34f0125190e17982ef162d070632181c0942b5cd450a4e0180aa39626fec3d5007137e615082990b7537de27d84ff29bd37d6b7f8df51f6214f48634df58a7615247de4ce79bf2339c797817d1c7137c67168f2303063d7217bc2f71c1d379e00d8aca9baf269caff499f997a05dc6554729933e1ca48fd4dd581be401a4c0c65d130137466e88df09b8b46749744dc1827e437a16cc66d05b12fc631e8bf09b5b0f8430a4973841225ca6cfcdad2ea135d609a8d749b1704f4726467f844e3ac22f8c5f10cfd12262068488919b01444664c6181ca31826c2ce3b1f7205e47b14d679ef23be40be8e0a99cf05fc0c08dd6945b28b484b435d9b0a0d72316c6230c5a114a672c6df0be21cca66ac227036d327e75e8c9f20f931e68598c79208532d61448d8a993f0c3c7fb4b9f81be2e7a64ed0c7278e4142648caa705762bf2632d4db074a333a5f6c3f10bad01d65f6807498bb458c8b282c0989b57f420e841f20cd0aae30b861f05552fd654082bb15bd2fce0ea8c4c97df0d941c44be984461232512ce991d1a0c2c735467f83aa32422e6d4170d0d12360d281e2881f103c056c0ad02ee05ec79a440f9e863b740c28fbc80eb2fcc5f74031869a0e72000d2e900622894000876f0cf622a42e640318002225c35e86bb0d5e19d403a8a25091a03c4018876f0e8a19ec207856d1e2e19fc04f8e19201609d413693f50c6610346df467f806205ba207c8970d761dbc33f9255081d1ca60c0817f1bb912360188a250cf601d4394848d00021dbc33d888302ce4dfc750849317e9220e0b38c388e5300045128c650cf601d4394867f0002225c35e86af0cea4cb42018a2500622fa43b788830182327464f839d0706054c3028c5d1ab1327e65a93bf1b8a114a64ec001006202ea394c001144a01d4018876f0cf615b49ec8c650e51173624685cd18cb4954a474c5d9b7e08946264bf5996a17dc24a92c68b3b073c2ce4be9856203cc2b640318002495403a876f00612896000876f00ea49540188a250cf612340ba4a2580021dbc03a92550062225c35d867b081e27e628f856c881f0ac466a40318cea53942e680e9019e00c4207941093d727e499f499f9dba3ef40c48dfe92d70a94054494d93d637f233fc4031d09176e06e80df208d16be83f848f8d0241d2246c4030ac23a1217fc21104163f22161c96b2039044609e81431d2102ee6728ce7015b3b2c0bf8f6680eb0004454400bad9a3e62000c0750586123c00585311b9a523c0738e1902c600046f0885a8017123c161816718b2) (ReplayFast.packedGroup 6 0x2f544ee97472e3e251a089c6c70d92044c62a8bf698cf342c6638d0119ae325465c8067191608447f44bd5875e0e2c68a4b5f9a8615ec00183ad0d9215dc2bc953f064a340c5af49478af6188430c894693bb15ecb978c8c936733e466c495981f2100c4ee46c182a6007235dd72d2e510ebe646851f0af61aec31086c70d921b0430c86b3075e05940b489591bde26cc21b869c956304fc7f449598c5618640b4827f0af615dc2bc85f719c2231e36485770afa231c0f043af873a256430c86210d3232346998d210a3e32841d78cc11af202fc0b38ef5292231fc66e8cba875f1864315827b19b218643108699075e5c3c2019128875f15ec61686c9064a15dc2bc8c251a060ebc6a14959991a15ec2bb8579080e53541ce49478d2e2ac2463ccc11f511cee4ed89f50a3226aa2bdcc590e7633cc28b862b0d9215dc30c86b321d205940b4836f131615ec7d4874f19f2321c4a3892d12b2231c50dc2f30dae24de1bb8bd48af71cec0b4857b191a5c041c8861919e601ec31585770afa09fc0ee8cd88af7186435990e9191a18ac364873b02ca0dbc50d8cf3131605a400183ad0af63ea4ba38cf9190e24dc4ac88c706ee319a679cc590e76323435d86b31436242c2bd873294371cec0b48a1b0afa18ac30c827f0aee1b247d481e119e5286e315861904fe1cbc6608cd88e77286c35d86b30e761ccc63e8b61191a143c50d86bb0d661cec3998c8d080e26a4b844a1580060eb42bb85792a7e2852687cd9119b11cee50d857b991a054c00183ad0d76188431486c70af215ec359873b294614349f68e0108a60e2c7224cd9800615dc6878d4318e6160466c4d039a1e325c1888cd89437186464686211a06100c50d86991b3e3c546cf8c8d0d761acc50d873302a6186468186290c5614042ad816f02ea3c6c13d9041044a00726cfca1b191a1aec35987331a06100c30c86210d3218ac2b091291b3d340e50d86bb0d661ccc30c862b1a06367e13f8cc119c1340e6468a1b0d761acc3998d03069a51ea681c6190c5609ec9bf8d9e9437286c6464c8b827a050c6454cf38e2a1aec36386c90d6633cc64b8d03190e481a670c62b0c3209f400183ad0aee460265dccc9192e328c65d404d809a45cc6704cc589a204c2660c003075a18642be8225264931fe0338cc501ca3302026c053009a31fa8c6c2272e09289e33c8a26a30f01f403b8478a30b1b443304a03982e280c2e08a08a30354fcb8a8a989bdf188430c8dee8b63188430c85b10d3145ee03e807b2d1116c6b96869c848b16c412251759b563fbc12d903ea2db50e485f516ba1b2214a228d597279611428b2c12d1871457621f866b086e54f434e5159a12e152c84d46918d161a428a2cd0907de58928a0c13902863b7286fc66921bd44ce325970ca2630b9c313861f13523f1c34b83fd2c8937be2618deea24b268c24f4fe19fc244c27c8c0f505d13b366b482791ae645740ef4acd959a2b1c2738aca9bdf3a548b64de38cd618cc215869c9b9f378c6e78def03063b326e7c17902ee373a732ce651ec126ee80c89bb1e453d4684690890a8a421a40ac08f10293c4e7c88f1302ee3d4263bc22118ed42fe34f93e50d3913fe27f8154a15708541078fd29bbf0f6c6ef50a79a7a020c1d183fb0091429637994370e3d428e1068818a003317c9074ffd842208647fc4ea9807e010c7544ab19562321c5b24fc18e463f646bd4f7389060fdc1fe84d70d5e3c127b6ca9f05762bc24b9c209051225cc0f887cf8f9e1f9a146c665051925264a4903e9ed7187c9144f5787ca0fac85141fd8b5a07f2092c5bd02493d3620d91de9c87083c10a82091f8104ee6c5813a89b73dac7b982071ed9131635786b509b512f626284bc82773d34800813b1c8514167fe8505217e0fb485243139eae16b41894ffd87de3ff2810c13f028639727fec3e907e242aa7eac5e52bd1395e72b90490412408272bc20d042e3ff2282c3eb07e6429a281c5050a06024a2f2c5e51cad3a1e60b8b591632006c5914e679faa399c1858e86a0b721c41b74e979d2e416a32ad49d0ca9446611381da95ff170c2e48afe9fc70fbc2d448cd81ae233274bce97061e3f8a32ac2410caa35a46b98632a227520461650ff87ee552a689c5251a26478a638c4e718e143ee2e182388fef1bcc36887f692030f8c4804a3f8c9628fa873cc0f066a2e1a1eec03707b9313e37e8c4ea1bf192c34e50cb8da259d2627c6ff189d099e31e82bb0466099a369c5c90da5312e6248c4aa18719c41e985e52c19179e38485e703ea53420fbc1f70bce57a2859c6d10e35313e3798b8496db2c6c00d8b6c901b024c4d4880c9093212462750a9ac020ca42d149cd9f6627344a0508b90921a0a838c6712bd1419e35f8734895b422478c84ad211d416633682d729e1415eb8985fb1322101422546778cee01fa168c66d05a2576a7c9c2151f25046e026811aa0831884b6d8452a0771bbc7d490358d7e1cca817c9a71a5906aeb7781aa9877452c90095a0882f305c20b8c3a945b28b481f43a9a7da226c1d45025a4fe34ac8f4501badce5a52803c097288940066c58f4d1cb93fa601f92cb12b53f86105821520053f6639180d31bfd3f5e10a80d720813d5e1fd94b31a55093e11281da815702ac1274f3397d618144f24e279eae3c740c18e26812b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe44ff91ed244a2b440008ad509ce5892198c1ed0b3e446c1c782b51366030c4ff8881112e16f42218f791d360a460bb8f4683d70e141c1838f00ae015402c96f303d62edc48289b312bd07ae1c5838507060e3c6eb81eb05221b744c1837506ee24b446593191e7a350c4bc4291ade607ac4ba805500ae01ec03e897f0522260c88885fd12e2170417c429192fe25d402a805700fa0ddc4658f3d12f227242e182f883d75bcc03e82b50b4a0a441ba8377118208dc0f58a2f12a623b479e8c2d1392229c4188a1c83d70cc417081ea8663016402a8057136623920f5c07700b2015402b807b00fa0ba44e481eb1366252a0f5c23700b220c40038a29143207b42e081eb1eee05e48ee429180ee01ec3ee82910662249a3eec07700f628cc198c6e70eae4d241744291846e0bcc38181ed0cc6367c3ef87dd240243bc1988a2100b2015414845a585e65bcc02c80550dba169451989270e0607b433182371b3e1f7c3ee920121de0cc451082918522060c6f545a586ea0ddc2d288c191f2230479e8007124116961bb8707046e243438181ed0cc6367c3ef88630b4a16f48f4490dade6243447293191e7a350c5144dd780ae0e3c02a800a990f265493f89a88f131e246434dc78de6488c23785bd0ade2a8627190b2860f2a84183837906ea29ca550cbbd15420dcc5a642638c8e2c0cad482629b3f49041ce4a0780ae281a6c8d2792c15360e08681328893114c77584489af319d4a304d43a3da000233bc1e5056a19da69fc6d10de6588a2b4c51f0ad1181eac48fa30c0d34ce38586e109061b32697c9f113521a72690c2370e0207b4b6c47f18b821fc268fcf6102f238da68ad42719bd2c261a68f3c960f0e441514b038c8e4982580ca9d00022a8a57fcaff18f62c1c2e48b0895ff2c0c57f8b009a1f001c522424384863b6a685c6d124f9341e0bc8e3e9a070e5c4ff839c997332e42074d01986214ac5ff4cf9a13e3e740bf8f2299e7193c5b046978c963f1c34b4ce983ca490c614463f8c8a18fc5ed42d185a22fdc21691d28c23191c30847d19d0a059c3e84ce18702466c95792d502ba057c6fe8e0299bb1be4b414cd9a2f22eda66bc70b137e25025b3d17916cd33262de85c32cb5331e73b91ba9983049c74d4cbfa3b60dba65dd62710f132e69408728996704248aa927921d532a6b1a8728994f0e2c872407f8cf201fa359c083116e08b4359400380064572344c0030d111a4600186909943000c6f144bd800612f24e6c00313991dfe001877e8e4b000c3924c9780063eea64ac0031b8d323e0018d82991b000c76a4c8b80063b1a25fc003097d321e001940692d7000c4b549998006266214bc003052d16ae00185aa84ef000c13b41cb8006072a62bc00318ad25960018964854b000c152429d80060a72634c00318d12176001885c90af000c42b489580062252641c0032d3131fe001954e98fb000c7ca4c7380064d02462c0031189319e001955098b3000c8cc4c55800654ea5fbc0032b5d25060018940887b000c21e4bd5800652ea18ec00306392da6001946e821b000c0864b6580064eda054c003015112ee00184ba96c3000c89b4633800618ca366c0030d992d7e04380ed02621ca2599c63906fd28ee00187470dc222dc69e814b1f2928c61a4834b13e128561a4834b1afd277611b92508ecf1d9c61649b383da359a1e5c3a10795251e351967492530ef40ee48f5ad6a30da467ce171c120cac6e948c78e3a28ec38f469b8c961a6a444c209041e3f12204c64f048210223e8c93505c2090482d839c8f3f1b6436b8b328ecf30c45c8801b17711d8e3689675113e20d439e865b0b8642a44b047558cba1d9c65946c9962e07b45a346c79c6a4cca35dc7551b791ad635b90668d67429c45b41ab8356112a339c995204918ae71c8dd68c530bb468f43ed81220fb2310d679125118662018f728b630ccc800457d81623f62089c139022515ee0a390208af305147cf41f78ce607da0d7c26b035d15de266879e84df0ffc13745638df228c2262c4c511e910263a38ca687db01ec64743af88120782132c6b504c90d0e4448ae884fb191c3b1411384160d0a033c6e11cd9017e108805e809b03747db400380063162021c419119d000e0018043191a158c2bd807d22f6016c02c86210c320134aa5869907225d1c50a40438086000a026cb610005010e02b8055199232a40be8c8280070134001804300ce0e44359406793ba01363158619008609fc02688c70c42186434c8b5e809b1b243158619008609fc2be85772d9e0c942bd85790bee16c413e404382d2000e089804d075e18a435986290006010c6648c971a8631cc033813d07da343c5b48cbf060209449d197492e6e33a2359d7471a1d18a62bd86210c5231f4ba58d0682270ebc0b381130d6603c4646937f1c4200b41728df72bc62fda359c9dd0aee15f49b68b5e82270ebc170851f0d661b1c02691d902250ebe026851f0c421b1c30c86b3075e1aec34c8b5f118e47646bc46bb8af615dc2bc86bb0bed09f6315861904fa321cb8a8a58875f188430c869d022715ec3e88d3f1a5e150c664404d875e251c026816907225d1c6c88c7d19b101365ea83af2e8e5c7c4a38c7d136631f4ba38c872e3e10bc690804d0af618840b3811318ce2d94a348e21005a52c46464947875e) (ReplayFast.packedGroup 6 0x2ac17983830e8a011a25ac0ab010a049c37c87590cea0ec417983830e8a12d4023c83b0ff633749958b4d1852001c3868047185d16ae0938cdc8b4b142c28389a8876302ac0f5838b070a1d14323837506ee16ac33a83b116922a74a86864d2666269c6ed43b1871e0e1405580850c8e0dd41bb867523da19bc15a8639050200040038b4b16722d0c1d8812709ce149c86d8b47219e3ed48c7870d0b4a347a2d5c38b07061d1433482e10b562962337cab91492001c1708aee8c8f47b41c2838f1f3216344ff8f5302ee3c640758f3f019d16367cc95cd0b1916ae7d486bf008d16367a9918f001515e61ba8377148906ee0038a62810b02ac1c58385056a02140dd857905c22b245c98a6b046e1b441bb8647267a2c0c1318b17113206e4883832305d648da2bccb9115921f540038b168923043490441bb83d60e2c0dd82911721021604296b91729011e17382e1071e1bbc023864b18e631a40b5408587162e4404282918e0e0a42042cb91071e0214140d1ed0a620a02042c08506631d645cd408597220e3c1c2838b010a18dc1988b91071e0e141c580850c762dfa042c085172a0cc68888b8c810b2e4c2bf8b910b92021447d88ff23da2b1c56680010dee42248688fb520f21b4cabf8143032a0c2c10891f6810b172415a865f0d0a21f441a808523da2e02055c38301562dca140c0010a5d08fe23785310ad902ae1c58383015608fc8f68bb90e0e0a02148d1ed05030004a32423f83d602ac1c581bb8e0e321a055c38b070a0e0c1c78745037619a4170823f176e1dbc38685a5050257dc2dd829108761a440558c391d1604ca148c70d0cd216ec3b785a509a21f72140d69523da00cc3b7870d0cd2169409987dc847f06ec170838b070a0e0c1c791ed047e47b42cf911b03760b841c5838507060e3c56981ed0cc63de48068335050208cc6cf87df10c61fb438c902325d2359c77c89ff05210a065388a53024e188477c423f95b629ec5d681ed0cc608cc6cf87df24024cac17582ed1f522ca20ddc33107160e141c1838f056a06ec88d8bb7047e1244140452f8a3e15aa248c703058607b456d8ad90da2170c31c865b22d21a1428b887d0ad620d455042c39ef2409c0bd81811e8e340c7054281856a0a048f682c315b22eac0f68527204d0b0e31c865b000202541a8845516be145c3438cb910f618843c1874d003e1b4459442819786305c56a8639076108fe8f6838306620e3c1c2838b0376446c1408d490a62272474781310a2a353c2bc823f13fe523c21b84431ac23424b129145082602dc102854b131a482a11fcbb7047e1242140c531071e0e0c1c2838b066206ec88d876b05020b7c5db874523da0b0c4ff80cf10ae110c0168653026617dc6a78e9b024e05dc56881ed1e8d0b0e5db849110de04c48c78133011e00d44e493b105862272248cd671a9e239c0f68adb15aa2b6456885490ec50b0e8bf96f10b4207b4836871915b50a0678b8437047e0a048f6876902610a062978830847f2edc21796b71ace0be42d082c283770e3c1c1838507161dbc337870d0b4a06ec3bd95f72d2a00cc8e4823e83770e3c1c1838507160cc4424870d0cde1dbc2d281bb1d1e5534140870d0cde1dbc3a485bb198a14c4478800b2d6e359c6a788e7154a0cac2a58f2c85035a54019812d047f1e1c61c41bb84560e14386866f0ede169416f81bb0ca6546cafd899111a506ee1c78383070a0e2c424870d0cde1dbc2d28745037608fc1898281092210ec64744918ede1244a8e91c889231dbc298800b2d6e359c473832b1dce0c2c46042818e8a10ec641423f871e0e14386866f0ede16941c195930b7600cc11f942705021244047812d110658f2248c385284e08fc1408745005e0e0c1c7957f0dda16342d584910d891bb637586ec837719bc3b787450376564c11f842b0c65212618f864d2bee1c3433785bb07f655fc11581d90b1628ac386866f0e8a1bbc639816a8c9b087468a43b19092598a198c38306621c345db870f0ed61bc4357838b070a0e3c1d882e105ce1d5c53e8bd115ba2ebc11981ed0cc6049c6cf87df24025a0c595862119710ec61c183310e1a2edc88d876b07160e141c783b110f244442fb888118f619345e44881929a340c4f54879856a2f4456e8bcf1366170c061888087630cc438786af07160e141c1838f023e463c0988e8f26920ec2198c759066119362e185bf17950cc6198838f07060e141c581eb0c9a047c1d891ed231d0ec656e8bcf0cbe2f4437c82b502de05ac28f8bc5076209c418f8ba51656102cb4187f310f10ec60788bcf15ba2f446a48e8f14fa0ec401087db1fcd193617082e70c9a2ef2418c51f0ee7463c0b7464d8cd21d143268c69097e05aa198c38507060e3c1988bb70ee62f44b5c876f0cde16946169435182e2e8c22d88e727a610141fb877a8ee70e3c1c1838507160cc45db81eb1062229ca1a876f0cde1694465808f07a63524a3b85b30dd21e1c4eb877291971dbc888957f253a57dc217821d2d2a509c3c38cdf0ee7373c3b9833511832c7c59348a7979e47b40008baf024e436ca1a8bc490630e3c1c1838506622edc3b7866f0b4a1f7661c82e10ede1d143c380ab2b26406cafb843b0d21169607580cf088600bca3b4331870a0e0c1c7859f06622b7456d911115ae1704b5c8ad90bee)) (q (ReplayFast.packedGroup 6 0x38c42588e3f095e38dc2538e0b00f2156c620871502261ffc3d3846592ba37221dac7b31ae909de25384af1c6e1cbc62041e3840a078c1048e1f0172101407c804907160a8a0f1c3e5041613342be8dff027a00f43c587c323e646bc3d595650f2207e4703800f0602089c05a82510cfe078c71781198afe1dd2081c3ef028e1e32065c66b227502e605c8f81019609dc1da8f031e9640fc1c6903702063a0c08c8d99291e40f4153830d20063f84bb241199d0602e47c080cb04ee3c0c7a5903f071a40dc081903d061a334c3d58119033211949ff411981723e040658277076a3c0c7a5903f071a40dc0c290510656400c1538437284e411c2ed8fd102324ef2232ce8301723e040658277076a3c0c7a5903f071a40dc81e8cd30f561e6c0748055040a3f84808821900ca024c153905304a252a42ee8fce84ef02e47c086c301723e040658f0304ee41440c48e131d0603fc81f838d206e51c41539003065604e47f0828502c6366408b87a50f5e1ec43ca88331aea07cc25384b10a4e167c822851b113610cc430427781723e040658f0304ee411441885ad209a20ec709805501d2058c21b8d99208e176c1f1841d1d0604d423293fb131e1514821820520960544a79483b9d0602e47c080cb1e06448481b81390b5a41344188277208a045c3d581630f3600fc05c8f8101963c0c09c8d99012e034c82a94dd0ec609441c390430cfe414a418c0b910623e0213bc0b91f0216b441882768b5b02e4544427781723e0413b904d0886384c74180b91f02032c7818135087e10bc82343dd861a545c66941fd87f607f42d683dc9063032c78180ff1d05032e0a491551d06032c09f88308197032c418d037071a40fa376d50b0b820f2a065ce831e96040437690470666032c1ef8403080a412c80a950b094e4d8a065cf4b10621e9441086ed208e03dc0a480570126032c821883b298e129c2638955208920ee06590430292015c376904701ee024c7a583331d06040482583eb26c6129ca859015044e34ac7e890031176544c1c340cb9076052402b86ed208e03dc049820506663a0c065903d2a960edc0969015006a3f1c1e044d789ae210637581069077052402b86ed208e03dc04994c7099233d4aca8b6490634e5474146eda07e3a0c0c88855206e40f4bae8f4b12b64d8c41884c320961ebc41484d1208a0f94253813f09e61514826805300ae05240968035005a27943d5879b033a05a46cc80df013202d47f494ff04a21bb4821483180ae40fc0a48e830322215481b903d2eba3d2c4ad87ad100a04b401a802d13ca4d8c186813f019641440c38e1301d2033c91a82a719c23f841a387151d0e14a45a747f98dde08944be86df06ad1f7e59c852b169d1f762418fac86771efc19d88408ec7086440c40cb8342032a361c1652099119620e84652c22045a21fd3972a4d09de0b18d9881973e0405cc1910fbe032c781817f20a210dc82381190ff21f7405c904d0d8609dc0cb8d990f821074b2a40b983221f7c05c843f02ce366221fc7df1e060644065817f20a23a0c07f903f086e411c08c87f9009e1d8c829843f0f951d8e741876303221f7c0658f0302fe414421b90470ff21f7407f93af0f4e1ef40cb85370a96412c0a9872f11e2124c82294f5208510fe109820d1fa2481480142778fbe3c0c0bf90510322032c81f80b919ea039ca46948f087e0a9c8018831040e3f4413b8e1890631f7c781819101963a0c07f817f20a210dc82381190ff2013c3e54763907620c481b81910fbe02e4065883b1e0605fc8288437208e046405287f900aa013c3ee87631b323a0c799903d19a61eac3cd93bd235e3f447f08219035a51e4829957104a2526c821483b807e3a0a418c7df1e0605fc828819101961fe43ee9037086e411c08c804f22023f4481f920b240a3f8208cc3e302311f7e3ef9051030205ec7098f4b0322042493c8d028fbf1f7c0c887fba4f20e723efc7df209600b407e81091e9605e4709903f0ff210dc2219047208a152c02987fb28ba04c4741904b010e033c1538fe129891fee82583ef1d0603f4253912a8fbf21bc3ef47f981c610dc82347df829a41440bd91551e951f7609e8e828ec71d8c828817b0a7a3d2c0b3904c8ec7064421b90470d86152c826904b02ce21bc05c474198d2192cac2471b845a2642376c6ed1b3a3df417f46ed841608647fe9479205107460e88ded03a21d02369c30d041607e2342ce5f1d6d19be2a590768c8f150c2a0906e8b1b36dc6bd85411b6512de17e815d24e112d632f85c32116598a1d8c8af115a20dc41a86832cfe1c6a0f5c4fd278906d688e81ad228e5832055c4070e96024a042ce0b06563772023c0ab03d60e2c1c7875f008e1c1c36e88b70dc2265493f8c87147a38044d88001185e2c041bb858c808f47b41d880ab010a0bcc1c2838f0cea1d640da8af3180630ccb5f80470e0a43f48a7880b24024cac25a8c2907861dbca1a85232cce306225ac2f325f24cac0f28c290e1a16ea0dac51f0eb20ec460c8c330eb20ec40da84e7180506d63ac83b118061d641d883850a4e2bcc04281270df21d6433a83b101560bcc1c58385056a12d423d8047096e0f0c0da8c290cc607b499587f922ad06d63a2870d0b7651dc0da864d00661b345a68133092a0cd47854047810a049c3ac86750762) (q (ReplayFast.packedGroup 6 0x37c4760838d071e03647f090050172317c416845908c226ba416c0550226015c2cc8d6d030635ba3b8c75b00aa016c02c80570ee205946f8838f144d1dc602a8057054630e41c0878c8d17015402b868b137a239a345c0550eb6015c0b289bd1d8115de29089fd00aa015c0d08c390546009c0128577070205822bbc05700aa068402c8d670eb227d40898577051224522bbc05500ae068415186390e52148cb0288af106e01646b3853700b602e4160838b0b7a083445c89691a9e2dc42bb45218052016c02a844b13d21a2c290807900ee016402a805700f601f42998d591be23b040238385017220b422d8bd712c61dc4484482d80b2015402b89c512da24643b8c1271d111d3e51981ed130519d602d805900ae42f444e84af1d3514861c1874f122a1484b7989e08a430e0c290805925ed14861c189792de601ec03e86750ee21c1c2ff96f312fe14844ba474f98de348c62c468b8a6238e2290c5c32141119e15d80b8805314840149191243a550c03c807d138227b429889db0a2a139c84d402993fa148475180290602148484b805b212a0f8c02a811301b2016480c80571e46215c33d807900ee012c03d807d007e062409a895d0f56209485191af08d2119c8508209040e146432280b916ba3bc434589ed147e277a014c521212e016c84a83e300aa044c06c80592032015c79188570cf6012c014807b0e9e50e4751803f026a20bc2338901105a082410391f301723fbca9281db04e236aa417c05b212a0f8c02a811301b219ec430882f08d227847e6893e90c3015c04d8f228e9f016c84a83e300aa044c06c80592032015c791874f1fde081c4c78ea290af5ae44fa48498a3e46ca290c05b00aa1484291844a9077011c34e4521907627f402a805b0cd6011c290483b90765ae44fa805500b65ae4335852111a627b49ac86d111561e0c42b88490e764c8417088d09093015402d88d326b222b441a851f1091215e4558783115a20d436892ef248a276c28b88498342371a094c7b10f2a4f3c094483b80b634a403c80770056015403d807d035617a41e086dd11be20ec4558783109227d439d8855a57a277a424c51f249120ee8dd87650dfa272a418d533000e24fa3e1c37516951ece4c589692a6224523c6c027004a0582308c61125551dd638491ee8ea345e429a472389f2281a361c7252da1113e1c0838f28e235a46b9844e8c5b082416245dba45e1d4226bd3cd25ae135c24e4159ac42423a066c6f32896251200ed345080e45e411087110ce258242418159029a024c00e844b019a248a00ec48302b205349a284fd0e2219c4b04840722f208840498473003a4d0c31685ad8dd60eca2bed0490a82413a224c89b089107ae2de81ea8acb2f3c5b58373155515865288377163513d63a28385122208f416688951abe09ea252c14301c233c2157c679055d126e7c78f4f02f641f2248cf21030638aa232d1591f3911767ce8e7b1eb9114605388948797393461643b38922132497443a189fa000213bc523147638120eec6e10a1a338c24e952f2eaa54e20e8c39528e63dd208cc6af0935044e71181191bfe07440b181131c3e015c1c68df083a3355c08c8dff0226387c02c8e0b00ae37746e4845d1c0e074413b874f0742077213bc02b00fa09dc1e043a181ba448213bcdc900ae3774180895d0f560164705845d1c0e044c70f8135023237fc02d8e31099a1644720820d07ce32c489041d180ae377402c8e0b1aae117408c8dff0226387c13b830103a20974890427780ae377402c8e0b08ba381c1d9874e83a3016c7188e2f07c2015c6ee81351aae044c4ae87a50f561ebc410879b103a20a40e882771c6e12bc22884f5079604ac3ba427780b638c41d083e100ae37740898e1f00b2382c03c8565078e530c13b8e4088bb097c50943b39c5e015c6ee813501fe016c71881e38afe071e88581168233016c71880591c1600a403d81910232071c70381db0e9e09442bf845d1aae1c8c6e4817503ba38bc1d08465041a08241d98e410172106c71981e31236158471b446580b638c471783e100ae4fbc6ee41dd80b2382c2c88e41041a077222ec119038e381c3a7807b0052076c02c8e0b04e202e410480e11b92015c6ee805b1c6207745828e2e83bb016c71880571bba16446b88e40838f016470580571bba071c6ab825f142637220e3cdc900b2382c02b8ddd00f201dc03d807d03b9046602c8e0b00ae377403c807700f601f46e481190e46038405c81c71c0e077650982511a35071e012900a82330c0402b8ddd1b9225743d5881d0f361e9c01f81370322044c70f805b1c620164705802b099a428c72081c71c0e0c6c22e878b276638bc08c80591c16082405c81131c3e016c718802900f607749b682511aae07440f195810e5e38da22ec05b1c6201e403d8c8507c20f8c1f28e2f1c6638dc2c893ad16c9071e18080571bba37244ae87ab0f9200fc09b805b1c620164705807900f6133410381a92e86071c48391af1aae15fc71983e12aba38ba1dac95d271e1292089c05900ae3774042811308ba0ed46e4445d88ba3722089cdc9022611761868e228227015c6ee811308ba1eac232445d80b638c471983e300b2015c04288b51bba12c471f84af1c6e382c1058139099a241c8d78dff0aba25b422e89628227016402b8ddd00b6) (ReplayFast.packedGroup 6 0x1da2252c05307ca129203bc22300ed1d0601b892881970ff407980cb0e8244ea26bc48309ad18ce28f8174885303cc02a41b3874a10c49da9505036610a431948fd813a204a47dc3fd01f2012247cc22b074123beab88037276523b671488ed030e06146e948ed9bca062476248e987061e32472c8a1115e251c8d148df81c60012008c04f04220c3c75a895d274a1eac008976091a7147c03d48d18a5a514a465cd8325d24f32462c48705fa1b32460c2bb18b922ee126815f06d922ce459942a8d3717a434d44e189ce4bbc28c84e091731b643688b4b000e30b243dd2e9026604c49c9849f093a00d404792d889c3138445145f9869a0e742fc86bf10f522d628f9108859f19e4167447f8ce211fa453cb5b1695084e1098ca2913b08b4024402b80563e247c3853f1f15215ea3484052bb91de6076896a808b011433387790112215a022c66708ea01123dbd2010f6d226e2de914c910f1b5437996dc803b0f6c00e48819b2a3dfc06e8d7690fb0b9c2fa40ab877a00e2012c0250155077601281dc90f7009464345a5804a16920e8c02503a1090e012824290f3009466b4697804a1a5a431c025146121860128a1490af00946974855804a3382423c025143d10260128408906300944ac482f804a44c2416c0251f9520360128ac48fb3009489247b3804a3f522f2c0250bc9140e01285028f1b00944e64779804a20323bac025205d1dc60128fc68ec30094771434f804a0d3a3aec0251de50d76012835c897f009425f475b804a34b23abc0251ab5072e01281ca8e9f00944b24115804a045239dc02523951c8e0128d7e834700940d14701804a290a373c0252ea9099601282648d17009447e4675804a25ea337c0251215191e01287788beb00942fa4637804a25da2cac0250b291846012884688fb009423e45cd804a23122c9c02513e115de01295568a630094a5e4521804a275a289c025139d116601289c6874300948d8437f804a270a1b0c025137d044e01289b8812700944db407d804a26c203dc025110d01e6012851280ef00944d6405b804a26a202cc025134d015e01289a28073009401c4055804a024a025c0250fb100ae323866f20e500a67968edd0a963ca2013c17f1be50096014802700ee015403d802508de28e2012c05500fa00ac01286fd0096009c0d08079133625e4093801b05e630b43ba8a29237622b4455920121de0cbc97f833310b623a202ac055022601f402c802908aa00ac02580250dfa0e8431c84b1056a0aa41c0805b0cba1d84457883706fe16f4ac3821711561e0c8778285004e068429b805708b21ca42ad92891b1605f42c98e9b06c22eda258c65d0b9901ee03e804b004e068402a8057070201ec656445982ae009c0d0853080fb0e8422c863900521154015865d0096009437e91a3115e20dc343807d12291166013802908de27a21d0c07713e901f602a8113004a012c013802900b6016402b8e890512409c80e855b095e408a012c025138101ee014805900aa0e041238435056501e6014846f004d01de8798026809700ac29585230096009e012802b13b612c4015845906b2276c01386dd00520e8422a807900ee015403d807d13ea27848dd88ab11621e0c3c2883113d2044c4d5873b19da15444ef817920b21eca22cc969004a270401383a113c20094015875f0a6a015c0938f1f00b23bdc0f6898b070224520b0c6372bdd009e01289c113b627b4273802b0a4a1bf40148455004e1534954884c804f00a428b873b2ca6461a012c025004e14844fa402580ae009402a81a10e51009e012872313b600ac294874900b6015c01284d909c600a422a805922f21cec2a690f911de00aa012c05900561d7c01281a10ea214840c885230052115439d89db0aa2213486c88ee804b14b42988523005600a40138025230e1164215852102c21cec67988df13ea27b437986d10c2114c602a80571871148601486e70eae461a258c52513810e8633883a088b319ac8c343a180b6016498f404b8e462702015c02b009627f205dd01306564182025c1a1004e009402a80570a625b8c1c18161017500ae4fe84b12de6116401491ed074201e403d807d2d7200ac28a85fd1382012c5048a030ce9012e03e96f300f617f44e080790a2a016c02c89e113da139c44e402ba3da145c22a87070dc222a4291852109c61cc42de86950172270402d802b00fa0f042908f570cf6276c27480550226035c03c807700b2012c02b807b00fa22e44fa89df135633b45ae88a3041e1e142a8817d1d1249aa290c07900ee01ec03e89db0a9a213c3c1885513e912c6014845923da0e8403c84b11882124c53b44b188b20e84b5c96f323da145c29084b10b7a27844e0870113b627d44f689ab0c8a139c68544b1a3da12c2290c7071b1912c6b79805b00b2015c4f08e9b1382049c4b443a1805201dc03e84790742594c4fa43a193b647b44e080290aee015c798805b217212c422a84af0a9a213c3c192bd094e01e42908c4107425bcc03b805900f601f44f489e113be17a471245778e921cea290c05b00ae3e3222cd187005300a44f485210052016c02c805500ae15dc3ad85170d161dc422c87291ace30e4291878d2c0a1d4445588d30f061d743a787f7003e27b4984893e8e9f1d3c49344598a4215dc3ad80550226016402b816502d2)))) (q (q (ReplayFast.packedGroup 6 0x1400580051e323a7c7cc80e3050a03fc09a804f022e1eac3d387e90f7a42040cb829f054e02e480982090f96118416440778602001478c8e9f026a00fc0279061249601dc05c80e5042a46bca9083f1210623bc848405b80b60f647a9405b83ee058c02d810c81773444a388439054a420202dcda7080603dc0a88055040a129c0028f191d3e03fc09a954b0cf6045c3d287ab0f621fa46ba805b0172037416586db044a086c05d41f79f32001478c800b02fe24a2086c403000a3c6474f80ff026a00fc0278469021a05449e480f702c6059402a8da703ee012c1028117124242143d58819127e15da0fbc40302a24f2407b80550dc231941d484310bce1ecc0fb8b8e88d3423c0028f1901de423c20193c9115238121ecc0051e3206140c1890d211d0f0e0c28f5284eb0fbc0f1415982c63d4a0a4c4430015043621b8005001503be0bf8f98802f05fc8474005802e423c0778f9902f63d4c002918e8013038c0a49086800b002484183c3210e005c84780ef1f320f648448541028a038c25391df08324234002816702f63d4a002c017211e03bc7cc83d9211215040a284a70012420c00290851b4e036c7a68275210d0026002908509aa03bc7cc83d92112051400b908f0a82129c68881070dd604341e1908707de13cc41f87a707de03bc7cc80e3002e423c2a08e9f2b32002493c815887870014842827581de3e6400b908f08660604711400581de3e641ec9089002e423c2a08275078600141d18c16800b11a484384a707b242241f280ef1f32051400b908f0a8213cc41e8821078e0e7c4aa9083079a210c26381490009131e10285c7042623ec84880b92766083c7f54469894e0f6484483e501de3e640a28017211e1504279883d10420f342cf89552106210c41283c31f5e344407188df08d208142e2867b212234cc87143d981de3e6400b908f02f652ac7a9429d8b42404a13ac0ef002e469a0a4c0e101b6035481e8da704ea388a077c0ef0292005c9b1829d2eba3d4a14ed0891d3e129c84383ef211e14fca564149802e03dc9b186b32eba3d4c0d084a701de42240a4908f1d3e18640a0810100aa081426b8117053a1eac0b48da72a9647b43d1805b09de02e463580dd1c46001419dc43321090a7607b912b07d60fcc482954b210642443b8920281df068468880ef094e131c2649085259e03f40858b651d3e420c4a59061027e051e08b87a510422552097c165211903be0a4812f2ea63d4c00b908f01de03a476f8dc51c0903be0c38e22802f21bc07780171242369a00bc0ef028e005c84241478886388c02ec0d90949005e14e9083002e2534830833b01de05a47a98e9f02024224846805d207a051c0a481c722b615fc8438fa10a423facb1b83d8853b005c4a69061067603bc0b48f531d3e0404844805d207a55bc3d7882901a20524688829d210e3d4406c88171c4642442008dae853b157c64a8fde80bb3a7c02e806b1fae039448a41e3886e421a077d089053a369c19d8f531d3e04044a69061028e03bc842805307ca1e4410a8211042640f47f5908303c63e82077c33b1ea6040400b80ef129a41840a3814908861d8c2668791040a08644c89090853b25348309089028e0cec7a9801702920a7484287632a5a03f474f842f210e240420d9083124e084c3c8429d929a4184844814707ca00f4029829d235e1eac19d8f53272a3a7a14ec33b1ea602644a69061002e052410a8219042640f4848829d0a42421a4a6c01712970e34840494790ba1bbc35b86af2906087c93c8cc50d8600cca83491b872240f219dd75d002d0a7689a9082802f005c8c78f99053a21bc7398f5302f2243214ec01728ba0cec84284430676421448d90890ec63e6448c84cd0539246e19d908529963d4c7cc81790987110c711433b90de42241f28f9900a6005c48c945d053b3a7c0ac908884274184108829c82b33e6401f8145241641847cc8145032e0cec05740179f32246425384c309a24224842814500a60f9474f803f002e084c6d3815927d616a214ec29d1fd5056684483e500a63e640a285371ce6246c739843702b1246e8308e9f007e422448d90912c6e08649ab42138986422426890851f3224641098e730a8e10dc8468e2302ce05e47a94213a1120f947cc8145094e483200bce9f09864224268908507ca3e640a284a7042613cc895883d002e5442109cd1110ba1bbc7cb814b1d3e130c84484d1210a0f940298f99123239cc2a380f3211a191c0b390911ea6040410980b9042e1f2a109c14b01e6191c8488e9f1da6084c7f5493f8a4242423b1c3ef094b10bc84341599c463e6483080b902f2002c0ac8f53094a404c14481092962422471182151f32050c8e4908507ca046a252c109296242247cc80b9012e02c401e821501c245548e4908512de12943cc85371ce602d412883870ed248ec89c4577a0c21f246d3803d01ee02e406e82150ec646bc84883e107ca420c84481510aee3df411390131fd60e1c925936e925b10dc0c2908e84eb4dfc688826d84da09d45ea4929886e423a14ed0611a22082c10a8219202640f414e9090924f014c266892388864212490c0df01a6245248cc0e301aa2456843890d886e388a485d08d121305947a9490587ca0fac84283a5210524065cf9394869f054c1a7851490d747cc43548ff8cf6) (q (ReplayFast.packedGroup 6 0x5c32086c3bf0ee25912032c39123860194bae8009002a0e441c7805f9eba4194751805f02020c349ff947904164062032d75d001200541c8838f00ca145c0b9827100bd01961289065213a3d740b48ea31b56256c18696410f561e6c03240f59d720c3483d405f9d4641947f7805f1eb903be6a391110dd2069200ac15907220e3c00a8beb25aa037c004906518be3c8c4dd90f71e760a6c0a7836d1c5a3fbc0b18dab2baa034c00840dfaeba04ba00ac11d002a066408982d302b203d41c8838f0012419409f830d021a037c5a591c31e4603bc6698e110f5a177440290a104320d1a06fd0651a2e17bc36f80df07660ffc50280ef036a166a086c391071e4194004801505a60b3408e81f702b206840c88be9034a04347f781e3154a370429492730ffe22c43d387b912b6334c0c541f787220e3c88886dd0219047600a819902260b4c0ac80f507220e3c0fb814907fe281433a800920ca425c8499095027e04720fbc199002a0b4c0ac80f507220e3c337852111f2264400490650506425c8499095023b0cdc1868dd5023a36ac3d58169103a36b484e410d97d206940868b4a802b1d641c8838f20ca001400a815903420e441c781f703fa0c34591830d04262cb48e7911725ee2eda109c6ff0a52084c80c80ef03da33649b14213856a0794a138f3b11223fbc01981a704664b3ca058f23271e334a0fbc159061a04fc00a838f03ee084c13a94271e763fbc01981a704224b3c7918cd30f561eb43e4880528160d1c128801b0ca109d6186813f203203bc10581ed2eba4d8c7ae895b0f5a20141a3801b16cd084e8e791170d9240620fbc391071e07f200ac15907220e3c0fb8759000a00540fec64d238603ba00ac30d027e2b4c0d0838f15822aec47b857903320b8403e8abf07be005419b801b158607e48e78463157a425c2e18521214100561bb830d03fa3fbc1088dc10ffe1e9c3e28015293107f6a138e7d203107de1c8838f20c907c65618b0f06f2293a0f1c2cd0722445432892af0d6a1adc35f866f0e6506ce1df8f0482b30e3c751414fa84e0b34a3c40ef81de3c8a0a4d06521361c6485041478dd60efca80957a825f0dac17e92ce821b399c28840ef8656406206fc5ef0e7102ee38291e080bb10e43bc4017880e34aa005c1f10f9e0b22002c0051e32002c0048f991232005a004c0092112001478c80bb095a12bc84284c3001242240028f19017612bc84284ad00ba002a05dc00b000a3c6405d8e2301a6060c0ac8da68177002c03580092112001478c8e9f01fe02ec0b181651b4e423406f9087225610dc29c908e8177002c035800921123a7c0028f191ea6061484780bb02d210dc7a894ac8177002c6d380df03c5002e00480ef00163d4473980bb1c46001478c81831211002e05d80050012422478c810d210a12bc74f8149001603dc07f8135009e1e4409781472105043605d80050219052605d8009211200141f29085021b10bcb0d40bb81de0024844810d211e14fc84380bb07ca0cea05dc009211203bc086908f0a7e421c21685411f32001425685371e3210cc21c908509b205241e683c712aa167c1cf90830892480c496864b01763d4a0a4c0051e323a7c07f8135272104be1fe814e821b0024844827501de00242219085086e421c7398f5102ca03a40049089000a3c642578e9f026a00fc0278f5302d2369c08681b3012210040a49091019e00bc0978781104207ec14e83cc825f04bc10941b3821a3a7c0028f19131e053e1028213029e01520a4c285000a3c6474f8135007e013c200909118c240f414f9080821b001478c8e9f026a420c20d890081df03bc0049089000a3c6474f80ff026a3444895811707de0fac1f983e5120a1e948439083212242149da87b1086235d40d99013065642048308779105a002a077c0092112001478c8e9f01fe013c25684af210a03bca6284a481df001478c8e9f01fe04d408b87af1052002484484af210a12b42538d1100e213dc38a80ef1f3204348309637042a082c81e9013087607f418982930d210436102810d212204be10b891a821b053c0028f191d3e03fc09a882d07f6421c22185311c46369c0c1843f121503be0c880092112001478c84af210a0524256400980b601dc7cc80090a6e001478c8e9f026a00fc027800b02ee3d4c84089ff017203bc90580771f32001478c81f7210e05fc847800b07c6248a077c209041e404c9028fea80ef068402dc077211e001478c83c300ee423c0028f1901de01dc847805b210e001478c8e9f01fe04d40b18da702ca045c84687af083a14ec419851a80ef016c84380051e323a7c07f813500ee0434165947102c6388c6d3843f025d0b2e086807700b6421c0028f191d3e03fc09a803f1f32002cab480b90886045c84287ab120e08241079013284e3faa086c0051e323d4c08681771f310a96a47816a821b3d4c03b805b210e001478c8e9f01fe04d402781831c464204a47838f071a369c22180b920c2037c84282152e5501de02d9087000a3c6474f80ff026a013c08682a51ea6060c7119081071e0e3415380b920c2404c7f080e506561e4408b918307be01dc3d542a5821a058c6d38165211a001478c8e9f01fe04d408b87ab103a016c84380df02a2013c21f8e2301d2110c84283e30c2a1e44841820507fe0152086c05b210e) (ReplayFast.packedGroup 6 0x113c1b74257835a142403a41ad8482514413c825710e2114c120945104f2095c438836f04ea01d420d96431ad215a493d88711a7a09dc1ae8327035a51f4182844884ef15a43a386e11a7a09dc1ae830509421c9408395e9193a3a646124257873a01d412086b506de54e40b2825684eb01d413a873904f25144120844708c721c4229c38d21c9111e03a8275088e1ce2224c7091281111e03a841b0482590ca28827910e2111c120836f24f614bc262835c888f0904a28827500ea590c6b98d690a3e3b6484c843f8dc21cc213ad45104f2089c20282412c8617ec20d8d730e8e105c9d590e504ea0454aa542758a5e1da413a86c3073909d6182827506b9105e9848074863b08541058ffe839b07345a74313969a2e5419a8c32839b2e5c19a8c3480eb090403a86bf21ca4abc1b781cd2c8635cc6b4839d28e2068422790ff08a50a6e75e8f3520fa44bc81340758482590ca2882791ad207345f583272b3e17dc18984b700ea4b3c0028f37017241fc814912f1d7d01d625b827928a235a41209643039a2fac193959f0626064420d829b189610ec36c81a1259e001420b821301720e0457f831d00ea1a0428c924f01ea228c0b2878524e23ee42aa86cb28aa381218ecb911d264cc46124313873a073620d82412c8635cc6b4945104f21d1c9e8887121ca0dbc1c692af039a05d41898de10d160c72189c52f060a2504b4f881525021d0a0e6c27928a235a4120964308364f4443890e506de10fc1c6927b0e260734083890309b1073620d827928a235a46b982412c864f44438836f087e1c4c35e86af0e8e12dc0af90991bc212f40e68312887f21c495794272b3e10fc388909902a64d0c2db8a05199e147c158443fa74e041c2db441b9ad20e0c20d443b914e444a218d75d02e910766de913d1b7605fc35d441b8eee4b0a1f6c8eb13fe42721ecd71b186d0f362958bd68347068cb99847708ea012a0b8d56902e10f1e07280dd1b610f0e6028e050a4600141e181a111ea147c4fc856b08e20f1c1ec8ba706ea0774430950d10b60f321ecd31d096e0f36af18cb8878f381429181a113f211c428f89b4878743cc70243c18e2625021dfc2f30dfe181a1cfd3cd093e127442085b2872b3cd4a6090ce87230fdc2f9869e82330ff408c438f8de61974652916286833d5c85683e1216d0cee1ba8004815319ac0544313875600e20dec1bd01ae364a0dece0d01ba35420c5ce99176d056e294910c81771b5c464403180621c0405d415585e608dc33181ed0fda4774a078867030606f205dc0311aaa4872059c5190cc100c602f839d17ce1b740188bbd0b2a0ccc1a6835306aa02ec0598593174234645da8b21176629cc28c893281670d341998be7222a00c4569805f0d3e16f42ef8bb71a324c345b9403181661b745f3805f00620e7418380bb86aa19a402f81548167056c05d851717ce445436e831303160d0c2fc8d19246e202c90080b317ae14645fc40b3867614645c58d2125f202cc609433b96fa348419d92f882b7445436e8af3172a056c40592010626300c6908ce925f102ee38391a10dba02ec1a0853318050d0605d8595222a18fc1898b8117f62b8417986d72cf902ee05d85f90c8502ee38391a10a46165488a805f0d6202ec31f834115d61b5c49b8753149208c43278ca0868308dc91b875310161b5c65b8b8c8177445436e8af3172a049c36e82371a4233a405d433b81662f72189c7070a6646820c5c509111d05567509661031603cc323406581fe282a02fc2e705ca019402f887d01de1ce2033c6b72069017e047805f00120b9c172806501de019c39c81550bd20f0401a813283bb1d7c3ef408b81160772178c14109e50b2e1c58b0683170d340c54159888e0562086c6eb0219051e048814685931b54178429d806e11fa14dc7470ca90a5e04483ec852719a4a3442838e8e231213ad34522f208841ed801d0ce2114c15381fb0e22122c04394a684df0504b014213872a00241cb41fd81ba261a0fbc49704dd078e06b8598836b1a6c8b641ab92a2415a0c5c2e11f3505660758296810b021470f411d82ba0e22077c50d0a1e0152032c2e7009617cc286952f0dc201941aa82e5094229fc03ec2e1001206ac395961280cb0b9c236804a80bf0b9c45b804b0be6020a00ac15900f900261c8805f01de002400a8b948013017c0cc811d00ca002400a877c80bf0194004801501fa017a0acc74902b20de41ba8a68825f29b41bc8b1881fb2c5c1bc8a6a80bf017c00a838f01fa454c5ca40fd80ca002400a875900fb29bc5bc8373163501960cc805f001200541c8838f059a1f3403280fd00fa2c6c832830d1d4503f602f838f25861afc979407da39e445c5b9837520ca062c80c812d041603f49ff8ea280cb005417081e280bf1d64032838f00be4b0c87086b70d9606640b28ce300f9017e032812f071e4b5400480150722560c7338a512baa058c02f412f87222faa032c065002a0e441c7812f036a0b5c0f1c007172106d618080090c9a062e8328f23203204e4105833f0ffe1e9c6698ea2825f0054004806503420e441c782b5025e0b348328ea3061a05662b08b10825f2c748328f231d4616c418680ff19a62c645888ab327fe1eb429482370416201471e8340823b1bbc1c8838f25aa4c0495d8fb305ea32041918f91105e))) (q (ReplayFast.packedGroup 6 0xb84618865f081615c2095c0050be62efc1ba8b4f0256001c618412b800a17cc5df8375169e193c1708b091e7a2f9461a8333069619143688b9708521d3437c861103720c6c44f8c230256161444d8c2a83b3001403385f30a2e059c28f85cb18621a0c5518e85271621b41708bbf23b606e41ba85bd169e2d740ec8c228d0717cc1bb8379177e002c5a745cb82ce17cc31c800500ce27dc4fd851718361f24450889f114620dc41a8785000e2d3c5f2837506f2116c5df8aa3263a2bd45cb865f08be102c34182b5042e01d4a2885230a6a308c2a8854d094e56b42e5819326ad019e28b81a10012306c002806718621f24451878502d206442f98517000e2d3c5f2837506f2116c5df8aa30aa2148c03a47c98be6007c0038b4e80cf00242f980b9000a06640ce81a102d2064428b8067186a1f2422a87cb0f9a308c325877124411f3660d85f3257a2d7445185bd0b821e146158551268a38123e5c1b904b221b455147c9817200142f98f6b0d3e590c2de8771154635ac6114067800a00240cc819d02d20594380832723b61f24b218e591546012c1bb8067177d1f263808199033a144ca9783fd10351ec67b38f35030638fa3d7c8e10425019e004870100ce32fa3d6c279205a0e1c542479b9d9606246f44429aabe09e4b0b82dd2cc21014214407180e20c341db84ef015d009e0c4802688ef41f46db84771e691e5e0d097328f23120c0b793cd093a1f741d2927b09b91d66334883a8923101c0a9805488eb0bdc2ea8681092211d2189c759062507c63ac81f0802b1d6400a45658eb215923c0c75911e91df63ac8e6a8ef31d6487347778eb22db23b1c7591889180e3ac86028ea71d6455243438eb20d0a1ecc75907b11d263ac8c488e871d646a647418eb2315a328c7590ca11cb63ac96be8e4b1d646a547138eb2288a374c75912ad1b763ac8c3c8d771d644f946b38eb227ba34dc75917291a2e3ac8b868cff1d6457946758eb22b02337c75915c9199e3ac8aac8caf1d6460746558eb22f42321c759183118fe3ac8b2a8c6f1d6461946258eb22ef2311c7591805185e3ac8c288c2b1d645b546078eb2310a2fdc75915f517de3ac8c0a8beb1d6460645f38eb230da2f4c759185d179e3ac8b1a8bbf1d645b745dd8eb22cfa2e3c759169917163ac8a648b771d645f145b78eb22cda2cfc7591529166e3ac86568b331d64610459581ba48422c9c2fd0071083610b820d1dd115f610f8de08aef3d8c86981871c75034e04b80d30f2e02d2183c759060d06b60d68a248ad3313c8b14561a50e211a23bc13908ed157e0af92708aab013c09c8f088973014c02784b88a87149c600453f8cd257741498857098e3cf4171844e898f06643a584c88723084c02f835306aa34a42ef83990d3e0e44263453b880e084c023874b0e75104611987d70822099a29cd0d3218e106485845338cba32ec3414531989a3b5c834452b8a560f0a28dc8350fde5b2caf282c884ef14242378277146a21240cd85f48a230de4245450f86f2001227bc489007113ce1388a2a886310c40b9447d80ae11f20bfcf071f0a05fc83144d7822655a226ad305060a1272264c405098f03dc02a44c586b61fd466e445f8cbe117a261ca9d0c22307225ec4d710f512ee3ff834684db09c41118c951455027604e826d1c4112be0a9872f103d12b600c8780894b4b3c3fd4497826a3182245c007169511fe8b186ff172511de06e825d1f2511d67ad8f550d023d22231c463154d11a65e08be088c7305c536801b14e9106e7ee8ff30e323fe21fdc6232d090f065698de715f90ebe1bb80048753068414043218a0214ba18cc4550ba2150c29f8e5c8017114c0058319035e3dac20d968e86330bd422981af0d3e182c00585f906320bd42298f6b06de1a7c3128c5b0c9e576cb0b8d69256a199ca84809f0bfa4dec1fd875a8633114c0059733008a0bd40d7869f0c161bbc18c83af06420d74192867f07510ebe229800b2e6617e40d7869f0dde17f4200846308d10ea618284a08633114c0d7869f0c960c643b8404588a606bc7b583831f65002e0d78e590bf20bd4229869f0c4a1bbc3a38fa90c16054c02a800b08ea0ac2005c45313f20bd47d48453035e1a7c3058045260209247b584f91cb2054c02a80d1064a0dbc93d867b0dde0c0428f8441075257740da859f08860ebc0d38537078202bc05c8d671d62082400543c18172359c6ff82090512002a022d3010492114c0d78f6b10fe13e417a869f0c1639647d481530bf2147c02286bd0cd616ec85f404585ea182c19286ef0782128c02286370e824fa223ac4bb097a5a1a234d29706b906be17a86ef1f520c94653834b105e06ba231c3052609114e239846d17d6113e1a5834900a911262378534888f395c2be8541041a3ffa20dc2f506de49ec5f544179d460c447f743278bea1a7a187c14b128d0ab61de80bd007109de0d1873884eb358c1878d8684af185c15641ad9fca3f6c188905c80eb090413c94511ad2590c20d8075035a105c193825704ea05442318165033a0dbc3d986bf231a47a213ad45104f209d413b844710e20e4c1b2816a888f1d1c18286cc84ef1cb41ce425784ae05d213ac7270739095e120827928a2118c0d68151082e0c9cb218d6904ae0674b8c4257842606b403a8257033a0904b218ef500ce) (q (ReplayFast.packedGroup 6 0x86e1c181a10a6903de8198e811dfe40e47ff831d061a5d9a012c07f02a2009481d40e9800a02e464f821b053501fe0d080e901ee100c02593c923da0544074883101ee100c4ce838d00aa01fc227805b04fe10cc4a48ac902a203a441880f7080626741c6805500fe138c025844f00b609fc219894922de08942cb93d1070e07c45258a451c9a293203fc05b0806113c1128831052e0aac03f8823086e19443a98529213d09fe05c8225105a03dc8509095223e3fbc2d08259035225cc21d8e2c843f14d47028c9c81d30f2c10f805b01d209fc1c688e10dde167210fc353092d03a600480b9079609fc1c680e927920ffc75482850666114a074c28502a2002405c83cb04fe0e34199821f055203a41a9805507fe3aa4229421f843e125e0ce80ee88a712d484b90a11d46013c24b43cb88a61bbc1e5827f071a016c2cec00901721a7c68b9097214228b41d980e507e2085c5c88f23009e002405c81210b2e26246d5459782c6523c6f84453879609fc004838d09c6067423e835300b6114c8f6869f145a30b45c88b0b157e393457c4453843e252421dd48f26064f4418343cb833a114c91a827f00121a7c1c684e308fa089410f835322f20aac03f80050b2e208c00a86510ea6428451683cb087511f62818de088a705441a4845301d213ec02a445386920544004827f071a0aa40ce8a052876372a13fc22d033a124211ec453001600247b58fb3071a2faa0eac2cd047a194c411827f039e075428f80bf017a11f20d1c5090345105e20b800489ef167427b45b5853244fca008388822b194c62d84b70a3e497c5f98147077a045401c815f2be516ce3018a9687772cbc28c8b42817729545338a6b148a02ec54c419b8bde0eec8b840578a3e066c285863325c202f424284870d8e015a2a5ce370a9638ca2d1c8bf0b71104632f84108b07082c8d645458ca2006c00a447f982e0f043b1846316ea3e0c5ce43d78ea600121e9c5bd06050e7e28b835c867b1c242f287328607349c92742898c721cf437a85c30cb61b544a2917d0dca3174299891f019a22b4104854501ca0cf418185a31fc508c61ad88ab06ea1aac8df8808806f2f84118803703eb349431b40378462145c60b96e5186a07d401b8523235214aa0fac5171926305a01bc47f02be3db41188b93182e5b9461a959b115a48044578837238248640038b4b05da0ad431b86d915e21c4c25b948f051200dc32981cf2b7100de01b8b930dfe2d2c31b86d90a2e0ad460f884b2b46160c23d8c27166636fc2de86af0ce216d42d9839f03ea0f4c2be873a85132e4c31b85170eae015c01c8c1f2b46309c2c18b330b7a19c446883d7073e20342ad82888b0718ec34084190b0511fe118851725a6305a118c6371eda001c5a5801f113e480425b847f008a0e0c11890e125aa0bac0af803915e253ec14e8c01184e4cac5c9447f800e2d2c00f889921b211fc61a42899802463c09391b9051237622eec1270a4e326c8dc4555871602e20b8d48f02e11446105855486e700142888636851b0de41b9865484cf1cfc119865f057618f487686d91afa228495282630fae452c41b86a90df606fc133828d17e21a1c208952510d62fb22e5d33d091508d61bb82350cf6454440788a511725b5a287c04511d1137e93d8ecf24f101161c18044895732a42074149a4e20dbc0b9824d01810116b71804502921c3438786bf07064abc87292fb09562e2c60984df15d112d6832945d1e45011625a804502921c1c28784e71725143e1c1909a808b12d4387800117221c1c1c180450f5d12d638687070e1e1af435f8383255e439496a836b25f6080c318824d02ba00e44dd84b5279a05941cc9569059512d615888e110ca0d3a118c383258505261c181490e1e5b8c5fc414984621c34383870f0de21afc1c192c30292143c5358a93151e2a4425a9619148d12d62e186392cc612d40f691c112c2224c2a290b28a1f1c1c1c1870d0e1e1afc2878b8518124abc8728ae309564bda287c70d0e1e2ff43878b810292143c3878bff0e1e1f6c570450f8d7e58620a4c6bf2c321afc1c192c30e1a1c3c0a48a6b151e291c0f6887f095640620a4c70707060114118870d0e1e05245a58b8518122b8c1bc81ed10fe12ac80741498a6e172c2ee81490a1e2c522eec50f1675172e2878ab6829307b480c92e72cca08046e6814884631c34383870f0de21afc32b868b0bee0e0c961859f0b96177436a877905da19dc2fa92af10fe4b54109866f046212ac127866303da3f1480782592bad19de386870f0bee1a2c38386570de2170c32d863d18a64a2ca1f86770cdd172e38786bf07064b0c2cf870d0bee1a2c3838657260219bc02287db0be908e62df823922ce33b22c2c199033a04343b88bf300a915c605f938a8853017ca7843a18dc214240d08731289e5cca18dd3c9001239620ecc51f02d906e60d0851f0ade15ac51a84490f221e4a095c1b903320674012812a837317cc0d081b9039a019cb8d907a83730664b68412b833213540ce874b0741019e03385f3000a07640958aa306ee0de43418bbf169e30c43a39307262e466c30f862715ea0aec05c838b1d1e3154a8691648257076403385f30a2e04acae1919b280212dc5a78be50db206e41ce84a51872523c9e88ecc837317cc32285170e9a228441b8af5056a) (ReplayFast.packedGroup 6 0x5bc2ac8e3e83871f148f9830b04be44b405a4081822200141c5800901023f2402881c305ae0a7c1378e0702fa0c6c773808f029a39c41788ff3007e0c34084918f030201847fb8ff909a647246fc90eb1391070e0408fc902220bfc0e4831d05ce0ce470381c3001209bc0408fc900a204440a180051ce20bc4a558ff3067b01c436942f185e2381a19cc67b00a2336c4ff88fd192e033c7a28d871fe200b40bb803d1dce264c9048ff2863b3a3c18d8e0701d627fc0678f45005a05dc0968ee6863705f4773915505e305e47a2408183920a6479d803305e250044ff8e0701023a3c09681c281030a6479d82f1280227fc703800904de00cc1c5864d0222001402f80810fc22d2a040c17d1dce48247388ff308360c3434a80811fe10bc614c8214851b0a345a5427f8e862d2a137c0d504fe23f470341c9822200141c5800904a20b6c170826f06b20bc4266814f0636050c06a81a71ce20c3488794e71021070e0be8ee6834f0014020830b04220dec40888010f8e1e3c1a381c303924dbc1ef87150b9e069c2bf86012d2a40a218dc0051c0e0c2c1bd88110f8e070c9b781a72d2a382a0a7c0051ee20c2c1bd88110f8e053c0e142f1801227fc162c8fd02d509fe7b880db1b0d070e1858211038509be1668215808e0e220a7d36f034e5a547bc41118716053c6d180091f1e09bc10a88fd1c3e05e47a794cb071641e40048f8f02220854137814f1b4627fc70f816701aa41ec2a381970f7e47e4084918f2392129c748906d07ca0bc20a7c38b1a0a00247c7814f04de08544378da520f2151c83d84371c3e05e47a7842b04fe0d9c8aa82a596d2156213fc0090716369410a8f8f20f2151c83d8d05086e387c0bc8f4f086a09bc25f86930ab2455210acf8f20fa126c0c08214829f0e2c004814f04df3c447c796b702ee27fc7a7414f871600140048f8f01b604440cb87bd23e609bc12f8fdd044609443dd87a10f8200f4023848d04fe2fac0a795832542403401780331026387c152818120f90a960998d052392132c269906d0d9a428c2c7907e84ff0e247b282852712387a137ccd1016a3d3c04b821593fe387a104c22309e5080631886270c3e1dfa0e3c141022e1e9441081c707d61bb20fec54b1bfd07ee934909483ef51741cd41b7900e4d6c13741359c0a0074b2e4123ab9e033a07bc8bd054903a60288053176e29744d2409b800a41ac83f8da30b023f7203fcf8f1f6a01847df405b83ea305a021c5290ea5004e009802580fe084a009c0430a1a026c074876d008600c40008b9126c61c1c1c28745033a009400980f70342002403f815100aa1b848f58673040a339419e8d1d044e07dc77a862f024605a413c859b112a02e402d8085070e034c14b412382e6128c3718741017a121c0db877481d3010c454809b80861c540d080090172016c04d85350772381475e409b834201fc07440778172395473f804d1ac5010e00981a1001201fc0918169008614d47028fb8808706849e483ff024605a46578043063600240a88c41103e01dc61683f907be373403f809b26c62e4405b83390172016c0fe82968247010c00481a102a2310440f807727920fe41ff831b1b9a01fc3718fa902464a7c04d936317223a4c59e8cc116c5048e02181a127920fe41ff81511882002429a80b9042a381475e90c70a7242c448b90ba808706846e693c900fe010c04d80e98a6a381483e409b870a4a7c10040438342054440f8c410012010c03bc001043d010e021800900fe06840a8881f1ff6004c83d816900b602e46d1804d1e9d010e0d093c907f20ffc0a88c4100fe4d8c788907520d641b40218e90802703dc0ce81a1001201fc0a8816302ca5d4c07481352792310440f831b07be0ffc7fd86e31f5201dc0fd853117ae026c78881271722048c009409b81363c320fdc27f041207ec737902d166908268168b1283f708240fd427f861a39fc749420996960ce40098b350a321852009cdb918f202e41e3801283f7305c19a8e8700022d5204dd0091d1a3684818900701ba097470d9281050a0824162809b0fcd04d638a80e92ea606840a88163033a002403f8fe10172016c13f829701ba09740fd8d690f6604d47288f1118be0c349d184ba826b35a46b980b900b60a5c01e8fe1009e0c746828e91201a04d48038e1f25020a14ac78fc3231a3bd483f8c6120e90c7612e80dd0b620f7473c9007065637241a2928110060a14b3442979b1e358c6b6912f1b4507ee0ce80250342016c07b800900fe03a47f087152ea607ea13fc1a100b6002403f80e91fc2067401287152ea6058c07b8279070e07ee0fd8015024e086e72883b71e2107ee2cf8a7106ea295a074c1fb033a054400b816501ee06843c380e9279237341ff83f903fe333c95140e983f60e140d08e050a6a0a140ce975302c6002403f871501de02e402d80e908ed07ee0ce8151002e068407b807f0f0e07ea07bc19d0342002403f815107020e0c9b18e0501ee005c0fd940102c6086c13f807f03420e0407b819d02a2005c0fd940102ca058ca13838300124f24620831b07fe087c3d6427f83f6069c271871501de081413f90331d020edc81c427fa84e33ec07483951d7a0ed47fb41fb83f6080c6e6870923d103de0d083831c0a4d8c004807f043609fc07b412f825e0cc213fc29b00b5))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7447380290d5a152479284931e6103c678786930d1a10ac6338b6906ce5ab2051c06f008e0e240048c3900c601bc010838b06ce03c405188e681e303e43948cab04460ba40518f2908562da2068c0eb05d2033c054802f22650316010806f284d018e0378021284e0444031820b0012359c0888063041601bc10c90290042088c00480eb05d255d406240638042018c1c58be880c701bc00481110042088c00280631d1e35246b080d100cb019463a40d18656509c6b3406380de0024088802105ce192c031832b284e031667580a91acd018e031806f00120444002806518ea0b9c4ff8177197a02a2031c06f001200841c580630012008408880c50416509c7bc40c58012044400280651cc501be035800902224504010800507160a1416a82d707020a5414c829f00de031406880631af63de46ff801504160c0419f8d450ff903467e0914102fa355c0428e0b007a005410583010e520cfc28887fd0f2a04a421781f3078a38c2062cfc1099a450476e8ddd1ada32ac77c803d04161ca408d95630a6e156c0cb8f2d0f7e1f044b794a11e4e3c9463f83a52a8d01be004806b053e0a641428111228200841c5806f1bba35b477c8f290416046c051c3f107d20be479285911f9d01be004806b053e3f0414c838105ae0a140889141000a0e2c0378d7b1bfe3574040ccd31cc501be266817d1aae02147058e33007a2e4400a820b060252bc23091ac80d701bc035802102220e2c10488fd0102028ca138085018a265c13640c582fa133400491411df23ca410580c50a92220c79840c59e52192c2598f250b22464a051c8fd004208240358111000a02040518167013e554c0048c89287231b41f68c7511ce359c2a4830d0b05028e0048c3881035c34017900a80d70024010838b1dba018c037802104120444002838b001201aa037c0f100120a7c70c8c3880d7398c7d080ff141608641058fbf1ef217646364063a24e353a010c111000a011c1c58009039200847b8830b04220204035806f014635ec7318063018a3b7407f93ff1a9e0a6479d802f1c41018e00480210716011c08881c9010201ac03780a31af6018c0028f71061601046658fb500fe0fbc1f583e51f623e947d58201074a4ed463f40c582220024010838b008e0724040806b00de028c6bd80f107be332c0a694ab02260154178822b1f620fc47df40a39ee20844002830b04be070c3ff8347029e0d6418f8544810303440888005001200847b8830b0392011c1c582b5010217145338a51029e1bfc1ac854504fe017c530863918ba16f439c8047071600241c482d505a60a6428192e91a9d0206088800900423dc41088005061601040e480470716097c13082551af6020437488fd1bfe028c1ac838106fa19d440880c50f1e04fc73140a38bbe179c37f82b52d160e2431f856505321ddc32e8c5d1a9e44142de81870e7221bc7de4081810200141bb800900423dc412f8d7b04c204441858ccb0392011c1c588fd1bfe03647d880a307020bfc10e8d4f018a2aca051c2b50ca20054b458a790cba2e0cacd4081800a0ddc00480211ee2097c6bd826102220c2c10880410392011c1c582b50146194400a89310dfe0204b45838914f20a6462e8d4f0b7a330c03f40a3801200847b8800504be35ec088830b008e0e2c15a838111fa13345a780051ee20c2c12a821104be35ec0408b17157219948c488af22960a2c0f286c91a9e45e43b9408182ce3d0c5588e62804304440028081061607240688a590392020401080d1014605ec0888005061604742e3417b93fe0444023838b00120ad4b45838905a60a640bd411d8102001405181110616034410881c9070204740d38b16823b011c08e89ff0222050c002838b00122d2c1a3805f0ffe3a3c3d3812d18ea334c10d41a7822203440238715034e0732051c0470b6a028a0d3c6d10df20e04002808104c2044418580d10392002455c962911561e0c3a68517140105ee2668211000a0c2c02081430ca2005437f817b22021e3c6d48529102215141bd863f164e09847788549096105ee266815702f60b0c6b3886f0212408c8e483e5203905ee00280150ca21bfc1858143065205ec0cb92730a5222ac87781a71b020d8c530860903f9069e002830b034e2c9c13081fd88c212c20bdc65104220c2c3de87bf0f8a2004a5283472836151453c856481470084088800501020724023800901460b5c1c0829f099a03448bf8c3902d605bc28b817b07be044c0a6851f0ea644a40fe8e6482f71944108830b0082050c880878f1b52259c29488110a8a0984778837c815f0bd419140a3801205ac05181c91c41028e004816b015e03c405140af8012011c1c4816b005a05ec61c87470042044400280810616072400482ff2412395473280ae8147044404080090042011c1c4816b014609341b786b7005a05ec2668747039230e417f812d2412023c74786912a565614282910103fb05e40fe417b80120b12010c0db004227fc47e84131ade10dc0bd8db6843b52dc10e90f716d228aa068c38b063d00860048fc103923224a5b80d5190a03440888081042200141858047071609bc1c082ff18720d9c5b48d491d1e31d4010808523050bfe1c094b705e20d9c8aa8b691d1d0bc6004816f192a147c6a4912884df5a2caa9802d013e30e46f4812d02f6) (ReplayFast.packedGroup 6 0x2d2436c931280fb1c540428bff0a4e025c03f853700fa30c429a8b9124e622b490080a326122ee2051cb910bd202145ff81270e0a0bcc11892f9065e2d2410583b70c42393a03ec5e90e0e35e45dc837500fa2d2204bc6e1010a2ffc5c8889f1132480486c91070f6a49cc61887450e0e360c6bc92f5222a2ee400c8aef0cb20bcc97c914f01724cac3b685dd03ca39849b28c24810b17a404b8b490db202145c880a315de4abc35b80a71862030c60a927311561e0c98940c389f2147c96b40a7810a028c2228aee8147021405196bb1861028e5c885e9012e2d2436c848317be028c61288c90a32234460a40a39722025c5a491891ed222b42de92010c52020c6164097810a120c2f4894126021bc4387870b15de30c4616962911561e0c5ef92ef2d663052042d1ed17721d9c27e86e11862120c5c885e919fa2d2497084d50a2e0eb41df8377069a130c09293c4810317a4930864517bd01fe2f4972717bd01f61a6851d0a764c6203dc60b099218ba038c39d0032084a037ca17003233da035c04507064bca032c1271222250c06181e5031e1edc97c406382ce127202fc5d106323abc2a08e5a80930d54114801900120b54933811300f601e435b86bf080a1cc2011c01904260124011805f1029012617282e70032018c024821280c7018c00c82d700121f8c0b540638012006417382e50e56018c165839680c7018c0479154804f009c71681811da1018e024839680a3177c3bb863e80470b9c00c8213089e008c41883fd00c5008e00c821306960b9c01182e5140a124403e402380120064170802300c611940284063a1323a9426a405180be00641098051182e002416b82490a2e0d2c173844f021a0ccc0d782e10dce0fd4b49806305d61afc752846308fe2e641e0876312561b5c3308bb680c700641098009035e0d2c173844f021a0b8419293812af21e1c0b54051801216944319732808f2fac1c4403d851a09fa017cdd11c3a0c3420e40218a0214b42974019807a0084023838b003227fc409802f005a029c7b281330e8e2fac1b7958304e6114421e8e028033008401e912702220014023838b00121334028801900d6018c1c48065076652ac135936680c700240028111007a008489384cd00a201ac00c8047071601bc1c48beb00c6500482f816a80c7001408880091cc60c341c5803f099a0084031809701023f0403f4063807a455404380470712463c010912722f2018c1388e1880c700140888009007a398c186838b17d600fc7da84cd0042449c1118fc10862018c03f91a50fa206aa037c009000a044401e8021224e1334028806b00320e2c0a180d502f20604038803f061a02140378061041645fc1619029012f00f40848021224e011c1c58009071245548c78bef220647245f58367011e134c36680811276163c21891a50fa233543389176810b001408880d50286008401e9127008e408c7b090cf0212463c5f791032392134c366808108621b4c24c83408103011c1c4815f201501c604080711d6d02060888021224e082c73c407180a206040bc80d50222050c0048005007a008489384cd00d6006472a8ebd021208548aa918f2392129c75683e500e23e9c0cb407186ce151c3428eb908560a92035cccb19d6050c06a81790302082c65e8d41299634e40378c98803301442668021007a449c08880050716002416680650af600646658ceb193234e406a833c80cb053490491b700d50066010822307160b3401e848d0afe0b5c1428051224e044400480651cc639e475b81790302082c72a8ebd22aa463c26884d3011e129c7568df907ca43ac2ff8ebf0b421c6400c88690bad0196004803d022215ec02882d7059a0a84032802104460e2c2468381050a1334893803f00e23ed481181790302082c7b090cf22aa463c26884d3011e129c85b8df921d617fc86883e7095901c6002830d007e15ec266806100c601bc105917f058640a48c784d30b16163c639406f861a01c40fc4063807e15ec7bc807f041616440318fa480cb035406c8fc11f62554c0168a01025a147c3b44051804200f4893822302220014023838b001237fc64280511c16050c105806f070212346e4830d0b5a38dc0328fc104de3222037c111004200f48938e0b041600246ff814300a232141118005008e0e2c0378389091a37245f5830d2b06019401992091c6d01be7e0826d191101ae019958280cb00fc26680611c821644717806387d607e2028c111001237fc0a184cd007a0084111800504a20b3416f82711f82355ca138e0b0416014471890f11c6e372418680711d6901460888021059a509c705820b04e2355c0048fc105c209446ff8143000a372418693a30ffe133475a834707ce0f8438a8e41274e38ba01ec05100c605f401e8c8513fe267a01ec05100c605f4004803d05be0b3465c802104e60444002838b02b2509c6b3808504160192031c009007a0b7c1668cb900a20084139827104a204440028ccb1af605647e08dff012e02d43cc87a90101014600481111dba008401e82711ada036c128827319560b7c1668cb902b2377404b80b50f3a1fac002804707120d648878e50807b0084111806f00c632ac068811100c6031477c820b00a2002476e806b1ada036c01e8cab00de45040108ddd0e5230e4051878b241647cc29b952501e2)) (q (ReplayFast.packedGroup 6 0x103c021851f10c211ac238856b00964e746f0857d044a1ca425580b908660e04ac38605000a15ac27182810a6e26d44118653234e1b146df86cf016e03c41ba87810e92435a078cb4b16b63bbc7df40b7977e19748528bba8087003c1c6800700861ca40768815029d010e1aa83530e5210cc21c842d01da1b0416e81f30c8e42641b4400f829a050c227814d0286012c1c6800f0d7202dc0cb800503020b64219813f09560e041c282a72b0e00f432880f10086062a05bc38d0e5102d612c825d19f602d44c2400f871a003c39440b583123592007c897071a050c0a6804b027e10cca5f88e106ba003c207928102ce0e0410d83d6801f0e34470835d081e4a040b3838104360a9c3c3824f001e0df40cb400f871a00649408285188e34d44408cfb0b1a003c26d8ec3088d003e09d80b701724f7c16387e70fca1ea48f980b5001e045c7558eba8723188c9a7869a84af4ce413c964904ad0e2e73f8124851304941448f1a832f065c02e438786e6199a1c1cc9101710dfe9fb837e83bf09e46b4816b0f0e26640ef41eb8dc207aa18dc34d0dde001c7d4831b0d7e084c45b80f8819f00e41e7844b0c56033a1becd350a6a3502022d6b10089044e0898044821319ec08440d58cf603520dcc1b9008908f611e80448047008c02243718b0a01121b1c57100890d2e3ac8044868f14fc0224345872201121a0d221008909de13b80448347068c022400b80160112193c32700890cfe2248044867b5a440224339884a0112054c0a9008900c601880448657215c022429385260112194c67b11710c9682c8044847f08fc02242d185a20112191d19f00890c7e34b8044863b218c02240a38cf6028a18dc5f900890c6620480448007000c02242ff8d120112068c0d100890bce85f8044836b06d402242f18cf62d5a174cca100890b9e7b5804485cb19ec87f42e3a3220112170c42900890b7633d8eea85b351a402242d79e72011216ac3a700890b1677e804485875ca402242a5a7160112150cc8b00890a7e7a0804485333b9402242958ec20112146c75d00890a26b30804484ff3a540224245848a0112139ce59008909c6aed804484df19ecaa5426d8cf63bd2135c67b1fbd098633d8eec84bf19ec74742558e020112124d429008908de33d8c6284630b64022422b926a0112111c67b129d08768ed80448437563c0224219ab92011210ac5cd0089084616e8044841b592c022420ba83e0112104cbf700890806aee804483fb19ec89d40c58cf603120fcc513008907ce33d940c83af19ec46e41d385c601120e4d2430089070e3588044835f17b402241ab8bd601120d3c5e30089067e2f08044832f1a3c022418f8cda01120c0c66b008905f6334804482f7193c02241598c9601120a7c67b08f105362398044828711b4022413f88de011209ec67b0b3504e634e804482531a6402241258d3e011208ec6d10db22d2a039c51f0a6e15bc723850b09f202e40708e7f027a01cc09e811c80e72aa49a980731a6d04760708a0c82371b8496b411380465a6a088c6e102ca238c00987d8821f13f4086c3d509b9042602280d5021217ecb0288ab0f06001c55d8343003d042633f80d5021201141a18adf1cea2392084c67f01aa01142de83430fee020c57840d5821203542948ae881ab011406a81090a46244c487867f151a2bb40038ab90db2068445a8ac915e20a24ac8410980d62bd206ac06b01aa2bd207fd0ed157103f617d859281f30e34009873481e30d642a240db81fa1a6a06cc3bb0b8d023e31d845e8117023c04540d58ebe14aa068c02321bd031628f9128814f08b4248401182720042051ccb3231d015e0e986110dde147c0d0805702ea1b1405f81d6812706843cb92c500e102160b7963d0f0e043c9c040818a1201fe0d0879708e211ac03ec04b00e101165c88081182a02140228bff00fa30b42738c310a6a393432c8621169101160408c15010a2ffc03e8c2d172217a4368804500fe227c41a8c711692143c5dc80932bea2a72049c07d185a17a40408c150da202145ff8b91008a01fc44f88351132441c6388b490a1e383c5dc92011e02250a022c07d0bd2020460a808517fe30b43688b9101262ee402283830f1a2d24638888d0f064c52049c08517fe2e4409385e906ea2d243108377153a074c261861100fa30b40408c1509ce3cb4791801326860e141248f372bee31ec61240818bd2024c5dc81a10a3e02041bb8375153a2d2430880978dde5a32040cb9100fa024c3b38c2d0bd22ee4b71838515de08dc3689151101e229404040938bd22f7c32296e5186201f44f189e7010a2ffc29b8b91185a1be43688d01024e214c77888ad1162145c90088350f7221ec2d581a116920bd45f583c926020c940cf833302ea055ca1384f30e3a1c7c87a818f041a13b4275842680fb024c5a4807d00de3052049cb9101262ee404b8c3119fa17a2049cb91012e30c40428d0117fe049c38280a326122d24176832f2402024c45691bb1849028e2f4833301462fac97840a386662e4404b8c31010a340403e8c150a122ffc09387050bd21cf4a6b925d0d6a1c242de8c250ae646ec45788ab23821fb4439887715de0ca41238381110a0dc4254918f1e39024e03e8c150a121c2486194d706aa024cb9983530e45025e03e922b182901f62f4809700fa) (q (ReplayFast.packedGroup 6 0x1ec2045ce531c92060c6e14069804e0e3403581a1116e14d2027c027071a05940ce88b701161b840098265093d009e013804f00d222ec96a8110804f0e64027804900d201ac01192d5004e4c047d992bb2ad2093404e88790229009e02492d50142008c027806900d622ec0ae8039004e14d41b0870b013e0274087409f809e01ac0248069004e14d438588bb25aa0d840508f3b0ea2057401c802305b60b7c10980a308fa0432013c0a1013e008c03480272956027408292c28143027c02492d5009e4abc16986cb05fa22ec07e82470cf2016415981ff2a0a057c1d5409fa5aa008c0348189044603acab495830e9e187403480a5255e03f417e86cb050a4b540278715009201ac04f8855231e381478f90171fda06a40f780cf02fd027e034804900d614d404f813c809f01a401780a10046002496a82131f3a49ec165822919f23c8c1119569086e013c09b901908864c0484b90952b06378407183e31fde426c23281fb0082081c2d440cb861a0362050c04900d200bc1cc81631b5602e4002825d02ca16cc84e404980925a6a03cc007102901260d08049005e0b6c16f8079047e234a024c069009255a408981a1013a0a8a024c0492d3501a6034851f25a601a612590e100d61d1c8cd88bb06d60db407e82fd0c4e0284a7b80df11da01a429a848907aa2034065817280d34384050800902d24c1c1b5836d0c3e092c35b88bb01fa040c1d29475036245d45358caf233653dc06f82f71aa623b40cc819d0d7e0a74244842f22be004c2ea818b00d2222471383ef0e36392c5209149119e078c65a410386da18c48cd88bb014253dc06f88ed06d61b2c07e83ab0d7e01ac24984dd0a6902861b686270c3e0dac17e919b21c21d1c0b5948f014204b40438c68813b49ec8aa825f072501260048071013a147c024409d801201c41699301048e1d1c6f0851f0ade040c04e8174819f012c77d80ce813f027c12380c11c424dfc04492d5141d057e33c82c5055e0984226413d86be4b548cd815d02be00e424483d50e9e4abc35f82470e8e0a640ba8493027a235c0118323061e0e5a14cc3bd091107fe01c960f03fd0a0639285f284ff1a0405c427584ea368a12dce6f024908fe00c92c300e21adc35f83550a421cc211dc11d24c108d695f80b9057629aa115cc73187101968f686370c7201ac5dd80650b962bc2032c3a9182e01ac5dd8543045608d40ab8c0100ca2e4a11ac06b177618dc11a8375091508d61d48c1717c2116c0fa8543045618dc31c8cef03220e144a182cd000e0e4c9f88f1284572a7c31b806b177608d45c94225961a4cf45e9421b8342086a0cfc1a7033e015210dc51f047d085670a902b1b363f4c8558214804f009c656421584b6034a0f9c0312d3e01c20e6cdcd0bf9072e08e874c82470e0409141b9870200da0a0c141120101763a2805d0695065e9e6849d11ae0e9496f418b88ea0b5a0c4c2cd2ad104567028535195904168c792d51f5e22ec17e83d50071040eb4d81030425033665c872901ce01d2017c02f0157001c11e402f80d600ba049c5291de100be1208093054a008c0bd84b70e8e00bc0c082a106320854206806304760a62017c093005e068403881b904223782017c4b724121d1c120809306c605ec05580a9054a08ac01181810632072c13f816302ce378402a84ff0a6a339c01780d8815705ec3a74093820a0474066806b012602ac5cb81cd031259d41ec811511161fcc0c585ab1809062e0358b97151a14b4615885518a62bd208ac06b172e5b2cad685bd022a308a0c4c06b172e227c90088352d9658042de8c2b0b565aaa055c06b1869024e0668105023a024c0c492c30d6e0bac0c581f5182e06840618c010ad222b49008b9317c24d3c8c580aa83174afc5c941898702006401b80b88157197431c873d17261bfc176959b2b22317445788ad0b7a486441b9201022a1a1c60f84190b7e212c2c38c2708f60c2c468934f1801024e04983810311024e0c481050156251406695a70de6197400c8105023a22ac3c196750a2e4bbc4568835240222bc41b8639019a12dc05c84a50316068404983b1095616f408a852d17f616ac5c6418b97160d0c4ea89d905da0cd42b185ab2d96023c2e988c68313041408e80ab128a22ac3c196750a2e4bbc06695a7096e4b5445d81890eae3042055c105023a25144558783015659d2082c6370316033436a8313123e04142e485bd022a16620c5c06b0be5041603585f30b76033431b86f30cba04148b088ad106a062cb658330831712dc12087470b7a17242e186dd0c0e194c375837e820b116c31d86370de6197425b91612d5214cc45785bd106e102c15a85990dd60414a2893f7055903362e38b4b03160334597418b969601ac1dd90cb113243644a28b4e8313068487082412d36084c98e95690207137c16540cd823a01ac5a7863b06b2094437989451a7e22ac1bd87830fd659d449c893d071e2d1458b811503aa16f455c891f019a317429982bf066e040a08ac6eb27ee0452055c0ab0da21b542db40ab965e062c09d891d123e2f6c2de84b70dd6062408293f70abe02aa0c4c13b0a2e2cbc0c4818b866a2df20c4c6cb0dd619748ca90a4827701ac5f24117a58600642af84b70ca656e40e7875681e34acc0b740b7978e2e74afa8aa68087003c1998019071a) (ReplayFast.packedGroup 6 0x1ca052c5070146142c00384d7273a01ca051c007273a0be447382cb04fd02869278899220e228441b882b08b6146431c866122a24bac307861308160c0c21182172e75027e16682568123004c038405f8be60ea48f680010c861a6c311872d00be23fc098809109ce13a427286370e0e1b8488a92f501f212ac21b842f0e0e1acc35d911525ea0064398867f0172377417880c7057a0aec2ca8a3681230004796405f8c8600ac22d800121821a6c39686230e8a139c31b87070dc2360c794402b8b76017c0158be480bf017c8f68ba117ae0244003833b165d02465d0803117c22df436881272bea13145408347165d020609f812480bf04ec015c02b0122017c04d802e80bf00ac048801100be02045ec851f00e2068c797408180be024401a85290b762b7c54092e5165d017e048802b047901660c082e0805700ac0488035002201642918529079a2f6c5ec8321005e2f845fa941a80b3017c04885bb2c0a22b441a802b00b226040138007010200bc04f8379150e29acad68a9880bf16ec01580590122581445587832cea145c4c080270032004401a87470ebe001c02f83bb0dc20de42d988e30a6a232c0664059800e1e7a015c6eb000e16ec04887470ebe00ac2919605115e22ac41b8783014214d402f870b09fa34cc14182fb006a009c08480190e6216f45f880590b66007c52a405980b2194c5b095b928a211042c880bd0eb502862dd802b0a4658144558783115a48044578837000e18e432e80910092028404f90ed14d6020454385ab0a5a2f5a04fc09f14a9028628f802f022e1afc1d0409f812200d455a809d8032119a015c0070b7618e4048809d2c0a22ac3c1802b013e00bc00b823a813f068445a402b805616ec04e960511561e0c003805f013e007c597409f800e16ec048875f0a2e2cbc87685b30022009c1ae82410ca617c400c91f101dd017e2dd86390cba017c048402b8b760274b0288ab0f061bac00386390cba0244061809f0056017e01781cb00b616cc4438b2e805758144578837000e18e43a387151a6634f41d184fd05fa0bec63e92cf1b22052c08d9505294623fc2de88ef0a2e00ac02f82c11c860edc3aa409f800e16ec0488b31003e43b428b8a8311c600ba04ec529079a2f6427c851f151a046c25e84d917ba4dcc5f0409b8046060413881d306560b640258255058502460488ba10b762df467e8b2e81230c6c234407b862e13bc4c740778a3e09da034c29f00e1019e37f88c080ab0604179404799fe306a01ac381004d005e008802700320e04035874700e202e475e801706ca49ec65c84ab0e52021c073969f02ea36dc12e8a5906223fdca338249193a0c1436140179f7a05ac7b3948f1a0d0046013801907020e3400b803501720014023975d28e2058c05a80551c7e41f46db8f351d7a3fdc06b801080ab06840138019006a013c0178047002e5d741c680af00d604d40b28068808f009c0028019017200d400b804f005e0e341c0806b0342011ca47805504b23fdc7a281871c0d0156027802f002e01ac013838d006a068402381690702523c2d98576808f006405c81730db63ee40268a96806b06840138381071a01ac0238017009e00bc00c80350a2e0594a00911902d23ee4140811d00f6013406a8235070501362948066806b009c00c80b907020e340358047284e005c027802f033a001401a81730292523c17e8577259e0d0c14d8e89030a1e6a01ad75d02c60a5c12e8a590b6603d200bc04f005e009c1c68019070201ac3a3803506ce5d74a388163034205940ce8199008e01341748159002e509ca198ffb0172001414b825d01a616cc71d4017805e005a026c02707020e340358035008e06840cc819d02ca013c017816328e25d7400c8005009a005e29a8069032e1d4400b9344809b14d4a138055009a024413740558172013411391431b722aa41c59007225e387a026c48d00aa1bac0d94035804e0e3400c8381006a509c7f080b9033206740d09401009e00bc035804d00ee01ec00381db012209bc12d8343057616ca03dc23d068205640f04077800a06841c6801902d2011c0ed81e1012201dc0ac834080ef02e41378d371b7201dc7ac85ae809b500488c94eb05ea01ec98b4035804e5004291804f005e0e3400c838100d602bc01a929103421d440268069800a026c2d9806920f60c2c7fa409b800a02e412c8ff51ce2032c7ee404d833a06840b48027071a0e04a00929100d6006402780af0172390c2de802f000a1b6c5358069009a08dc0dc8c51066a1b549be8a1080d317145338a5b14be295408e9122809b09d40268f4f06163d1201ac027003201ac01a8069067e0492034c03526c6004c013838d015e013c0178019017200140dc841b04b229ac034830b14ae249409387191e6d01a68e6907f086e123a01ac027071a06640ce8069280200641c08459006a1abc35f8711099e12841b782030c5e08bc1fe8054806b009c22c8069071a02bca00804f005e00641c0806b033a06649a28203045e01541e8814709ba4b3c01a82fd06de0874317800501720ff43ee81b902d2145c20d86db01360c2c05d85c480d3009c1c69401009e00641c0855d02a223c42608069045e58bc1014069804e0e3400c84fb0e75013e0278069033a009c1c681a100d628ec009809d0d6a048a04ece0526c6)))) (q (q (ReplayFast.packedGroup 6 0x11c0178241096e00440138019002e05ec01c82e9094a523c3944017800200c45d98047002200bc5c580170c861b5c60d92bf0a2e238c027c07306b9011e000802b183600c45d9803515d2199400b8643152e08cc13480ab168500e600b857f063601a2018c00117160d6401c8c170c86306c67e831b1685005e00086430062305c00b8b99187e00d40178af71532199444380ab16a1005e00086430062005c0038611047a118c0028377000e08f45d940398002011c5d940178002190c0188c170da2005c5ce8b5900722f1c1ba804f04a200ac3228c0700cb0bb419a86f90fde48041648315065e0714196404f802e00e460b80010da202da01cc017005e013c00240179686305c37986d1002e0dd4177958a802f005c60b803900ca00ac5ba86eb21ba227c41a851b2d9633240ac4065982e1bcc37586d1006a588c0ac802b0c8a4374952889f0cca146c565403986f22ecc0178a96802f000400b8e87015e000400b8e871b1200e40ac86eb182e01940338b750a36227c86e802a80cf1bcc368958a802f001400085351c0a00bc00b404f8002593201cc00100722d64027802f1bf60012027c00106762f1a01cc001182e00e474380051b120dd45ba8ba9066a1bcc8b19253115900e60008c170de61b440179623025e01cc95f8011073d00c6321831b182200c43298067048212dc0278027003209eca2881cf017e02f401c819b00f9019e0328b43176633f45c540658002306a018c0010062306a02cc00107b100c6032803100b1019600080590e2a2e74535812f1632019401a8267159501960008059173a197413e8b74806300c452d86d90b664afa018c0590cba1bfc31c8f6f00622c8c01a959b157622bc11982bb00ce452c14585bd10b207948388b5280631b641bc962280070a04000c0010436000c0328031182d0196001800104361d14045806500d602340518b4317660dd42d587f521de21d497f8ae9152e0e1416840a38002000c10d8b8a80cb0194046c0010436000c32140658da2000c000821b171601ac0328bb32bea2a5a045d1ed0006000410d8bf8801b14643124003800600040358031001a47b4600802b011a022c3118ae1174e0194322803b1671023628c86228117188c5d38b81230a2a2a02ac51926f24bba014d4710731000e000802300621d1410c838524aa1abc35e870d048a10dc00180d1024a0aac110805528124a12006c0290002086c018805b000205f400681590dd60344253806b0e8a022c1b8861109ea01c410681f301525174007876b0455022e000800d004605f40ac8129035e06ac10580d1006201ac0148b930c6e2a7c5dd8c270cc20ddc690811d15e20e140e8400d800200c403580290436016c006817b17262a7c31b8bbb1436307a02ec143029a113a006c001043600a4018805b094e008c0be81390252101402e8897043210dc05a94d50bfa07340468205044e04c404586ef00020b0c014800100622d2c0358023035a05940b48279007a0032045c4a7000200c4011817d025204e4202805d112e086c10c80b50bfa02340988227040a0734a6a874505d210dc0358c73011612843a58d9681170004011817d027200a4018806b0e8a1b2c24384851f52090c5a5803d191a003610a81bd1d2e022c272898f00190176000802302fa04a409c840500621c34a6a805d0ed6084a02ec001004605f40948139080a00c410d870d039a0b8c02e82d5213100a601580b3005200040be802300d6028c2de82930252056405240a389ce1bdc38a80a30d36171c18985ab0daa57b439040a38c8a028a059c02b0052139c37b8065016619143248480816700040be802300d6019405280d102b2082c09485bd035606bc05181d10c4a1a6c30b838502aa19fa052c599171a2ed454c86d1016500a627386f70e2a129c000817d004601ac2938029014a0a4c09281290056115431a80c70c42032406585c10c2e2a6c5db83770185032e0518f2b0e5a1a6a064c0010046086c1588dcd04e60d3c39d40c78e2a346418380c30c2e12042e383130fe1030e28c85da801f517400740a5805616f425386f709ce00a4000806b00461d1432080a30c4a1a6c30b81550e5a19fc1c29255048a07dc00184371e3a02949f3853a80530004011857f04361c348e7876f043200ac32080b50672049405285bd034e188405181a50d360e34257872d005102d638680010e8a10bc215877b265e31dc17f40a58c8200040358023067204942de80a30c4a1a6c2e396c90901028e28c8d0a80cb00041a3405f88b60502000c005000e1d7c02f91ed01460ea405a8065014a030c1ba92f500321c1c000806b0e8a2c5c59c81270dc20a4401580d90f1203e4398835308b63cc47948405018a077a061d1150e0e18e4000806b15a6197c59086d90dc200ac1e98730814b0ea403580a48177146401540b5875247b403580a5016a0dd405d8527167102ee05d8b38816b01ac05a8ba70177138401540b58a4e2e9a057c375176502965d983751685028e03583068123116c0154073a5d20294048815300e6004c67c80190146147c021856c814b02440a980730026000428486e10a1a1c9c397835325d21ca43608e01043d028e000881f1882087a039c013000214d42ab8073298205ba039c0010a6a156c009850b0a0e024405180a51d3a076400c80c9045a) (q (ReplayFast.packedGroup 6 0xfc00e8001006e00f44a288ab0f065b5c01a8306807b00fc01b80350002197400e804904fa001c01e96d711324364acd8b76809300dc01a801d14f60054455835b037500fe194801c806f0074194801d007e005445587832cea145c01b8009003201240d080f10012068401f8037003a005445587832cea145c0b88019054500fe00e801511561e0cb6b9675009a0074569803f000e15e201fc01d15a60dd4006803f169501360178a49000e03fa01fc0010cba0074569827d00360dd4687800d156500de0048467006e00bc06b4037803a000400a88ab0f065b5cb3a8037115a20d490080090a6e29ac05c8007057e1bcc46c88d514b224bc2d58cdd066a174c09088c6806f0dcc54f801d005e2a7c5dd800d0f850056000959b128a2e4a000c007014a000401a801d067602ba000c0090342000400a80c3006e01242aa8070802b00fc0048015005e01ac024809d016d00fe0048015009200bc00e811d007e03d4002403f8032007431c8009034214dc32f806704660aec87683790aaa098c2c48f7b1142227c8158041037e452c41b88350e2e0a3c2d18686802b02bc000c01d023a18e41ac8001002a00fc05b4015803a18e499e837528320d6c069889f111a57d400a400180022d2a01fc63900674cf4052401d803a01f2018c00d1695007600e80ee805307545c640258b8e22cc312401d806a00bc1c38945115e22b441b92010d3619fc24087db17e2185c2de93450c4616ac00385c6802b56b436a8064801300c400e80170052002421b8015050a024402d4015803a002421b8031005205940b48059002e03440128f5d1b56426c751805f212d00260148009017200c40b2816903320164002801d002a034401282131be23d746d5909b1d46345c93c81b710ba00cc3fc8416802b00c4014816502d201640028517003a148c0268df1071a4734003809f007a037c00a87f7007d0136018802902d2002402c8005003a4b3c085804d04260aa41fd830e809b0e347d4809f060d00fe19a805080530164018801d00e200a401f8c3908ba517400c80d109a205ac026807901890136770830f144d00fe00e801700e200a421b8443012201346988fb1216a34241428193032a014c881886f28ba21740a5830f21821a1425386b70dde1b0c1ab901f07ca00fc8648205095900a60388059000a00c400e801702ce49ec036843700520a14015845b1b623acc7948fb1275e06543d590970fd2006415380b9203e0974316402981a255a4014406d80e249ec00b802b08b6001c47388152d3e053a02cc017006a00440388007102a5a7c015814f08b6013493d928111cd01367d88d091ebe03dc7344031803a02fc01880170056116c00e84a7009a431407981fd05e223fc217843704da42bc86a90b9219a016447591551b0901660b18f631d7204040e34031802e00ac22d863b003a148c0188191033a002405c8059094e013406a90c51a7636d42a8842f086e08dc13580dd10a242e471d90d5215e085c33e841512aa2114413828704a61f4a02cc0bf003900c600e805900620136291804c80b3005c015845b003a431402c84371b09016600e843711d649ec038404d8056005c28c805903ea597c4578837285a43ec2de93450c2d007600b806d003a36dc02690d300de00ac22d841f218e42c4130826b07fa0b74044819d0e520d4493d873a80df013400e806d21a636dc00b802b08b6107c86390b102da0674135404d80de007403680170056116c86388ff013205949a9804d00e1026600b802b08b6431c47f8073219e02640ce800905ca08dc75340998262103a037c01d002e00ac22d90c7013201bc04c80710c32053c076927b0e51026630c826e80df3d9c00b802b08b6431c7de81791c7e03b430c814e809b010c67c401d803a005c293852901f2036400181030da218e49a2808d0cb6170c181802a803b005c294804d06a2138c039801d011a01c406c80030b8654d40eb853d1f7d0136026801680db005c036806f009a005c1a88df501e609b2037c01700da14a40088169000a041406c8003015e040c9a2837706ea023403380a50b86003486a406d802e00ac22d90c701e607f41369513002e00ac22d90c701e6053c1fb90bb04da433c17890d703fa42c47de835100e2059c0568f671d7a517408084a7038d016e004816902ca02e46d88f5f1d66001404c880703d21e64036955480af00ac28b8057002e1464077869b11c61cb202bc33d0a2e047c8da860500ae01cc0d086c51f5a5cca02bc4f9032d0036006806f005e015a006c017063600bc015805900b61464006801b0d3500060008224809b0004026410980025ba2074c00101d101460008050820b00047024103800204aa07ec00109a903e600083c281eb00040f840ef80021df2075c00106b9039e0008bee81c7000418240df8002194206cc0010f45035e000967681ab000438940d380022b3a068c0010711033e0008bb0819b000457340cb80022d02064c00113a5031e00089d0818700045e940bf800214d205bc001158502d60008b88816700045bd40af80022efa055c001134902a600089a0814b00045a740a380022bd2046c0011855022e0008b9680fb00042f9406b8002299a034c001155d019e0008aa2809f0004479404780022f3201cc001184500c6000804e802f00c45d980350e8e) (ReplayFast.packedGroup 6 0x604294806702060b62003c0050022000c00b8007075e003a003c003075e00040068251000a00440ce81990322000c011802b0c8a005c28c818100122b4c0098ef1000d004e00080b9056e0ae428c80c3015602a49778055113e228c22a8457106a1e14092831f0a9e16f40cf804709e22edc46d857503ce52ba006c001004602e40028011033a06640c880030056191400b85190302002414283af001a003c009845501ca115c092831f0b7a067c5db80e90e06005406180a9008e342c5ae84f1252500569b58ef11795004e28c80550aa2030c8b5884c801f14a4057400d80060ebc00280110012000c00b802b0c8a14645bb8093016500160008023001201c400680050286049420080fd10290016000807100460e640098005000202fc0074005800201c400980030012017408e8455004600ac00b8519002a00bc00280b9248a228444c882b21b20064535927300cd0066322851906f20974211860d01b6056c0524015800201c40098003001201740068023073200ac00a80430a4610bc21588d701a21ae43788209000a047432280170a324aac06f4015800201c4009814d00ba060444e82d9060e0012009c00d00e2005c764809500020024011818102720564092822d0bfa186c07180bf22f20c3c6ef400d800201c401183990302002413981530a2a003409281390402029c0ac93e722f20f6c89c82312d3e217c068400d8002008c004827300e2054c28a84830732060402e814d08fa191c4ce8211043a04a430d800d0026005414480c1005a49e461c401582a614540b5927b0086130407386cd092a05d2009d2812c2500360008023008a10dc9bf8043295605aa004c00100460054092800909fa004c139800d00e1005600484fd00261cbc038400d829a012a004c0010dc2008c00480e3001a06640ce84a1064e0ff40fc400d8002002407186e10386008c00b800d010e31f400a8249012a02fc4618443020e03ec0318c38802b00040a6400d802e158405f809500020a32004c001002e00241a88ec9017e05342b0400980021b840118199033a0c9c14a811903f1000e00080190dc20024001807d0b8e1a6c0068625002a0c9404d8599060e12040e08cc70e12185a00cc009000601f400b86370b8e006c33f9359115a22ac3f7920121de0074312801913b90076000807d0cca008c31b80b90b8e1b54017800506261a6c2408259214a0bb466e82b7057201ea00dc03501dd006631b807d26b222b490080ef0002055c01180b90b8e18dc008802f2802001434d80710902093c12c8cdd02ee3dc200ac0010c4a01f434d86ff01a219fc1a286650eca185c45788ad03da30ea006c00100fa1a6c37f8035002219fc0388765066622b4900970303ca07b40e486168013000418d823d01dd001e5dd8a9f1f062bc2000c01b00fa0034686800900021cf400d80070146019c05282bb199a2284208802a801b000400d800700ce0de40524009806a000400d800701be0012000c0070012000400d800d01461f54057400d801a005c015800900020a1436c801b004a02ba004c01b0149000600d80a5006a002400a801b0db2007c45088a310561e14051800d002e00ac22d80010e16005431c865f060616f49a280190a9a138c21f4019801a005c22d8027003212dc00a801b0002148c03a808d016202f411c842100720eb436f84f68013003400b8015001218e400d80010e2a032c06380c90db2007c45088a3106e1e1400e80cf006a0414066802b0cbe023c22d83030d0e15342a88217028a0fcc9ab401d8db2002400d80b5001a005c00a863906ea00ec050802a8013002400ac0bb00290026003801d0c72006c00680170e9a226486c8009050a00d40158021021200961ba80a10115002600e8639094e003400b874d1132436400d8009096e02fc09986590115002600680170c72006c0048108803b006c36c801c8043006c00ec0070149006e32e8015003602ec010801d0dfa478c2928309115e22b445886a50d4e001c41b920110721e1425c89390056116c689942d081615340708b1700c24d3a00ec021003a001c59c402180361b6400a80bb0612007495f8b80803b006c00a8529005614644728837285a16f4041800080370054048801b090218f400a86a1115e20dc294865d0d0e0aec33f8035000e009200dc02b04a2007431186bb0d6601cc00a86a111621ee43c288ad240222bc41b801b0a521974000845b285a102c01085bd07e6085c27480070dc2171c39b869b0e120bb48dc872d0c2e2334995818d032a2902010c5370aa615340c8851701d50076000801b002a1a844578837005607aca16401b80020d3419980150d4222b4900801b094e171c1c882ed0d35006e00d8001069a0054294865d0902009401a8027013a19fa00dc69b0dfe005435088ad240222bc41b800106a60d34199802b08b650b42de85c70c465c0c385934503ca185c0b081ed0b3219fc36f82cf0a061cc2006c00d000100560008017001b0684010800100e601fa004c0330145000601b803500022eec000803d007e007400a88ab0f060d6c01896748003000400e8037007a00ac01f8009001a006c00a88ab0f0659d41c78028801b00ac01a804d2cea0754006865d00ae012445788ad2b8248045928cdd1719013601a889921b2012201ec00700790126acd8b72807b))) (q (ReplayFast.packedGroup 3 0x63c0da8096800b00340018001001e004400580d70002000c006800f0022002cb4b831d024a5ccc2038349031e06d400282e7014e0d8c0424011800e171a007c1a1000500360008022800f0004001800700460202004c00100ee000a003c003000204fc180879703424e7403840058a3e000e00080090046000c00b8181005614643228005032206640ce80b9000e0034007801108aa039422b8125063e16f40cf8a9916ba33b4020820f1132228c86c87850a9e004c034804f09e24522009d1bb1535004628c80550aa201a4427884d0f06436492786a30ec9003e000819105b2080422a84c70aa2169c0e5400d8002) (q (ReplayFast.packedGroup 1 0x4942de851f0012159cb99811d1696077462784e32c39004600580070149002e001851f001a0004001800f2d2e0c740929733080e0d24005839901a2) (ReplayFast.packedGroup 0 0x1a003c0018007001600040028011027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37826 : (runProg 6 (evenMask 217) (s37826,get4 s37826 0) p37826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h45 h64 h74 h78 h91 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3583,Z7576,(R u1 Z4 1)⟩,⟨(R Z968 u91 91),Z4650,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5793 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,Z6946,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z165 68),Z3830,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5130 u45 45) u102 102) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6078,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z2878,(R Z7115 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5299,Z1288,Z1288⟩,⟨Z2274,Z6526,Z2274,Z2274⟩,⟨(R u57 Z3013 57),Z7236,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4362 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1581 96),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z6798,Z2576,Z2576⟩,⟨Z3327,(R (R Z7433 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3642,Z7625,(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),Z4688,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1946,(R (R Z5826 u45 45) u109 109),Z1946,Z1946⟩,⟨(R u117 Z2742 117),(R Z6998 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1164,(R (R Z5170 u45 45) u109 109),Z1164,Z1164⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6190,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z2911 u128 128),(R (R Z7139 u31 31) u74 74),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z499 15),Z4240,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5332 u45 45) u109 109),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6646,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3076,(R Z7263 u31 31),Z3076,Z3076⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4417,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1663 1),(R (R (R Z5524 u45 45) u102 102) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6835,Z2623,Z2623⟩,⟨Z3382,Z7462,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,Z7661,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z4727,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2020 103),Z5843,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2759 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4124,(R (R Z7836 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1195,Z5206,Z1195,Z1195⟩,⟨Z2221,Z6302,Z2221,Z2221⟩,⟨(R u121 Z2939 121),Z7173,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4286,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1417 u32 32),Z5389,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2461,(R (R Z6708 u64 64) u128 128),Z2461,Z2461⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7305,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R (R Z4592 u45 45) u109 109),Z882,Z882⟩,⟨(R Z1761 u102 102),Z5566,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R Z6889 u74 74),Z2668,Z2668⟩,⟨Z3472,Z7490,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 Z146 4)⟩,⟨Z1094,Z5084,Z1094,Z1094⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R u53 Z2817 53),(R Z7080 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4167,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),(R (R Z5277 u45 45) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7204,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4322 u91 91) u102 102),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1472,Z5406,Z1472,Z1472⟩,⟨Z2491,(R Z6742 u74 74),Z2491,Z2491⟩,⟨(R Z3232 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z915,(R (R Z4632 u45 45) u109 109),Z915,Z915⟩,⟨(R u4 Z1822 4),(R (R (R Z5684 u45 45) u102 102) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z6920,Z2698,Z2698⟩,⟨Z3540,(R Z7525 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7584,(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4656,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),Z5808,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),(R Z6962 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3854,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z169 68)⟩,⟨Z1135,(R Z5137 u102 102),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z6118 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,(R Z7122 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),(R Z4208 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5304,Z1296,Z1296⟩,⟨(R u106 Z2280 106),(R Z6546 u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3027 121),Z7242,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4390 u45 45) u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5480 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2598,(R Z6808 u94 94),Z2598,Z2598⟩,⟨Z3341,Z7439,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7632 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z4696,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2004 103),(R (R Z5830 u45 45) u109 109),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2747 117),(R Z7006 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R (R Z7807 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1176,Z5185,Z1176,Z1176⟩,⟨Z2191,(R (R Z6230 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u57 Z2920 57),(R (R (R Z7151 u64 64) u74 74) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z517,Z4250,Z517,Z517⟩,⟨Z1343,Z5337,Z1343,Z1343⟩,⟨(R u15 Z2411 15),Z6662,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3092,(R (R Z7282 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4482 u45 45) u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5552,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z6850 u31 31),Z2646,Z2646⟩,⟨Z3415,Z7472,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,Z7680,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5065 u45 45) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2024 103),Z5855,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2763 53),(R (R Z7043 u74 74) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4130 u91 91),(R (R Z7842 u64 64) u128 128),(R Z304 u39 39)⟩,⟨(R Z1207 u32 32),(R (R (R Z5214 u45 45) u91 91) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,(R (R Z6346 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z7186,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),(R (R Z5393 u45 45) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2469,Z6717,Z2469,Z2469⟩,⟨Z3158,(R Z7334 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z890,Z4602,Z890,Z890⟩,⟨(R Z1788 u39 39),Z5573,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,(R (R (R Z6900 u64 64) u74 74) u128 128),Z2677,Z2677⟩,⟨Z3493,(R (R Z7500 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3793,Z7708,(R u4 Z153 4)⟩,⟨Z1101,(R Z5088 u91 91),Z1101,Z1101⟩,⟨(R Z2055 u39 39),Z6002,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2834 117),(R Z7089 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4176,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1231,(R (R Z5285 u45 45) u109 109),Z1231,Z1231⟩,⟨Z2249,(R (R Z6446 u64 64) u128 128),Z2249,Z2249⟩,⟨(R u121 Z2979 121),Z7215,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4340 u45 45) u91 91) u109 109),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1495 u94 94),Z5412,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2502,Z6753,Z2502,Z2502⟩,⟨(R Z3237 u31 31),(R (R Z7397 u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z928,(R (R Z4636 u45 45) u109 109),Z928,Z928⟩,⟨(R u4 Z1831 4),(R Z5688 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,(R (R Z6931 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3548,(R Z7529 u94 94),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3601,(R Z7589 u94 94),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4672,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,(R (R Z5817 u45 45) u109 109),Z1928,Z1928⟩,⟨(R u53 Z2732 53),Z6976,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3861,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z173 68)⟩,⟨(R Z1155 u31 31),Z5161,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2167 106),(R Z6146 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2898,(R (R (R Z7127 u64 64) u74 74) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4222 u45 45) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,(R Z5313 u91 91),Z1305,Z1305⟩,⟨Z2285,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2285,Z2285⟩,⟨(R u121 Z3039 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,Z4398,Z758,Z758⟩,⟨(R u96 Z1649 96),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2602,Z6818,Z2602,Z2602⟩,⟨Z3355,(R (R Z7444 u31 31) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7639,(R u65 Z30 65)⟩,⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R u103 Z2009 103),(R (R Z5834 u45 45) u109 109),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2751 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,Z3885,(R (R Z7816 u64 64) u128 128),Z228⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨Z2207,Z6250,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z7160 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4259,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1367 u31 31),(R Z5356 u102 102),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u103 Z2435 103),(R (R Z6672 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3099 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4490 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),Z5558,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R (R Z6873 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3422,(R (R Z7478 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R (R Z7686 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z5073 u91 91),Z1076,Z1076⟩,⟨(R u103 Z2028 103),Z5866,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2784 117),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,(R Z4144 u102 102),(R (R Z7848 u64 64) u128 128),Z334⟩,⟨Z1212,Z5226,Z1212,Z1212⟩,⟨Z2233,(R Z6362 u94 94),Z2233,Z2233⟩,⟨(R u57 Z2947 57),(R Z7193 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4303,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1436,Z5397,Z1436,Z1436⟩,⟨(R Z2478 u64 64),(R Z6721 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3182 u64 64),(R (R Z7353 u31 31) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z899,Z4617,Z899,Z899⟩,⟨(R u103 Z1796 103),Z5584,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2681,(R Z6907 u94 94),Z2681,Z2681⟩,⟨Z3503,(R (R Z7511 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3803,Z7719,(R u4 Z157 4)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u103 Z2065 103),Z6022,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4186,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1245 57),(R (R Z5289 u45 45) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2261,Z6486,Z2261,Z2261⟩,⟨Z2999,Z7220,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4348 u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1499,(R (R Z5419 u91 91) u102 102),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6782,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3259 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z940,(R (R Z4642 u45 45) u109 109),Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5696 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,(R Z6936 u94 94),Z2707,Z2707⟩,⟨Z3568,(R (R Z7556 u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R (R (R Z7604 u31 31) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),Z4680,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,(R (R Z5821 u45 45) u109 109),Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6986,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R Z7788 u31 31),(R u1 Z180 1)⟩,⟨Z1160,(R (R Z5166 u45 45) u109 109),Z1160,Z1160⟩,⟨(R u106 Z2179 106),(R (R (R Z6168 u64 64) u74 74) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2907 u128 128),(R (R Z7133 u74 74) u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4228,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,(R Z5320 u91 91),Z1313,Z1313⟩,⟨Z2362,(R (R Z6626 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3072,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4406,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5488 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2609,(R (R Z6828 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3375,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7649 u94 94),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),Z4716,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2013 103),Z5838,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2755 53),Z7031,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3942 u45 45) u109 109),(R (R Z7829 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1185,(R (R Z5200 u45 45) u109 109),Z1185,Z1185⟩,⟨Z2215,Z6286,Z2215,Z2215⟩,⟨(R u121 Z2935 121),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4281 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,(R (R Z5382 u45 45) u109 109),Z1404,Z1404⟩,⟨Z2455,(R (R Z6688 u64 64) u128 128),Z2455,Z2455⟩,⟨(R Z3103 u128 128),Z7296,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z864,(R Z4506 u102 102),Z864,Z864⟩,⟨(R u106 Z1740 106),(R (R Z5562 u45 45) u109 109),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2663,(R (R Z6883 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3465,(R (R Z7485 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z7691 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,(R (R Z5080 u45 45) u109 109),Z1087,Z1087⟩,⟨Z2042,Z5962,Z2042,Z2042⟩,⟨Z2806,(R Z7071 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4159 u45 45) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1218,Z5231,Z1218,Z1218⟩,⟨Z2237,(R (R Z6398 u64 64) u128 128),Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z7199,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4308,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨Z2482,(R Z6733 u74 74),Z2482,Z2482⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7367 u31 31),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z908,(R (R Z4623 u45 45) u109 109),Z908,Z908⟩,⟨Z1805,(R (R (R Z5680 u45 45) u102 102) u109 109),Z1805,Z1805⟩,⟨Z2693,Z6914,Z2693,Z2693⟩,⟨Z3534,Z7516,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3826,(R (R Z7726 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5111,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u102 102),Z6038,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4192,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z5294,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2269 106),(R Z6494 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3003 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4356 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1518,(R Z5429 u91 91),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6791,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3317,(R (R Z7422 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z956,(R (R Z4646 u45 45) u109 109),Z956,Z956⟩,⟨(R u68 Z1853 68),(R (R Z5789 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z6942,Z2714,Z2714⟩,⟨Z3577,(R (R Z7566 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3585,(R (R Z7577 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z969 u91 91),Z4652,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5794 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6947,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z166 68),Z3833,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R Z5131 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2880 u64 64),(R (R (R Z7117 u64 64) u74 74) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1289,Z5300,Z1289,Z1289⟩,⟨Z2276,(R (R Z6530 u64 64) u128 128),Z2276,Z2276⟩,⟨(R u57 Z3014 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4364 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1583 96),(R Z5476 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2581,Z6799,Z2581,Z2581⟩,⟨Z3331,(R Z7434 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7626 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,(R (R Z5827 u45 45) u109 109),Z1948,Z1948⟩,⟨(R u117 Z2743 117),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R (R Z7802 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5171 u45 45) u109 109),Z1165,Z1165⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6210,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4242,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1338 u74 74),Z5333,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2401,(R (R Z6650 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3086,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u96 Z803 96),Z4418,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1668 1),(R Z5529 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2634,(R (R Z6838 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3385,Z7466,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z4730,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2021 103),Z5845,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2760 53),(R Z7038 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z4126,Z7838,Z281⟩,⟨Z1198,Z5207,Z1198,Z1198⟩,⟨Z2222,Z6318,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7177,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4290,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1418,(R (R Z5390 u45 45) u109 109),Z1418,Z1418⟩,⟨Z2463,(R (R Z6710 u64 64) u128 128),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,Z4594,Z885,Z885⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨Z2671,(R (R Z6891 u74 74) u94 94),Z2671,Z2671⟩,⟨Z3479,(R Z7491 u94 94),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R Z7702 u31 31),(R u4 Z147 4)⟩,⟨Z1098,Z5085,Z1098,Z1098⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨(R u53 Z2819 53),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4170,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1224,Z5282,Z1224,Z1224⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨(R u121 Z2976 121),(R Z7205 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4324 u91 91) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1473 u31 31),Z5408,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2493,(R (R (R Z6747 u64 64) u74 74) u128 128),Z2493,Z2493⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7394 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z916,(R (R Z4633 u45 45) u109 109),Z916,Z916⟩,⟨(R u4 Z1825 4),(R (R (R Z5685 u45 45) u102 102) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z6921,Z2699,Z2699⟩,⟨Z3543,(R Z7526 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z7586,(R u1 Z10 1)⟩,⟨(R u4 Z978 4),Z4658,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1881 53),Z5809,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2726 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3858,(R Z7763 u94 94),(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),(R (R Z5157 u45 45) u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2125 121),(R Z6126 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2892,(R Z7123 u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1299,Z5309,Z1299,Z1299⟩,⟨(R u106 Z2281 106),(R Z6562 u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3028 121),Z7243,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R (R Z4392 u45 45) u109 109),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u96 Z1637 96),(R (R (R Z5481 u45 45) u91 91) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2599,(R Z6809 u31 31),Z2599,Z2599⟩,⟨Z3351,Z7441,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7633 u94 94),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z4698,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2005 103),(R (R Z5831 u45 45) u109 109),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2748 117),(R Z7007 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,Z7810,(R u65 Z218 65)⟩,⟨Z1177,Z5188,Z1177,Z1177⟩,⟨Z2193,(R (R Z6232 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u57 Z2922 57),(R Z7153 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z523,(R Z4254 u91 91),Z523,Z523⟩,⟨Z1349,Z5338,Z1349,Z1349⟩,⟨(R u15 Z2420 15),Z6666,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3093,Z7285,Z3093,Z3093⟩⟩,⟨⟨Z833,(R (R (R Z4484 u45 45) u102 102) u109 109),Z833,Z833⟩,⟨Z1706,Z5555,Z1706,Z1706⟩,⟨Z2648,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3417,(R (R Z7473 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7681 u64 64) u128 128),Z88⟩,⟨(R u117 Z1067 117),Z5066,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2025 103),Z5858,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2780 117),(R (R Z7044 u31 31) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z310,(R Z4132 u91 91),Z7844,Z310⟩,⟨(R Z1208 u32 32),(R Z5215 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2228,(R (R Z6348 u64 64) u128 128),Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4296,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),(R (R Z5394 u45 45) u109 109),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,Z6718,Z2472,Z2472⟩,⟨Z3178,(R (R Z7342 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z891,Z4604,Z891,Z891⟩,⟨Z1789,Z5574,Z1789,Z1789⟩,⟨Z2678,Z6902,Z2678,Z2678⟩,⟨Z3495,Z7501,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3794,(R (R Z7711 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1103,(R (R (R Z5094 u45 45) u91 91) u109 109),Z1103,Z1103⟩,⟨(R u103 Z2061 103),Z6006,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7091 u74 74),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4178,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z5286 u45 45) u109 109),Z1235,Z1235⟩,⟨Z2250,(R (R Z6448 u64 64) u128 128),Z2250,Z2250⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7217 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z4342 u91 91),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R Z1496 u94 94),Z5413,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2503 u128 128),Z6758,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3256,Z7398,Z3256,Z3256⟩⟩,⟨⟨Z932,(R (R Z4638 u45 45) u109 109),Z932,Z932⟩,⟨(R u4 Z1833 4),(R Z5691 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,Z6933,Z2704,Z2704⟩,⟨Z3550,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3603,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,(R (R Z5818 u45 45) u109 109),Z1929,Z1929⟩,⟨(R u53 Z2735 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3862,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1156,Z5162,Z1156,Z1156⟩,⟨(R u106 Z2173 106),(R Z6150 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2901,(R (R (R Z7128 u31 31) u74 74) u94 94),Z2901,Z2901⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4223 u45 45) u109 109),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1310,(R (R Z5315 u91 91) u102 102),Z1310,Z1310⟩,⟨Z2287,(R Z6590 u31 31),Z2287,Z2287⟩,⟨(R Z3050 u91 91),(R (R Z7248 u31 31) u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u15 Z765 15),Z4400,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2605,(R Z6819 u94 94),Z2605,Z2605⟩,⟨Z3357,(R Z7448 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z7640,(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),Z4704,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2010 103),(R (R Z5835 u45 45) u109 109),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2752 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z244,Z3886,(R (R Z7817 u64 64) u128 128),Z244⟩,⟨Z1181,(R Z5193 u91 91),Z1181,Z1181⟩,⟨Z2210,(R Z6258 u31 31),Z2210,Z2210⟩,⟨(R u121 Z2932 121),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4266 u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R Z5357 u102 102),Z1394,Z1394⟩,⟨(R u103 Z2444 103),Z6678,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3100 u128 128),Z7290,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4494 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R (R Z5559 u45 45) u109 109),Z1735,Z1735⟩,⟨Z2660,(R (R Z6877 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3424,Z7481,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,Z5074,Z1079,Z1079⟩,⟨(R u103 Z2029 103),Z5869,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2786 117),(R (R Z7058 u74 74) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4154,(R (R Z7850 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R (R Z5227 u45 45) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2234,Z6378,Z2234,Z2234⟩,⟨(R u57 Z2948 57),Z7196,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4304,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1438 96),Z5398,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2479 u64 64),(R Z6722 u31 31),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3183,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z901,Z4619,Z901,Z901⟩,⟨(R u103 Z1797 103),Z5585,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2683,(R Z6908 u31 31),Z2683,Z2683⟩,⟨Z3505,(R Z7512 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z7720,(R u4 Z158 4)⟩,⟨Z1115,(R (R Z5107 u45 45) u109 109),Z1115,Z1115⟩,⟨(R u103 Z2066 103),(R (R Z6026 u64 64) u128 128),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2845 117),(R Z7096 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4187,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R (R Z5290 u45 45) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u42 42),(R (R Z6490 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3000 57),Z7221,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R Z4350 u91 91),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1505,(R (R (R Z5423 u45 45) u91 91) u109 109),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6787,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3260 u128 128),Z7411,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z942,(R (R Z4643 u45 45) u109 109),Z942,Z942⟩,⟨(R u4 Z1838 4),(R Z5699 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,(R Z6937 u31 31),Z2709,Z2709⟩,⟨Z3572,(R (R Z7560 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R Z7611 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4682,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R (R Z5822 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6988,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3874,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u1 Z193 1)⟩,⟨Z1161,(R (R Z5167 u45 45) u109 109),Z1161,Z1161⟩,⟨(R u106 Z2183 106),Z6170,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2908,(R (R Z7134 u74 74) u94 94),Z2908,Z2908⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4230,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1316,(R Z5325 u91 91),Z1316,Z1316⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R Z6628 u64 64) u128 128),(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,⟨(R Z3073 u64 64),(R Z7259 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4408,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5492 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2610,(R Z6829 u94 94),Z2610,Z2610⟩,⟨Z3376,(R Z7458 u31 31),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7650 u94 94),Z35⟩,⟨(R u53 Z1043 53),Z4720,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2014 103),Z5839,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2756 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z3943 u45 45) u109 109),(R (R Z7831 u64 64) u128 128),(R u78 Z256 78)⟩,⟨Z1186,Z5201,Z1186,Z1186⟩,⟨Z2216,(R (R Z6290 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R Z7170 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4282 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1409,Z5385,Z1409,Z1409⟩,⟨Z2456,(R (R Z6697 u64 64) u128 128),Z2456,Z2456⟩,⟨(R Z3104 u128 128),(R Z7298 u31 31),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z869,(R Z4508 u102 102),Z869,Z869⟩,⟨Z1741,(R (R Z5563 u45 45) u109 109),Z1741,Z1741⟩,⟨Z2665,(R Z6884 u74 74),Z2665,Z2665⟩,⟨Z3469,Z7486,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R Z7692 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z5081,Z1088,Z1088⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨(R u53 Z2807 53),(R Z7076 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4162,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1219 96),Z5232,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,(R (R Z6400 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z2955 57),Z7200,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4310,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1469 u31 31),Z5403,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2485,(R Z6734 u74 74),Z2485,Z2485⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7368 u31 31),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z911,(R (R Z4624 u45 45) u109 109),Z911,Z911⟩,⟨(R u103 Z1808 103),(R (R (R Z5681 u45 45) u102 102) u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2694,Z6915,Z2694,Z2694⟩,⟨Z3536,Z7518,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3827,(R (R Z7729 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z5112,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨Z2859,(R Z7112 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z384,(R Z4193 u91 91),Z384,Z384⟩,⟨(R u121 Z1279 121),Z5296,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2270 106),Z6506,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3010 57),(R Z7229 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4358 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5430 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,(R Z7424 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4647 u45 45) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1854 68),(R (R Z5790 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,Z6943,Z2715,Z2715⟩,⟨Z3579,Z7567,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3586,(R Z7578 u94 94),(R u1 Z7 1)⟩,⟨Z970,Z4653,Z970,Z970⟩,⟨(R u68 Z1863 68),(R (R Z5795 u45 45) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R Z6949 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3835,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z167 68)⟩,⟨Z1129,(R Z5134 u102 102),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6100 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2881 u64 64),(R (R Z7118 u74 74) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4200,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1293,Z5301,Z1293,Z1293⟩,⟨Z2278,(R (R Z6532 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 Z3015 57),(R Z7238 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4366 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1588 96),(R Z5478 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2582,Z6803,Z2582,Z2582⟩,⟨Z3337,(R Z7435 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7629 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,(R (R Z5828 u45 45) u109 109),Z1949,Z1949⟩,⟨(R u117 Z2744 117),(R Z7003 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3879,Z7803,(R u65 Z212 65)⟩,⟨Z1169,Z5176,Z1169,Z1169⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6214,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2917 57),(R Z7145 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4246,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5334,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2407,(R (R Z6652 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3087,(R (R Z7271 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u96 Z804 96),Z4419,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R Z5530 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6845 u94 94),Z2635,Z2635⟩,⟨Z3412,(R (R Z7467 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3732,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z5057,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2022 103),Z5852,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2761 53),(R Z7040 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4127,(R (R Z7839 u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R Z1203 u32 32),(R (R Z5210 u91 91) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2223,Z6326,Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R Z7179 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4291,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R (R Z5391 u45 45) u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2465,(R (R Z6712 u64 64) u128 128),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,Z4596,Z887,Z887⟩,⟨Z1773,Z5570,Z1773,Z1773⟩,⟨Z2673,(R (R Z6892 u31 31) u74 74),Z2673,Z2673⟩,⟨Z3489,(R Z7492 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1099,Z5086,Z1099,Z1099⟩,⟨(R Z2052 u39 39),Z5986,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2821 53),(R Z7084 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4172,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1226 96),Z5283,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2247,Z6430,Z2247,Z2247⟩,⟨(R u121 Z2977 121),Z7213,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4334 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1485,Z5409,Z1485,Z1485⟩,⟨Z2498,Z6750,Z2498,Z2498⟩,⟨(R (R Z3234 u31 31) u64 64),Z7395,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z917,(R (R Z4634 u45 45) u109 109),Z917,Z917⟩,⟨(R u4 Z1827 4),(R (R (R Z5686 u45 45) u102 102) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R Z6923 u31 31),Z2700,Z2700⟩,⟨Z3546,(R Z7527 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R (R Z7587 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),Z4665,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5812,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2728 53),(R Z6972 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3859,(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),Z5159,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2163 106),(R (R Z6130 u74 74) u94 94),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2895,(R Z7124 u74 74),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),Z4220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1300,Z5311,Z1300,Z1300⟩,⟨(R u106 Z2282 106),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3036 121),Z7244,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4393,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u96 Z1638 96),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2600,Z6810,Z2600,Z2600⟩,⟨Z3352,Z7442,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7635,(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z4699,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2007 103),(R (R Z5832 u45 45) u109 109),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2749 117),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R (R Z7811 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1178,Z5190,Z1178,Z1178⟩,⟨Z2196,Z6234,Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4256 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1363 u31 31),Z5339,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u103 Z2432 103),(R (R Z6669 u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3094,(R (R Z7286 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),(R Z4486 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5556,Z1712,Z1712⟩,⟨Z2649,(R (R Z6862 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3418,Z7474,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5070,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2026 103),Z5860,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2781 117),(R Z7048 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4134,(R (R Z7845 u64 64) u128 128),(R u103 Z317 103)⟩,⟨(R u96 Z1210 96),(R Z5219 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7191,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4298,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R (R Z5395 u45 45) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2475 u64 64),Z6719,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3179 u64 64),Z7347,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z895,Z4606,Z895,Z895⟩,⟨(R Z1790 u39 39),Z5576,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2679,Z6904,Z2679,Z2679⟩,⟨Z3498,Z7509,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3797,(R (R Z7717 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1105,(R Z5095 u91 91),Z1105,Z1105⟩,⟨(R u103 Z2062 103),Z6010,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2836 117),(R Z7092 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4180,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R (R Z5287 u45 45) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z6470,Z2252,Z2252⟩,⟨(R u121 Z2981 121),(R Z7218 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R Z4344 u91 91),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R Z1497 u94 94),Z5415,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2504 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3257,Z7399,Z3257,Z3257⟩⟩,⟨⟨Z935,(R (R Z4640 u45 45) u109 109),Z935,Z935⟩,⟨(R u4 Z1834 4),(R Z5693 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z6934,Z2705,Z2705⟩,⟨Z3563,(R Z7536 u31 31),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7597 u31 31),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z4676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,(R (R Z5819 u45 45) u109 109),Z1931,Z1931⟩,⟨(R u53 Z2736 53),(R Z6982 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3866,(R (R (R Z7781 u31 31) u64 64) u128 128),Z175⟩,⟨Z1157,Z5163,Z1157,Z1157⟩,⟨(R u106 Z2174 106),(R Z6162 u74 74),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2904,(R (R Z7131 u74 74) u94 94),Z2904,Z2904⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4224 u45 45) u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,(R Z5318 u91 91),Z1311,Z1311⟩,⟨Z2293,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2293,Z2293⟩,⟨Z3052,(R Z7251 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z767 15),Z4402,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5486 u45 45) u91 91) u109 109),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2607,Z6826,Z2607,Z2607⟩,⟨Z3359,(R Z7450 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,Z7641,(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),Z4706,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2011 103),(R (R Z5836 u45 45) u109 109),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2753,Z7029,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),(R Z3914 u91 91),(R (R Z7822 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1182,(R Z5196 u102 102),Z1182,Z1182⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,⟨(R u121 Z2933 121),(R Z7164 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4267 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,(R Z5359 u102 102),Z1398,Z1398⟩,⟨(R (R Z2450 u79 79) u109 109),Z6682,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3101 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4498 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u42 42),(R (R Z5560 u45 45) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R (R Z6880 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3460,(R (R Z7482 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7688 u31 31) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1081,(R Z5076 u102 102),Z1081,Z1081⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u117 Z2788 117),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4157 u45 45) u109 109),(R (R Z7851 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),Z5228,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2235,Z6382,Z2235,Z2235⟩,⟨(R u57 Z2950 57),Z7197,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4306,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u96 Z1439 96),Z5399,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2480 u64 64),Z6725,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3205 u128 128),(R Z7364 u31 31),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z903,(R (R Z4621 u45 45) u109 109),Z903,Z903⟩,⟨(R u103 Z1802 103),Z5586,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2684,Z6911,Z2684,Z2684⟩,⟨Z3527,(R Z7513 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3809,(R (R Z7722 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1118,Z5108,Z1118,Z1118⟩,⟨Z2073,(R (R Z6028 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7098 u31 31) u74 74),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4190,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R Z5291 u45 45) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),(R (R Z6492 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3001 57),Z7222,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z4352 u91 91),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨Z1507,(R Z5424 u91 91),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6788,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3261 u128 128),Z7412,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z947,(R (R Z4644 u45 45) u109 109),Z947,Z947⟩,⟨(R u68 Z1848 68),(R Z5700 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,Z6940,Z2710,Z2710⟩,⟨Z3574,(R (R Z7563 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R (R Z7617 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z4684,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R (R Z5824 u45 45) u109 109),Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6989,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R (R (R Z7793 u31 31) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1162,(R (R Z5168 u45 45) u109 109),Z1162,Z1162⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6174,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z2909 u128 128),(R (R Z7135 u74 74) u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4234,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1329,(R Z5326 u91 91),Z1329,Z1329⟩,⟨(R u106 Z2386 106),Z6630,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3074 u64 64),(R Z7260 u31 31),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4410,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5493 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2611,Z6831,Z2611,Z2611⟩,⟨Z3378,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1053 117),Z4722,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2016 103),Z5841,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2757 53),Z7034,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3947,(R (R Z7832 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1189,Z5203,Z1189,Z1189⟩,⟨Z2217,(R (R Z6292 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R (R Z7171 u64 64) u74 74) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4283 u45 45) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1410,Z5386,Z1410,Z1410⟩,⟨Z2458,(R (R Z6698 u64 64) u128 128),Z2458,Z2458⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7301,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z871,(R Z4512 u102 102),Z871,Z871⟩,⟨(R u106 Z1746 106),(R (R Z5564 u45 45) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,(R Z6886 u74 74),Z2666,Z2666⟩,⟨Z3470,(R (R Z7487 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R Z7693 u94 94),(R u4 Z144 4)⟩,⟨Z1090,Z5082,Z1090,Z1090⟩,⟨Z2045,Z5970,Z2045,Z2045⟩,⟨(R u53 Z2808 53),(R Z7077 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4165,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,Z5233,Z1221,Z1221⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,⟨(R u121 Z2973 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4314 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1470 u31 31),Z5404,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2487,(R Z6736 u74 74),Z2487,Z2487⟩,⟨(R Z3209 u94 94),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z913,(R (R Z4626 u45 45) u109 109),Z913,Z913⟩,⟨Z1815,(R (R (R Z5682 u45 45) u102 102) u109 109),Z1815,Z1815⟩,⟨Z2695,(R (R Z6916 u64 64) u128 128),Z2695,Z2695⟩,⟨Z3538,(R (R Z7521 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3828,(R (R Z7731 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1125,Z5113,Z1125,Z1125⟩,⟨(R u57 Z2097 57),Z6054,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2866,(R Z7113 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z387,(R Z4194 u91 91),Z387,Z387⟩,⟨(R u121 Z1280 121),Z5297,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2271 106),Z6510,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3011 57),Z7233,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4359 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R (R (R Z5446 u45 45) u91 91) u102 102) u109 109),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6793,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨Z966,(R (R Z4648 u45 45) u109 109),Z966,Z966⟩,⟨(R u68 Z1857 68),(R (R Z5791 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z6944,Z2716,Z2716⟩,⟨Z3581,Z7573,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7579 u31 31),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z4654,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z5805,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3837,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z168 68)⟩,⟨Z1132,(R Z5135 u102 102),Z1132,Z1132⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6114 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2883 u64 64),(R (R Z7119 u31 31) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4206 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1294,Z5303,Z1294,Z1294⟩,⟨(R u106 Z2279 106),(R Z6538 u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3026 121),(R Z7239 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4374 u102 102),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1594,(R Z5479 u91 91),Z1594,Z1594⟩,⟨Z2585,(R (R Z6805 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3339,Z7438,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7631 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1950,(R (R Z5829 u45 45) u109 109),Z1950,Z1950⟩,⟨(R u117 Z2745 117),(R Z7004 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,Z7806,(R u65 Z213 65)⟩,⟨Z1172,Z5177,Z1172,Z1172⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z7150 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4248,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5336,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u15 Z2408 15),Z6654,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3088,(R (R Z7277 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z811,(R Z4478 u102 102),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5551 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2639,Z2639⟩,⟨Z3413,Z7468,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3746,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z5064,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2023 103),Z5854,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2762 53),(R Z7042 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4128,(R (R Z7841 u64 64) u128 128),(R u15 Z295 15)⟩,⟨Z1205,(R Z5213 u91 91),Z1205,Z1205⟩,⟨Z2224,Z6342,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4292,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),(R (R Z5392 u45 45) u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2467,Z6716,Z2467,Z2467⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7331 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4598,Z888,Z888⟩,⟨(R Z1787 u39 39),Z5571,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2675,(R Z6898 u74 74),Z2675,Z2675⟩,⟨Z3491,Z7499,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3792,Z7706,(R u4 Z152 4)⟩,⟨Z1100,Z5087,Z1100,Z1100⟩,⟨(R Z2053 u39 39),(R Z5990 u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2833 117),(R (R Z7086 u31 31) u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4174,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1228 96),Z5284,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z6442,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7214 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1487,Z5411,Z1487,Z1487⟩,⟨(R Z2501 u128 128),Z6751,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7396 u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z926,(R (R Z4635 u45 45) u109 109),Z926,Z926⟩,⟨(R u4 Z1828 4),(R Z5687 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z6926,Z2701,Z2701⟩,⟨Z3547,(R Z7528 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R (R Z7588 u31 31) u94 94),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4666,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5814,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2729 53),(R Z6973 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3860,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z172 68)⟩,⟨(R Z1154 u31 31),Z5160,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 Z2164 106),(R Z6142 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2897,(R Z7126 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4221 u45 45) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1302,Z5312,Z1302,Z1302⟩,⟨(R u106 Z2284 106),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3037 121),Z7245,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4394,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u96 Z1640 96),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2601,(R (R Z6817 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3353,(R (R Z7443 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7638,(R u65 Z29 65)⟩,⟨Z1018,Z4700,Z1018,Z1018⟩,⟨(R u103 Z2008 103),(R (R Z5833 u45 45) u109 109),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2750 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z3884,(R (R Z7814 u64 64) u128 128),Z225⟩,⟨Z1179,Z5191,Z1179,Z1179⟩,⟨Z2198,Z6246,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R Z7158 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4258,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1364 u31 31),(R (R (R Z5355 u45 45) u102 102) u109 109),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2433,(R (R Z6670 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3098,Z7287,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),(R Z4488 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1718,Z5557,Z1718,Z1718⟩,⟨Z2658,(R (R Z6868 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3420,Z7477,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,Z7685,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z5072,Z1070,Z1070⟩,⟨(R u103 Z2027 103),Z5864,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2783 117),(R Z7050 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4142 u102 102),(R (R Z7847 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1211,(R Z5221 u91 91),Z1211,Z1211⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨Z2946,(R Z7192 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),Z4302,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1435,(R (R Z5396 u45 45) u109 109),Z1435,Z1435⟩,⟨(R Z2477 u64 64),Z6720,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7352 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,Z4610,Z897,Z897⟩,⟨(R u103 Z1792 103),Z5582,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2680,Z6906,Z2680,Z2680⟩,⟨Z3501,Z7510,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3801,Z7718,(R u4 Z156 4)⟩,⟨Z1108,(R Z5100 u91 91),Z1108,Z1108⟩,⟨(R u103 Z2064 103),Z6018,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2843 117),(R Z7093 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4182,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),(R (R Z5288 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2259,Z6482,Z2259,Z2259⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7219,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R Z4346 u91 91),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R Z1498 u94 94),Z5417,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2506 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3258 u128 128),Z7400,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z938,(R (R Z4641 u45 45) u109 109),Z938,Z938⟩,⟨(R u4 Z1836 4),(R Z5695 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,Z6935,Z2706,Z2706⟩,⟨Z3566,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R Z7602 u31 31),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z4678,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,(R (R Z5820 u45 45) u109 109),Z1933,Z1933⟩,⟨(R u117 Z2737 117),(R Z6983 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1158,(R (R Z5165 u45 45) u109 109),Z1158,Z1158⟩,⟨(R u106 Z2176 106),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2906 u128 128),(R (R Z7132 u74 74) u94 94),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4226,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1312,Z1312⟩,⟨Z2348,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2348,Z2348⟩,⟨Z3061,(R Z7254 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4404,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5487 u45 45) u91 91) u109 109),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2608,Z6827,Z2608,Z2608⟩,⟨Z3373,(R Z7451 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3706,(R (R Z7642 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2012 103),(R (R Z5837 u45 45) u109 109),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2754 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z3915 u91 91),(R (R Z7826 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1183,Z5199,Z1183,Z1183⟩,⟨Z2214,Z6274,Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4268 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1403,(R Z5361 u102 102),Z1403,Z1403⟩,⟨Z2454,(R (R Z6686 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3102,(R (R Z7292 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z859,(R Z4502 u102 102),Z859,Z859⟩,⟨(R Z1738 u42 42),(R (R Z5561 u45 45) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2662,(R (R Z6882 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3463,Z7483,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R Z7689 u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,Z5079,Z1082,Z1082⟩,⟨Z2041,(R Z5958 u74 74),Z2041,Z2041⟩,⟨(R Z2805 u102 102),(R Z7069 u74 74),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4158 u45 45) u109 109),(R (R Z7852 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1217 96),Z5229,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2236,Z6394,Z2236,Z2236⟩,⟨(R u57 Z2951 57),Z7198,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4307,Z599,Z599⟩,⟨(R Z1444 u91 91),Z5401,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2481,(R (R Z6730 u64 64) u128 128),Z2481,Z2481⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7365 u31 31),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z905,(R (R Z4622 u45 45) u109 109),Z905,Z905⟩,⟨(R u103 Z1803 103),(R (R (R Z5672 u45 45) u102 102) u109 109),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2690,Z6913,Z2690,Z2690⟩,⟨Z3531,Z7514,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3823,Z7724,(R u68 Z160 68)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨Z2076,Z6034,Z2076,Z2076⟩,⟨(R u117 Z2847 117),(R Z7099 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4191,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z5292,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),(R Z6493 u94 94),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3002 57),Z7224,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4354 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1509,(R Z5428 u91 91),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6790,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3263,Z7421,Z3263,Z3263⟩⟩,⟨⟨Z950,(R (R Z4645 u45 45) u109 109),Z950,Z950⟩,⟨(R u68 Z1851 68),(R Z5705 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,Z6941,Z2713,Z2713⟩,⟨Z3575,(R (R Z7565 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7622 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z4686,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,(R (R Z5825 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R (R (R Z7795 u31 31) u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1163,(R (R Z5169 u45 45) u109 109),Z1163,Z1163⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6186,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R Z2910 u128 128),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z493,Z4238,Z493,Z493⟩,⟨(R (R Z1335 u74 74) u94 94),(R Z5328 u102 102),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6634,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3075 u64 64),(R Z7262 u31 31),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4414,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1659,(R Z5508 u91 91),Z1659,Z1659⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3380,Z7461,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z4726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2018 103),Z5842,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2758 53),(R (R Z7035 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4122,Z7835,(R u78 Z268 78)⟩,⟨Z1192,Z5204,Z1192,Z1192⟩,⟨Z2220,Z6294,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R (R (R Z7172 u64 64) u74 74) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4284 u45 45) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),Z5388,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2459,(R (R Z6706 u64 64) u128 128),Z2459,Z2459⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7304,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z875,(R (R Z4590 u45 45) u109 109),Z875,Z875⟩,⟨(R u106 Z1752 106),(R (R Z5565 u45 45) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2667,(R Z6888 u74 74),Z2667,Z2667⟩,⟨Z3471,(R (R Z7488 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3783,(R Z7695 u94 94),(R u4 Z145 4)⟩,⟨Z1093,Z5083,Z1093,Z1093⟩,⟨Z2046,Z5974,Z2046,Z2046⟩,⟨(R u53 Z2810 53),(R Z7079 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R (R (R Z5250 u45 45) u102 102) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,Z6406,Z2240,Z2240⟩,⟨(R u121 Z2974 121),Z7202,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4316 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1471 u31 31),Z5405,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2489,(R Z6740 u74 74),Z2489,Z2489⟩,⟨Z3211,(R (R Z7387 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z914,(R (R Z4628 u45 45) u109 109),Z914,Z914⟩,⟨Z1818,(R (R (R Z5683 u45 45) u102 102) u109 109),Z1818,Z1818⟩,⟨Z2697,Z6917,Z2697,Z2697⟩,⟨Z3539,(R (R Z7522 u31 31) u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3829,(R (R Z7732 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z5114,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2875,(R Z7114 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z389 1),(R Z4195 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z5298,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2272 106),Z6514,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3012 57),Z7235,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4360 u91 91),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5452 u91 91) u102 102),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2560,Z6795,Z2560,Z2560⟩,⟨Z3325,Z7431,Z3325,Z3325⟩⟩,⟨⟨(R Z967 u91 91),Z4649,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5792 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,(R (R Z6945 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3582,Z7575,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37826 ok37826)
