import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s33687 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3490139) (lf 8191237162221244547104) (lf 548899)) (node (lf 3288670245) (lf 1080958476085739564) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1144031961552699470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 7010591488410552565774) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624369291) (lf 1080958477629521964) (lf 999900278654730296) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1117004865827602478) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48934106488855) (lf 1117012562409193562) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7231862348601457147924) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 1080976069681348684) (lf 8560289168072744091736) (lf 118207768879251)) (node (lf 1531963) (lf 1144014369366638646) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 7674512144379207122956) (lf 1810525) (lf 1810525)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 2214813719) (lf 131948912345095) (lf 2214813719) (lf 2214813719)) (node (lf 56630687948871) (lf 8486511182484352008250) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179297) (lf 8117504218126684389388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457327) (lf 8191147086930162090010) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 7969786163542802956324) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 981902372551442516) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693613) (lf 7674728318260832927758) (lf 7315693613) (lf 7315693613))) (node (node (lf 9664848006) (lf 126452897726510) (lf 999903577189630012) (lf 9664848006)) (node (lf 12550856883) (lf 119853479051310) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 9372063005305799114848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 828743699323617300) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 131950455947342) (lf 10268893333) (lf 10268893333)) (node (lf 499771) (lf 9150593966940080570422) (lf 499771) (lf 499771)) (node (lf 1826911) (lf 7674539165976971395084) (lf 1826911) (lf 1826911)) (node (lf 140204243271902) (lf 8191102048734865047574) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228046863) (lf 1144050653854679160) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 981896874993238092) (lf 7047028807) (lf 7047028807)) (node (lf 59930430971941) (lf 8191020979543525720078) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 7674701303260138422298) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3539315) (lf 8191327236412815376420) (lf 1630343)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080978823225868432) (lf 1144037459110920276) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523735119) (lf 5903633724897170210836) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1144014369836744758) (lf 1044957166320730172) (lf 14026940559)) (node (lf 11363716797751540088852) (lf 7527109351664846848054) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123709622509769) (lf 855765299705135124) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 7674701299961603538964) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073868939) (lf 136348502523988) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325175) (lf 918836585276473402) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 7969732107153134878732) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 7969849206241004863510) (lf 3383707) (lf 3383707))) (node (node (lf 123156108083344) (lf 8043600165833586163756) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638143177) (lf 8855401037858544992332) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 5903651735997144842254) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440973) (lf 8191345245313766752282) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384593) (lf 3539327) (lf 990888681219260464) (lf 1384593)) (node (lf 8707655931444491223180) (lf 102260219002926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981902380672499858) (lf 9371927891819419615318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057856721) (lf 8559982885914686996500) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 1080966174210916410) (lf 8560280149878373056580) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8855355989767643299894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1044959922079203408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8120901689) (lf 8560262109091584475156) (lf 8120901689) (lf 8120901689))) (node (node (lf 6241624091) (lf 1080983766262743130) (lf 6241624091) (lf 6241624091)) (node (lf 14161584323) (lf 102261292957754) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 8191183108030599725068) (lf 6510338129) (lf 6510338129)) (node (lf 3490077) (lf 7305631313796454940698) (lf 3490077) (lf 3490077))) (node (node (lf 56628003282983) (lf 9150422824656682041388) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458639373) (lf 1144026463994675276) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621465800) (lf 7305631307199385174030) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490133) (lf 7674674284960909033504) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8117504229121800667168) (lf 1335429)) (node (lf 7046832169) (lf 981879282807242796) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784583) (lf 1117012562409111630) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941675) (lf 855761998687207438) (lf 1941675) (lf 1941675))) (node (node (lf 5167751181) (lf 1144008872412823596) (lf 8560145035292481929272) (lf 5167751181)) (node (lf 11879686289) (lf 131948912164910) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8191093040436098662420) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198214) (lf 1144026464464650316) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558541550665754) (lf 8486466144289054965814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294605) (lf 8559955859918876213260) (lf 51133398294605) (lf 51133398294605)) (node (lf 1999084) (lf 7231844335302459260950) (lf 1999084) (lf 1999084))) (node (node (lf 2214780943) (lf 139647037456484) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821735768226848774) (lf 1035930175722520634) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890896033) (lf 8560262104693537964044) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 7674674281662374150170) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3441003) (lf 7674674287159932289060) (lf 565253)) (node (lf 3154468875) (lf 9150566939844758159404) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192781) (lf 1117010363385823316) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8117459183229922230286) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 136348502523950) (lf 999906875724562492) (lf 2214731791)) (node (lf 12550824083) (lf 123152013983790) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1117024657037197412) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7969822183543728963604) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 139647037456462) (lf 10805780629) (lf 10805780629)) (node (lf 34638576148527) (lf 1116992771199893558) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 8559982881516640485388) (lf 53332690001999) (lf 53332690001999)) (node (lf 1148553160883421374) (lf 8191147084731138834454) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10551960966120767406094) (lf 94563234857004) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5973352521) (lf 1117004865827618892) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 6124994650483552600078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 8560145018799807512602) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598041) (lf 3449251) (lf 828753594928267302) (lf 598041)) (node (lf 90671650296583557193433100) (lf 9372062976718496792620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728595) (lf 139646433263700) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 7674521155976508391444) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 102263507550266) (lf 8191246185913173721150) (lf 11879587985)) (node (lf 34638441930775) (lf 837769592960401462) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043033) (lf 124804905009178) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783959) (lf 7674728321559367811092) (lf 17114783959) (lf 17114783959))) (node (node (lf 119859250946186) (lf 981902375437156438) (lf 119859250946186) (lf 119859250946186)) (node (lf 12819308705) (lf 9371864826031473524794) (lf 12819308705) (lf 12819308705)) (node (lf 140202833862875) (lf 747674507984289804) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260681) (lf 8117459187627968741398) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 8486484170782192386124) (lf 6107537483) (lf 6107537483)) (node (lf 62129454243941) (lf 7231817309306648477710) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408207) (lf 738678303845810208) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646761) (lf 819749699241558060) (lf 8560145030894435418160) (lf 1646761)) (node (lf 34637904994343) (lf 102261292744750) (lf 34637904994343) (lf 34637904994343)) (node (lf 51133264076869) (lf 9371954913417183887446) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587536) (lf 7010483405318030360596) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 172051) (lf 112159112151116) (lf 8560226107782356140102) (lf 172051)) (node (lf 9076653869361651826838) (lf 981884780365332534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350227) (lf 7010402336126691033100) (lf 122610379350227) (lf 122610379350227)) (node (lf 136905775456441) (lf 5903651740395191353366) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4093911053) (lf 1144034161180262490) (lf 4093911053) (lf 4093911053)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 6510321745) (lf 972854491232043020) (lf 6510321745) (lf 6510321745)) (node (lf 3473695) (lf 8191075029336124031002) (lf 3473695) (lf 3473695))) (node (node (lf 127005875314855) (lf 7896125292435443646508) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939107644646129676) (lf 9150666036628746534988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579047833768) (lf 8191075022739054264334) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490135) (lf 882793492458733600) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3424613) (lf 8191327234213792120864) (lf 1335431)) (node (lf 12416524455) (lf 1116987273641623596) (lf 12416524455) (lf 12416524455)) (node (lf 52232104501263) (lf 1117015860944044110) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859755) (lf 999877188910546958) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 9060335662) (lf 7969930289725995352120) (lf 918813498284261508)) (node (lf 16174686353) (lf 119852807913518) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 1080987063388242016) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 7010510426915794632724) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 117656804573262) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 981884781036519478) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 7010438364923710062604) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 8117288050842128351254) (lf 2089087) (lf 2089087))) (node (node (lf 6375612431) (lf 1117019160485757030) (lf 6375612431) (lf 6375612431)) (node (lf 963880284776317062) (lf 8855473085556978401338) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714698912) (lf 5534689832924518449166) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506485) (lf 855768595756974106) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1613957) (lf 3285391) (lf 999889283538452516) (lf 1613957)) (node (lf 12550774955) (lf 8855446056262632734764) (lf 12550774955) (lf 12550774955)) (node (lf 101553901350691461164236816) (lf 1035947767908483156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 8191291195521168441358) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 100064618463286) (lf 972891874627551292) (lf 3288473613)) (node (lf 3422855189) (lf 131948912345134) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769429) (lf 9372026979807314968678) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 855765297222090772) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 119855827861588) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 9150666024534118629430) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523620447) (lf 7674566187574735667212) (lf 8523620447) (lf 8523620447)) (node (lf 8121098337) (lf 7305739397988488773654) (lf 8121098337) (lf 8121098337))) (node (node (lf 10551960982613441822734) (lf 94564711252012) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14027399367) (lf 1008918473160163404) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 7010438366023221690382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 8191246166121964421146) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253511) (lf 3219847) (lf 8191237165519779430438) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 981884780365135918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5704933395) (lf 1117024657037197396) (lf 5704933395) (lf 5704933395)) (node (lf 7584161873) (lf 6493947549655459119124) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 1008908577555300357) (lf 7674737355146901635140) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9371783759039157452854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 124806381404208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214813709) (lf 1080981567239487574) (lf 2214813709) (lf 2214813709)) (node (lf 12752191648) (lf 102261292908602) (lf 12752191648) (lf 12752191648)) (node (lf 1144037465621479638) (lf 7674638245168773726220) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162391) (lf 8560226081394077073430) (lf 3162391) (lf 3162391))) (node (node (lf 3020234789) (lf 837764093925867564) (lf 3020234789) (lf 3020234789)) (node (lf 14698520779) (lf 1008918473428697164) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 8117261024846317568014) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178833) (lf 8560036935707285307424) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597722763) (lf 94566926155820) (lf 8560262124484747264048) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 112155421147182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 9372026971011221946454) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 7969714097152671875092) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83572884127876) (lf 112159246417996) (lf 8560289158177139441734) (lf 83572884127876)) (node (lf 8120639513) (lf 1116992771199713334) (lf 8120639513) (lf 8120639513)) (node (lf 121510733373595) (lf 5682263784414951669772) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641107641) (lf 7010456384819777716246) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6241296397) (lf 1080987063388209159) (lf 6241296397) (lf 6241296397)) (node (lf 97926090784102505085681668) (lf 8855401027962940342330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 7674701295563557027852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 8191093043734633545754) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 8486421102795223040044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121509793849485) (lf 119852807913550) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 6789149494732342476814) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 999887084515196960) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597579) (lf 3408231) (lf 8560289137286418513952) (lf 1597579)) (node (lf 15637749925) (lf 963864884968865836) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 1117019159478976590) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194661) (lf 8117423154432903200782) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154255887) (lf 119855693643822) (lf 882809985133166652) (lf 3154255887)) (node (lf 483379) (lf 136347495596078) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 9150621011627589025888) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7674638249566820237332) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 8926298190) (lf 3825410069) (lf 3825410069)) (node (lf 104466155389082) (lf 9371927874227233570870) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305051) (lf 8191029985643268849676) (lf 15101305051) (lf 15101305051)) (node (lf 8523604031) (lf 738672806287671318) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375563287) (lf 1117024658043895920) (lf 6375563287) (lf 6375563287)) (node (lf 1035945575395639430) (lf 9372026955618059157562) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843875) (lf 666610814203101198) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 972862187813437466) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3391859) (lf 8191237164420267802660) (lf 581639)) (node (lf 837764100167843978) (lf 1080958476085919788) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353737) (lf 123152013983828) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 8560262105793049591822) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 1080963975053443126) (lf 990910671452045372) (lf 5436219409)) (node (lf 4093943829) (lf 1117019159478976558) (lf 4093943829) (lf 4093943829)) (node (lf 103972048137830297584173080) (lf 999877189246369806) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 7986798679) (lf 990873288056471572) (lf 7986798679) (lf 7986798679))) (node (node (lf 745499) (lf 126452897726548) (lf 745499) (lf 745499)) (node (lf 8523341879) (lf 918836584202731578) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 8560009903114404757516) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 936831191234347030) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 6863008545114027376684) (lf 6509830169) (lf 6509830169)) (node (lf 14564270277) (lf 1117004865827668044) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7969669057857863204878) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 8560226083593100328986) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 3408255) (lf 882802288551755824) (lf 1253509)) (node (lf 130304007577741) (lf 1116992771199516718) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 981902373222563926) (lf 14430134467) (lf 14430134467)) (node (lf 111225344864161882050265136) (lf 7674539170375017906196) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161191059) (lf 102263641899066) (lf 8191291225207982391364) (lf 14161191059)) (node (lf 105015777091735) (lf 8043699250522946633782) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454455960) (lf 972881979761164350) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66528440164409) (lf 8191291198819703324692) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 4093861909) (lf 1144031962157006934) (lf 4093861909) (lf 4093861909)) (node (lf 4765294659) (lf 1144016568389845050) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 8560081960708442816524) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 6789122479731647971354) (lf 3326231) (lf 3326231))) (node (node (lf 92370051022980) (lf 8264979109117012951084) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 9371954907919625748556) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 6789122473134578204686) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 8191147090228696973344) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10403045515) (lf 94566926286892) (lf 882806686598266936) (lf 10403045515)) (node (lf 1450033) (lf 1008918473160097838) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 9150593986731289870426) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 6493992585651732906004) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 981896877879017548) (lf 8191345275000580702288) (lf 1237015)) (node (lf 16711622839) (lf 100062269702198) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 6789068428839538032652) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1121531563521802424) (lf 7969687076654419230742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478164998020239933460) (lf 1144037459580928096) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 109964384813188) (lf 8855419042361449857082) (lf 109964384813188) (lf 109964384813188)) (node (lf 123710025212121) (lf 8117450174931155845132) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 792718200839471130) (lf 3522861) (lf 3522861))) (node (node (lf 2751782949) (lf 94563637772332) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 136347495596110) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 792711603769704462) (lf 909355) (lf 909355)) (node (lf 3359067) (lf 8117423164328507850784) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8117459193125526880288) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1116987273641574444) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 1008926169741606990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 7305739393590442262542) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 1116987274514333740) (lf 1044936275599523896) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1144026463994478638) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 47834326425623) (lf 1144034160576069722) (lf 47834326425623) (lf 47834326425623)) (node (lf 111830139851395718072385586) (lf 7674584206371291693076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782145171) (lf 1080976069815566412) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399027) (lf 8043744286519220420662) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555817045) (lf 7969660049559096819724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 2214813711) (lf 131950455947364) (lf 2214813711) (lf 2214813711)) (node (lf 98530627489893313900199942) (lf 8855446063959214129210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 8560226075896518934540) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506479) (lf 8560081968405024210970) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3309929) (lf 8191147092427720228900) (lf 106501)) (node (lf 3154485291) (lf 981879283478380588) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434569) (lf 1008923970718318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315497005) (lf 8191237152325639897102) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597698182) (lf 131950321729582) (lf 1044939574134423612) (lf 9597698182)) (node (lf 12282388643) (lf 1080983764853276718) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1080990361923141732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 7010591491709087449108) (lf 958565) (lf 958565))) (node (node (lf 10805780631) (lf 136348368306254) (lf 10805780631) (lf 10805780631)) (node (lf 4094124077) (lf 9371954895824997842998) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 7969687071156861091852) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204243271870) (lf 8560036930209727168534) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375530511) (lf 819749693805674540) (lf 6375530511) (lf 6375530511)) (node (lf 5436416069) (lf 1008918473160114252) (lf 5436416069) (lf 5436416069)) (node (lf 57731139018789) (lf 8559955861018387841038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7969849208440028119066) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3252619) (lf 8560262117887677497380) (lf 204817)) (node (lf 33538393350157) (lf 9371981911925203976236) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898653840) (lf 126450683117652) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523735087) (lf 6124994653782087483412) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 918836587491065914) (lf 8117450202418946539582) (lf 10805715085)) (node (lf 11363716799950563344404) (lf 837769591886659638) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 136904298930391) (lf 1022424877485293588) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 7969849205141493235732) (lf 16712130775) (lf 16712130775))) (node (node (lf 102264984453258) (lf 139646903238740) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551866551) (lf 8486421110491804434490) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523604055) (lf 8117306059743079727116) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 8117423158830949711894) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 8560262142083443769540) (lf 9150548943038434689100) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 6493947546356924235790) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 8560280126788628873242) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646737) (lf 3244417) (lf 999895880608219184) (lf 1646737)) (node (lf 1062946280693907596) (lf 963872580610506798) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51133264076883) (lf 1008923970986836054) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507057856689) (lf 6051252713483388846100) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1116994971095728186) (lf 8560289157077627813956) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 9150503894947532996662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 5682236762817187397644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 8191345242015231868948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214764557) (lf 1080983766396960858) (lf 2214764557) (lf 2214764557)) (node (lf 13624729795) (lf 1035930175722389562) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 855760899175579660) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522845) (lf 7674566195271317061658) (lf 3522845) (lf 3522845))) (node (node (lf 56628540203047) (lf 9371783753541599313964) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 8855473095452583051340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465768) (lf 7674566188674247294990) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408215) (lf 7969822190140798730272) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8191291205416773091360) (lf 1597573)) (node (lf 7046897705) (lf 1008900880974118956) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1144034160575987790) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958115) (lf 936826793187835918) (lf 1958115) (lf 1958115))) (node (node (lf 112711552835723) (lf 100064618266670) (lf 8117450199120411656248) (lf 112711552835723)) (node (lf 16174686381) (lf 136347495546926) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 9372026973210245202010) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219))) (node (node (lf 963870385950048390) (lf 1144026464598868044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 8855401025763917086774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 5682272791614206427148) (lf 6241869909) (lf 6241869909)) (node (lf 1999068) (lf 7305631311597431685142) (lf 1999068) (lf 1999068))) (node (node (lf 4228128791) (lf 1080990363332509798) (lf 4228128791) (lf 4228128791)) (node (lf 118210990497987) (lf 1080966172667314234) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709622460577) (lf 8191345237617185357836) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 7969822186842263846938) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3457387) (lf 855774093315112996) (lf 1155205)) (node (lf 3959775267) (lf 9371927868729675431980) (lf 3959775267) (lf 3959775267)) (node (lf 101553310987325458780586000) (lf 1144031961552699476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941709) (lf 8191246159524894654478) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 139646903238702) (lf 1044942872669356092) (lf 3288473615)) (node (lf 837769598262853778) (lf 1080987063388209198) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 1144046255204073572) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523817079) (lf 8117396136133673811988) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 117656670355540) (lf 12416393365) (lf 12416393365)) (node (lf 4228341815) (lf 1144014369366769718) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 6789122472035066576908) (lf 6510338135) (lf 6510338135)) (node (lf 8523817073) (lf 8560081966206000955414) (lf 8523817073) (lf 8523817073))) (node (node (lf 10551960982613844508694) (lf 94563637510188) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047094345) (lf 1144026463994495052) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 6493929531958414721038) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8117450182627737239578) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598057) (lf 3473785) (lf 855775192826740774) (lf 598057)) (node (lf 90673421238059478307651620) (lf 837769590141796398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 1080990361923141716) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7969669061156398088212) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 102263641767994) (lf 8560226103384309628990) (lf 14027071633)) (node (lf 31339772698647) (lf 8486340043499488362550) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930377) (lf 936833391532834842) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783927) (lf 7969876226739257507860) (lf 17114783927) (lf 17114783927))) (node (node (lf 981886983751221386) (lf 981902375571374166) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819243169) (lf 102260219166778) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862871) (lf 8191102043237306908684) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 9150404810258172526636) (lf 11476983971) (lf 11476983971)) (node (lf 5167996939) (lf 8855419052257054507084) (lf 5167996939) (lf 5167996939)) (node (lf 66527500755045) (lf 7305604285601620901902) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440975) (lf 7674584212968361459744) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7379454317793767374980) (lf 837764097751072812) (lf 7674728336952530599984) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 1080966172666970158) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076821) (lf 1080981565830103126) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 7231844334202947633172) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 204821) (lf 112155823800325) (lf 8191327255104513048646) (lf 204821)) (node (lf 9076653868811560468630) (lf 1008906378532208694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 7674485122781442850828) (lf 122610379350219) (lf 122610379350219)) (node (lf 136905775325369) (lf 6051225692985136201750) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241394701) (lf 123154228609120) (lf 6241394701) (lf 6241394701)) (node (lf 55530505150531) (lf 8043744288718243676218) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332555735073) (lf 990868890009960460) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490079) (lf 8560009910810986151962) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298467) (lf 8043699245025388494892) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 9372026965513663807564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621220008) (lf 8560009904213916385294) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539287) (lf 936836688792485920) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 8560262115688654241824) (lf 1597575)) (node (lf 15637749927) (lf 1144008871808499756) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 1144037459110920270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 1044913185855340558) (lf 1663147) (lf 1663147))) (node (node (lf 918828891447050372) (lf 8926167086) (lf 8191327247407931654200) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 123151745450030) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804653084887) (lf 1117015860944076896) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 8191102047635353419796) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 119855693643854) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 8486484158687564480566) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 7674521151578461880332) (lf 6510321741) (lf 6510321741)) (node (lf 8523800639) (lf 8191075027137100775446) (lf 8523800639) (lf 8523800639))) (node (node (lf 6375858209) (lf 1144040758115811430) (lf 6375858209) (lf 6375858209)) (node (lf 1035937878814244998) (lf 9150620990736868098106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1013431976446263456) (lf 5682263785514463297550) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522869) (lf 882790193923850266) (lf 3522869) (lf 3522869)))) (node (node (node (lf 122887) (lf 3457393) (lf 7969849213937586257956) (lf 122887)) (node (lf 11611234443) (lf 9150593961442522431532) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 1080983764853276756) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 8560226076996030562318) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 100064484294710) (lf 990906273405468732) (lf 5435957261)) (node (lf 4094107685) (lf 136347495727150) (lf 4094107685) (lf 4094107685)) (node (lf 66526426865689) (lf 9372063008604333998182) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800679) (lf 882786895388966932) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 123154228576340) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 9372026953419035902006) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 7969714092754625363980) (lf 52232909938767) (lf 52232909938767)) (node (lf 1729451534196801632) (lf 8191183113528157863958) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 1318945) (lf 1080958476085477420) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 112156897607756) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 7231799294908138962958) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 7969930273233320935450) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384583) (lf 3416479) (lf 828759092486406192) (lf 1384583)) (node (lf 97318390292621) (lf 1008906378532012078) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1144046255204073556) (lf 6107619411) (lf 6107619411)) (node (lf 7584161841) (lf 6789095454835348815892) (lf 7584161841) (lf 7584161841))) (node (node (lf 10134659219) (lf 1008908577555300359) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 918834384776822838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867454570648) (lf 990888681689284656) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 4093911067) (lf 1080981567373705302) (lf 4093911067) (lf 4093911067)) (node (lf 12752126112) (lf 1035930175722340410) (lf 12752126112) (lf 12752126112)) (node (lf 139653010940122) (lf 7969786150348663422988) (lf 139653010940122) (lf 139653010940122)) (node (lf 3211543) (lf 8191327228716233981974) (lf 3211543) (lf 3211543))) (node (node (lf 6778331173) (lf 837764094328520748) (lf 6778331173) (lf 6778331173)) (node (lf 14698504387) (lf 8486511192379956658252) (lf 14698504387) (lf 14698504387)) (node (lf 66527500738633) (lf 8191048001141289992206) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 792721499374354464) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10403029131) (lf 981879285692973100) (lf 8560280138883256778800) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 112155823800366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 1008926170010091610) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958563) (lf 8117288049742616723476) (lf 958563) (lf 958563))) (node (node (lf 83572884127876) (lf 963882476215304197) (lf 8117540284307098763344) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 1144014369366589494) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245066907) (lf 5903624713299868942348) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 7231817313704694988822) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241624085) (lf 1117015860944044037) (lf 6241624085) (lf 6241624085)) (node (lf 97926681115941660810297348) (lf 8265123232001670463546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510288929) (lf 7969849200743446724620) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 6789149501329412243482) (lf 3375405) (lf 3375405))) (node (node (lf 1035927981128999046) (lf 8855355984270085161004) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510062301381) (lf 123151745450062) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 747675607495917582) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 1044923081459990560) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 747687702123823140) (lf 1335443)) (node (lf 12416589993) (lf 8855401020266358947884) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 1117024657037197390) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 8191210130727875624974) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 123154228576302) (lf 936853181466918972) (lf 5301985295)) (node (lf 417827) (lf 139646433132590) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 9371981940512506298464) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 8117360107336654782484) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 126452763508814) (lf 5972893717) (lf 5972893717)) (node (lf 102816283967642) (lf 1008906378800791606) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 5903651734897633214476) (lf 14832853197) (lf 14832853197)) (node (lf 115457101795695841518534718) (lf 8191093041535610290198) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228079631) (lf 1144046255673950320) (lf 4228079631) (lf 4228079631)) (node (lf 1646665) (lf 9372062984415078187066) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 7010429358823966933006) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 990876586591354906) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1171591) (lf 3424627) (lf 8560172045895129923620) (lf 1171591)) (node (lf 1417261) (lf 1116987273641754668) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 1035951066443415636) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735143) (lf 8191345238716696985614) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 1080963973643681799) (lf 999917870841004092) (lf 9731956877)) (node (lf 7852040213) (lf 1117024657037197358) (lf 7852040213) (lf 7852040213)) (node (lf 103972048106303450790821912) (lf 1022407285298987028) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798647) (lf 999880487445430292) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107389979) (lf 131950321729620) (lf 6107389979) (lf 6107389979)) (node (lf 8523341871) (lf 7896125300132025040954) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 6493992581253686394892) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 972859988790181910) (lf 3449251) (lf 3449251))) (node (node (lf 6509830169) (lf 7527091331768779194412) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 1144026463994544204) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 8117243010447808053262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 8117540254620284813338) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384581) (lf 3441023) (lf 891809487940714544) (lf 1384581)) (node (lf 130303739076749) (lf 1144014369366392878) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 8486484176279750525014) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 7969687075554907602964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 1035930175722176517) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 135802505339063) (lf 8265060179407863906358) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 999903577525436478) (lf 1794139) (lf 1794139)) (node (lf 8121131097) (lf 8560226080294565445652) (lf 8121131097) (lf 8121131097))) (node (node (lf 6241345557) (lf 119855693725786) (lf 6241345557) (lf 6241345557)) (node (lf 5570617411) (lf 963872580610719802) (lf 5570617411) (lf 5570617411)) (node (lf 6510338141) (lf 828739301277106188) (lf 6510338141) (lf 6510338141)) (node (lf 3375389) (lf 720660606801412122) (lf 3375389) (lf 3375389))) (node (node (lf 94569074278532) (lf 837764095402262572) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140421) (lf 1035940071327170636) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 720654009731645454) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 8560081971703559094304) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11476787339) (lf 94567060504620) (lf 936849882932019256) (lf 11476787339)) (node (lf 26941189365801) (lf 112156897542190) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 9371954915616207143002) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 6789140490831622602772) (lf 974899) (lf 974899))) (node (node (lf 5838675991) (lf 1008918475777507404) (lf 8560280156475442823248) (lf 5838675991)) (node (lf 16711622825) (lf 1035927976699134006) (lf 16711622825) (lf 16711622825)) (node (lf 999920078253801626) (lf 666609714691473420) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1121531562716496056) (lf 8117261029244364079126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478164998020239933452) (lf 1144037459715145824) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 112163408068740) (lf 9150566947541339553850) (lf 112163408068740) (lf 112163408068740)) (node (lf 123710025212113) (lf 8191237151226128269324) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359023) (lf 7674638252865355120666) (lf 3359023) (lf 3359023))) (node (node (lf 3288670247) (lf 981879282807193644) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 139646433132622) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 7674638246268285353998) (lf 811083) (lf 811083)) (node (lf 3391835) (lf 8191210140623480274976) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 8191246169420499304480) (lf 1138821)) (node (lf 7046766629) (lf 1144008871808450604) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 119853479051342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 8191183109130111352846) (lf 1941731) (lf 1941731))) (node (node (lf 1155085) (lf 1116987274648551468) (lf 7969849224932702535736) (lf 1155085)) (node (lf 11879686313) (lf 5637783598) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 9150621008329054142554) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 7969732111551181389844) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 1117004866700378188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638710399003) (lf 8265105215404137693238) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555817037) (lf 8117234002149041668108) (lf 53332555817037) (lf 53332555817037)) (node (lf 16443613405) (lf 720658407778156566) (lf 16443613405) (lf 16443613405))) (node (node (lf 4228128795) (lf 136348368306276) (lf 4228128795) (lf 4228128795)) (node (lf 98531217785703672605851654) (lf 9150593969139103825978) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 8117540246923703418892) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522863) (lf 828746997858500634) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3359083) (lf 828752495416639524) (lf 172037)) (node (lf 3959791659) (lf 8486484153190006341676) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 117654455763028) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974509) (lf 7674737325460087685134) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 131950455947310) (lf 972885277557686332) (lf 1187857)) (node (lf 12282388627) (lf 1117012562409111598) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1117019159478976612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958549) (lf 7231952420594004721684) (lf 958549) (lf 958549))) (node (node (lf 12416393367) (lf 136348502523982) (lf 12416393367) (lf 12416393367)) (node (lf 499757) (lf 1035927976699265078) (lf 499757) (lf 499757)) (node (lf 69825498701915) (lf 8117261023746805940236) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204243140798) (lf 792716001816215574) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375858199) (lf 837764092583591980) (lf 6375858199) (lf 6375858199)) (node (lf 5973286981) (lf 112156897558604) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 5682272792713718054926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 8117423161029972967450) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3408249) (lf 8560289139485441769508) (lf 335889)) (node (lf 33538124849165) (lf 9150666019036560490540) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069898621072) (lf 131948912345172) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7449731119) (lf 6789077440436839301140) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 918836587625283642) (lf 7674737351848366751806) (lf 11879456909)) (node (lf 1499191) (lf 8043618185729653817398) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 999880487781253140) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130743) (lf 8117423157731438084116) (lf 16712130743) (lf 16712130743))) (node (node (lf 119857170497674) (lf 139646433132551) (lf 119857170497674) (lf 119857170497674)) (node (lf 139650796044470) (lf 8855355991966666555450) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604047) (lf 8191093036038052151308) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 8191210135125922136086) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 819749696892747820) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 693632411967373326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 8560289133987883630618) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384601) (lf 94566925844524) (lf 1044931877553012784) (lf 1384601)) (node (lf 1062944631225090188) (lf 981886979388424238) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369477) (lf 8855446079352376918102) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057660081) (lf 6493974571253223391252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1116994971229945914) (lf 8117504250012521594950) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9371864823832450269238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 5903597691702104670220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 113643491687329514818043960) (lf 8560280123490093989908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4093911061) (lf 1117012563281772634) (lf 4093911061) (lf 4093911061)) (node (lf 14161600707) (lf 1080966172667183162) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 882782497342455820) (lf 6510338081) (lf 6510338081)) (node (lf 3408159) (lf 7969714100451206758426) (lf 3408159) (lf 3408159))) (node (node (lf 88859811084653856798556166) (lf 918828887218683948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344237589254090412032012) (lf 9150621000632472748108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080992019110232232) (lf 7969714093854136991758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424599) (lf 8191183119025716002848) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3375461) (lf 8560226086891635212320) (lf 1138823)) (node (lf 11342766245) (lf 94564711563308) (lf 11342766245) (lf 11342766245)) (node (lf 61029271347279) (lf 123152013983822) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958091) (lf 972855590743670798) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 102263641554990) (lf 7969885253729721565240) (lf 112711552868493)) (node (lf 132503030833297) (lf 139646433083438) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 9372063002007264231514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 6789149498030877360148) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 8926167118) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 9150548930943806783542) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 5903633720499123699724) (lf 6241869901) (lf 6241869901)) (node (lf 1933532) (lf 7674566193072293806102) (lf 1933532) (lf 1933532))) (node (node (lf 6375612439) (lf 1080990363466727526) (lf 6375612439) (lf 6375612439)) (node (lf 127008023060679) (lf 1116994970223149114) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714764496) (lf 8560280119092047478796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 8117396139432208695322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3506539) (lf 936838887815741476) (lf 1220741)) (node (lf 3959775243) (lf 1008900881242652716) (lf 3959775243) (lf 3959775243)) (node (lf 101553901283135817486237712) (lf 1008926169741606996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941677) (lf 8560181040999756775438) (lf 1941677) (lf 1941677))) (node (node (lf 5435957263) (lf 139647037456430) (lf 972886377069330492) (lf 5435957263)) (node (lf 3825623061) (lf 1117015860944044078) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 1144050653250650212) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 8191183112428646236180) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 117656804573268) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 8855473083357955145782) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701903) (lf 720652910220017676) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523817057) (lf 828744798835245078) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551960982613844508686) (lf 981879282806931500) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 7047159881) (lf 963882476215369804) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 6789077437138304417806) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 8191237158922709663770) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869320014184452) (lf 3539321) (lf 972868784883204134) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 918834384642424878) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107603027) (lf 1117019159478976596) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 8117243013746342936596) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 963872583899070522) (lf 8191327250706466537534) (lf 14027202705)) (node (lf 34638307581975) (lf 8855274924974350483510) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 972862188551864346) (lf 136904298930329) (lf 136904298930329)) (node (lf 16577781975) (lf 8117450179329202356244) (lf 16577781975) (lf 16577781975))) (node (node (lf 981886983751221386) (lf 1008923973335646294) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416589985) (lf 981886979388588090) (lf 12416589985) (lf 12416589985)) (node (lf 140202699612375) (lf 792710504258076684) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326217) (lf 8117504223624242528278) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 9150566957436944203852) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 7674539167076483022862) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 8191093047033168429088) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812062219) (lf 918828890909671468) (lf 8117450194722365145136) (lf 1812062219)) (node (lf 34637904994319) (lf 1116994970222805038) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972254741) (lf 1144031961552814166) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 7305631310497920057364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704458261) (lf 112159112200268) (lf 8560262136579375169606) (lf 5704458261)) (node (lf 1515577) (lf 100062269653046) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 8117206980551277395980) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238745) (lf 6493947550754970746902) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241624097) (lf 123154362826848) (lf 6241624097) (lf 6241624097)) (node (lf 55530505183301) (lf 8265105217603160948794) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321697) (lf 999876089398919180) (lf 6510321697) (lf 6510321697)) (node (lf 3522847) (lf 738675005310926874) (lf 3522847) (lf 3522847))) (node (node (lf 819747502366670982) (lf 8265060173910305767468) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121510062301387) (lf 9372062994310682837068) (lf 121510062301387) (lf 121510062301387)) (node (lf 909421) (lf 6125057700878335901710) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 972865486348320800) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 8191345248612301635616) (lf 1204363)) (node (lf 11879653541) (lf 8043744281021662281772) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 131948912345166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1071986468854513834) (lf 7674701296663068655630) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 918828891648401540) (lf 117656670355502) (lf 8560262128882793775160) (lf 918828891648401540)) (node (lf 1466419) (lf 6711574574) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1144037459110953056) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 792714902304587796) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 119855827861582) (lf 5972893719) (lf 5972893719)) (node (lf 104466155454634) (lf 8855419040162426601526) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241820749) (lf 7969669056758351577100) (lf 6241820749) (lf 6241820749)) (node (lf 8523735135) (lf 8560009908611962896406) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812127759) (lf 1144040758250029158) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 9371981919621785370682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 5903624714399380570126) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359031) (lf 891797393312808986) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3482023) (lf 8191210142822503530532) (lf 188423)) (node (lf 12550758563) (lf 9371954890327439704108) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353741) (lf 1117012562409111636) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523751535) (lf 8117540248023215046670) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 100064484425782) (lf 999913472794427452) (lf 3288604689)) (node (lf 4094107669) (lf 139646433263662) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769369) (lf 9372063014101892137072) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 936830091722719252) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 8926298196) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9372062982216054931510) (lf 4228309039) (lf 4228309039)) (node (lf 69825364451415) (lf 8117288045344570212364) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 855766396733718550) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 1116987273641312300) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 1035940071327039564) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 7305586271203111387150) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 8117504225823265783834) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 3359103) (lf 7010591507102250238000) (lf 1646727)) (node (lf 95119232770189) (lf 100062269456430) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586579) (lf 1144050653250650196) (lf 6107586579) (lf 6107586579)) (node (lf 62129454063665) (lf 693635710502256660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 7969930296323065118788) (lf 10403094675)) (node (lf 105015777091763) (lf 918834385179476022) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117012018962432152) (lf 101161714024504) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121147481) (lf 7969930269934786052116) (lf 8121147481) (lf 8121147481))) (node (node (lf 6241394715) (lf 1117010364258517078) (lf 6241394715) (lf 6241394715)) (node (lf 104465954111648) (lf 1080966172667134010) (lf 104465954111648) (lf 104465954111648)) (node (lf 139653010940118) (lf 8117360102938608271372) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277079) (lf 8560289131788860375062) (lf 3277079) (lf 3277079))) (node (node (lf 6778363941) (lf 7896044227642150830124) (lf 6778363941) (lf 6778363941)) (node (lf 14698504331) (lf 8855446073854818779212) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738601) (lf 8559982882616152113166) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260753) (lf 7674638256163890004000) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11476770955) (lf 981879282806915079) (lf 8560289146082511536176) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 963882476215304238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762974726248130400632852) (lf 8486511200076538052698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 8191075026037589147668) (lf 958547) (lf 958547))) (node (node (lf 10000416900) (lf 963882479369502796) (lf 8191327260602071187536) (lf 10000416900)) (node (lf 12416639145) (lf 981884780365381686) (lf 12416639145) (lf 12416639145)) (node (lf 122610245001371) (lf 6051198665889813790732) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933528) (lf 7305604289999667413014) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6241624077) (lf 1117015861816655968) (lf 6241624077) (lf 6241624077)) (node (lf 97926681115943860034904068) (lf 981886980059775034) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510223393) (lf 8117423153333391573004) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 8117315074638915878938) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981061849222) (lf 9150503889449974857772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 126450682986574) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007727) (lf 7305658328797149446158) (lf 1007727) (lf 1007727)) (node (lf 3293529) (lf 7674701306558673305632) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 8560036937906308562980) (lf 1597587)) (node (lf 15637815465) (lf 9150548925446248644652) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1144046255204073550) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 8560145012202737745934) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 8926298158) (lf 972881979022753852) (lf 79174434898054)) (node (lf 417811) (lf 981902372551442478) (lf 417811) (lf 417811)) (node (lf 9076798002144061571270) (lf 9150666047623862812768) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 8191147083631627206676) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972959257) (lf 126452897726542) (lf 5972959257) (lf 5972959257)) (node (lf 855786745484361882) (lf 8486511180285328752694) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 6789095450437302304780) (lf 15101305037) (lf 15101305037)) (node (lf 140204310257855) (lf 6789149499130388987926) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375563279) (lf 1144046255808168048) (lf 6375563279) (lf 6375563279)) (node (lf 4899528773) (lf 112155823816780) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 7674512145478718750734) (lf 1859779) (lf 1859779)) (node (lf 3522871) (lf 999883785980313626) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3473779) (lf 8191291207615796346916) (lf 1237127)) (node (lf 24741897609229) (lf 1144008871808630828) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653896) (lf 1080987063388209236) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7449927759) (lf 8560289127390813863950) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 1080963975187660854) (lf 1044953867785797692) (lf 10805715087)) (node (lf 11363716799950966112292) (lf 1144046255204073518) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 103972048137830297584074776) (lf 81370504724500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 1044916484390223892) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 131950455947348) (lf 6107389979) (lf 6107389979)) (node (lf 12819325111) (lf 8043699252721969889338) (lf 12819325111) (lf 12819325111)) (node (lf 8523604059) (lf 6789140486433576091660) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 999881586957058070) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 819749695819005996) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 8043744298613848326220) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 8191029986742780477454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 8191327230915257237530) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 3473791) (lf 936845484885508144) (lf 1646725)) (node (lf 792728653582860428) (lf 918836583665713198) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 8855419057754612645974) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 8117261028144852451348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 1035930175722176519) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 101717107859607) (lf 918834386253217846) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 972885279906660420) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121032793) (lf 8117540251321749930004) (lf 8121032793) (lf 8121032793))) (node (node (lf 4093861901) (lf 1035947769988956250) (lf 4093861901) (lf 4093861901)) (node (lf 13356277955) (lf 981886979388637242) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 7010591487311040937996) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 7010483408616565243930) (lf 3391773) (lf 3391773))) (node (node (lf 94569275629700) (lf 8486340038001930223660) (lf 94569275629700) (lf 94569275629700)) (node (lf 44535388872717) (lf 1080976068271964236) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7010483402019495477262) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424597) (lf 828750296393383968) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13624270987) (lf 1035922481355735084) (lf 972878680487854136) (lf 13624270987)) (node (lf 62125695688749) (lf 1035940071326973998) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1035947767908565082) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 738671706776043540) (lf 811091) (lf 811091))) (node (node (lf 5838921751) (lf 112159112331340) (lf 8191345279398627213400) (lf 5838921751)) (node (lf 16711622809) (lf 1080963973643927606) (lf 16711622809) (lf 16711622809)) (node (lf 990912328639266970) (lf 7010429357724455305228) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1121530463204868280) (lf 8191048005539336503318) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164998019837231116) (lf 126452763508836) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 112163609419908) (lf 9371927876426256826426) (lf 112163609419908) (lf 112163609419908)) (node (lf 123710025212065) (lf 8560172032700990390284) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408175) (lf 7969786158045244817434) (lf 3408175) (lf 3408175))) (node (node (lf 3825541159) (lf 1008900880974069804) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 981902372551442510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 8191147080333092323342) (lf 811051) (lf 811051)) (node (lf 3440987) (lf 8560145022098342395936) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 7969930276531855818784) (lf 1204357)) (node (lf 3825606697) (lf 963864884029325356) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 1080983764853276750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941707) (lf 8560117990604973473806) (lf 1941707) (lf 1941707))) (node (node (lf 5167521805) (lf 1144008872278605868) (lf 8191210153817619808312) (lf 5167521805)) (node (lf 132503030833321) (lf 123151745400878) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151174) (lf 9371981937213971415130) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 8117306064141126238228) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 1117004866834595916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 963870382527004726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 8191020978444014092300) (lf 6510321755) (lf 6510321755)) (node (lf 16376496348) (lf 7010483406417541988374) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375612443) (lf 139646903238756) (lf 6375612443) (lf 6375612443)) (node (lf 98531217821732469624815622) (lf 9371954898024021098554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961569) (lf 8191327223218675843084) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 7010591495007622332442) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3391851) (lf 7010591500505180471332) (lf 303109)) (node (lf 3959808043) (lf 8855419034664868462636) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434513) (lf 1080981565829988436) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 7969885230639977381902) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140973581) (lf 136348368306222) (lf 990899676335603772) (lf 1140973581)) (node (lf 12550824099) (lf 1144034160575987758) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 1144040757645852772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 7674674278363839266836) (lf 2040053) (lf 2040053))) (node (node (lf 14563877015) (lf 139646903238734) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 1080963973644058678) (lf 1564735) (lf 1564735)) (node (lf 6510338139) (lf 8191048000041778364428) (lf 6510338139) (lf 6510338139)) (node (lf 140203706269886) (lf 7674638250666331865110) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375858191) (lf 918828887084220460) (lf 6375858191) (lf 6375858191)) (node (lf 7047028805) (lf 1080976068271784012) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 8191210137324945391642) (lf 3473723) (lf 3473723)))) (node (node (node (lf 335897) (lf 3424633) (lf 792724797909237798) (lf 335897)) (node (lf 59926403915789) (lf 9372026947921477763116) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609772716176) (lf 136347495727188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194343) (lf 7010438369321756573716) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 102263641718842) (lf 7969885257028256448574) (lf 14026940557)) (node (lf 34638441930791) (lf 8264979114614571089974) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043081) (lf 84669039607834) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783975) (lf 8191210134026410508308) (lf 17114783975) (lf 17114783975))) (node (node (lf 119859250946194) (lf 139647037456468) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819308721) (lf 9150503897146556252218) (lf 12819308721) (lf 12819308721)) (node (lf 123710025195735) (lf 8560027917512914272268) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 8486322023603420708908) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 981896875664425036) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 7010456380421731205134) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 6125057710773940551712) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646745) (lf 94567060062252) (lf 7969849220534656024624) (lf 1646745)) (node (lf 1062946280693858444) (lf 1008908577555300398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 9150593984532266614870) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 720657308266528788) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 1144016568994218042) (lf 8191291226307494019142) (lf 1220629)) (node (lf 9076626847213796245654) (lf 100061195911222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 639588116927201292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905775456473) (lf 8560289130689348747284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6241394709) (lf 1144034161046044762) (lf 6241394709) (lf 6241394709)) (node (lf 8338874188302428700867) (lf 1116994970223018042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321753) (lf 936825693676208140) (lf 6510321753) (lf 6510321753)) (node (lf 3440927) (lf 8117288053041151606810) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120682653817520134) (lf 918828887621337132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947084) (lf 9371981929517390020684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 8117288046444081840142) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473751) (lf 855771894291857440) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 8117540257918819696672) (lf 1204359)) (node (lf 11879653543) (lf 1080958476085788716) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 1080987063388209230) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958059) (lf 990869989521588238) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 112159112134702) (lf 8560181064089500958776) (lf 774698310208405636)) (node (lf 16174686377) (lf 117653516222510) (lf 16174686377) (lf 16174686377)) (node (lf 122610110882003) (lf 1035951066443448416) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 747678906030800916) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 9060384846) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 8265123229802647207990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767885) (lf 675616913946230796) (lf 53332555767885) (lf 53332555767885)) (node (lf 16376496348) (lf 7969714098252183502870) (lf 16376496348) (lf 16376496348))) (node (node (lf 4228128783) (lf 1117019160351539302) (lf 4228128783) (lf 4228128783)) (node (lf 127008023044291) (lf 1144016568390025274) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764448) (lf 8560289126291302236172) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473717) (lf 8191183115727181119514) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1351813) (lf 3539307) (lf 972867685371576356) (lf 1351813)) (node (lf 11611234467) (lf 8486511174787770613804) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461298454544) (lf 119853479051348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 8117504219226196017166) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 837769595309211702) (lf 999907975236206652) (lf 2214731789)) (node (lf 4094058533) (lf 1144037459110920238) (lf 4094058533) (lf 4094058533)) (node (lf 66526963769431) (lf 9150666050922397696102) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 8560117993903508357140) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 119855693643860) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 9150620988537844842550) (lf 4228341807) (lf 4228341807)) (node (lf 6510338127) (lf 7010483400919983849484) (lf 6510338127) (lf 6510338127)) (node (lf 8523751521) (lf 7010591492808599076886) (lf 8523751521) (lf 8523751521))) (node (node (lf 10551960982613844475918) (lf 1008900880973807660) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 13490512069) (lf 981896874993287244) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 675618013457858574) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 7969885237237047148570) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3187075) (lf 990883183661121574) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 100061195714606) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5704933443) (lf 1144040757645852756) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 5903651739295679725588) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252850316) (lf 981886982408585274) (lf 8560262132181328658494) (lf 7674638256168252850316)) (node (lf 93696104730989123407855654) (lf 9150422830154240180278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570696) (lf 124805576097828) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781943) (lf 8191237155624174780436) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214813717) (lf 117656670470230) (lf 2214813717) (lf 2214813717)) (node (lf 12752191664) (lf 1008908577555464250) (lf 12752191664) (lf 12752191664)) (node (lf 123160269373654) (lf 7231916387398939181068) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522827) (lf 8191291199919214952470) (lf 3522827) (lf 3522827))) (node (node (lf 6778298403) (lf 7527109346167288709164) (lf 6778298403) (lf 6778298403)) (node (lf 13758980291) (lf 9371927886321861476428) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 7969687072256372719630) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490127) (lf 6789149504627947126816) (lf 3490127) (lf 3490127)))) (node (node (node (lf 80396297311661228071944203) (lf 94567060324396) (lf 8117504237917893689392) (lf 80396297311661228071944203)) (node (lf 34637770711055) (lf 1144016568389681198) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132995510293) (lf 9150666042126304673878) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 7674566191972782178324) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 696341) (lf 112155823800327) (lf 8191345269503022563398) (lf 696341)) (node (lf 8120639543) (lf 1080963973643878454) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 8190993956846249820172) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 693636810013884438) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4093812749) (lf 1080987063388209157) (lf 4093812749) (lf 4093812749)) (node (lf 55531042086981) (lf 8486466146488078221370) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 1044912086343712780) (lf 6510288977) (lf 6510288977)) (node (lf 3227943) (lf 8117306067439661121562) (lf 3227943) (lf 3227943))) (node (node (lf 1035920284480454790) (lf 918828888695078956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 117653516222542) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 8191093037137563779086) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 990879885126238240) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3539301) (lf 8560280130087163756576) (lf 1335435)) (node (lf 12416524453) (lf 8265105209906579554348) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929432590) (lf 139646433263694) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 7969849201842958352398) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 117656804573230) (lf 8560289150480558047288) (lf 1171471)) (node (lf 450611) (lf 131948912214062) (lf 450611) (lf 450611)) (node (lf 135804250415255) (lf 8855473106447699329120) (lf 135804250415255) (lf 135804250415255)) (node (lf 1108019663920054450) (lf 7231916391796985692180) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214797333) (lf 123154362794062) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454618) (lf 9150566945342316298294) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709890977997) (lf 8117243009348296425484) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523735103) (lf 6125057705276382412822) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228079639) (lf 1117024657909678192) (lf 4228079639) (lf 4228079639)) (node (lf 1035945575462789254) (lf 9150666026733141884986) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 827491) (lf 6124985643284297842702) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 936833390257602586) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3359091) (lf 7674728330355460833316) (lf 319495)) (node (lf 12550758539) (lf 1035922479141126188) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 1144034160575987796) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211023) (lf 8191327224318187470862) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 1080963973643681797) (lf 1044949469739221052) (lf 5436088337)) (node (lf 3825508373) (lf 1080990361923141678) (lf 3825508373) (lf 3825508373)) (node (lf 103971162662587912732344344) (lf 693631315072991244) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 972858889278554132) (lf 8523800631) (lf 8523800631))) (node (node (lf 483355) (lf 126452763508820) (lf 483355) (lf 483355)) (node (lf 69823216672815) (lf 918836583800078394) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376087639) (lf 8191075021639542636556) (lf 6376087639) (lf 6376087639)) (node (lf 3195139) (lf 891795194289553430) (lf 3195139) (lf 3195139))) (node (node (lf 794657) (lf 1144008871808188460) (lf 794657) (lf 794657)) (node (lf 14027399365) (lf 1080976068271833164) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 7674521152677973508110) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 8191291202118238208026) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 3383707) (lf 855780690384879664) (lf 1187973)) (node (lf 97318390243469) (lf 1080963973643681838) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8265123247394833252438) (lf 14698602707) (lf 14698602707)) (node (lf 7583965233) (lf 7231817312605183361044) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013707411) (lf 102263507681338) (lf 8117504248913009967172) (lf 12013707411)) (node (lf 105015777091751) (lf 7896125297933001785398) (lf 105015777091751) (lf 105015777091751)) (node (lf 9150593986187843141784) (lf 990893079735795768) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147449) (lf 8117504222524730900500) (lf 8121147449) (lf 8121147449))) (node (node (lf 1812111373) (lf 1144031962022789206) (lf 1812111373) (lf 1812111373)) (node (lf 12349472928) (lf 1116994970222968890) (lf 12349472928) (lf 12349472928)) (node (lf 139652943790294) (lf 8191147079233580695564) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293463) (lf 6493974574551758274586) (lf 3293463) (lf 3293463))) (node (node (lf 774711505958748292) (lf 8043618180232095678508) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 981896882577490058) (lf 9150593979034708475980) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108807751488355205487591464) (lf 6493974567954688507918) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342673) (lf 8117360113933724549152) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13624254603) (lf 1008900883457245228) (lf 855785088431390776) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 981896874993221678) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726246480931749908) (lf 8855446081551400173658) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 8560009907512451268628) (lf 974947) (lf 974947))) (node (node (lf 10201768068) (lf 963882479503720524) (lf 8560262142076933308496) (lf 10201768068)) (node (lf 12416639129) (lf 1008906378532257846) (lf 12416639129) (lf 12416639129)) (node (lf 999920078253867210) (lf 6493920523659648335884) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1121531563521933496) (lf 7674539171474529533974) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164982626674442252) (lf 1117015860944044039) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 918844288368394372) (lf 8486484160886587736122) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106389051217826615441096736) (lf 8191210129628363997196) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3457325) (lf 8560036932408750424090) (lf 3457325) (lf 3457325))) (node (node (lf 1384489) (lf 9371864818334892130348) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 131948912214094) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 8191102044336818536462) (lf 909387) (lf 909387)) (node (lf 3342681) (lf 7969849211738563002400) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597603) (lf 3506535) (lf 792723698397610020) (lf 1597603)) (node (lf 15637881001) (lf 9371909854331165917228) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 1144050653250650190) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 7305793436785970806798) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 126452763508782) (lf 990896377800671292) (lf 79174434898054)) (node (lf 3959873587) (lf 1117010363385823278) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 9372026976508780085344) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 991349) (lf 8560081965106489327636) (lf 991349) (lf 991349))) (node (node (lf 5973155865) (lf 131950321729614) (lf 5973155865) (lf 5973155865)) (node (lf 4094124077) (lf 8855446061760190873654) (lf 4094124077) (lf 4094124077)) (node (lf 123160135155916) (lf 693631312455745548) (lf 123160135155916) (lf 123160135155916)) (node (lf 140203773386943) (lf 747680005542428694) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375858203) (lf 1144050653720461432) (lf 6375858203) (lf 6375858203)) (node (lf 5436416071) (lf 963882476215320652) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 8117234003248553295886) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 1044919782925107226) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1368199) (lf 3506547) (lf 8560226089090658467876) (lf 1368199)) (node (lf 33538393350181) (lf 8855473077860397006892) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229187940496) (lf 1117015860944044116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449927727) (lf 5682272796012252938260) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 1116992772072472630) (lf 1044956066809086012) (lf 11879456911)) (node (lf 11363716799950966112276) (lf 1144050653250650158) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 103972048137830297449857048) (lf 124804502355988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114800375) (lf 7231979442191768993812) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868947) (lf 136348368306260) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 8265060181606887161914) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 738667308729532428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 7674701301061115166742) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 7896026213243641315372) (lf 15100813457) (lf 15100813457)) (node (lf 15638077641) (lf 8265105227498765598796) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 8559964868217642598414) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 8560262112390119358490) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253521) (lf 3506559) (lf 972874282441343024) (lf 1253521)) (node (lf 1062946280693907620) (lf 102259816349742) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 8191048004439824875540) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 8191345268403510935620) (lf 14161207443)) (node (lf 105015642841255) (lf 8486421108292781178934) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 1044942873944719428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121032761) (lf 8191327227616722354196) (lf 8121032761) (lf 8121032761))) (node (node (lf 6241345549) (lf 1035947770123173978) (lf 6241345549) (lf 6241345549)) (node (lf 13624713411) (lf 1008908577555513402) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 8117396131735627300876) (lf 6510338137) (lf 6510338137)) (node (lf 3473693) (lf 7231844337501482516506) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 8855274919476792344620) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 1117004865827799116) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835915977) (lf 7231844330904412749838) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 7305739403486046912544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11476885643) (lf 1080958477495304236) (lf 990893079265771576) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 1080976068271767598) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 1080983764853358682) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7010501419716539875348) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 1035940073407561804) (lf 8560280160873489334360) (lf 84023517546404981246148614)) (node (lf 1116994424628641944) (lf 1116992771199762486) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 999919527894007962) (lf 7231790286609372577804) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1040507) (lf 8559982887014198624278) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020239884300) (lf 131950321729636) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1630279) (lf 1008908577824047162) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 7969930265536739541004) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440943) (lf 8117360110635189665818) (lf 3440943) (lf 3440943))) (node (node (lf 7046766631) (lf 94564711514156) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 1117010363385823310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 8560081961807954444302) (lf 614443) (lf 614443)) (node (lf 3473755) (lf 8117450185926272122912) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p33687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf401f82ea9bbf377c78481951ebd490628a836f1f5548fe6e98da102ae33ba91ecf671e2206546f3523b801a003c0a24fab9d9a3eac0ab8d78a473166431f86bb24711e8642b87a1222948e60f185b08e831d043d052378b2e20343c585a7057a171c17686f6a46b1afc90b523384f219aa918c78f0eef20d43bb522f805600c421a8406a233089c88c522d8c8e19aa915c4530a6a138284cd099214548a641a87cca133168c84c5227a44a34b40ab8f5aa44b053c0b18d1ea4471c0c1138329060d48862c581c0a43f0af4409c813106a1e3a90ec81110921dd290dc28b04cd4866307866ca33f1e043d35141a2821a0a13ac63f0d76078c8cf82748ef7215c3bd52178c921c8a130c02b005e19ac3078260a42b191c2df52138d86130c37a521185f21b1437b51f5906a204a3a3c8430e8e0132217c42f23ea0132907c12500d51d4642787509073214c41c8682a41b1204488520b887601aa3ccc8490f314826351883b909220ec3415207903a1e9a8c9c6b9090e464c2d75205826203240355203819601aa900c1b306ad47fe3338356a3fb149462c51fb8fb211d24b6c96b12da01aa8fccb8f16560ca455a51f7a23a1e5a3a4c04d0e921fca8fad1f50e8d1fc63f891f590861f4a8f9c987131201aa0a4c13300d5051e0a48015028d47c6148828f00d547be089811f091147b6185876709cd1f9617582e301b6049408347698e020a7c09e912309c21d9e3d587af1005122e3b484170ade15d424581af0fca21243b347698f961f3442488350fca1da42458573035d47ae363864b0e45476635e91d8a3d321243f251c5a38a1c8a8f3c80b0f9d4796066806aa2971c0c09d850d2295478e3d787aaa3c31e6c40ec8351039477e2a484f6a3171c0c196918aa3bb1c0c09e852709c51f1e42b87c6a32b16648ca51db817e027a8ecc0fd05a5475e1c085aea3ab0c543458708a3a7189438451398a26188c0449138a3a302241b783e8a39f0eec03551ab83c609da883d1050636441c15382a9235544b6385870d0d1644b28e6c749009944163098235046e44128e5c601082a209e41388530f9147263fa879f900a1e7a8e3c45309111d063a08772a38b1a4418a482b905618028e1c6490e4146fe28c91bf2383181c38651bf8a321c2c8dec68909ed469e34a82a70552469c27f47f990ae1fe289bc14107aa44dc8ddc23702820c6a8dcc06300ce07028dbc6490e4d134e06d810a899f12ac24444a5899e019c269449f894a1a3c24f45b38b3216ca8dac6c90e4146ce6bb816f214146c60de82f706a120963a088250c0146be0448d769003200488491448e7b1cf440051ad90a61fea8d5c3d5234d46a6040813f234f0f4c010444388861fea8d2c01d0289468e316825e8f8720d43e151a18a3a328a3c2c44d0a12137a39fc73f0f09463e150918ea33f16c43bf881b9092206a8cec22704e1466e111827d04e14666307860304bd465e3078314a22344443005195870216ca8c9c81d106a1f9a8c8c6010ffe20d4415518f8c1e463619e8314a3170a7c1835189813603f40d85187844e0a7c1875185824e04128c1c44b090d460628c917f88ae13da8bec51b0e0d45ee28d870ca2f3195c3289074a2ef0a8418a4781906a1e028bac781106a21728b9c0a30142005402f810683db00fc0f6474990621d222dac03f0b6a07ba8b8c02f041a07140ec516f807e083c0f6516d88ae13e206cc0d901ae1a5a8b5c1050da2041a8b4c3b10881459e34886950939124e2c1866c891f123c24986968b77166c2dd8614a2cb00fc11781eea2c708c430a5161807e084403540f181aa03c28afc0d5025603c28aec3b10889456e02083b500d540363298657201945662cd86c70d2d455e04780910c5e097a047c02b011d45561a4834d20ad454e01f820f03e5454602683830e861ede42787b6a29f0c3c0d887a38f46214c3b2514d865e026c0d6514b861a1a0427251498462099412f831b00e60314048473b83aa0c9439d514785f60bf403551458dfe1adc19c871aa2871a0c1839141907621243d2513f81a603d23e0c6ff0666445488f871a8e7714541b786a10112165c2d488110e761dd43e0911b0bfe0fa289ec05f09a120b63e286010e7a20b289dc44b0956121a39cc8570f41110e39c8858887b10f40318442a27310741e383e6a26f1a5427f5103a20613fa89ad0991ac60f7484d513384620c6288dc623223544c63168262a227165c3518621222544be0778474a25b182418a51278c56147a88bc7f9089a0dbc3a087d908e132c61e884fc8e1f18ac1e8870f0d1213f2651c62b0e1921566588531222e32bc35387090c1218b489387410f42215451f911519462e4288ac6ff066604dc19182250615328e37f911519460c5419e8b2d156e1adc321871a9947312c51f8ca313160a9c15481db01ea44ae19281d5225303bc73e51278d4e1c2465185970c5a28fc3158be30c2e2034625836f03aa1a842d4512587721bd2891c13d061d06ae07e81aaa24318b4384511f90b2447642987a2a2370224127511985320c1a88bc72d1961445619d8ab6a22707542d4511190a6209a887c29f06194436380813d0615442e42b8854a2131cf442f510789fa1a5418d510589fa440e22e845f00410d8e1b18398882714a41e383810825178e1138225136917862f080690bc5) (ReplayFast.packedGroup 6 0x2b8493cc62b0e1149de2269275879a137a939c7ff100648a43b6924d15c2146c58a81b7027206b2938c289050a01aa937c0dd0209499e23892658fba1ff237ec6c90a96130c8eb86fd0726498e00e8104a4c32c7c0308a5715de028404d8e310aea07046f450959666425492ec54515dd493e250924981b6041284ad095040d48de1e484e2a44b1d143c48282a3af127c24e845b020945fe2a3917ea12b295c599833b165a210442c91ad10ba489452b8b3306762cb4420885d23ea1b0c57e86a70e121bdc30b862b0b8e2c9c57090718d42380e1b785a4840f081c83890951662380c10391ef20e242548cd8b3116162cb452b863f23ae423c58f84d7095e43dc2ba9013245703240e051d7a3de41c484a91d6a0e347bc5968a5716660cec420885d10b246b48389225a2462cc43968b1f229f453c386507194ae41c4599521b8c061c228f7d1751615380e36f8b0b14ae2cb445e839715de498c1c0809b017e380a8f6c227061d423e5858b2d0a920e5c5778b150702114c84786e110ad475e103919b1662425c37084d52201466e10e85e8a32702fc0505187844620aa103c207212a2cc45969157040e42541cb8aef165a2c2c1c08b3115fa135425685e121d9425658586a70d7e1be437b909522eb150457750958b8e2cb452b84a9161618fc932926110ad081e5968b0b14ae18fc59985430676210442e885b103a47a484a8b3122462c2c5968599040e45ce42491578b962c9a891cb3123ea2cb430b862b164e2b8434d85cb0b4a0dbc57e509594ae2ccc59690718d4e0cec58585431082217437f863f0b321c2430b862b0c5a2b844e4822310560f1c57742079616150c59686b9116e1c243538afd0bc22c9c59884d50896172c256872d212a41c442b90f7040e47bc891514f8a3a14645708afd162a1e161e48784a2971a8c91b448b8a5e122a891c03924b9446638191ec83b3085c0ec510f8e06453a04ec03b0139215e2cc919290a70f248a5476986561da23f2cf090fc921460159156909f0cd48ba42758b3209d2424c6b923ad211e3819122882718f420948438dfe499a420c6ff249d20fe0b39248907b059491248378e06446241ac629243520ce37f922a906318e48cd482f807a45ca407c329230d1e16380878486171c0c18545a58b2e16922d7c5990b5d0dc6014837086e700a41b940ff806a03fa0f2c03703c9079e01b81e686eb00a41ba480b8e06443a1c2c03907090e1e01c8386870700e41c1438980720e222d8c5990b611d76429875c8fb7214c3ed47d590a6203a3a6c8570e991e5642b87948f7b20c43ea47bb90621ef23b7c8430edd1ebe42187ba80df1ebc037479d8f5e1e723c9c7af0f251de63d787788edb1ebc3b647638f5e1d8a3f4c80b0fd11f8640587e08f8b202c3e2476b90161daa3b0c80b0ec120ae41a882a904720d441948119092211a3c6c8490f191f7642487dc8f6b212440847ad8f5a1ed23fbc7ad0fed1f5e3d687d6900b20144114789900a1e223b8c8050ee1000e42880028f6721443d94735909e1cd2341c8410d0520a641f86828e9f20f4341474d906e1a0a300c82f0c011d2e414860080df1d3c037404d8e9a01323a2c74b00991d0e3a2804c8e6f1d0c02640038e6e000a936c36f0c3e1a841f4808504ca07342d447ab8f561ebc430871a8ff714f4199813d06121a0437f830b0bfe19ec2fc871b10b2214c3fd84e6860f1c0c183430f8e060c3a184c70306110c36381830c8e371bfc38d44e38e02138a273c70109cd137e38084de89c31c0427044e58e0213922d3c5970b4d16a62cb85a88e77188c39d5185807a46128edc03b23b548562cd9214a45f189c917516b807a45aa2dac20f0b69468e10681eca2bf08c48d144d3807a134a387c02d22bd03c601680f083df00fc0f741f1807e07c20fac03f03e90e560208394873301041cc439380820e4a1c8c04107210e5e020839686c701041b141f3807e07ca2cec51b0e1d024e0158092812300ac04843678b3a0d9a07ac02d01e9028e01d80a28b8b166c2e2513f805a44fa083c03d020d042e01e810a821300f408440a18076028204fc03b013d0256015809481e700b40794105807a041207bc02d01ed170e2cd85c28b83166c2e045bf8b3616fa2dec59b0b79075e01781d683bb00bc0ee526b805e07620edc02f03b50dde018837686f700c41bd437980620de21bec03106f9209e4138600a3bf0cfc56647cd8d7e2c2c37d86f709521a2457e84d10896121c3f388350f9a10641e383cd15c22c5428b91dea4d30cfc0a352678676150c927526588962bf239ac7350005497605c925ca4c7295c5858b2d072e2bbc050809b0702380a930c38115dd497e8cf8276a4bb0e7c217409d813a01ec03e8614a4b715240a3525989da051a92bcd0d1c82055c77452558c2208dc11a869724a7116422d8020a16342c47f5856f1fd942c62ba857321614426823905305963c923e7c6ff0c82105438d91090f9d45d63218545013645148ba8276a4a318840ea824a86cb0d94020849ea49f18fc359871aa49b0f1c20e84148dfb1b0c25086890df10d96361849f09420d941c946fb8df61a1437e524b9aea3b140b18ff8a493053c0b18d24a48f491c0b3816b1a0d491e77181631b1539b67378d95081639b2922cd2f1cd205c47fc52439db236842058ed29e13)) (q (ReplayFast.packedGroup 6 0x14843c440c1840e0d9471c80c101f62cb445e8b0b22ea2cb410380fb01820d9471c88bd16162cc45778397070243c436e88bb21d53b4e04d8e2a917b22f4769925d16653b4e8da860d15de14ec8c08b14917b2cc457e91a115c22c9c1be85cb06de438a1b2c8bd06ca47ba45ecb2d06ca2c2c07d820715de0e5c1c082fd15fa03dc0778ed286cb030407d820709861b0c1b28125020a475c00e8392818303ec1038b2d018238e458f86fd16622c7c5938afd0b9612c4880813309b1030658f88bd16161bf407d8b2d15de0e5c52b8381013638ac05080bd018240142ba90e6917b1bf410386a7117a2c5438483c50c5a2b84593909793921cec57e48bd8d4e1b0c384862b212e22f27efc5210a922c544218aee9c73087c2f448bd95c23f7c37a48438c7a166435c8381103e21242e384530d7e1a9c37a84a9090e2bf43f191ad250d207e1e684531032207c8d691e70fd2139c20c8195091903ee71c928d161603ec45e8b3314ae2cb4290884310ba216489191ad229d38b6599863b16161484577838115fa12b4713c44b22ae215a45ec0fb1662081c71c928d16162cb42a48b1515de0e5c2298381117638b42f488bd00be389a716c061043e389e5778a570142026c71386dd1c5922f65778b2d117a22e403581bf25064a8604d8a56a5072bbc31e8549162a0f3429092830832106c3e48595235a140426f529d890e4a6e8f487fc917704cc26a40fb965a38e4103928d161622e445e9147014a03ec45bc55710c71a9c399c5190e1503ee36986b90ab214842cc88b711761c442a48733162a2bbc52b886308a60f3431e8381013610643e591e91036121c24688490b660eb407d81ff0e8d4a362908b2d0a96151c5778b33162a18f43599281a06e2bf2876c12b01e540de943873d10be1c6c19d8a568f570ccc3d587fa9c73081c81b813300be019417e85e9163e2cc45778b2d15fa2c9c52b80a10962172c04d8e389fbf12a457e844d0d4a3f7a81bcb1f165a2bbc81b8b0b072e153c2aa838125022cc426b84af164e17842e590eca5032cb45778b0b0c7a2c7c2cc86bf0d4e0f14570841d08261f2c40d88490b8e134437a527b83aa452a933c079014540de5778b1f040e2cb481b8b3114ae026c57e84d905fe2c9c2f084b100c2172c0508e38a06f2cb481b8206a12f087c2f250378d4e2bbc31e8b1f15fa425c58a83c5087a2b8420e929b05f61c243168b2706fa27240ee81d5206d425e57e86a7163e148426d85530f1349ec52b42818e8a1e2414050938b96380e30f8e02a11f1b8436e9096a11b4a048494fdfa5363cc628492670f09389642c91ad0f09081e7988e25040e3f7c577805f0a7615042a28b1516162ccc22b84c50d9246d4250860d024613dc2c9851708813f7e10380651c4a3cc495085e91662017c94e4f319c4a081c03292a3166217a459686ad0a421664577863d251a2c2c1cb8f31166606f4952871b10ba20748b94f31965a2c2c1c0863d0d5a14842a4908f162a1b7436f8453079a121c84687e70262049c9148fdf1e62062420c528d8d5a14842a5854716662c540de92a50e3621648d6928ca54b0c9c1a852a39c4a081c950c4cd2533019494c529b86de2c9a7c5cf8b0dbe3efa712c2072536295c5858b1f00be2cb45778397088a02841c0809b1c4a15d42b78de10262389a94fc0ff0ea21cda94eca5715de028404d8e050dbe38f294dcb1f040e017c0328b2d15de111452b80a101364a6c59885e915fa2c9c25885cb1c7238cc09885751bd54a6e03284c92533179437d52978272114c27388330792140457092958c561c1a8edc07923b54a4e03c809ea523181c383528f8d7e1c82946c52115de4a2e57e92878a1649da93ec5a522fb11c43f08814878b18ac8be4207840e0f1457786fd163e148429d85410a8a2c545858b33236a1b2430692868dfb14bc57743c5840e4a245968a57083649f457783c51666026c37e8b310c7e4a0c70286df0bc238f2944c0c101414a1e22b84f709fe16149275285a4521ffa941c6ad0b32152c2a48b0b162a0e0422984170f9647a440d84870dba212293ed27d040d4a0636f9100a4fb49f4222527f83aa3a1237ec20708362cb452b86fd0d4e081c384862b088e49f606580cd06ad1bf637e8b33078a2bba84ac3c909bd0f1619d884110ba48a4359863f01361f3c20b83c5079a0f1c1c08b1515c22c2c2a384570f9b145c27b46fd840e295c59686fd15de2c2c35c86bf083618fc04d8381082e1f2c40d85af0b8e1bec3e6857f0c1a1c82821d2290829081e10390950d92410c29087210c1a2bbc29d852f162a460458f526fa4de1a5a156c2ad08e949be93784a2a08b153457792771629410e10390950d92295c5968b27208a41d49308b310b96410c2a58aef0136464c71e5043965a2c9c59885cb20ea22f445c8b1f24e2272457e84d9096207548219273842a0772930c6a70ded41d610e85e4a08b295c1039095164e1b2459692610a961bf43908b310bc2183c2e58aef20ea026c71e80a1014602ec03080172262363c0eb89c904824112930ca57040e42545938b2d0c7e498459885e10b962bf458f8b310962136487b91010ad2153487f8aef162a026c93b834f064e49ca930cb1f14ae081c84a86c9165a18fc35386f715fa1794930927b8a9a2bbc58a809b0a0649dc3ff9229249a) (ReplayFast.packedGroup 6 0x211a957cb5516e229ac9578b90a5674a8409e8b6524ee2d52958c1d505794ab606083430d961c8c30792aca55f026c1c08418a55b45dc06052ab82724aa622684e0a54f0dbc2d452a5879a191420c52a38c961712950c4e109c611341e68bf6a52f110c271529583c64762946c79d0d054a2e39f8600a50f1c943938691232d1f8e2fd84de8fb711d43ed87e28ed311343b452838d7e1c927a9c6790d622aec7a98b96a5031aec3588caea4df1b042e2525d8c862ada900c6b70d6232d2544d14523de190c54451ef8c824512244c0fd095a12228c4cb5516e2462453551e19366448c5004121824204128efc85f2289471635b87fd0e7a20ec42f85f32289461e35d81e32472460e8f082cea3030cac5cc51758c8a461a8b9c237063145ae2e385bea2af0f341e48ba6a29f088c4125123813619141394769827a0a7c3b45101830206147a050f180d2019426c50e38136191492648bb84f20bb490044cf8896133a3b4c76909c217f445d50df88a611346135097879a026c32284149fbf3f7c5aa5071853e0c22822c127021140de19a832b14d53f7e1e6809b09c606b43b688029ea7089c3b44f3180c201940e04e2d8c0618248e24e278d0a1a2c8cb87229c0f04bc0e0806105fd37de02f8446962b04dc1844aef9ea6062471b48b7824604123f4c29906191bf6112830a8bbf08c418a448780f6028a103c075011d0306060848716162ccc92e82070d121bf406084870bbe2c5428c91c109ed1f361e887cc8bbf2c2c59986a7166222dc57742078182121c5858b3324ba1bf42ef8b31040e1ccc58a420790c62b841038afc882714342714207889a1e143ff91f50e12104c59386dd040d177e37e886315c2030424386c10bbe1fa458a8519164e0df457e8b2d86de145486f47e995de2bf4360886315c24a1c22687ff23ea1fa437a84a9082522e63b0817a8fd322e430f8b268dfb03042438aef163e2c2c5998afd0c821cb459886a70dfa49e457087e9164d2c2e363864b0e411f4e352883a8f5f1ebc3e948bda3ea169245cc5c720e22c9a3e5c5c70de916be39e84e0890f121c59985af11722cc43968b1f0a322bf459391a10e1a2b8431687ca917316bc35387330d4e16bc1e28ae115de121c59986410a422c7c5938afd0fd3187c20e83c70a1e0dbc1f187bf0f8e4a8492641c98392075a243c5af15de148406091eb0a9a15245858b1f11721a643538b310d5e12bc57e8b270896165c193864b0d8e0cfc52b8acd0c8a026c1138703053220ec414877f0fd209dc24381df06fe171245cc5af0a922c7c06091eb15de14841e28ae1078e0cfc52b8acd0c8a026c38482270e06493459386170f92165c88848438c3e12ac350844b0a1e0dbc23883e30f861f7a2d7caef0a422c542d78b0b0aae210c06086a716621abc34c91eb08a61c0494587fd164e165c41d829923bd218e28e92948bbf132c2ef86f48b5f16bc2a58b33162a2bbc29088b710c62cc245bc6410d564a02431c6a7108716bc59391a10e122b8431690968b5f03042a991eb0a9e2c7c2d78b148fcf084c0f645af864e148419f8a57159a04f41138afd0532140c8228767061d081e35085ae81f7036c8b540c18fce081c07d80c100ce2bbc42185410a8a2c2c5998457098246d4364860d1171210e5968aef01f603044218b0b0702218c5988aef00c6295c050809b1c560ecc45b48638fce218c10348438fce081c07d80c100ce115c260851909ee163430383b10e121a148eb47e7962a2cb4577853b10862cc445e87e7161522f65968aef10862cc4356853b0c7a22f49408b32917b081c06084c115de03ec03380630d92295c05091d7013622de1da8e370dba38f2421c3cd0a762cb431e88b716161ae41c0845310862ccc35392970ffe1ff439e922923d2217c20c848d03421c6a103c20716622bbc58f86fd01f603040348063165a295c05081f301362bf46fb84b11c6e0ecc1e08e2b0b5a38f245cc4a1249213fa103c207162a2cb45778b1f0dfa03ec06088b716160e0435383c515c210f420e90e715fa0ecc25590f4916f03ec06080670d86131c8eb83b50f5b1a9c37a4207840e2c7a3c4c3710f5a0132103caef0dfa081c3c48b0a840f0f34596863d0dfa03ec06080670d86131c57e91d70a060dfc93b82070ffd1f9e1c0863d0d72166440f91728b5f185c31585a506de2b8207dcb2d01f62ccc2d78b310e5a2c7c2908b330d6618ec57e8aef1c5a40dc2a38b148f971cec4e445af81f603042d788b7018203ec5968b330c761acc2d78aef0a42151c9408b148b5f01a40338063117215542a984c70d86115c35387090dea18148ad926e81f7148459680fb0a9615245858b1515de1ae47ef8453079a18f41c08b31103e16bc36e84870fce081e91492a1083103ee07d82070f9522ee39e88288f972c7c5988b0b095e14845968aef0c7a0e047138afc840f03ec35f82068f131a9c57e84530956104e3848b270c561a84570836586de3cc2156c6a724c20f0437c4207965a2c2c35c8b1f0a421664577854f0c7a0e0435383c515c2107420987cb23d2206c42485c70dea2bf4254918281f72c7c060806900ce018c07d80a115fa0bfc5778b3114ae026c59686ad0a9a2c5438085210b3212c434e8503089a49dc3fe8b270bc21f7441d85cb055a381a07dcb2d15de18f457e86a7163e))) (q (q (ReplayFast.packedGroup 6 0x1a9c8e951058246041a279c69509d213cc882831ca6bb0cfc391535b8d921c928d3c4ff07aa469a9acc45709394d5e2799106a6ab01cc18c53538a8e45b29a8c1ef05c54ca699485a68f9b151c3e6534f87c6106c334534d8c9246d29a5c6dd08e14d264128772a68f152c585534590561d3a95fc6c5257d4d0e8fa87fea68316941f1933f8f8a2052892c37d0776449299ec5490e414cee10c81dca6730eec1be5337852e1d3299ad0ed0df14cce1dd8376a6630bb425486f8a65f0e0442b532d844a0c1a0d5c33903554cae2e785a4a6531f54422485590aa325a993d23903c620843ce82d2a443037406f86e6a3fb032c91046e78dda1b9c34b41018036005408091fca64b037c06e8696a4df180c3068400880f179493785ea87ff101c30383fea6470fec1f88614a6430a9c11a831aa63f04a4079531d859a16b40f34661804602cc39b465b877e111c330865b0c294c6e0e98372a6330ed42dc8392a62f11b41ac83708e53192c39453158bd24c4e03284d6a6230334223530f8c061834201530da61a12c42578a06a61b28442558a1ca61704c426b42e98d961c92170c2e90d220b82984c21f07821bcc2f55307903a1d3a982c0e10d2d4c0e00d926aa60339a40b78fe6a5ff01cc04852fd80fe051297dcc2918561cac61352f980e202ec04f52f780ea031c04852f5842a49aa8e7c031239d4bce38086ff19194bc605580a91fa94bbe05b80ad1bad4bb616c8108a4a71a7c3528c54a3fb494c2504273844e09ca427cc6d23fa318a0d7c1e3109d06a60d484ed1c4e140428c851b035d2a2609680f6835f4b4c06092e725d206bc54452eb82621344961c063038106be0db81ae951330f45ea8c910e7628c20d7ca8910b21d7442e92290f864b0c19281af227202245fb80ef02fd06be1928a7f176e2e9c11186a5035d4b0e50092c313654ba66298beb19561cec52352e7a24208c4345831aa5cb02240bf41af81de06ba96cc2a9063506be04d833b23de0a5c427885b10be1e343b582bf059606ba96ac0c301294abe0918108a24f02f40504c0780f205120d4c1a9224e14745e58c331c4e322c63f8c07255e0a8419e85df25ad4abe6198c5d08961ad463f86ff01824b9461986a10b2e3f7c42d4c07835231fc893851d179630cc7138c8b0dfe301c32083c725aa21748a292af01821a2c96c833d231a177c11a81daa5ab2f2c63f836f0c3e1a842cb850123ea1f0c41585a907d2073411e92d92242289a893c1a91c4e322c63b92d50d4e449c38452e595464b8e19d92e18c861c6a96fc1951bb94b76304831aa5b703bc15f52d1867e4b423edc4ab0896133c35280ef0fb54b665e589610d161c148a492d78e76289a96ac72d19114b4e150833d062d12262258488a5a30c5c18c8691259f183c39152cd8c3e4a9a965c3c907d14b263fc875aa58f32440ea8a30a58b4b1461384b118dd4b1625784ab18a14b0e87189f2a567036c08352ad852e0b428f0c223224547465aa841d168938b6307831c8f97089c88647698ade0f8a3b1c4a90f9506a60d48e2d0a021d8c2be851d0ed21ffc3fe87c30fba478440191e30ffa1f743ff87c309b6051c7a98b65168a2e2c22683c923a1478626d814718a62fac22683c919564746350861f06de11dc1f4808502de489a3b1ce2d0ec64ab4280813909c2138c33c844d0bee2d9419087aa8ec738b426d851f0c5604e440191e30ffa1f7428087090d321a9c8f08f5317062d940db844d0ec53d4e19087fa8ec7200c3b187fd0fba03bc23a817906422e0c2588b969c5b1404959857d0a3a3d4c38087ff0ffa1cf43e187770fba217c9618e2d21be4744384868b0d321a9c96280c1052e4712962d0df067a46342ef8353044209e496292c9188a4b1c50752c981de11dc23a836f18d612b465452c5a59227ca8e8c6090c2e18b48c680c1228a17dc3218a7f152e2ac48e889b2a31b0a848c64e2da5861cf442f87ff0f021ddc26d92af0d1638b419e92c49c5b177c18a8353044209e471692c90c460224192824ca5932f74963c32524a14abe95792c595120302961c7fd0fba314c6558beb089a4b06350836f257b03bc23b52b389b6154a957c2a1067a1b447848317062a08dc92a800702894ab628092ab18a54a861e085eaa3c3140464f8c53196a113495c518983aa1a8c2d34fdf852e20ea7a9c139254138b652391e1067626ca246c2f906a106a60d48e27091a1da628092b2891b389c38085011006478c246832b053e04f44078847044a1c044d9862d0e121a643538f530ed22a5a246c8030eda1ff48f48e2716aa38b42a5813916e2437c07e86bd091a0e045c891eb064e4622716ce270a022e0c5358335027206dc7ef4e27867e389c7168708956f0bb417241a981821b2c1a091eb255a140495987fd1006478c0d492af0af2152c86f92bf06420a6409e8701256a0c3454b8abb156e17f495e52bf85f21a9c37c52af8a024acc40191e30ffa136c2a792af027a1c041908299256a0c3454b8abb156e17f422692bd8d3a1ab441d52bb836e453295bc29925694abe17c86a7256e125437c41a98a021b2c1a087232566200c3b687fd0fba1ffc914863123d62d945358b55089a0f3404d92af0a962e0c09c81b7035203e495b8b970d3a4ae6258912ea56f1a9c17c921105ca0ba410982a3854607ba95ac32f044e) (ReplayFast.packedGroup 6 0x418406d80e301c23c940f8940b20be161c09886e709b1502e0f8801d08da50161bc90588097005400780c30122012c82f846d08d641641fc906080970f0402553e39fa6053c0b18f791a9a036c9f18f24a803031c1fb92f710a14fa623693eb07f241621cace9527d24ffc792839528011ef605280b725fe0fdc82e43959d2a4fa49ff8f252606407c668940d1ef2038c070940b1a9a05c4830940527b20e5482f86e70f790e56065905d014a043c01a8025008a00741d482b720a615bc3a4847b08fe1204831905b0afa13b41ca834923d61542a02ce952606501480f426787e60dda12ec25d0c12099aa05d01f001e502aa06c00f02ae3534a05d317280b04bc15b9052a7ff003c06d8f79029e055c7e98d4d02464c5a9f4c06307360ed41df83c10776416c82e905f20b2046c0f887891e4907c61e0905f077641641da905b06b20efc82e839b00c6005424081f10f6e4fa498dc40b27e91e260128045002a036c7bc81571a9a4be40488df907b202b43c447bd8b0e13622dcd3ff1e4902ee05d8d4c8b6f04c406593d883ff02cc82e41f983da44220f8c10f006a011400a83bf0776417482c866104a235320ecc1951bf10116022905304061ef480f404b82624c5a023c015011d011602381f7003607fc2dc81d920b6011c0fb931b20be011479281f700360074668926b203e07e482381f10b5616dc06c8e950096502a98dc1330de60bfa025c359009612041c387b90f664c6a2dcc047008a3c940fb801b0b721bbc17f812b025e3a54a00c1fd1fa516e60fb81fe83b307dc023801b03b207fe83281ff0f75076602381f7000e006c2dc904703f2076480f45b98b7207c298cc01d07211eee0f690468ea74fb49498df883fb058c9f18d4c808f00743de901f03f2081482390652632416c3de901f03f2411c1029065058a0114792804b008e07dc068801b003a1d4c1e081fd08f603fc3aa83790f76500482c4753a0b6417c06880451e4a0b14023848101fe1d4c3d987bd203e0814832940d20b20d64a02931b809611b498d540d803a4f32a05d3cd20b150169c88e94a8030d641c385ab03dd4ff636e84baa7f3055c6a680c327e70fe404847bd83ee4c0a0fec1330de60f0426a404583ee01140fe905305ba4fe2022c0d31d2a036c7bc81fd20a604940229059280645543de80bd27e51ef60fb800f0036473c8328205086349ac80f4371801e001c1db9202808b33440fb81fd20a604949fe905f05fe1b4c0698e950096011c2368045280a12ea022c37120b607f4829812503ee50047e980d31d2a33449fe905f01b63de40258045002a003c00387f30f7a055c6a680c3262e02448ad83b107b2419482e86510ade10c21b8c1fd20a604940fb94011fa6034c74a8cd127fa417c23682ff0da6036c7bc804b008e00541ac940509761fbc3d9815706e23534a04c3d9280f030c04841fd83fa411c1019171203d501623d8108a807053c7e9540181a63a549ffc0db029e3de29fec2ff0dd64fee3789324a7f3411c98181f9203d4fde061808ea7eb027c6fc53f3833637e29f8c3d907ba02446a653ef83e2411a9f6c18903063c9406d8f78a7d711b41bb905886bb0d741d78376a7d30e7c1c153e7843e01aa9f2c1fd05e54f8e0c480bba5f237e2038c071017602421fac3f501214f8616d82d50d2d4f7e1de858b09ad4f760398850a7b703549e053d9800e003c03553d7800a003403553d580be018c26c53d3a64a4f123c4c03906b21e229e8c21f0bcd4f3e03a80770c294f2624a93c8a79b0eec1bc537d841a4df29e5c3590b5a0e12146c62905194f2609392b2a62f00ac061806a8f630dc43d987b886c30d841bd42518736018c3d8931707b20242124c2490be209429e3c57d03814f160938495020d126624c80df020d461606d9184a7870e5c1cc80630032027a9e0c12d01e544f6031913c907b20f4678815319f54efe31693bd8d0e1c229ddc25f04ca031404847d58faa20629dcc5cd18852f962e48be4a76f0b740f84ccf805e00ac1324cbf87720de265dcccf197e0acc65d4ccf856a0adc667455d86b215729dac3f70121330e012802919854ece006804f01214ec609983b309b14ebe41587a706194eb661a813b16cd4eae09480f6a7530c249d3c179274b1d843d453a3988e1724626455d88fa15729d0c0d501e9167e2cf938aa73f172c2e68c90a73b1ce43c5539b802a02429ccc0b524494e5e2ff84e4a72b499423a527d8c3e0dbc93e428d851a19b260ac5a3182920164028744a7270a1c10f866aa72304ac07b538f90b24474184538d818e10fa9c5c21724d54e2635185a305794e1e10781eea70b019c03285e4a707200c8f18308a7030efc33391c9819a11123a4c749096d1ebe17991c9097515761d4855d08120e0c3d7842aa6ff0d741bc537d838a075a9bdc26f208d4de615086cf05c935266a482cd1a1d4dde9359171043216fa9bac2a7046a0c523f3c5c50fce16f2538c429084a29c29b9cf6d1a7e055c73e501b8c5e099278cd02b20360b3478c532b8d364caa9b8c0cb019a0d4a9b7cd6d20620904831536d9356075454a536b817a4a4a8d3c6650cbe185234ac695234d4da63098235046e440a9b3c45309cd4d963539120a6c7191c2ec8668a6bb19249ae4671a3e219be33886030cdd4d8631384350cd121262cc8848a6bf)) (q (ReplayFast.packedGroup 6 0x18400a93f50086018400a80012636104482e906306e64fb47e9400181663c9401c81fd01a63a540128045000600041c187b70e6e02a40568fd320ba02cc79280d31d2a036c7bc804300ca01840ad80a4800702cc79280d31d2a010c00183890b5a419410c821f04a1000e0598f2501b63de4036803903fa034c74a80250086018402280d1002a1ee43db80030e6e0d6405680a720b241741fa8d4c83fb02cc79280d31d2a036c7bc804300ca0184034801519a2046c08c905f20a6012499286f109aa1254831809f03cf06746fc410d8086007403483908167010c00e8069016611ec1c881e7016611ec086905f20b61214831804300d20194268858106ad079e059847b008601a4032810d20be1354030800f000e451a071c0e326090436059847b008601a400e848101ff0e4482d40b383fa3f4c05981e720a503560538d4c81670b7482f811501f2010c06882ed021a03fc05991091ef2083406a901f056e3a52086c3750eb21fdc16e905f022a04340fe8fd320c61b842af84b906e24eac74a4375821a07f47e983738086019403083f286e3010c034801d08da11ac9f5837320b10b760fe8fd3021a162c798804284cf1b4c26c41e7a2aa010c1089047042e407c0e1821f20ca01a4022801d059a099c3ab877103ce4c742d5839320b5099e06880ff021e065c74a80d51ef104360fe8fd320ba043408781131d2a414c06a8f79032e4552086c10d04ce3a5212ac2550c29099e06a80b31ef104362db8035008604341338211041a094682982b7203d04363aa8025008a04348e6825120b1099e82381fd1fa603e4068826701fd094600e83ab279a4192059c04300c202ca0ffc04300c2125a0fec04300c206043a98f78821b00a41d191cc8087010c06a80d31ef23c9408681811fa507661d9806a821b010c094810d27b203547bc80d31e4a02f40ec410d8086034c792806301aa3de4059c015032a4fd2052d061009716240e04043802a3a5405980db1ef207f4086905f008611b482c846b27f24182021c1fd014a02cc06d8f7900964194086905f075a010c74a8025008a005400d93ff02ae056c0318d4d20c2501c97c93f307b237e482c803306e907f605980db016f3de4a018e94814b02cc086905f1d2a00740fe846d08d6416483080a51fa602dc057905d1a9a0edc9f440a5814a0054091837127e607fa0fec0b31d2a4ffc0fe85b720b907f6033839520b602cc06d8f7900964194086905f075a010c74a8045002a006c1db905906b2055c6a682510f6e10b41c385ad03fa411c16282dd20a61b8c3d7442d9d2a043482f80b301b63de41ca905b02ae3534052847d20c64be46fc80a91fa60fce2c181c083ff07fc6a643958166036c7bc8e9502ae4ffc6a692f907620e521b9c3f320c1099e88482cd22a907f62d585ad27dd02ee276851e81673c9401a804b20ca043482f83ad00863a54012804501a2006c05d905b090207f47e9826720b202cc05280bd01961cdc6fc905d0f6e1d44205838901fe16b416287ba84cf043482f8481009641941d680431d2a11b41ac9303203e168c1b987b30fde4ff2059ce95002a0074059905d076e0fd46a6817104ce4182059c04b20ca043482f80431d2a00540598067085a35349f984bb20c110b60259065021a417c01a83ad00860114068801b0b721982059c035075a00940228015085a11ac83093f31a9a02cc8e687f30382156436e84bc83fb419482f83ad002a058c0b381fd0ae2353483083c300c64fca05dcf25002a02ec03183b1075e417482c93f10b6e043482f8e9508da00d40259065075a010c012804500360dd63a187b306ea168c218442d806a009421686eb1fa510b605b842c8dd700d401285b70e9215640e045b781661baa05dcf25006a012c832810d20be0eb40218e95263211ec2b88fd3017616dc8314571804a011400a801d029e058c0b381fd1ef23534830905d0f7a4fa4216c5710e9102ee98c847b1e4a3a5425d9061085a3de40ab8195017510b679287d120ae068421647d1a4b213b42be8745867e154a25dc04b20ca043482f83ad00863a54068800f003611ac0b88d4d262e04bc82986e309761fb42dcc75101fe0b140f693e28b6f06340cc81a31fa63de4216d36b1bf10e5682e80ad1bf10bce099835683fb058c0b38d4d20c207e606393b4821b3a540868fd30b7207f474a410d8086012c8328e95004a01140078007003604c4086905d07560e547928035085a418c2c085b700d6029405e87451bf21e7c0d0915520a61b7c17982c503f116de09892c2885b10b482d83951e4a00d40259065021a41741d5813100863a540128045090a10242db83b920b20d641c187b70e6e1984375c0ad017516de007800700d602f40d18df8885b0e547928131001e001c1d9806b017a37e421681a320c510b61d981310922160426843959d2a0e1606d8f79070a036c7bc81310186056c83085870381010e74a810f1e4a036c7bc8043070b055c6a6410d877a16da024c6eb0729010e74a810f1e4a0464829811b20be045c7e98043009204340259065002a003c00d80c3262e0ecc1dc83bd20b6416482e931b28120e143db87d10ca210b21c2c35927960e1482385ab276d4f8e091812f2211125e00a809e872b125c26a41f18b0e04c426c404b9d2a33441ca93e3009635340ab81711ef2) (q (ReplayFast.packedGroup 6 0xe0440f87d0a8630f3427251918a120f248c8542fa03237ac0d18f14a85b181c3098264a85700bc015825ca853006400e8142a84f00740a654258cfe20aaa04c50928113f7e3588fdea8471b3490a424d8112188c1265191a3225042a10ceb91ad6058c7f7541fa24650648d6877ca83b188c4154fe59e1e068c6f24f339bb63c140d18ff09e0705bc0b88fee9bb3379c78881a3202910b66d6842d1e7936b60c681891c211d663ac8fe51e06068c6ec47598eb23ccc0c88daca837390473a81a31b29343669b8ce503463432a0cc44d0a76505e1e684e6a82b14ec3c25413832236aa34ad3690d2a0c6a74dce9b1efe055c6aa54098d420dbca049411889a5032936d1f50f8649b2a07c16502d23422a06c3c909c9502e9e78090a7774eec0398264a34b14248d25409a68616a2a02c0c50129492e301860d07f90d7e1af837aa34b1a8430c85cf089a0dbc1e485a5268613927ebcfd7280a059c92547d780324692026c04d0fae10aa925d40502b63d5a922d24b248a059c0b58cfca80b39440aa8e649faf3f5c74d814f1efd500e020838f0041500610881eea7ff0a5c9f453fda32213929fdc0c701514fe60938106a7eb14542858bcea7e71cec5f653f183de0b829f7c61d04994fb631e93eb8702207c2d953e98e02113441c431da6d21a5418e46018792180441591e30ffe214a9f1c73d09c54f7e0398092a7970a2c9dcc6290cd94ede113829f03c60b3c13893b58f021e6a9d7c32b160101ee93380a300f60c6a9c9c29f027a114c8a09070a6ff2ee40448a10a6af1aac35b8afe88bb11741e984f6a5170f349459122a6ab18a4118825ea6934bb4990532d844e18fc98e532b8c4a485c993c6850e114c7638193aea637087c2f5531996ca04ec61953178c4a18b4507531584464942982c6bf0e45460e0f1918325e3172c91c52ef846245da086c6430a8a026c086871a8f9b115c3e6501b8c5e406c97a8262a5db005c00d8144a58718e43218c52a4431c3438586030d0a1c8a905c61f0c42279a901c61f0c322eda8fed1210d0a18b432491c3051615ec33651f78dfe190c113833110561e9c3ff830f0d0213928f7c27d04464d241265059863e41628e6c017045e4eea8e2c089064a34fa8d1c09300ea4d52884c62d04624752875c4392415438e29e8c32a12f1aec0f191830b9248e2847c29906422c52846c299063e4cb282dc6a30f4e1e948fa878d0b4e1b7c15e50598532089418387a70f4a1ddc3c686a303aa494415e905384f2407e176834e9c6f173c9dc47db8a221f6a40fc53b103d381637f91c48357150c0d5410180b20402668c3c12629318635d9326980313a49ab44898d7a12223d5c53d0f550d96350836490c3423c8464771853e1dc23b6c64b0ed90e1601e838481ff0f4c07f48578c524e4a0d4c5210351212629790e2901f0ee426a47f7843249aa3f9c13127bd1fbe30c932a8fa318f442447bd815a4bc23ddc0b925dd1ee609292ec8f6f15148f747b38e06203a3d7c3af26fd1ca636387288f1307148d14771844a0cb4183476d8d8e1f9a3acc189031a38123abc53b212d1d5635f91c28ea704ec27145ed8a72138a21bcc390c2e1864310861f187a282c5d8828b277e1c345f9851b185a17b46208e270c922d7c3368a9302760c8421b809d028e026c6e245ed8c3e2ec430b862114161c3428d8c2d22421a9c61f850117e617bc2f886ab0a7217b45af813b05320c8427187518ece0c322f6c6170e1a14042f785ed04624b9c8ea8135064e138c3a1c4430e351bc636785c48dd7026c322833b0a8a1c6c42e8781245209dc2ff84188293086c0a44667842a075a330c3bf0cce16e610e85ea8b6f20e43cb82ce8b6b031c04a41eb807e00840f581048b5b130c24f4571818a02a226ec0170b6a4f3a25dc0cb038112e606383f725fd117e09881c0886304c48fe442d832236ba1fac6c3094d01fe040807f0c290fce0658446872b4e7415f4389a20604fc01043858246480a1c1c29f05a647dc18343758d92485a05fc0bf01390dce1e383e286e31a9c43142dd87620e4a128c251180214ec63042518a8214dc60542339c6e120471541ab83561db4430914480db01b41fe41ff85420cf42ef41fd88be13da086c10d0359079e22b854d09ed04363b5885e81ff006400e845d028613f206fc68b05c9034619083088167030c054c073011d020e1198082814f38dc87a840b21d501b6317808f07fd01261c085c910ad01161c085cb10ad010e09282d90209000e8e687f309790006668804300d201940598f2501b6037c7bc800108f6000c82f84d52442419403680a7008a0124831858b0b0e4174337906109f2194426e8c32814f000c82f800108f6010c052c06900ca1342024c357000211ec021806900ca000c82f84d501663c94668804927f501b60218065000211ec034800320be13440598f2501a63a5406d8f79003a0de482c846f20c2161ca0140038002000c82d847d20c601160598f2501a63a5406d8f790086053c0ad8fd320c215f47984003800211ec08640018002416c0598f2501b63de4001849b20c607fc0f34003803a010c03480ff0003010c034801d00020e74a02400183fa02cc79280d31d2a036c7bc804300c200540009047041a053c0ad81571fa641846a693f92802416482e878908da0e1482f40018086) (ReplayFast.packedGroup 6 0x4b4c64a93a1155203bc192833b1d6153b636984a5170e28d463480ef064a4b4c25693a11d6d450e9ce82f1145a0c8c112829929ca1c0c34e86d3068247aca488aa9191e1294631832f0d5a112c2569142a9cb1cac64a539d98e64e745b9918d25a607fc11a93a11442525e0ed912aa73b0bc463985cf0c9a1b4c0778321292e407e1a091eb0bc23af44b8d39127560d42409c1d52312204c16142f18d3a539480f86ab29da0bc44b8862d03fe2e0ca6e828b0a362cfc53392a7101a442c9718545169d25c61788971273a28c439d8bd4a73b1894077917b231a463c19e92d3046a0edc9d081db29ea27b44d7836f06763afa8bdc9d90e762cfa4b8c2f10dc62e0c518918d067a08d49638aab03b60c9419d902a8dc718948bd42f18d3a0bc431686e301de0c8414c917b17aa2aac19888370f4e1e948fa878d1c061b7c15f46e386421aac31694dd0a36140407786e305320a2c34e836f254e25be40a88170fc21e4ca7946e385324e3c5d142f18d3a1b8c4b8896f14620c8c07782f10e761e842248bd5026a0f4428d84fc8dc71b8ca6e538f8c8204dc1998545271e1c6a3d0c299044a0754186939d05851b8e190851b0a021a7407782990f4227b41b78333211e1e9c3d291f50fba1e3470184790dc60afa3d0c0ef05321a740ea82c30f421e2aa76d4e501de53b45b9918d25a607fc11a93a1144253de0ed94f583aa0c9473e54ed8642407c3888301026e52640a385531f39407ea7294ed203e53d464f8e27170553d6a5e8b87067a07fc89690c7946a146ca57501f8d3a407c8638c9ea03f52f43128299064203bca6e851b17b252bc51a828b254e2abc4068817044e1ce43c98307057e0c9c80f54f388f21b8415f54f1826e44549d2d3a502f9431e1a090c6a9df1abc8fd54ed98f652f463b54e5a9da53bc63994e50a3632445bf8bd10c4a463c19e81ff296e28b45548089064a0cec6b154efa9da1a7463994e50a02146c6488bd101de0a64190813706660c243d287a90f1a1d84161817d039a02140448835145901fe03f8142a3f71a7422584ad0e9a47eaa76cc95297a3242a75c53d1c4a4b8aa74c44309c1539e19e912ca9cb537464854e38c5a1c32178c31f05e1175631085d4a9c320ec26fc7fd09bd537e23a926509bd4d2e3958c76a54f187c9538e03039a171c8cc866a8bab0a6418f908d03aa416a2e9c36f2696380a178c299044a1aac37f85970c4207543a7868323ea1ddc3c991e32312494412782bd060e17542e980b105e20cc414050438ffe107c82154dd8c4a1c32a6dc74d101a052c6518bd8a9ab1ce44065441827a1c0c95a94350f4a510427353c38c8a0f1c412514399b2450a863c6d30d96524490b91eb29aa12946328c0f192e0cbc25683810136431c9e18e16a8c70f34a3146d7889a1a7414c94c301de1b5436b847528b7516c15f54d98a9e1c92a6bc28b06a5535655792171555530e22680ef0d3a0a6409d8321298613942ff85fb22820c32a69c60f04c553463148262a29f0f248a754cf8b964622a66c63b0b65532e9ba81eea993303c55580ef298f026c6d054c589424ec425354c385321a743fe88030e7a1f743c691e308ea0afc18686d90bfa20a2996c599078e4cb2a60c599265952fe064820f052531d663b85b118e952f63658341242d1f2e19787caa9771834a5854b981264f7c03b84fca96b2c8ca5a8b1ea96f16d4a02866ca96b15349a654b38c4a1c1a3f5c2d10f3a1faaa58c4570a9a13fa0f3c1e70c1a521aa57cbd90e763252a56c6250c5a52ae3958a30a953171c372534f8c3e0dbc1e486490c4a470c29087850ffe47d43e1934f1c050ede99c837d076e19a29a7c5c7269d529e28d8ca2a94b14e493b47e3a35a1f8aa51c6cf2429083610681eea92b190ca4a54a1855e20eaa4fc44324e9527609c84432551526e9f48858a93352642a2853d1805526663d853b1825525e3958c7aa92b190454354938d12129a22cc4a1093e11641c954918d92523e2a68724a91b3f7c563548b8b8e4852a44d39d211d521e2a691b49ff338647a181891ff152161db837ca90705bc68d54818ffa4aa2a3fc59727d14cde3589336a8f3140ca3c547d87720df2416c82d06e551ee364849ca2fb1a741b7917d0295027605e809ca8f3148c93b4365889a0d92a1bc44b286d51de1e88402a8eb1f0c1f154738206116c07254718b962f9aa37d3cf012551b603085e6a84b5094186546b82761392a34c1571a69519e1b78372a8cb1b042de54638c8a20aaa26c7390ff2113409d944ca8c300fc02085c4a8bf14ec93b5431889a50c2319c1e3106116c631985cd0d5a16c29acc6c926b1517609e9418a87b1664a1e539b80be4e6a06cc0d901e9516e3f08790a8b34cfca27447188e2515e3f08828a8ab166431e882aa8a71d9c185545188ae1a5aa27c5092595513627285ff061550ee34e943a8fdf17fc186414b86de1fba000c001029e058c7bc8d4d00e6052aa25c13b28213fa67f481631d65512600a80f2a88f019c03285eaa88b3a54a028cfaa5935044964817c8ea31d44a0854438f4a1394a20c5fb107550fe7c693a11d5550f635c883aa877166435693e8a323113431c82270e06186ca0891910cee19fca1a54398c961b1c2df5437895a11d2a1ac7030ffa200c41d91e30bfa0c3aa08c509282150ce09e9118903f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac42cb883b0f4a315a0f0c8d30d624164114869d18ea325436487250a42078263ac8d3089a08a414f86b120b21c0c34e859710761e943fe8c570d921c94290850b18d304ec2704c5782761ecc55748d384520a7c35890590b6e1c0c34e86d3192e234c2528c6918f631cc66c8c5723d6165c2e78839095a178440c8845219e31d46c4c2c70dc931a69ff851b0a021b4c46984a504520a7c35890590b6e1c0c6348c9518c647ac25685e1191e16649cf91fb217a05940b7815920263624a798fbe98d34ffc28d850111a6325c11490590b9e31a48f5832b0da616dc2f082290642428a634cc6917b2112c256917ca7ff234c64b8229053e1ac482c87030d3a488464a8c690b2e112ca6d48d3992e41642db82290da6234c63d8c7323d6173c2f08147065604dc7d448d3992e08a482c9491192a165c30c93ff0a362f640a588d310194ffea4890590e1a18b43158cda992f41642db82290da6327c63b91eb2922178464b84a518ca4e7c256832b219d4e5e38190c2a0b316dc02290590e562c7a993c3d10a3646f41e2505984520cb4177832101de41dc9c88eb0945f32445ea829d192d16de1148703008a18942db9327272e28bc5918b1d161e485c356868520b21c1a9cbd3270b6e19341148703008a1b8c5178adb163a52d428a82990b321ab458280ef23f54b6e96d87a4945f08a4358832b145d4c9e3698045253616dc114869d264e2c744e18299063e03bc58d932f8b9618844094a2f945e08a296dc78d25b54c9e11486ab065a28be3698045253616dc517529b85160d4c1a7812f05fe215e10b919910ad28be177829f145e323c5168aa9211a481e0f187a50f320b3a517c2ef053e1754341ca2f230626ba2dbc2290e0601148f5868316461ac42db8c7b2187142ca6145b7808a1a0c36991eb0dc616dc66dd4af14691a0e1148703008a1aac3418cdb161e537482cc5012985336e11480450d061b4c52983310dc616dc4e185d5163516de312828b0b6d3366226844b18ad1a0e66c82290d5647ac34e868299b308a41968625008a1b4ca4a86e30b6e09e41458cd9181a41644fe4cd9865a1edc42e88590f02447484689af013609ca2dbc6470cd619b42ed85dd0b6e10fa601c01b0285109e077874d084d1a0e196829f0aa6526466d8683089a300c408c321271d1a0e196829f0e061a0c41d91e310b61c6c2fc8641061e04f460145b780be032c17f83548453011434e8ac70d6208a48f58b810b6e2e0c2e6881116da12b45339239103a212c17786e4902347ac5c0859929222dcc533923927fe20622dbd32b0451118e19c8ac6845301145638b8706722e1c1148b8708c62dcc0228ac7052e1ac434e8b7f169e165ca4d87b688c7118c5c08a67008a2b1c14b82ef0d62460c5bf4463808a2b1c14b82ef0dfe1ac434e86d30c8e118c2528b6d089612b466c88390b6e21140ef86e50b8e16fc232c68523a5118e02286ff08c62b1c3db8b4e88c71b343238045158e0a5c17786b10d3a217442d91f50f32204416781df0b8a48541c785c7279a1b945bf85971c06523459f846508c6146c86151c786522aba849c6b103c648e436f82ce998b1ecc9039238835f088c0d7496f877e10fa469c70318262abc11393c291a3112ca1e885a909f4e5c18744b3a74203d41548316884f1e2c15f442381fa14dc09c91c7253613821b4c3c728390a7634e909285374614253420d83c616c20f0c32b053e1c0c226813d00de139c2ff85fb2282211a037c32b053e04f4a1a4045808a1134a12850b00de0c9c19e834114ce53ec5c3406f83c24634304932703c24b4c9d08135054207fc14d806f0d561c44022850b284a113426d869d0fca15449be80ef053a14d4106884e853b1c042708cc51d123aeca5087fc853701bc388804509b61b4c0f0918d25a60a8436892fd0206116c17285532989078603780450a7a0782114c72b17050786a12806f0d5601140f0873d10be4b8c53341e18a164aaa037d425008a1134037896f1c4e52f43658b6d0e4a47ac3918b83095a14845c086310b9a4cbc5a7406f81de01bc71381ff054228d4a7c8c9480df509436880ef008a142c22687010d3a23444698b87297a1c948f587231706299c5a785211702180c3068631079a49d404d81390b321ab43ff87fd10061cf44149229103a1f7414d829d0eae10642d8847508ee106c213841f08460d640f084b306d22cfc39b84010e6a0214114806ea9f7190c29e81390d5653a6a74871aa9f30c5c9ba93a129ed53b629e84e0a84b011428587010daf0c8436b539d95520cbc8475143895a14dc7de501f82520702178c323044a1874a12420d96da463496981ff01de08d49d094f7142d0116178872b29f2450c106896f1c4e1b2c5b6844b095a0d0439291eb0e462d3c2908045170125be5c381ff29d9083617891430b9e4e7432686d3053203bc190901f12dd01163188044838b071410654f985e21cac8a1939d29f2523c5c3918d25a607fc0778235274253dc51a54f985e2450c9ce948f01de0c8414c896f8d3a18642e78813146a18b438685010a362f640a5836f12dd539630c827d2312487690e9250a2874e7417886d3228607fc5bf94f9094a318c25694e506821b2c910872509da0c8409b8f98a9f34e7417894e5291f1b441a0948ea9e701cca035143a28628b45bf8e27067a) (ReplayFast.packedGroup 6 0x1cac196829f23420bbc34f8771262e1c34280908f0f4a1ea43c6873d057a404c1808c33176e4c641e490e309c5404e0e68d89141a279c504859724160f2409d91f726d93626145825d233245ea3b8cd89065a423a38ac72d053e1dc48b187710f521cf4634829f2342404c8498bb30e2a30ba849cd890ee131a6395872d0e221b4c18082c5212631a41ca8c3d14160d1494d4c698e56424c28c870d18d24c5a849c7710f4a1e34396829f05de1a7c80982bd22be1464a6e8c69212545ee12f92f72795458e809915f872a30e2838d11d20e1431e7d186e11f0d41c609d9070a1271cac0ea8c448e2b143409d83c90e2a19f427247158276089438183c90c46180438a84e2a0b304ec45ec50d28191d3e3a786dd1179404e0ea862120b53f7632085390e3531a628c832d0d623624838918b026a17e46348fbf89f213ec344929098d3148438d8c6910b536263d28c698f1a31a266dc6410a7e1c6a64dd48918d31a7414f8c68992330341ab4c779ab63f740a88f8498eb181c306866a917322e43d44c0d80c2017c17f4b0f868a0d4a582d16f06ad1e4e21a866e88e3165c1b784708daf09f48f041e18136151470d4045872a01143c98b0f0e02142c0f08b231c4e1b5c56341e18a161134022839503c20c9c3558a530c8614f409c94e88f2701141ca81e1064e1e4c5918e27158e529c58d8adb160a2c7c0a5880d0e72423a582c395008a1e4c59194a715b62c6c1b78e27158e1b4c32686250c9252d41db84a5160a12b419090a48f2701141ca869d294e2c6c56d836f0e562c7c31294dd0a021cec07789c305164a9c40a88170fc21e4c23c84770dc21a0416082bf039a0c848af8ac696db0c94111827d04992abe04d92a4945f0bbc956484fa976521a3f5c13928211a0e285844d0d6212b42114489844e0c8c044827d060e1d049f7439583c21a743418489072a0cfc63d8701089a142c64a85971fbe1ff4a2f8c12872b1fac14f81e1064e1a7451782ef01de0c841ca88368fd71a74244804516fe2dcc5a7859702721c042269419291a1ff214dc29b26b1122634181e10fd618b43158489067e336a3f5c6830d620784193869d09120cfc4bc8aaf192a0bbc14b80ef2306326c3f58c9f0e1a1c2428d868b17b2336c0a59149102e07343c982c08fd7166c32394dd191e431a244c1e1008a1a741a28a2f09122dfc14f8fbf273912260f083270d3a213c35881e1064e0bbc14b91831702192c58594870a422db424480fd0fd528be0f083270d3a299c427c29f1b1121363c091aa8d071ac4341884d0c4a18ac606934a909b1a0c34e884d0e561c3463b8501089a04e414b8818909b31d434193490d62537428f884d01de213c517823105164b9c80d825f0972318e3fb866e945f0bbc0ed8c63064a53d40ea93912049213e554884f18e5213634e86b118ea1a0c42d88590f1a0a5c17780ef05820afc0e6832504522884a3f8a2c8d071a0c312862b109a52b4395873b192121363958bd48d071a0c63a872b0e121c3464881a90d16146c5ea873b2956303c03d92e70a8a4e84a64468398ea078419386d323a6537434286870d12140428d829720260bbc42690590d0608c414592e7226212e451792fea0b3191c6318c8fa5ce13c48b14c638f6e27f2426c0ef05de1ac40f083270d3a0c9415f878f0f161e4440e87950fc20b3c1688aeb03be03e482c86430e36148442690930b8e1b7490a8479191e0dbc5e9484d857e1e4c42686e5095212846318bbf0c3e204a82cca790e762aa2809cc7523a61a140f086b1064e1a7442e885b23ea1e343cc82ef01de0b0416782bf039a077c192822903c20c9c34e89ed145a1a0ca458e028d071ac43418a2c9f7f0bbc19092da9b130bbc19080ef29120afa66cd17b16fd325e8de870698eb1c440f08045068931a61778c5781de0c8415f4c0d981a1caca758bd4981b1cac555484f8a7a4b8a3ead2f10faa0a722e9c69d0ba501be14f8701027a01bca21884e908b18a433548398f1a0af20f0c0450da607844228e2716461cac58f929b23a6270c345883916352c76192808919f52bae34e9436945f19bc031946c908b078471381e1221221140f08a35096603bc1928eb1066a2aba4d7c6090e11234e02f8292908b07849ba86b10d3a12cc3959109225a076c4d7862523a64754345860f11a60cdc42283b7145e28b44f680ef06de3afa422c643066e12cc9ba81db135e474c3458317026a140428d8845052e17ec42c871b0a7227f48958c0c8bf746b422684e50bf64fa2517c0ef064a3ac24d7ca3122563242469c9af10722aa2422cc73144220e607794f8903314f470284e08b6f0aa409f83168b6304bc0e0430389b2128a114c28b26a9078602282290e0641640f08b2323d62c74356830321862c3a181c1e1008a41645919491160a12b422586d3094a16dc58f91eb163a1734356859904521c0c34e85e1219e0c0c41c88190fa22baa181c30321790786114829f0d6241642db869d0da6234c0f084a5145e32546488c6323d612b42f08c8f273e50ec8678819108a36242d84a2f83c2234c2268229053e1ac482c85b70e061a742cb93e910761d3440c88450ffa203462b91eb145e18ac91087090a021a14392852118d128be36985e1094a1ac434e8a2f0b9e052c5df8bd3095a16c46c490ce98af113414f869d0e06)) (q (ReplayFast.packedGroup 6 0x383e649804326425324a508a33062e0c64348860f26ee343e0ea83252055328602192d3155a190ca508a3304464c84a6481df03da09dc108820f0f0221741a7813f867a52ac5904043a98a536c63c94c9067e0cf46508b210d6e04fc0218aad026a3044933854501360434708816b09da383a021c13f155a010ca508c1124ce026c67380a900c2077209fd4a1064a28ca021d4c529b631e409f8141294228cca578bd727be022419e8325008653e4090931f1a1d53e66ad8d3f056e33ea021c0430692343e6968d0f0312028c67354afa9b652baa62d4a114664dd461f93a12989536e26d94daa9d31fe488584e309c217dc33c871aa9b752845198c3f2742324c07794f5299f4bb40ed51958c7a4652a66c44b187d17b61e685eca993389c650833b15595316a4b8c92a943528464954c38d4a52d607782c2a95b03d49d092d8a9434b9c3168c3f1c4e32840ff8b2129422f5c11893bb039a4b34a56880ca94330fca50868b052a0a8459094b52977389c65054b58d46165c37f86b7078a31e4285844d10761ff4a528c10a94330fc3518231062a0c6c09a833f194207fc5908297294252bea538c78a95b442ca55c7b718215286285844d103151b61978aaca86b0d04174446f9d6e11bc8524cdd8b2e33729ccc5112869493664d8a6488431c0c210514d8b961f42210c53b027a0f3494287a70ffe108495a41b98a5e06e2413c5970c3e209c92641b9865e04f41e6876503721e9c3ff94a088431a0427341b98372026c32283cd065e089c38185970f0248a4942946d224609dc3ab861903f610849cc4765827a0f348a68765235a4474a50c4e70d0247b29b4c31326d1517e32387e696a7026ca2f853b16a551b62cb946ca93f04dc186451787a2145c1fe549b87da19a2066c6690cd6033421f4e359bce160471a54959666326c5cc4fe98a5e302a0dac34123d505ee0da808702f535967f48d64a91b2d7c1ca8af6a91714f42a18c20a91312c4022547f8f0a0d943ff86dd28f347d4701546d8c4245d2375c647284616f40ef86eaa8b318d43218a968dd70dfc375544382f211b42bb543ba8f2307aa1bc32f061541869e187bea09f4184707826b209d50660a392ff0462098aa0ac4ff0afa13f29d1ca59065a29b211ec5ff04794ae606292fea5330dbc4165285844e518a66ec36f0c3e143c66e51fb8cf64b8a8b3c5e70cdd443e226836f0a1211da84cc629233219b271bd0992055337620e882c972b142c9544b938b9209d25c8c0fd221d2e2635c881e9703172486d48dd91ba50525bbc0cd08812dbe31c809b0dae10948b34b638b8a16f43f381e90bd5198e331861496a71ffc91492a49687441c2be8694959712542524a8d99362e2a4eec42528f2237694287568e8714d43a1883291b718dc31c8a8c908738dc9d143b780ce4a6211ec23d07d103b6076870d17122d8c315862d13b903b65c48b6301da2e0428083b70a362ddca1a87fd0fba113431586a10e121a9c95c8b92876f2d0c5c483b717261a9c5b1912128311da620e83c710850ede5b18b4317120dbc2cb876901da2e0428086d309621cc43968b91172a189432494bd290e0edc56580ef16de129466e86bd052e47ea3b4c0ed0a3d08163c287ff0f860f241b7861f0ed20d92076c50116a62d8c46e88db0a3a14645a18b77089a1e141e487ff0ffa47d43e187dd17121a841b7861f06ca50742e98e03289e11dc1f18205075a021c0768651100a175aa0ec78526864b325a9d41d172a15145a9541da86e2e0464b941d16ed50de2978b52a86b149c9555425851653429f3c3bf27cd507629d8b5293bb277439d8b42a8331cec4ee5395a8f203bc2269394a81b107c29d8fb6a7ff072c0f65325821204143619324a7df18949f4c6a70e0d4e7e1e4862301120f9c1d191e0a73b04a4078536d812602549ef940525aa005402f80f31fad4d86701836f28b14d6604993df046e0c6a965c1b71a5949d6192921e8ac7114c29992748a0b144c09d83c90a0a138c2b1817aa3c3143496548578c4e4782415c3c910550a1e1438856a6ab1884a674f0382c63c0a080c0510201336e35a8cdaa59b1a84966534d8d665332701c6a11c0546263109188a6970f249a0531780c217aa282c3c90a0a0f9a90fc6212312075490f530f8c4e19aa978c44b0e9d0dce30f8372a48f491c80a8e7502e234da903c29f240e457a64bc5490a324bc43838c970d0a183499e52f18a92180c303933d0d1e13da96dc60323694ab68f387a8871b1b341c6474f8d3a1d3a1c6c6470cd619a42de8291071a10fa3a7c59708e20dbc30f874ea54f1c9439386852435326e1958c9aa44710d420183ff261e0f3c9e693608f4706dc09b852f0f661e8c8a6520b8a5e45328f0c4350cd947563fe88031076478c2fe830c86e70dbc1b951bd865620e28d5c7412235462e02f843ea2fb0df41b3482d878e20b21b9c41d06e545ee14f832b1629209e1e38826a2cf105c8f38782a2c71b2434b84a722ce049c992810480df0cac037515f853e488a849c54b269941c61138306a0270ec422c43698c820da2068c13b01a13896306840490731a6c14f82ef03aa423418f88390f493626712871a98d33f7429c949e8ee314f47ce47158c5236221cac32118d21cb419686b10e2a0e543b8885920e230b23b8cc2d1fba2fca38ac71518d2) (ReplayFast.packedGroup 6 0x14bc60e44f98a324a448bf43b38e5a0c1a14dc79d09f214845aa854116e21b2422b8341161646d430694b128520a6c1c980670766493a3cec33f09f313e4290928689f313e4a488b7089f315045aa44f386664b8c88f91ec821b0cec08641218122025431493ce81a7034c09041d9808207621eac10506050d8e19c833b14b10c76293853119190c1e18381b707aa0d8c644831d264e2fa21eac973172e389c65a879d157613cc4b98b9703520f541838c1b24ce026c70c851118a113ce65a8973172e06a41ea8135064e0cf455d8b312402043460d43d5932e0d8c644899912e6441c5cb431d92e62e5c18383d50639126691e849909f90c764bb8a4509e6022418e44f392ee0f644b98b9706c632244cc899727be1a5218ec8b9063a25dc5228973172e0d8c64483071332265c0db8d370696355c34a8d6d15764dac11f8cef1a8a09ac9be8d4a863b0c744b98b971c4e13e21eac1a9036e25dc5228089060e144c1ec8559183610f420e8d8125aa402218ec973172e265c1b18c8913320c74279897707b22ab49ef809307aa06a427e4aad92ee291404483070a2625cc5cb831d035235d218ec977148a0f644b98b9706c632244cc8997063a22e49ef91ae9467427c6ba816f1d8925de4b98b9703fe25cc5cb8b3111720c1c7138cb524022aec971885d2452212460d48b9860e14bc60d46fd8646022445c86fc92e70d8c6448973294e2fa24b9cc5107b20c1c2ac8c1b087a107407783211d6a4eac54490b09003143c1b94507a3b24ed413b43a1853e2e4214dc6c908ae0a6a1b1c5071c4e2e5c09d88010742200c8f1836301a1200618385231835141e2838b9702760c1c65a85250742200c8f180d106622aea068c29901a11bf619186fc8a0f32d42838ca910024dd48848a4503b6343a400c3070a4a0cf455d8b310272190c40083a08a0f32d455d8337166207fc522832726ea32a40ed8c51096644aa1d0c3070a0e0e82426c12525650f2e8538eb908da42e21b1c32f15750c1e1748307172e0ccc1e5808706c632246288821889a14f428584e109cf200c8f1908e860f0c1c598808703fe208452244138a1652921a1c3c908250c1e17486b7010e0d8c6448abb23423144a758be885d3306c1748b97010e32d41838b3106560d8c644813d068631bc2a591b515762c2c318822701361ecc657884d0f4d0d0e0438363191214ec1e682e9172e32d41838b31027a114c273880323c61ecc55d430786820c1a174ccb5010e0d8c644833f06860ba48f58b310a9632bc9408c6f183618f49f581e315750d0e1a183068797021c1b183ca884f1c0422686a5084d20868d08ca918a21cec5f447ed84360a4a1b1c51906c513e63ce8cb486c70d8c65a84f90f3b0cec55d44f9a9c613e41b18cb50a8e31bc60d8cdb10b244748478b971332265c5228325225a441c0a08c1b18de0cf459884d31576028c07e809b1b5d1cfe0778ecc89f30d8c65a84f908ba4c9c628837b19522cb45f4468f811235b227cc54518350d8e39f8c1b0c1a152499e81e716161a3c3658c6f195e0d8c27c8b310702134c2a080fd1e951cfe2a4845d22fe13ec6378b0b183632bc1cc83811576306c93385411da50c1e38886cb060e1ffc914873f18de306c392872323d62aec29085490c6232bc644838101360f3420c473f8d961ca62a58724897b058c6b14451813e4a4c8b9444f8306386a1f4c5f90e350ba63948caf0e4e1c941748abb0c621aa43648b31183631bc0f18c6710421cfc3ce83e91c4e2e5a1f4c329053e467482982ce860f32d43928549060e0f2e09c8c888743138c1e68c1a860f14842a5854918de322460d820388a6505a0e7c36f1d6504fe14c80ef01334e9418640878132021a021c043170a0ccc043c3a118f2021c1e283a118f2021c28d8043170a1a2434c8cb1192630fc09a832101de1e84a718a32810f04fc3f087c500862e144bb897317ae0a641908aad060e1e9c3d291f50f1a30fc28a86a501de315c16182031926187c1b781cf1c0611dc23c83ad0896113c228811f097a000c3f680870e6a0f2c1f44aad80862e141138aac993303f41c14c678d724652608c73922bd2c86359871a90771aec90347d3889a1f4a3f4c32102761fa22ebc45320b10fae29d84e287cb089c891919f22190e8609f873d00862e14608945d187d0d6e33e84e685a7089ca1b427b87d617bc1f242718b36179a0fad1eb03dd06be31c923903c6194c138413f8f52010c5c28099211d044e35a85430e350266021946d1709010ea5d8043155a4b4c59085d71932078c2cc86b70c861bfca508a33044653244bb8973052e07d43458699062e04fc42e885b035e1e0440e8799107609dc1389239269a0b4c16791d906b6026413d83a1022645420fac04325a62c8455685d71932078ca508a33299207d409f885d0f02319a0fac043155a4b4c5908c9903c64c840fa94c9294228cc192904a98cf20c48e98c9c900b087c17f45d78086383c09f885d0f0247d442d94a11466324c2cb92d316421adc37f82970d46462441d85c70bae201436694cd18cd201655694c9294228cc90a8c9d0dae30422ebcc930d465284519862100862ab4707813f10ba47d40ea85a923120e9c9698b21052e216c3cc87810b561adc99094c912ee25cc0ef81ed194220c416982cf03ee02642eb81131009))) (q (q (ReplayFast.packedGroup 6 0x1aac11888091276237c28c90c312c1104e940935f11061aac396887710e2145439f851929d621ca123c8650dfe00b44b5874b11fa24d4927895b12320c9407783cd08261ffc1238cbd22e9091e49a80ef064a00b40178933048e39f23a5c86512d6088c32186ff0b2e188469d893b11da493c497890d064a0f3429c946322221d2c897885d0f921ed413c91890b8e4c3c3378647083624dc20a826d108134ee016802f225533de19181d5235642324b5c089126600ac0179214926700b40158935113703bc1928cfa90cb228c432889b0e5a4d7c4534865a502219444e88930e76223c471c51d245d010e395872f0086229c44d936506e2227443288930e76223a021c9330e5e1cac326805700b60a4c9b2862d29c626140218ccf0a02147428c85970c3208c4482896511c60f2409d91f692671cbc395893328561cbc395802d0062220c43c887706e21864351887110da03bc28a836f0e7e3a5c28c86530cae4d2c4394933805a00bc13e8cf712d6075473c80ef126533de016802f19ee26140ea8e7901de24fa67bc3711a760754016802b126a23f4077808919ed34ee016802b005e34ec73c808920d703bc47643df87be41aa066d49b0199414e1599052a52303bc57545d98c8e1762940c02b005e20d2928c2972411235e39d8900916b24d445a8c9b11ad493e315802b00620f4428d8404a25324fc016802f22511cfe0168031249e0dbc39f524f805a00ac43c808901de341291cc6e10dbe43fa918c02d005e41042368e88a43b00d494f5113a712444a904c597241148560ea91c4a047090c81152079ce234cc0ab8f64a40306740ca8f12a3b337a40cc8da6a39f15e439051c19eba4b7c78351afa70613828cfce7328d23d9a2e0c05b0b814676192813b0f4146561b780891a9d45ce67d8e6702a239528a8cf6508da393a897c597104a1dcc928510d81120c940779444a1f3462418f921c9703107c5c050ef8e76221a873c5430a8a2442869c53d0a8a245213fc26b04fd4346107834b05c142e61298206a0a70adc75e500386821ca27a6cf4d21b2102c8694f4d8822103c8684f498e3209423f8c51d080912de10f91ce88570ea421587f1096d3d1e32986df060d3b4e2b780869d8b048c0e04e3b8dba0c1a71ac54b0381383e225847692e725cc043404d823601326bac1232565352e06181c099c301145494cb587ee16d2659c61f268132be31a863b147d2fa62e585c9060d1a36346859b0d0e2fa437b4ca98e72452a650c6bb0c7e0ca49db4c9d99662cd40f18abe9927296c1958a6e9837306c6554c89989e078c5804c7995ca2eec5f68c9b169131c68c494d5211931be9eb808e87d70f341f54c65a8e22fb2628d17105c530fe62785cb18a9101e1e08406800704740014c1b83aa291a607c2990d4608940ea925124620af25f4c6f917af0f0483a4b97878217925c8c60527792e161de844491b323640434b3181de314a596c22329c92aee0778c54955b2ab42ba857321e52ab6807856f20111eb626187ac93331824307866a932f314c62a85cf189125ce397830691b3011462048d5877a43ac26c48cd808a010a404c72d0a7d170602c8057005a00bc02e91f32256250a29fc0451265145e288939489f327442a0853b0a8a27544eb81e713c5099e463851711aa099c2e085c30a7e13e4467453f8a2e235413385c10b86218c465853b0a7d170e3428689132d14fe4628509089a14fc472869d09520dcc3c245c18b8614fe28b88d5009e015425484c306e21a9c46588cd118a231c404853f0b82233c1b288d88b8314642e0453f8a7e14cc4738c97119d202622085852965148e87c8e3b081643ba28bc51711ce1cbc39688e126be239228bc8c70a461564133804f0076015428b88e1088a1094718809b1119148e291852d119e239c2ac8267009e010402a88b90a2e03b447088c7088a10942bb88cd0a520e0487345778d92115c4cb451780a201543aa84d8878b015402884d084cf231c02a804f0a2e099c21f84450c4e236446a80510952136446586a70d421c1c1e28501272a233a133c8d90a2e2354020800f0022014c02a826711ce22e407685770d4e4d7c47085e5084a172467090e90702233490882ab091d15de028805509b10dce3fe87dd225d099e38888d90a2e23542908013007600f402a84a90aa6099c47286a7078a232c1bc88c50a1e10741b9836f1c421f0c7a38189101215da133c51700a2015413345178afe15e44638517119e151c466805100aa13542e0c8cb008200fc009805300aa1a9c1e28707118a0ddc46c86030c4a0dbc4708407083e1704868838101d9145e28b850b119522e632586c728c1170e028805509a9145e463857f0af2170c2c08041001e003401d84a9117238a471a81811ba205342a388cd070203b428b88ca91730624801840b2011170e020803b007a3d247a6840b1b75145e4668051008200fc00980550952112c26a86c10b8617142e3860311b24f3428b86a124fa23122ecc5d928c91e7616b845d842207b214dc29b08ba1e7429091bf11711e7622e852118e214ac8df8c9e88bb25cc655852118a603bc3ce8c9f0f9a14645f5845d26a614541b7837b27423b324b9c99912e529160778cfa933314648e0917e932f00f402084a6923f248448f802092e714c42a28c0e9173150c2988c648f3b) (ReplayFast.packedGroup 6 0x111c74a8eb50482195c43f42b185620b7e024805900ae07040218e27000e001435f86a70e12180c39187210e161814004834105561a5c274814d0056489a158c0430092016402b802b0062016c02e82b105fe1b2c15dd4bd06821c8c301860f199e111493782de85630124017803120f2409413082b10a7d0986016805b00ba26142d181d504c2220c94085ea856300bc81282bb056200c483c804900b200b402e84d920fa11b436e85c1126a487ca1588708b8315bc36e907b0cc2098229fc53f12e9119e04d882687c71a8c95842e98b9e2cb216fc05700ba0124223805b0bd60b7c4bf893b11ae21fa16fc04900b2017426c82e905be173c49f89050e76220a16fc02d005600bc01882df20763a2c6a3903f07ba41aa174c04900b2015c02d805d130a1cc44b642df83aa220c438846710d90986829908305723aba021c043130e09844cf804912f21cc44cd9281110e075402c802d005e01744a184d9096203bc7424261808617049b288868093010c002800b05d21a9c1b883e30b2e012431293e90a02146416f873f172222ac484874b12ce187c38087ad124e0f5c322874f083620b41108223234e09823a7d3630e9d1eb61f182e906e2010c39f8909009218949f4851912ce0b7c35085c71c0620543f080ef221d1d3e02189931156015c002800b0062017404f892707261eb4290874f0f0a1b0c36287ff12ae230440e81e318cd1eb67a68e211c46102470f474f8a4215e43c286f50ffe171ca3c473f85d2012431293e90d4e1afc91a87550c9215ec2bc866d068e1be216fc2e9009218949f485190d4e010c449894310ca1afc3aa864921260b7c2bd86691256243449b85c70d72191440f404987c60ba41b886a70086015c005805b00ba01244a188ed1276325c35f82df121a110449b83930bca107c2e487ad21d20e04495404987c60ba41b8804300ae016c02488ab1212266c39f8887052609f43a7473fa6ca0ba2024c3e305d20dc4353805b00ba325c35f82df0bca1bd4254873f0a421f9c024888f06ca22623f3c8e906ca244a024c05b00ba0ba43538c970d7e0b7c2f2805706e211041f180310c8a012447c896112ba0dbc5c042df800e0024005805d0c962c2c8f5854b08c20e448ac87e705be1712024c44d05d21afc1f183710d4e016c02e85e50dea1eb4254873f0a420d9448088f5009223fa39fc6bf0d4e486c39043e385d20dc4021805900ae016c02e91f3113a24d447e8c9712b624641f1897f0827107c46e43e38086016c02c805700ba47cc1748919126a0dc447e8c9712b6142444e86a70eaa189484994b30af6253c9b18b53070225f2174c04300b2015c02d805d05d247cc4c283e311c6424c47e8935129e1354256841301124a0443c4413926a00b401580ef1a050f8e174893505d2010c02d805900ae01748f98c9712b6468447e850d0bd625fc4c2889d00560f8c209829310f2202413e808912fa17346ac44138086016c02c805700ba47cc3168e27224222d43428ccf06824b3a1f1d4e30e7d0ba602d805d05d2229c1f185eb08264684447441387c6228c02188ab192e226444985cf0c3200b401891a526c20dbc0ab8ed087c7010c4558c9711321a6c4719093111e224c44a85150826113425686c724fa172c44f42e980860024018805b00ba0f8c4cf8c9712ca0ba431288e30c92424c482893f12aa0dbc35084130d0a1b1c36594b303de179c4c788bf0cd2078c491857b0a664142174c3e30086267c64b89650ab200b4018805b00ba0ba42f58619127e1a8428580ef234224141b783c9221e3b443ef865128e91d3e015803123290f8e02183e32342250c3a783e30b2e389c3f8862d199e24ec47688652406232414c83210272088431c83c926391fc61f188ed07c621c430f8e270e9e0f8c2cb8223127621944648639064618023a7c3e30086238c4a188ed1c4e4a04a5e88c910e222cc113832919ed0f8e02183e30e9e238c94090ef12111d3e021802d005600c402d805d0bd6266c2e7874f0e963b446be816f21551d3e021802d249e1474077892f12cd0f8e64b869b0b2e0164002800b00b601743f883d90c3e0dbc5c8874f0c4a192484984d510ee1c041e484130a121b1c2f3866b0cd2119c1eb841b234e172c1f1822120c2246a3a7c36f005a00c402d805d0bd61d3c2a58b0b10e603bc76848738b9e172c4c5474f80b601742f5836f00b200b401884d508ce173c077887312a1119e1b7802d005e00c486e8ed12076337c233846b0daa0ac43a747f19186237c02d805d0bd6015c01680050d92152c04f87210fe2240483588e90b9e026c6d147f18c1a180c01580310fe1237e02d805d118617ac64b802d11be254447a89490b9e03bc28e892f8a163b9246fc05d00b2135402d88c30bd612b48d0802d120241ac2e78ee09187325c471909311f223d471387010d5e430c461487790ca0164016803100ba325c84984d5129203bc439c4ad1d9521960218943192e24ba300c7010c010986021866b04c2192444348418c4a192433548098012002c02e864b0d8e2c2c2a5857b07222d8c3dac6250cd91d2e021890906de250a209c509269d091e226833b18d1010e021824708261d2c940886d11c620249af88828e97104c123890110fe538c9b2851d10120c1a209c24710ca1bfc209887f0c5a538c9b28977199e)) (q (ReplayFast.packedGroup 6 0x1134102935f0c4a1c2434c88290f2215643f3867a9053217c37f86b70e3617cc14b88288cf7296459489cb0c8603bc0ea83250e3619ec16147e7846219aa102c72f0a4a1f9c304862b231a256c35b871b0c862ac41028a7e92b72b841028b2690ab1cbc29287e7171618ac1028b448bf3217c18785010bf214941f485590e221cbc9af88548bf3149442f83e901da4aa43ff85f90c861c6c33b86b7165e07fc8c68ca514820884310882d183117e62928ab907d318ec590430f8f520fa42fc8299061d0fa6292885f0f521564388871b0cf61acc355872f061e47b4110822507d2256c9af89b50cd718942cd88b50c8e0a2c9e5866b22620efc1f6938c92b71cbc29287e70c5a18ac51c820513e50fa642a935f15710c2e8d7830b0cf60fa24abc7d90f161a940778865266211d24aac35d06c251f424e4951a8a650c24a7c6030e4125263128668916b191c31286148bbb09f445a41e983d21774a514943920a19b2372c69b26521b9249fd3ab25aa340a415c70110550d9e1e783669277008c0138029004a3a1c67a83f91d0102660118025013124de3fe9398926b01cc0a1493387021504715492f8a32328a495c1370f41235601380290d4616a2002c00511a9076600281d8924f00149b44671800a19c2491c00516851a56002869492370014a014919800a43aa1c2c005070907ae00281ea871300141c44149800a0522489c005180124360029254921300149384905800a47c2480c005220d23fe00291a891fb001488148f9800a458247ac00522b50f86002914880430014010406b800a01aa1efc6430e850f6e1ed83df20de0f7483643df87c20f7a1edcd551aa20f6c6a748ed98da03f459548e9a7460cdc1988ace885700141de91e488170454240840b08550e8619583a091c714bc5b7400182ca0002443c639110d1f4e38087d291bf0cd494a4479826211e213fc0ab04fd236e351919c91af089467b43e5865e0f923b2c32f0ec9232630f9466847b17c411e48c3808a52323a1c6b50e85230638092848a071a8c93a42058a06081243cd3bf10f1108e35e8422917f1b2480148b5844a43e2459c31f181d22ae350910e8c7b18f45c448a78c3e4d82451c50d273d20ee194883a913f4d9494d48658d4a21923d0c31f0f41227630f94088e531b2439448998c6a236a152c2a528e515de2a68576912b1c0c9c948938e024a2a238c6a108e1223e197944085e31c0c17848878c3a47ba441c627244521fe34f932e90f318b46474877864653c2211c453084521ce28692c890e31aec8c143698dfe0da2436c6a3243d078619d81e090cb0a6462b47a18d461e82416c70128c5209e34f9336903f142ca2648138d3e3f7a404c0050782087490247f1842a0d3a2fecabb149253d465644df8bfe17f4380844d0fa6137a3f3c72d0e121a9c18347ad83560302169c13705a51e760c18dba86074fa438386850d120c0a3a7c6a70e151d2e0c781a11e191cfe342868909450fd6020803d08ae0fd237acf4b08163d3a330c0410076402c6f4840b2009196e3c293431c05176e24a90448b83026c31c8419082e17fc32b91228b671774916453f800a451a247c00527cd120e1ab879d06a511e68dc84d688e701cc276814488c3018c03085e885470b8415182e487073b1c6cd81a31c8d0c3662481d50d46188414c8225063e0e0c8c48813101a205c39c8779061a055c12743838b8e0c7c624838318aa265c61f86250c8e19ac13c86df181d0e0e2e3831f044a0a643818c4903aa188435392111602118435486c30d8230ac6278a9b22be0ca4644863f0f4e1e941c1881d2412120c2d944618532452c6088a9a85cf0a5c17783e285bf0064a1342bb8852107c5a742b18d4e171c2e486f50d8203b2155c4790cea11ca130c62d04ba098c0e3926a80bb4e1c173405b800a00f490740598bb619a202bd2d5280a0d4a024c6030c1e0992021cd0b0312338a018c09b065e3872017c6130801002e13e93148013114c2724007a11a075465440058086001c004800b000a1a9c35f87090e16180c30287230e42389c1a0802f05561be434b848f09d21182017c00500921a9c384862b00861afc30187210c0a1c2c00380091c4e0be4155869709d2147a015c02b0ade15cc737402b9daa15d473840058086016402d80050e12180c01582ff005b1b2c1a087228057001438486250c5a015c02d8293009201640e08356800b0ac4002802b005e00c401682b902de34f2018c6850086012402c8057005600c402d805d05760bfa016c0490a7e016402e84d905620014016802b005e00c47548e7b1d4a33e412282610e62522449d928110e10ac600280430092016402b802d005e00c402e82ed19760acc15a8e810562136429f8e850dc2157c2b9893f2462398c2558e3512a90ac6018802d005e3a040158cf50086012402b805b0d4e4d7c35f870924c2181c304862d0c56196c1498e831cf20f7432b8900800b001416f85c0800b001415882b700920164017805d09b244a4370902e85630014176804900b200b4017803100ba3acc73e84d91d6e1b8413040058086016402b802d000a0024017803100b601741588eb31cfa3a842e082ff297a0d042f591eb1d623af40f785a31d1e027c44e826f1b311706015802d19f600bc73e804900ae016c02e86a726be1c24316862b0526) (q (ReplayFast.packedGroup 6 0x14841bf85c085cf08d471382e707c608a462943e384620a9c7138c5306e7537414592e7226212e49a48c6285cf092c38082ef052e1a8c2cb844d104e1e2c07782c084970a9c71382e7039a538c97393a1186e03bc11882a71c4e092c30f8619179e322c28e828b18f644c460592f90aa62a9c29794c685cf18b411882a71c4e08a4645873125ce31ec8d093ba84970bbc14b86a304620a9c71382c10f1e47d496685a7179e172c2e7851d190e19ac6454235854e389c4008373190632340ea8621064a1dd46458625186e2a9c0778223046a2c6414b82ef05ce21b443f878f0b8e321c3bb86472466092a11ad18d067a08d425994f686e720047138373052e0f8c65682ef0d62389c1928c4901de109c65e939119a90f8e400859706e61c041f1844d0cea20041f18e270e020dcc226882d11b2075435182971c4e2aec19282c30f161fe4a1d482d9c4e46849f985970ceb209c3c5867487c720047138a9b04460dcc62a859707c61e3c33ac32505cd0dce40082a71c4e0dcc33a867d0d02114c2268c4903aa2c04615918d067a4b4c15086d104422a6c1f1878f25fa0c940818ab705790f8e310882c86e7389c1b98c4906e6389c58088010c42165c1f185011c4e46349698221026a2a6c42a87ff105b20b45fd485589ca0f345fd43739002389c1b98b2b10aa468439d8ae490ab2cd43528b232912145c57943739002389c1f1833d25a6463411a81db026a215446c86a50a0212cc1b985fc90ab389c8d084b322562f84425c32501de0224439480187c60a9c7138a3d149228ac2cb8701100228d48d089f71426113407788ab0fb21fe44139411139a04d496948019c4e28f435182a7145620044e692d3026a212c2ac850114260dce293948906e61382425c44d142520067138a3d0d620a5c1538e271456165c50987d3126d0f8e71383e3147a1e6c7138a491002328c4fb48498e024ff2400c1351c4e537452382a71456469450943e3a9ba0a9c71383e3190632ac6568ca317c21e6c09a912d18920cf4a088509156a2cac3fe827d052e0bbc35887d319ae0d1c669479b8e161c3434592dc87c7389c0ea83e3026a1e6c400870d18aa18ac44e8bec90031e6c1f1813503aa537471388010e1a314c315889d17d52006a7385cf23122034380862103aa165ca6e8e270e1a18ac400844d104e227457248018e022eec54d92c3229d1e6ea6e82a71c4e322c64683250eeb173c5968aa687c70754a6e82a71c4e4c8496981db07c60ba458c8c8b052e0bbc2e7850285d34c840ed81d505d10f8e64682e982720c947b642a7854e537471394a70e161c34a71868b0d4e18249ac94ad071a0f8c174880915050f8e4fb8a47147a292428a80ef06de173c77293391d990ba6192880917c22fac1748bec871b2eec50983e315350a9e71385190a360a9c5dd8c4118920e345098a9b07c6474c345935910a90f8e629832518922db459687750b8e17244cb878d189e1a9c36092110dee2c04176829707c50e361538e271892146462081ff26ca442443c8b0118aa0c9c54d829705de21c462786470e62314a153c51b1c4e0a9c5f080ef054e146c28c8e27071a3254656935f26ca1a9c3848cab147a18242148089064a52b467d85b51d691c164d7918c871b03bc153851b1c4e2004345838d165607fc19e9359147a12cc58e438d9c4e200455a87050a320114a4486a50a360b1414b82ef0d621cc419a8cab0f360b3c16881e311da329c42594a907191e6e424879a9097212c424d2291092305a400d1d30a320114713873119550a9e28d85191c4e2e44077880117b2227c4fb890d12b61a2c34882a701b253da4adc9f7064a07540db895b046a076ca7a93ab1f91256ea56831b09da3aea44fc51b1c4e14644008bd903fe4d945728bed052e0bbc3988beb113e1f9c1938be718ca461c541480181de146c28c8e2712b618b49b288d910022586345912092bb46e41be480186de14041f081cd259a20543e287e110020aaca448c1e92b70dbc39d80ef0a3214047138a3512b64d7c524948905561f7c3e188011409256e7138519146a03bc28d8b91148e10a44ae86a712b61a44153912501b2076c7598ec91d0216d41598cff1d4a05a473580cb0b61257652387311491256e7138519146a2e4435387090c12463418d89cd09de1a5c35486c3143e14ac07e87da84f74cfc13d490d8a424c9c11d91370126389c42a852f175521560ea83250ab208ec04491c503ba3cc49654829864a0f6411d8fc925aa4712404c08901de1454682480780ce37da3d7c6a30d4a311a3b1c63b0c6a497233dc21b042e09722f9c5f70be653822fcc6070c1a0fc49e794068b5f269c04d89e48a4b0a84353890d2319133e3d7926e86cb078429285ae861f196c3b18364861703f4267430986624b820f0c72f03c20c24396874f060d0c26312870d03c3078435392790ab2136c28f42058d4e498437c880906a107a609d885f0f520c24340830a83c307a4292885f0e5a1ea42ac84db1532190c38d935703c203445b341e197f22a6438892d3067a499c2a981e083d304e4102830f0a4a1cb42fc850129d2201c3ec875b089a21549af8b8d0d4220a456781e901de11dc23a856f0ae6510c0bb8325010a27841458260840b1cb42fc82050a4a0cf438884b30ab2136c07785531d8d0816292885f0e5a) (ReplayFast.packedGroup 6 0x1b0493d8be0861714a41c0913b177506be2128637211a1e948f4800b14ea293429486bd061629ca005c61d211a1e9c411881d0f021ddc112831f04fa20c4005865903be171ca1c8bdb035e2b72156d35f10f621fc1148b451692109435f8a5d0f062cec44f86bf05f20d0415691eb072e03b41c090c4913f1f9c5608507844618dc471809b06fe0e0428380ed03be4a8a3c1ca5d26be2d1421286a70dae238c3c1837f23ce1d5c59e8457291e521c2a6860b22c521fe9af8cdb0c8214b4397871b12062d145e086a90d6e1494570487ba6be2e9c43b8b3690db4d7c9b289ed13e621b443cc9cf10ef1cbc114486d85320c849b289e526ca269c83887a90ed604dc0db920a90ab0a64638908d0b8e1e9c3d286fb23ea1e341769112905b165c38189bb13e2279c4f582990d461aec226914101a1141639e87610a09209e88e908e90433bf40c48dd290373fec7a281811f4d141604486230a09180611286230c01200604488768e9b1d343c594b48fcf0a5c56047c7852e2b123d9c29715851e5614b8ad08ef70a5c4dc477581de236a37bc0ef0e76236c572851b1631122e4e68329136d044e198832d134500c6245811313b61dd418986f7145a0cf401891a1138a288c50689ef237e1464a56854701de145450c84d301fa39323bac775144600c60188a3d0916044c4ed833d138a1adc29e89b10c861bdc5168327234227bc6c48a0c8eeb1bdc516811313b614643cd46f7806228f43968a3b26be1dd2089c031147a044c51686f70eeb1cbc51c46f7806228f40898a2d26be1cb451d4113822600c451e86f71446170628c94dc822728e40898859223a122c193908e822700c451e863509160c9c3958a3b0226286426185c1006228f43958a3b0c6a451495f89c4891721ec245877b0ee9145e35285168efb40ac83b82b71d611dd60188a3d14761aac3ba89db06420a649c789fe8eeb1dd451d848b10f61dee36282f9040912f625e8eb08eeb00c451e87750e5a28b23bac031147a1aac2459177136218248d0870d141a27bc28c94eb1445122e0188a3d138a1adc2458a3b072a1cac39689db147228b48d08a0d23a6537425989ef052e03bc3458519062e288c4d88135089a0cdc45e8cc10c7f1f4c3fe448b938a00c451e935f147218d43978a2d0672122c2e0c54513fd122e1b889ef0d4e28340188a3d138a1adc6c48733144500c64d88031138a0cd43ba863f146e1b1c32585c1144615242a68a2d13fe2864322809b0d7a03f4245837f0b8a077c71389db044e0a7c28345c18c7e28dc4ff86450136389c01889c5066a276c2e08227053e211c0ef925e8c7f00c44e283350eea1aec0f1877b143203f44ff863f01364fb41c0877c8ef700c44e287750a9a27fc511809b0ef61dfe0f1863f066a089c14f925f108d17064ed8031138a0a7c19482270eea1484363864b23d617141bf85c1143215344ff8a230136211c95692a48b8300c44e283290eea1af407e89ff0c8a026c2e0877d8916288c2a48a2c806300c43bdce2713b500c61a091eb146e52f451c877b147617842e689ff13620cbc01892892326432c32b90688ef71b2c1a087230c161dd417c877b03be0b8c170868b27a61be23bdc6cb06821c8c4ff863123d628dc4d882270eea0cbc04d82770efe1df440d91ad18ce28642a68a2328ba28323bac775286a27123bacb0b146e26c431f81e30eea28ec35f92830e420c9c19f89ff0c1a276c04d8227053e09dc283877d143244743d98847026a52c451147759c4e276c64d8a0c8def28341998139104119d6954866b9006478c06845c18a66089c1a089c5013604f41d043e38b9246221c6c51f29b90dce118913085cf42d476c82b920790a9e485899d085225ea125ce6902d233f2114c24b04524d941538e2705ce28ac61b86a724f21cec5e74205840a0d3a173c2e71c4e08a49b286a724f24d7c1c642e7849608a435387090c121c2c280927926ca0a9c71394ad2692076c89582c1889a27dc1e480ef027222ac93284e4846b1b048fa8781231208d48b5424b84521a9c384860924f24d949af82a71c4e320c51e8cab17c21c041e48c49295a0c940778089197a221c55a4235846a084410986f6846b077c0f68831064e4dd2114ce27045231241148e2704962f84656823503fe2cac17782970d3e0a9c641862d04624b9c09a93bb01de50440e687fd0f1a0b02125ce27045232b434f82a7190646846248c952912145c60b4229846a0a9c713824b191a0b9c8d08c5511b208a41838abf13ba307a114ce27157608c4a5691a111b207fc15394dd04521f9c8b88553193a0c7474942e79c4e2fb471382a7191a0f24316823118aa142493687df157622aa125c23503fe08c41538e2704960b9c1f1837316650f8e17381cd03fe389c35186190b9e169c40a87e11602389c1538b190d461134077850b115611d41f18ae485cf07fc71382a7163218b4118822904ca2ccc0428b010b9e229c57291a105a31cc4591424b8d46165c11a8e2704961c0416881cd04520b9c6298b310a16113441387d9115611d45f583e3a3425222173c9610c5a08c4713831b27761c3428e873111b10b4611a824b0e021ac417782970d46165c3168e2705ce18642e785a70dca2034254870922121dec3ca87c7104e1a14344832705a2114c2268a9b01f230ac25084a317f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c43c193650ad602bc19290811d760adc81840af937a0cb44e94003864e0e5c35387090c064c149b28003015e0c943ca89bc815f000c19383970d4e1c2c28c87090c064c14304850124f24d94057848d0b2e109c1938321064a273c4dd89f706320a5c3898719026a1f4ca404427864a27aa15fc36f0ffe1ff43e187dd289e05bc45540af815e000c19383970d4e1c2c28c87090c064c1430b850126ca0afc190832513ae26e44f183c9052e113438086a10b2e1c4c38b871909bd0afe057836f00060c9c353897124f24d9402b87090c120c54348912503a703bc67f81691cd502be00193650919000e193835105da0e5c353870b0a3215644b8804b04f21e0c93c936500ae1c2430193050a024d7c36984950d46171414b88791cce39f4a2282bf015e009c0e981d50f161fe40018a131412279c0a88719246d000e35182bf0f221f843c791f50b2e000c4fb842713d5000e455836f1c0621d451382ab1c1e17440014879864e015c4b885c501de21e226fc4df268921e619380570f2a07547e481631a7d1e5619c8a128b8b17140778ad5242a26f22e2ce7d03aa27344de89c113761c6445592650f091256193839712e21a9c93c936500ae00c424a8af915ba02245224495a6ca00c4193835105da1a9c385851912e2012c13c92790e12180c9828297092a32f4a22808917c22ecc5e384278e26109a24ac0ef06723122246c32500610e5e353870b257e161c246430b860218dc19685c480f3018c03c42fda6e24c4403cc0690525012e35383270e160d3c1a982fd00f24dc402540bb97322e3c4f187950562140a03cc327069e0bf424a80f1072e0be41a987830d4e1c2430193050c121814385935f264a0c2c1148315055202ec28c857d028a01e443c40bb8d4e1c24193935f0e16180c982878306a60d3c17e82f9072e125418582290c0a4c9407881c1017a02ec43cc8790a7e1c64173865720c60ae474e40bb8d4e49e405d870a90f31c646f781a11e350c2e92c8147237e0c2a24ac397064e0d3c17c82fd06a61e0c35393650e12180c98286090c0a1c2c9af8319264a21e4185857d092a3bac0d28f70866f118c3978a6b066e2b3215dc2bb23a22e0a15dc2bb167e109459b4879872e0c9c1a782f90d4e1c24301930526ca21e4245c48b13c521e635387090c0a0c9c1a782f905fa4c941cb83530f0649e49b280570c064c14385935f10f20c2e18583e290f315f40cf81971e523c6c1208d188fa304e44eb4397864e0d3c17c82fd06a61a9c9b287090c0a1c2c18087d10a3215f49928147072e04dc7ce81a51ddd0e5e1808603064e4c1417c832f072d21b643686570ca63ee2436cf7b0ca23e0a3e8c6a70e12180c193930506020d3c17c84630d4e1c243018327260a0d3c17c935f065e0cac3e841af8d4e49e40d747f1848235a23e8ca5b0e5e295a3c1c32726ca077417d87f08c030c8c300463794260c345b445c595862be445989bc8ad708a49d78b688a7f030419c832b04522e62296c22923f114a639780c08917269419b89b88227044c245446388c614965c391c71645118e2318331065a294a264c4c9216a15947f544c98ac215d47f84495892a131e19a832f06762b4224ac3e30656268c0ea8a5487c729bc19c8a4a872f0e5c195833914dd0e5e4d1831f14950c2e197833501822b443978ac686071b04a3085c50b7e0ed429f4235a6ca08d44e7830b059f0ce41144235a6ca0cbc4d3400b80162164413800b10ba47d435382cf052e0c2c11a8ac10606484211ad1f526be1a9c156870915c229343018add046a0f8c56f430ba6ca273c15689ba859f4d7c9b282cf13da21e44f942cf801621748fa86a7059e484415683038b8e46245a042cf80160b3c181830b17a621dc076430b80160b3c181885d23ea0f8c18582290e5e2f42185c00b10ba0b3c1818781167e2b04319872f06150c0e42d879926be2d145f182ad15c20c0c3618bc111be29fa181cbdd22161a9c1928302859f002c42d879910ba47d49af86a70d820e5c5a28bdd04520ab48c4870915c2171c30192610b7e0bb40ef82ce872f0e5c5e8887716810e5e360800b10b61e6442e878123ea1a9c8c485c70e124844930860305da16fc0ef883106160b3c3978ada859f1adc167430b84522972181c62124f50ab63538704835f147c385400b90da002c5d188fb035e336c5df86c3055a2cfc29287b715b50ab60058ba310da06bc66d8bbf0d864d7c5ea861d0d4e0a6418f908d0e7249ec5e841afa6be2f541148b3f044a423453c87a704fa1e04891400ba6be10f443686a7055a0a6418f908d0e72002c5d3861d035e2eac35f927b174906be9af872f174d002e436935f087a0ab4353800b0c8214b4397871b0d6e2b8490885c718e22f72005d08d0f521dac39e87a724524d7c0058beb14fe06bc5e08529026e4aea0d7d35f14fe14bc0d78bcb22ae1d943ab856b23b906be9af8a7f291e1e8c570400ba11a1ce418f82990d4e18740d786c324f62f843538299063e423439c861d0d8649ec21286370606002c53d43038d864afca4783410992131c392872309221254301851f060506be21286370c3a42343d38823103a1ce418f82990d4e06bc362921124f6171c32c827d17c20d0453a91eb0fa229f20d7c61d211a1e948f48739063e0a6435381af15ca2f1435e830b17ce) (ReplayFast.packedGroup 6 0x74604c80570d4e0ab411481cf0e1614049af93650062074429e82290c6a0f243808325011204e466384e3110e1cf48ef8a5483a3123409c81a90ee102660e7805726be08d41248099171629a41e48701064a022409c8cc7110d02661248235039e0f2402b80030d4e1c2430b870b0a024d7c14c831f044a42343d387a90f861ddc39e8761011204ec37e911b1146141412683e7198e138c04c931d02fa045c0e880b9081a193c4c0842e849308d40e7800311ae073c1e48235039e015c9af936504920ac639d8b648493022419281d50d4e1c2430b870b0a020ac48c48815102e1f143bc83e70cae0922158c6a70e12180c93c85c70562172454480ed07d21b049be85be846b1a9c38585010006073c1e48235058214f40f4c13b06424f8c0f442c1846a4d949af89df0c6a073c1e486a70e16140429e82c11372451442c91ad0fa2138a160d36500621a9c36282c0846b4d9401881cf0d4e1c24301823513c61afc947852105830c3c4e94235a6ca00c411a86a70e1649e45098501058108d60e783c90d4e1c24301928f0a42000c353870b0a0219ac3a941cf8d4e4d7c3848605039e110c9b2832d046a4afc02b80030c121c2c2809279084e00c44f389bb0d46113414b8449092a273c190881f12ad1256114848382722062224c6910d820c6c41689ce888703649c880f70d820eda213c32507d22ecc07781391ca90fa619281d529ea3db49b9814f25aa3f22196c1dd26760bec37d4235839e015c00186a70e12182493c9365178e27ac11a8b3d175e4c84a569496839f015c00186a724f21c2c9af9365039e2f1c5e589eb001616145d78a8901de109ca7a8eb52676194475e41cf82721a9c384860324f21c2c9b281cf045202ec2bc928f17c227dc5a4863703a703bc3d041cf80061a9c93c800b0d4e1c2c93c93650b0e130c2bc84cd01ee073c29a8f691f3a059472f41cf93d22eb419280ef1ca906be35091172821015e353870b24f2147c19683e90d4e1c2430181af0a424a3c385805727b649e4a3e936527be04d430b85870986074c2218449282203bc15f81ce8893522c1148636888700c4192808919f603bc61285351891074e0e98337864a02245228336865b0fa435387090c0606bc290928f00ae4f6c9b29279065a2ebc5e3912b13d50cb629e8bbb17c244ac4fb41af8d4e1c2c02b93db26ca49e49ef83e9035e161c2bc832c87d34d94a67439785321f1a003c299063e001a16fc72f16c9033e192868e80af015c0d740bb80061a9c057d2790015015e02b8229028d015e0a386a70e1602ec9b280af257e49e400187090c0a180c9af87110afa15ec29082fb03ba1c3c9ef81350a024bb42ab86c301c6301c02b80cf05bd0c0e20f88c8819f04d412583470622033c34b8483060611243b184e10e7a217c1f4871b0d6e2bec592873b15bd0b7e1258347019e120c16f83030d6e1acc4e340578fae0dec9ef805703a7074c0184057866e015c8958bc6866f30bc90a8bae83a727ac50481d306de3592196c30b0632351415c8d06863305bc0b48e7485fb4dbc17e823f048a355a17ed0231a8902ee17e86a724f24d949ef80af0e1e000c05d8305a3663b1a05dc0bb05fa1a9c93c936527be02bc385870f257e04d400187090c2e14041a4830b0fae0dec192803103a60b7c33c86b709c226f415f89ba83a7109c504836f03a50b7e16f85ed08863f7216fc9e513f253ac4d440bb85fa1a9c3848603251e02bc38782ed257e49e49af9365045218dc05d832105be0dec1cb42fd8d4e49e49b293df015e0bec0ee8147045214f42a28ba1180a48544fd424b84964c04697424b897a05941254235863e2152102c5750ae643d20bbcaab083e2a1a057d35f0d4e49e43859365040a147c057857d00f20d5a057d35f0d4e1c2c2808003257e1be435f86c30d821bec10283bf24f24e1407883bb0a3e05dc9b2933b0d5204d42c981b3028e02bc1144177826a14842c981b304a21d8c0bb4205a6be1bec35386f90d824e14078936526761b0c35492bf026a000c385850124f2179483a806106ae06cc9e381c10fae051c2c4933304521d8c05781778a7a151457481ab17f902be3b1871b10ba21643c091ad0eba0b9c05781770e8617b45f7417795ea30c45048c330c662a42057c397255203bc0bb842707ba3b3a02bc0891135012e66c8b5e80071a9c38592790006147c1938971009602bc3c1936500ae1c2430193050c124d7c102834d060a08a418c871909da0bf429f82e7065a1cbc11a841f13f90cb638c8325061735b475d81631fe10c160018327009602bc35387090c064c1493c935f26ca0c1419b8b49171e2da439d89e2860b012c001820505da1a9c3858327015e09e49b287090c064c149af830b060a0cb4195852d0dee2732196c32d0a510c161998524840b0c9c9af8351019246e40e08f3100a204c410286fb0d821792057d35f26ca1a9c36282f92422081410e804f0525000e193897100961e0c353927926ca015c3848603260a1824385851900060d342c3857d0df21bec34886c326720c540a38f49015e0e5c24a84df08da3a2468383051cbd137e0a38d7b20720c147d64495828e41046c38fbd060b091418287d0872f42a475d846d217502be0258003069a1a9c38585870df21b0c3848603064e4c1428c857d1e9218243488315072e)) (q (ReplayFast.packedGroup 6 0x10a42128ba88a0b0f24a1944e19bb63d6c0ca8f0489bf05640ae8cf2897b489c8b944959de23d740c48dc6881b10340cd8185032e369a206d1c1030606046d842ad891e10340c081871b79092612482ac891f123c20691d8891f370477481a31ed1123679883568917114c94e8562891303143f644778d4a4af2233c12f0196123a224c4530a6e1382221c36f0061109e06082ef060d10360c1920087d3019446943379b863d5c0c48eec865b1434211430f8036005411c430d9c9239bc0c48d9c85e31ad42a187c085d314647df42df81de075474341138226122a157c0f9247a06040c48dd0855b3da42ba8fb6849315842b28f6284270a64a6041df85321dea02bc29900ad073e0cb8f1282ff04dc09c8b7281b303647f1856f1fc103662ba85732121033e0678d8b1a0e056c69340cf819e3f040b88e5e819f055c0af8ee2817703bc00540af844a0a64a4f40998112187411283c9289604ec3ff88030f861ddc8f183e7049a193c1784057852e2b1a025c03f042601aa005c1b7026e4e9ca4f400781de06dc09b93a722f5000e00186a700ae001c9b287090c064d7c0058a0f0096521c04c404b8016000c003935f26ca283c02589bd0e5e08a44e989ab0f4627e204cc72f1425012e353870b00ae14649af9365257e0be4908913d25d60d5c10e82928017000c9b2800700621a8c353870b00ae146405d87090c0a140493c935f06de03bc005804b015e1a0414b84770fbe47d49668e03055e171c04c92110d7e273439789c880971a9c38580570a32001c05d936500621bfc3818229009502be00580ef0d4e1c2c02b8519000e02ec9b2803106de000c35185970a024d7c057872f14361ad418740af801603bc353870b00ae146400380bb26ca00c41b780030d46165c38486050a0249e4114804b0642026435486bf061e287a025c9d50ed22742005c0ef0d4e1c2c02b8519000e02ec9b2803106de000c38486050c0649e49af86c3290e449406c8eb30642002c397822913c5002e4ef829b03523b3a001d365000e00c435185970d4e1c2c02b85190176000c38486090c0a140493c935f141628c41b780ef015e012c11482ad295a1bfc4e182970d6e002c8928ebf1d660c3c50b945106220ba472b843d13fa4b540ae841f1a0102be50580ef00621a8c2cb870305320c840058099a24a0364759400b8d521b0c1878a16800f1a9c38580570a32000c93c9365013202bc005800711ae012a003c09903aa000c353870b00ae146493c800b015e1c2430b935f019e05fc84680070f4e1afc8fa92cd061905fe001805701321a9c385851924f2002c39d935f0006015c04c80af0d4e1c2c28c92790016033c384860316ca2da435f93050682521c53087b315862d6c2838b4a819f235c39d82de815f0264353870b00ae1c24304927926be4d94057817f06020a6c19693df09da033a0bfc6a70e16015c28c817f015e026413e88770e762a4a057c6a70e16015c28c8003015d05fe02b86a70e16146400192790016026435387090c1249e49b281d5064a022419693df1a9a49cc8e240998d4e1c2c02b851900061c24304927926ca0264a56817f0016073c8868c38839f0264114936526be1a9c38580570e121824a56872f039d05fe35387090e16015c28c80990c1252b4114935f26ca05fc0e7c301091a311414d80ef03523aea0bfc27d0e5e2aa204cc6a70e16000c280927926be4d9404c8b8b091a2f746228225211a022407787a70f4a1ea43bb878d0ec2093443288bb02fd0266353870b00ae1464001850124f20264005872f16fe30e407788008133015c353870b0a32000c93c800b039e02642148aa881331a9c38580570a321c24302927926be02640e7c0030d4e1c2c02b851924f2002c384860526ca09f40e7832516c22e3c04480ef0d7e0364a2241cf80061a9c38580570a3249e40058299091102665348a95156a0c7c07786bf01b210f475a4057a6be02642068c7f039e015c63984290492000c35387090c2e180c19b8b75211a1e9c3c0882307d2320c35f930506822a84588863904fa20c4319865903be45ac63e43e9813210349af8c7f00ae1cbc6394337a6be02642068c7f00ae21dc639432da6420c6c0ed869105520fa4544933480af092404c81cf00ae000c35387090c12181493c935f26ca109c361921301b24cec1968c2f18fe0c94044833701de51142da86571d69109e35382490132073c00187090c121c2c280927926be4d942068c59185e31fc192808908961a94077842716ea1c0c14c908d0f4a1ce4a1e89570d8231f2213d4ad154209f4a22440d8d4e092404c81cf00ae000c384860924f24d94196c8d70e762d7499094ad03b60fa2124c099039e015c00186a70e12182430292790e164d7c9b280310d4609241968a2114120dbc077840d0d221aa435f86c30d8a1b0418d8a2b142a289465783970dfe234438d440da24a0364174857d1d9d0cb6124936500624d7c04c8a27039e1cbc11489d70e0626b4113863908ce27ea187c44b28ae383a174d12501b23acc72b81531cd5092604c93650d4e1c243018521251e28ac0e8c54513f5026604c82290a7a4d949af80990452015c12482c103a21a9c384860906361a4415681cf07921c2c280830f137a04e494b9144858318d432189b28493074402b809926ca0ba211ac53d0451) (ReplayFast.packedGroup 6 0x2a2070c4cd0a9202941aa8073028e0514070833f0bbd1816689818919d50d5626680a50a921f5c2bf83550af232fc1ff449591da3c9a1aac355014a496c26643558c9a05242668581067e0d542bc8617014a4f24933849486ab47ac1e0919b06a9125619f84950c0a4912266c1490949132e328865720c905260a485790e9d125624a86510e2d052637c80a502920cfc92c84cb107e052419f913d0de6133405244cba27a1bcc97f80a482930f1437992eb0d7e0294a6c872309da132c92583b902911bce37980a525d61492379c0a50d7e49a4a6c465587d20d5a292c4ed0fbd1336039806d285232fa265d13d25fd101e4168ff4814b2a24052420f901e0ffa052c0a511924be42bc8581041e0d0482282af0d86100e0b9816d02b63d6a107c20f12ae02942c0857f0af2232443b806525f210349e28127208a4f6436583b90ca9083e05288c9099a132c2bc857f0b02193429286510f3a031410784030e3e200410e81d9080d100e40086f306a10f3e1ff862b08060f3c1bc48c9814a160425e40a5814a1be6326868da27a2e1232ad24b0e45029625286f925f2029447192eb0caa0cdc1a3840c8cab4bac4ab883f0df2129489e80a50c9a195434682930c5e094c4ad8350907f0f442a746f9a5d62a2425e4655a5d6129405288e3227a237a0b5c6f910da23240a7865482ab20fc26f815502d633c24b3c17102e6347a4b2c15702b605646b548d39baa234c7d449619cc205bc69448d384de3dda37dc6031c491b0637d86c08d03234c4b081830d0125866e681811b6d23464688ef71b9a06847d048d192c223446db49618336065479f476392c21d8a471c6bf278a411400d80dd05f20d04471414986a60d44062814892c3194c0ca8f5092af25842bc89570e1a1d3c3168a8910ee02543ef4961800612924adc71f0c29255e2c092ea92134ecc4849404926f34c40ba8fea8f3b3f5c32b85258a4a1e7240fc823103e3fba3b4c6570ed11d760a9814f1d7917963ae86530bc923b63298f5091c707d417148df81420cda30bc3bd0afe201c26b4355a3d638e41aa45d18c2e194c2e84887975e2e745d6863d17691e3e47d88ec8d1f377c3c78183030236ca19bc337126e237c471868e8a4b14944438e6e91f7195c47d45258a4a1e7249bc657066d24366fd86531c6523ee328907291db41bc32990fa91c7060c0c086571b6d237e32b88d2866f0cdc46f8183030236aa46fcdd7032a3c02469cf0d1bc606547b146558c2e19542e844df89be467a3cecfb51dae053c804452582ce055472c42af8a4a0abc3ce923c919321b437c88c9029e194c76d48d1832e3852464cf7b1d32053c7ea48bb9dae36040ab8fb48df3403437c416d82ce05b40aa8e5490f33c440d08de6905b35c40b18ec08cb3196443c8dbe805f18240174823904620b46b581511f3522ce0b081751a35208e0a9816d1045229e0b6816b1acd21560a384bc8f8f21543e348a39f3e3af40ab8d6e913f053c0b18d209137402485981691b0122560ac8f66910f056c7b1487f9e2a40640cc8f6a90f71abc35886ad161121e60c68e3c80cb01a4032487780c6017c26a4875878217a4032c06509a914961578efa89bf20fc72e81511a0904ce09982fe897b149425e84df2906393a42ad40f1ade058c75e483d82ca05a4680483180d24c4a416c16b02aa347a411c1691a49207e69a815d1ecd1ef668b81631c991816302818f0f79206600b926a80db01b404848179d6a053c7cb48019002205c0b2816d1dc9205e85f81671d7920067f98e7702e6405a3f6c60329a51f7e40087df0fda33cc0ba8e72900320040b4816502da3412400d42102ce05ac67d47ed82e63c0c69a47df9a5a3c0c73347c79fe639dc0b78d388f8b173c2e68bda8f83055c69847bd82c6059c67641c7838e076a3b1cf7b0ec637ea12dcf2d20ee0b34824425584b609523ddc507010d00e63dd80391d6a0adc81647bb80720ad41598e82807340a475382b920f500de01c8037006637d2011c0250052008c67f4027804a009c0118cf48f2b1e540c081871ea91e5677f818d1f891e466d68f38892b37ac78a81a11ff9103624a840c8e871d0c6f147718d960a8a01ac0350ee11e3e6e481891de51e0e0c88da48df702d437d440da38210346e081a11dd11b0636086fa8ef706040c5818d1f4d1b0605c86c08ee300dc0198da8841f00fc107806a840b159410246c38ee21b0a3bccef903163e8a3b8c771030606046c847719c8206546ca4495881a12540c7818b1b49043e08d810f1a291da63288f2a8ec70654793475d9ab219446a847178e2e378a3a9c2ad0d851d0e78681a320151c5e3a58ff48e2706240c68dfc8dfb39bc3288e768df71ef43dd8dfa8df33f543288fda8c2f3a7c3288e988c0b185c3028d908def375c78081a31fb11b1635e88948c67045c31946c39b26393c0c48e3e82ef1934538817714f11b060558de28d4317a445c806a875f01041d7806a8d1f3734340c1891ded19ae12080308cb306440c48f548c67046c0878f0e823b044408e8e4a8c2f06240c78e468c0b062c6cd45ed84d209b46cb45e58cae360a2e8c6571db5171639783b28b7f149c7f4456b9a6605747b245638ad215846c5453f856a0ae4813452d8e5e021a294c8cd1879149625e8169107908365fa8ae717f208345424507860e))) (q (q (ReplayFast.packedGroup 6 0x1bdc2f241cf839e206a49bc9351eba069477444b197de12c45ff445d88ba2c123dec1170c6639c2283c28b108912be5fc84af17dd065e0cb8e191e8606547d241978f7a37440cb8dba884b141c25884af184e10945f747798ef23d947fb81971e1d243648689371e82065470b4937832e066c6dc4205840a253a476c57311d908161028936929f08148088561200d19ae71b902b0cd6358a46fc8df1fee237c7b2819b1bc924366e78fa303423be2474c6650cbe02fa377c5731219073e37781ce889f386c7d381951e8906164748185089d23a67d3818f1ba51bbe474877b1dfa064c77846e98dde1ba434b49378ade157c80549358332067c783490d8abe3da2476c56f1ec523a60c281811e89090e6918f9904863df23bcd1010ef1237e46f8fa30306385a471c5751f65237e0c2818f1b9d11a61189424879711a41e54879810e236439585288317062c43c8ff88fe334b40af8f5a88df4e843ef446988de11a42358eb2847f08fc81787f120bd073e0e78f68919315c41a948c39bde3c6c0c48fcc84c70a2c314883504c619ec117926a916b019c02f8444914f18aca3b489f86420c944ef482d905a0c1a44dc7531135203e0319316885310a4407489ba30203023a9c339018110163b18752848b18ac1bc8404847f08fc6a982452041225683e904d05963cea11fc243047e3502449c893096212ac54f4893953212bc547487f84224ffa43bc2f705ea01aa238c44b08e120fe2148c9e8ad315a4556455b8ab620fa43ac067231520fe43a855f0aca403a2b4c5690ada159c803455b8ab620fa43ad0fd0ae6405241fc5670ada4042416d49518a520861ca8c9b18a5140e7d38ec702ae35da02bc9d916fe2b1c02b82ef0a05203e5f5841d18391d8e19987629003082410081fb203917b62f68e9104d6366a3f9c163029e349a3ebc6470f8b0ef48b347c18c924ee23dec19b03423bea0c5c7bd0316062470c47bd9e86063c6dd43bd87820ef4337479d85de20ea3cac44d29bd1e46303860d0cd91e0e313866c8ed304f44a84309a23e0c223b2c01718051d8e19d8a6a8ea72e641978abc8c3b4b6c3834429885218742128baa8e9f06746ee4727877a07c2168c2d1166910a6214861c8e4b3e846b881571d811c4e04380451761123e2478de11e1606547b0448f891e372c0c48ef4891f060c0c08db4855b0ab42478821031a1e0a021c14f00851bee398872f15751bde0ab886c892b1da424a41e783ce051a216c42d1e650ab609a82ac835f14240d746ed8a762aba13fc1fb04fd1bae17a90d08b3714ec3b2411d8252352a08bc117023913ee2cd88b48933126427d46e78d9a1baa35fc64511251876609841f17b10f8e19d833307c516fea4c85310b7d185e60680a88c17032c22245df8d0a524a2c8c0871186236226fc3b9079e51f2266c5d102e21792201c8e908062e6c1948b34880723a455f420f8f8a083a0e4d37d03920b8a0b6c4cd080605b473981531cb905b60b681611c9d100e266840302ca2252266c4cd1cce05b475c44cd88063fbc0a78f9a88f3226c453893686230c441a244118ae21f7a0aac4df02aa104468d81711c9d10460af815b19e50fbe30c861d00610d566cf8ced02ae374219bc15b12cd083e5f28bde814b2a2405241678e161c34342894e81c7104487240a581c602943a740e3814a2c2c1078167066e0fdc07192f908f219345eb86590ca21d0c18681650f210cde107816701c6031497f8479014a2c2c32691930d4e0d5426681fd8782466a0b3c0a50b22083c071847923260cdc1f781fd02cd0cde23c85df066d16462ef820f01c611e406280a5161619348c986f70b22334497f84cc81c711e410780e325f20294585864d0e490cde0528591094907f63b181fc81c7029410786bf25f24a3c305928308f219342ef86a7066e185c03986ed01c624d40a2831109de1b9a353c3f70d4d0cde10792f908f20cda2efc0a508f2083c97c928f0c1a4a0c19f81fd02cf0abc3a98167091d07f6039814703fa050a23cc479014a1c4a23cc6fb0006083c05284790b0e177c0398763028e050c1e881fc8bbf193400180a5161621d43f985df041d1bee0528b0b000619342f0820f01864bfc05280030fe6177e97c85de8d1b17443c7815b10d9083e052864d06aa1bec1078127208a1b2c39084d507721a32107c35510ee02841078355094a16142c380a50c9a1c9a3b1c33f250d083e05283550df6129410787630c09083e09887f3041d1d8e94485908df7029437d874fa86a4112392c8750c2d1bee1aa86fb0e4a193437b80a523261c9e58588750cb219440704725814a1bec389c34b254d1bee0528b0b06aa193443b88750142185c0528355094a193458588750fe6161c37cc5e50ba205c43c746178c2e194c32cc659285d1bde1de8b768de71e5443f46918d221c922efc86d0bbe1d8c48646918e4e1a44716404382c6010a346c60d0c061bec20085850d19185e30b86f68d4f161421e46178e26504c7944605a48e18146ec818d0f7918163028191031a059c6c846059a1a05c4a0d45df8ca2195c8bc8f2b034637fa1aac6a706a910462088e2e899b123c34086510f290d56052921b251d05260a48e59113e3d8a0a4c149113e054468041498f8239ba070c30d0e86058c30240a581c24f6c05240e186aa052405280e110ee) (ReplayFast.packedGroup 6 0x1b8450a41f7824a0e320ddc3070dc22432092c12506ae117c8dc8f3101ca000430581470bd61bdc51e412586ae117c8dc8f310aa6039408e8001028e52f4324930f0c4e09c4336881b29ba14041f681dd0c2a08840dd808703be04944e141df864a0c844f041bb8dc2285417789b8824b4dcc40d89ed03be0adc00589e0823b000404540e5a03e0d5a046c05f01ed022e2468260806f1bdc2024029a7560d5a000c001023a154c0a38029144a0d4c0b683410e3e3034103809526461a1c93c402986ae0d3c96a93f70e3e18ac93c80218d0e4f3a000c11d0aa6051c11d92f922424efca71862d0d121a2c280851f07f20fdc1f8808d01161f0424a85b106a61d7436083410e3e283451a8615005210040b58331045e21fc18383ab074a00843dc81251596126c17f90b1006e07dc0009225037612d437e81591ec900863ae8331075605ac36080e5006a00841b393b1022a42c44008000892b154ca71851f07ee1f0404692f9023a051c1ab8f31237207c476285eb147a174424a886d032a05642658e0a947b0c1c1d28a3d148304e409b8b78947b3e2c2b786e11f11289606185b0943f48e43c78306823b04749c8835692c321e451b85d1060e041e51286e1143d03760838109003603749a848019002489240dc961103519ae202889f0cd528ee44f894e939b132c85b865320b9047e08f89cc94734efc3169199279d28de37d83070e5a2cc237ece6b1cda398c73b86fd182928d610f85eb00ce0bfa518c0ef10e70c944394997986a265c5144a2d9d4635740ab8f86944b3aa436e8eae93d317842e849d99f0e3a8c0ac90768f7b522455d41738cde19b41da8647072505863de89d902c205cc72948b38462081a2b9c003221216442b986fb0e621cbc201899b06423ac2414c8290a5b1cac2964829860e1cb49638a3110522f523b4c2270ed100e63dd803884b722cc12d8f350596412a471d4e30e1a18ac9b645738ae60c1a3b7c9e9240d15ce396882c84ff15d42b98d7f02a2238a135c8b501ed07960fd826b04fe07943b787869447018421f4a21a7aa081250fc6df1dc12866304921893fb35cc8338241206525be3c8896f18e927169df87b1818a1ec24b0c96102ba05bc729496199f2056468e493b92c205640ae8d089167096c16482c71e3d1ec64e3940a873b03dc07a805f008d0e1e7508d5b02e241fa1acc359073a1ec41c3428182ea05846784269850209a4695428182a605a468e426d9c8a3a341668ea284d305747ac411f84d227f208cc11f02323ada12ac12b1009000640b800102a63942014ccc304aa24ea012c025102e00a491240259fa600947334117806609b2012c0252449045608b811484db09b4140445b88b60aa407248238d12127240fc6850d1212823f8cd6b138a3e6a3ded07f1d5605647c64633a1e63b5c23690d688133b9487f846d21c10e9e40f882311661fc21d2c0451879038e0718409081e38a208ac6330f7a045472043a387460e9487b83a721a927a64f48d0302a2396a4f4c163029e348a014c025005239aa40bc9e91ead1d763ae881687470ea41d1453f9fda14fc7cc43ad9d8605647d14113864a044a1d1c3a3075643721d2c3a5075a436a41fc83f1fd9285e7f38f91029e3ac250acf991ad2055c75b4817902e3faa4dcc321064a26e2506c05300a20bfa4ffce6f05723f2a29fc1511ad10ace29f8e7f05663a8a4fec26d1be527be7cb8eb502ae359a4f6d4f904824dca4f4c1591cc927960ae8d30907f3adc0b18d68885310a441f475d8eba054c0b28e588ebb3d8c0ac8e6e86631d7419849dd94d62a5c64d8a5693b74efca05410181ee03d4544810093b341fc7c2815b1d41119623291c293a342ec2408f3c939b4dec6fc49c99f3a3aec0ab8d6c938f031485c9322938b055c75c49c39d2a35340ab8f78938303bc9bf424f83aa188412749b582ae3b724d8c325261926be031809093531cac11449a38d5a4e5a2b6cc3119362c4a2b3c5670ada34cc0b88e70895f1cc45aa44ab895612ba4cfd215188918fe31f9276933b05bc85d499b84522e643988b9a92f714442898bba890b25ec515447d88fa121479d499799021cec5e6499398a62fac0d78caa92f702245e746b58d6a25ea4c7c45310931af492846738ce621223a6c6a5064a1d324c5cd491ac525ee35b897a90a703bc3ca45358c6a14d23b9cb031842326c62f424d844a09343b987f90e72214a300c3c90c020c8c4bc40998a1602624c3c3cd07922cda4c2cc0919362ba236cc6d910c9255e19082990d4a255a4c0c59912d9080e19082028e9b165c0ea874c81330c8c04c47698a161da24bfc5972531080e357820292f319cc4bc45358d6a14d46c4497d975a326c56b497b8d562c324bcc67d0cee19fc4ab84e492ef09e4422496d853225b24bac06b120a16ca23fd0af215a11fc79b420388a604ec299895b040525c6190830892db03bca77496b99c2021a200c62f04aa10023f1c51f0e191f4e42d88590fc61f4a4b3c00310f1256e14c869f12af1c0c8ea42038276080a4a8c6dd0dbe421241bc07707f91f5e3eb866c8ebb1d740a981591ced1d7673081651ed50cc67cf875d1fe50c261988309106d0c66096944886170c2c18c8d3702ca341a334c6070c1a19a2335c66b20ad253e7c88eb102ae358a40dcd5b1d42055c7c246f78ba2)) (q (ReplayFast.packedGroup 6 0xac01280c91e62022c149808b004a00ac1a680371036032422f8ec506963cc48dc80c523d6028430585e904d624ec0dd865111a103160458025011b00ac0648ec5069a0d2c89086850d160b942b9408b804a00ac1a5932b004a0a2c015834d006e206c064845f1d8a0d2c8dc800123a61b8c342868b05ca022c089843f02ad022e50a894f0dc2100a01bc02504f24964471876524b200ac01280c91d8a0d341a58f3103660004a6e94e303ae488438594a70d0a1a2c43c882912f60b9401b8a3280570004012808b011a05b406b808d000200940458115005609642ce816d06ea1d7497c82bb026e0c846e28cc91eb61ec40c7871f142d00ae0008025011602340b680d700020094045808d022a0314142825725f205b4045859d10f202441ba8a3700321d74015837b0aea129424892a10df904560b6828b01af146ca02408d8002022c27680d68117149425e4025811a022c5129391004902de9e5866f0c8e4f42012c08d011600040ba8025181a02dc2ce8094816f022c0128001016e0234606817502560d4a05bc025161d01d6033806905fd00d639692e8804b0d4c04582f705ea05d4046800106820b6c16c816d09d613a40128cb50eba00d42ce8095101e05ac21487bb0e5a14a201ac16d196a2864337803500c60e4201acc6f11ea0ef42518554804b00040ba808b02da13a416c808d25f20b5c01a80b705aa0b6c1a0823b02e6062c360875d0b3a01d4031880f27aa0df40b58331074604541838209004a15d41d240758122005c03a862d2716097a0c5c37502d905ce17a8629031619bc84c93b90b3e191c34b85550fee007c3e281730e7d062e17a81f907ee005c935871482eb0004276808d01af529ca7193de811b022c9c8808d000207dc2a6808b01ae12f479891b90b620d24985860b181a47ac36585e90e461bdc3f6889f02ea285206bc00103ee022c27680d7244102360459391011607dca5e8c0d0b6200042a6808d097a16c42a684ed109a4a4c06b92450316159c0f641f7811600040fb83ab048a06cc79891b90b62032c9c8859d04c207742f586f710524ba21d5c08b048a46e42d880cb0f222864337839189f64f42122c08b272212f40fbc08b00021c3ca1484ed0eca035c0fb8f31237216c406594dd294e538c43c8377146e4e2c2f585d10cd507de045870f000213b41a980d786921f7a045c3570116000406b94a725a9035e1a783570116030c06b8245000204ae38f859d0c5a276a045c08b06ae46e4095860b1e62035c9d585eb03ee206a1c3c6dd0dc24222135c81b142a09ac4f7437587ee10f20bbc32f02ed07b6043804512d60cbc5af4175860e4b141d240d7800209141ab91b901ae1534a1483911aea4c2c9ce8f310eca13b41a783410eda17a40ba94e3016505d679881ed2372182c1ba8387113e17940ba878e870f0e1c50f84cd060e0304370889486eb3cc4130424586ae0004014812b048a09c68dc859d07e605fc798837482af09c40ab43758bd62582122c001048a0d5c05984ed29c50916095835723723cc401482450bd605fc4b04245800213b427a942902560d5c8dc824507e50d9e13588d085d70fdc9c6412b81ae0d5c8dc8f310002167410d812b0f6909c6516826b0e49055e7d18d7302ae3b0a135c6e11da508be19b8cfb02be395210dc875097505fe9ea845e82a719b4095c66f023b191c2f340d7800213b4a6e40b7816e205c0a981651ca1016e39683a480af359c0a88f96805f06dc27040218b3a03d49cd80f68003051c0008021069a00bc9c884bc805f000401083470aa600bc9958488805f051c0008021069a0d1c10d8553005e05b48f580c504b20a2c97c87e30bc20fe41fb854f081a016c565849b078500be89f90ed0256006c06b811d05fd0086000802100ae3cc4064829300ae00040648ec50aa600bc010817f08be448431686850d121f8c39194d909464574267417f80ae00040648ec51e62154c01791eb0ee246e4010919b25f2117c0a391530c1608bc043817f008a2a4c1d2884311a508be0a3890d0ade2342103c0c9203d015e1a8802f8002051c1a5802f01b205b40628057012a0fec2a9871f024b4ef43d84057800200bc0a3805701b100be0008021024a00bc0fac3e901ed00be31687e301ea03dc00e801b00ce406c1bc826b005d04ce29f856b02d2054c6914125873a000402bc5530e3e09644e2870c804300040a3805700420364072c54f06ea154a06cc34b09790086072800105160a4404780950c4e00848e9405780ae52f42a94057828e0004148901f051603941ce83a71512039c31291d30fc61a1c07a80f70036005403382390c2a03341f685c701b2021c0bf804500ae282c3d08c3881b342c406c827f0ad61b840ef408d906204ca01bc89b08c61cc4397899b06562cd2000c1f5024a02340008147097a16c41a480cb181a153c368803723d61c8c23087ed0dee0c1c44f88a30dba4f5450a4037828e12f40658f3104c2203c37b8037147507d6092808d0002051c25e8f31025e154ca5e82fe824b4e44046411d85ea153c36881f505d503963248552811b000408e80e5011a04940a383571036032c40781f78dee0c1c44f86df114504960728357069e0e3406585530e3e1e0a046c08d01cb047400080e506ae3cc48dc845f024a07dc2238147103617ac37b8307113e) (q (ReplayFast.packedGroup 6 0x148400181a916f604dc1138c09083e07a604d83c71996472a0d4c61b0a420f2409c84e30e7a217c971867723ee2d9c12b88dd16ad040e5368aa506660f240f440f1991a2fb462a8abf173604e41e482710c36113431c82270ce64642015c519000614741d181a925a646340ff833d23624f7c93380f125fa0d441a9810305ea00aa0d4c2290a42000c28081a906c60c1c31a8411051a2ee45718bcd089a0eac35b82970fa50a3614686b726ae2bc42098b16851b18d438d842910ba1f0c1468c09060630d2146c6350e3621749148d89051a2fe2208ca590d6e10421d1c519000614741d192d303fe0cf48d893df01e20d441a992b305ea464c015c0790bd600aa1d1c2290006140429084250352190c35a83630e36216c42c91ad087e116c22383a318bd116e5dc92ab1799111e37f8429088e114c84a4447986a112c42443a3a9d604e41d1443f95c62bfca758b1688533204a758c46884b10940d4c72b035110961b1830715022a7c5528535153110461b18a81154a362454c440f88fe11f44e8440d867e1a4200fd429003d06360c686e10eb10c362a2830c87bf14f41ef440b9f7a1b847c741579722055a06bcb9101ad00765c8801c804b2e44012409d97220272203cb91138d10065c886e880ff2e4403f43fb9722502a1fccb9128dd0fde5c885f882432e4409043f39722458a05fcb91017d0fc65c884dc87db2e448d343e3972218521efcf691a4e0f4e0b48f9c87a30dfc37643ad91be20bc3bc43ab8d6e1edc9718a8a874b04e4a7643a3953230a419d83de87231f4c8a2402b8f8e06a4328802a871f04ec300438797220d4c1ab93e10689007e00c801f07a623f2095c12b04950df62638c9286eb165c2104367895a2bac073876e86630ccc19d8a6c861b150c5fe42f782720aea172c33311ad02861c38951219d023604680a1217901c603884872326534216dc6c308da1a3a16bcae1072a2d1216ac13908920fac27183c9173d0afe290813907d6138c1e48baa85773d7c7b183dd1a350a3620f875685132f3c20f8c0a84ff2bf44108b64831b09fc7f28191031a36e213fcaef202104ae095830a84e32afc1978b9a84d71c441f14269a136103c70441eb871e07aa12fc3310ca21d72122c1cf048a24dc3bd8ef08257064c0d3812a84af2d5c20f8b46825704ac6ed425596b2107c5a4419f832624da0c2c255030a067c0c981a71b81061612a81851ed2066c6f4425584aa095c3a78f5c84af061c0c88dc684ab06147fd424d84b25012122c187126908de28d88a6840f039c25e40cd8c0e03320fbc5f50be507d6056840a83e70cac36241ed882205b20ddc5330915063e30f82be83174f441ab41778b0e117a0bad13f00e20ab20b9d2f9055905ae191824c822b04547cf4105801e04120abc0c707ee0482095cd9502de339208acd2902d23daa082c05101e503d61e8896e81af197433140c5a06e0302059c4ab096102a66c289b51f7500be5c880a9005e0004062879b25a6035c34592790165035e96993590636183c11b88b3138e4fdc64840c5800202a497340b3a5aa0254a028c90815300bc039800101523cc406194f3016622cc317870d09da11cc99192ed0552465c935834b10a102a60178001018a035c05480f529c5035e017800103fe0cf446440c5805e0004062810501ae5372082d4d70c2e0d42054c571192202a2062c1ff27be15c405493fb0c4e018c0308152805f00bc34980c50002184418d402f805e4eac06283a7003a000407ac1a9011714b4114402f818a0004968802f1e62031400092d31c0e00740459133069e039606482928117031400092d31c0e0d2c1388552805f031425e401d803a03149688000803b0314000801d005e081c09480f309760aa450c831a805f155400080c5003a00bc18b868b23a500be00080c526423cc496991b9069600bc22d817f23a61a2c39f8553063646ec48d85e7133100be1c2812314324b64082401d818a12f49c8802f018a12f4544813300024c84969845d02261b84043808b23fe508c89f91d301ea03dc39f801d01c900be06284bd0002154401783510b6e43b2017c0c5097a0004969802f02260d1c12a90ed13324b62089c26918ed00be06284bd151204cc89f800108d20bb43708357010e022c47489b1005d039603383928103020427a814481af13b43a240c5818a000406b8e270452171443c40d789da1d1407240c588de5374000912d1e6206cc1a58313226208a438681dd0c5620a202eced702de360201bc2e126f207ba015c407061a1d2c38b816319d5009631486492816031c14640218ca638ea000c02b004200940fa80010056008401b839d227e0094148901f15120e9c27591d30c4a03d49c886850d0e1a2c00d80150472469c27d8615011601743248590814302343709082811b1b7c36e907c804300ac00080370042000401580250512407c01b8a89051644fc099859d272203dc403919300ce0df404580870e261a0434786e107ba09a46ad408b826642c413f88ed0ade279201bd3a1005700940158f310192028414980a1000200ac01280c91d8a00dc04592f908be0d341a58f312372095c046854d23d61dc430581f30b3a031406b81ed121a109446840d7875a0d9c4ec40c591a21df412d82bb02ee0302046c025011a0286000802501160a2ca5394048117) (ReplayFast.packedGroup 6 0x1f74226800301a2030412591a5256e2952125d2c11651034619580d0841b04e4a0887fd089a000c38081a9060e2e2c2cb8813018106a60d491a516a2104c53441a996ae095c46e8a6c81e304e400183c903524484342869903e6081c0788af915ce0dd452742078c36187c62240f18272000c10386b100de19f4229820d0a9603c42c9420d951e10845f742079532311c1ba8bf883e70f245b28a61169618e429d809b20860faa0d4c139137a283c50889d3052e0c8434f832b162a25e40f987a70f52281c40e873d0a960fac585820c82a304e452e8b45066a088c13e941f166d052e4dd8c9b13e902de71380098012054428e80b70a3214740a581a90a3214742808003040e092c13189eb04aa2f3419186ab061229da131c333026e03bc1908299211e1ea43b0817d011228a4355938f13f5092e28e8519167a275c39d8b74840f2d7413d8c35026e0a6435584f3152106a62808b7d186e04dc05b8a2b090a0c8c0bac225027d02de001828b06ae1c54131828724d6005c0fc80b6829714640a38139040e14f40ba82070a32051c1258501027214f4954873d10be200c8f185190a3a000c0d4814b0d564b8c7a98a5c835304e429e92a91006478c0778f530352000c4f086ab29d62692125c53d02721474280824b02eb1474001828b06ae1c540ba8263050e49ac2bd8017016f26bc05b424b8a7a04e41258b3913ce445419187a90e7a0e9427186790bee1eaa125c1390a7a0f24271873d10be200c8f180031ea62d9c35592e314c1081e09c8519028e1474103824b05122d2419080ef05160d5c9c88e548513092c103851d0272504440191e305160d4c38a8327039a22748478b8e8497081c28e824b169227dc07788db17c1092e10381390a0250443fe87dd089a000c92980ef08ea06a43fe878d13c6292436c8956840f14745b4863705320c845dd8003051631541a9871518920c9c0e6861f20b603420b1c2971c09054600482290a3214740158163040e092c07789eb064a05445e342558a8a2e82125c2290a3214740158003049615144fd873b1809092e28c851d0056140428c851d01de265c8e9868b26b2092c04483251ad233ec37093911ab5092e3558031135a0dbc971885d10b647d43ee8e030dba0aaa103c0090452058c28e85190a02092c1034151a3a64d240ea868b03b63f249ac828902a234fa103c44d005614f409c83a50e7a217c12a800301de4d240ed828917be081c53d4289864a0754a7a93a11ed9095629e800313ea1aac97189a6849708a428085190a3a00ac22683a50272212c3fe87dd089a4b0401841638a321474015824b175e04e44f383251766474c9a481d50d16076c9ac8fc91eda34fc9d0816329e9092e28c851d0056092c5048089064a095213dc54517e109565048255185d092e28c851d005614041254255a3a64d240ea868b03b64d6469f424b879214f409c84e30e7a217c00191d326921a2c0ed93590496022419292151ad2311c54a86d525c5092e50889ab040f1aac97141a9811221ca0bacf691f3a05a40b28d2702ea397a089c29901de4ea2015d3490c5a08c497393bb24d6018410a94188013147428c802b0af606a400185010012044c0a586ab0e562edc5a293971795052e5dc8b47179a113409c833309ce53b2089c14700062fb463c8bcf177604e48a18bc50da203c608980c70b6a44848b488228013051c280800901e2052c5bc81371866521463f836f06423e4a0a5c00302720c1c35581470836052c1e48307022650442da92f70ffe18b493681e9a72e2e2a0a5c1472632438c622920303d103c6001830718a6322c09c844d28221ffc3fe91f50fba314c28085d3195500260a380030a02186c004872b01e22dec09b8321022b30d4a428c8106de3e4a078c41b000604e407883c90836000c04280c70b6a0f9c89087bf22d21a1434487f9093a50444198c2881e304e40a3820701e20f24a0887ff0ffa200c3e187dd23c60f9c4558b8d0a7a1fec0b48f6881e3051c9d683de8013051c0018501001230dc5be8137191a106c0898c83010a052c1b7827a8013186c0a38003027203c408983c90836021406385b507ce44843df91690d0a1a243fc849d28220024615411382661b74370811502260efc98d41e98792138c7b487ff0f860f4c1f340f1800603c20d4c02b0af6147428c934903d209540d442358a7a51fa0d4c22900060c2c25e871904960cf41888289046a14f40d442358452000c11a89970e5630cc96b8c7e851318b41f08373050a49aa12ac4b925ce16d20f4d3a1272203dc9738654820708848a2918d15fd00ae2c9851d0a3214040159259020506a65e6872b1795040e2c98521020606a435581e904aa190c3958763176e2f2ca4e871a84ab1cac53f41e98d5607a4321872b0ec61c6c42c91ad04aa25c45bc425587921e1498c84e283d31cac54b8aa328fe2ac20d4c52103522f3c5a48a83177604e419786748353040c29081a9157a314c6458b99080a0afc22682270a0a063c65541a98a42186c0d4863904aa2df43818137044e0a240f48c0a84ab148409c83c909c61ffc40191e30c72186c1468b6904aa23745ac428d844e4ad433f882a83532a9c54d8139234a2ad2081c52100064bcc18380f102062a045a38bcd08b6200c39e91e310be47ec95a41038a42000c081861b0c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x490c708815902ca043203ec62517e62a4c21b85d90c8e00bc03e8cb922ea0942122ca9325c61aac9af808683230644123819118820ccc1228c3b049609460ab8a0a8497000c04385d51871091e0fd8c3c848b064462086b315262fcc2a28970832310dc1228c3d0c92092c61d85990322521c549824717e506461228c3d297a2bdc611832b049630ec1228c3d297a2bdc14c80fd04a2282c18f819115250946a5e8af70c92141c2e38c611525092e1228c3d297a2bdc3248b0b0a422a4c113824b185a521c5f98c23013604dc1d0424b9526089c8f583271616148414c8437027a211c3d387a90e7a2fcc46083cd06b50916001824503620cac57b4245848a06c457b4247884230b2122c08715260a641778245187617348c342458602084e0008b0a83f719344b341f783ee0e42088c003178629d405a8bc50d562e7c0888bad03f62f04a6e85010a32091c5de41fb816a1cac5e240b58006389c5e18b3b12fa389c59d8111192e2ef447982c514ea2e7c19080b482232efc0018bc30222000c5e18e27167625f40d8c003005e50d2088c72d1789028e8e7802480fb121c03e80a2816b14ec1e6864501361f2c113832f027a0f942cd87a70f52446405a878124521dac22a82770dda1d5c0d881fb073e044490e420d8a3a10d442b8883249619bc32393cd077600642f38061011d055e3238156840f24644a142038a32538a02bce2700ad07ce2bc80578afa015a0abc62529c60a2c9dc85b302ae09820c8c2270d72078c64c4121851620d48cc8120805b12a4052802d060e03040c88b79144e46f463f4191827207cc0c889f3065a286a0f9cb71065a2d120c8c701044a202c3d387a50f521ddc39e81911782263c5ee4191844a175c044824f18d5061e19985d48307060c73a8d95033a393a0c1c1871b42060c72f41878322061c6c941cf8982131448241bb826e04e45be41a98af200920cfd1db06ad064e5b88b7916aa0544076417d8d160b8a0b5c1cf033e09120a8c3810375052e128830d0a7a094208ac64512fd03e64c28b4c81e329449268aa481a3475c1d882dd24c6116205bc5370a762fba04cc6b1145d01f603e83e280df09fc183402580de002405b85190a3a1404078806f001202dc02b8099004a015c8498519028e000c06894bd0ee5034609b87030a3214048fe80d1095a33344b640d1822a28a2012c009016e14640a380570a3a1894012806f013214648498b6b0a0252f48fe8003072e2b144eb8b7b01de1a94177832528b60d9a04cd0930a322d7461094bd00062bd461a832106561ac48bd80fd0f4a1e64517406f801202dc02b806f0a3a424c04c80d1000652f428e850123fa064c0a540d18a3a14048fe816b13cd026659c8b3b297a000c5608683168d01be00480b700ae026402b806f0a32051ca5e80d0804b192401294b681a3512c40191e30ffa1f7409d86250c92424c28e850123fa000c1fc80d101f20d9c08a89be81f304544e5406f8a32051ca5e813b0c4a1924849851d0a0247f400183f901f201bc50383210112347a037c13b08a6175c357806f1372256a037c6af08a6108c36d806e81f3284457f8c290646089419584530a6e141204cc099027250443fe87dd212614048fe80031096092a04cc7010c4a19248498519028e14742808b5b297a47f4001813908a6112456189d307f22d9c3fe8089196e204a02bc0990a321474280805701e32cf45d7870300062f3464d8ad9036a22fc5e489811779015e04c8519028e1404078813700ae03e409b8003036a0d0445f83ad02fa12b454e8c5d17fa316c190815082fb0c1c1908c09154a32140a8c61b078e084a07cc51918662fc454894350682107c197857b1f41015e28085190a3a026407880f9026e051c1cb805701de0c847cc8e550dc24e447c24115864202240ba4057800604dc1838321162e03bc8bd832b27521ea43b0817d010a045402b841f130903e657a8003065630d4358908f0f4a1e6451780f901fa30842a586c9093e164c585901281e32de45ae800316f61a745a683c7083e2dd41b7820c813314640a3851d0a0203c404c816b000605440c9c2250646113409c80ef053204fc3f488db0f4e1e943d487810f1a1cf43b094c3255213940bc8241032606442fb827314f505460a88ac1068222fc10383ac82d704e459c82250fd21ea439e83eb173902660788501027206a41c78323044a18c4016816b01321d4414b80c082d705ac112838f0272022431187e907921e9c3d487c30e7a0f9c1f5864f17ed06a609c8089146204e40f940f181e2000c28c81470a3a14040d49435068222fc29083ad05aa1ff43c6820704aa2ee45ce82031759081e59c8b47095a2cea0d4c139000606a410383210532113409c825719362b4c526853b065e46ba12bcae315022ea41958768840f000c56a8bb906420bbc7cc8f850dba28d47cf41a98272000c59c89cf0fce2b045a386a522421ac434186890bf62cec3e4854b28f62cdc1e88a5c81e3140428e8519028e03c43658519028e1474a1a81b5068222fc290857b0e46180c30786310a020b543ff87fd10061f743c691e3040e06a412ac35105da21920d4c13900060f24125926d03522e2a125c9e125222752103c139000614040f98351040e17849c8828d04be2a5a106c5cf196503c6078820d0272504440191e30ffa) (ReplayFast.packedGroup 6 0x24402880f30c09098e00e890300a2013c0e085870e56242c05282458b8618720fac953114a091449040e180aa00740278441007a00ec0068091001e4f04070830b03ea0a9a12bd0e7125215044ac4255808200f48028f13202219849064251919a01c20fdc0f3061507d62988545122d05262ac803b007a0ab40fb86c30d1e04dc2bd85790086052415d8f6522a237040fa8ee8803b01440278041001e0034008805300aa07ec00194dd04c6474c079808f0d0a1a243458251067a517c2f3801d0a32051418d80d9133100760298051067a0bfc00780f3009e010402a81c1003a0f5402283c5097a0d5c102923b062613c41f64251800601440278053062e3c2491d82ff0a3207041a841fb80060144027800f001a00ec079814304c6023c12894bd03f6095c12a888d11ca239c076822306761aac2cc88c70a8a026c971923f10ba00043c083692246231413c820c84ab0c8c12a88a9115a0a64355938f11210956191829904aa26844c886b3271e2492135c72d031909561918051009e00ec01e82d304d6070412a426b8f4e47d4191826b132a4d544c4426b8d560c2429082e921a5095e435888511120c8414c86ab271e21ba128c26304ae219c128886b10d2221445c832105de20ec43e4263801a004402994e3051649ac84c81f904c1095e029805105fe003c00680f3009e004411d808f03ae095c191826b11160cbc131877c84d7013c006823b011e095c191805300a20bfc01f803d04b6098e027800d0476023c029800f02860144079805501b20d1445c85e71081095e029805105fe003c006814301e622bc47282ef1035094644488690006094212ac02f055909464358395110909360ea88c28497010401e90c91e8a120486642479296257c1c08914829b238445c898d0082003c006854b0a92254c4b1814d070218f409e86dd1f5d091604d8041007624ca11cc041007a152c2d641fd870226320fdc041007e191c37841f7808200ec01e848e83cf100440240e381c6148a0c8c29f194206448c341a98afa06a20f1c26b06f9060e199832f150505ce352844d0d6e0a5c0fb4169855a44fc0c141659ed23e740b281691cbe349c89f8172833f14341c741918b8e25da0c6c0030089036e06d88b680970efc0254133843e23d2092c6f51b79042e0df81bd00d504263c287fd0fba507415c88aa81a3429c1ee90b2819b284c2a289f8812f257c48e88a10b3603b203cc01927ed019e001809706820cfc1a5818d005a042c092804501a20424016834b068206340858125067e025c02280d1019a472403c806729c50346364871f0c9619240684125831a00b408580970d920cfc1a58045028e2a2409b816d005e12f412491c30d4d042e19f834b0a96034c26281471512091a068c0d10409042603394dc819b15a4033c045028e049409b8133005e1bba016c067068241148c9818d067e0d2c0a382ad0e3e153c2bc80a52342028ca71889f0059019e0c6833f0696019c2a780250b2a051c8d094e30b6a0e9a033c34b067e0d040c6806701a60112033d1930ab2153c0a382ad02160424822801b002a019c102855b23924e04324828b019a08e41f6418d992e00bc64b80452326119464b8341294e10f45858347069608140c882ad085a06343dd874325724f6c41e4191a08a4614427418d8eb2063436f81fd0cb1059e4ee830681a322d4068409786820cfc1a5809702ce2b1c0018acf03221cc45664191800606268e98685030300bc8e1416781462b340018c9723422b3c5648ac515862b0409c91a4814719248e994dd0d0a028a04bc003012d034e012858e812f025c34291d3067e025c36380ed0e3a0d1c1a580d30bc2059c5f481911715059e379819f0cb1034e04b86c90d0a0d04084912107d1025e19f8189161603b4390860d0c060c9c1a58341012e0604069827902ce1c24280868903ce492408484ff03c6091c12281fb0089091e8d084c112120362122ca6d171a0c1c5ab809b172507ee0fd84af0d761664398852f16f20a5c31f41fb8e622d920f1c02501a2078a0f3c127004a22d40f1c205008b011404341898312025a0c8c5cd0b922e320c4c71f0682034c19f818924b2079c2694189869605b406c8125824a101c126418181a6470c2ed802f21260094269816c812f0cfc1a5809701da2c2c3258181161606445858189005d06462a5802e808b011403841898c96028c8d094e300f20fa426a8b770b290606a6e80a3005d025e19f834b0b561aec04b8a6d14d2172c0c08a6b0bc2464c32c873114ce325c2a58a6514c618f452f418194d2192414594dd014626943108a6103aa0bbca4486e4812f0d042d59153067e0d2c13c832703c6025c5c6919303120a2c0c089e124e607547e341898b5617845f4819083032e3414589e124e6075478b81891bd9025e0f183410b56454c1a3834b04f20c9c0fd809723b609d412286df1e3a06047b942458dbe3f3a0fdc1e305de3f3c6f881891e3906460f182751fa20624791407da34200aa038c071188206447138b5e80e301c403e94dd187901c6388824700e21404616853d0272091442c91ad07d62fca038d4a700e101f638881fa80e31c441238bb117e60f1c549809b0a8a190c37f819116be10dc122885d2452106420a837f083601f461d85990d6651548ba822114164d94a568071005e)) (q (ReplayFast.packedGroup 6 0x191c2d58bb301c6171c5ce833b0c86151404d92e310ba47d4914918913ce4f2c20d87cf082e17bc1ac85a481c74d7c5dc86ab0dce2e7205fc0090d9a191c47588ef212601c49ae8b39290e29cc5ce8bb30372028a004c00917761b1c5d6935f177202fc56a921726ba0c9c59c80fd0132209c3cb40bf801252f45dd4009975a4d7c312854301c6055c03581bd001202fc079c1a929b9002638894dd0b0a002205fc62500d606f44f386470f6a164c93980bf1766049c126406b80b2191c035806101010166323843900b1038e0798bb88147028c00194dd186a30cc08580a329ba30cc0018c35185e173c0828b5d2442538c1938c711411028e0518071000630d4071872d186d038e0a18003186a028c03894bd01c5050e548810516ba0a646178003186a028c57a82ef065221c41098c308147000c61a8c2f028630dc0168c330b9e04145ae813703e604145ae943516162a4457a8cc5186100b60018649212611949958625014600b42494143800630d40828b5d0d560c8414c938f17e1049650c806d1331042e3958c36820b08a49a48003186a1cb439580711866474c8d0802b0d1630bc0ed8baf14124d6490a40f38e5a01c2071c731186503863988070819f115c2a3916d09fe16143c840a78b724c241ab40978b9e1772006c00d0215023e00681ce803f003400f4081801a081a036c00d08cd01ae006897480af003443b4055801a12da029c00d08550016006800480a30034493404f801a19c2021c00d124501060068694807f003448c403d801a0e2201dc00d122500760068904802700344804011801a23fa007c06b001b000c01f802f002200fc027800f001a004c02a803b24760204276801d0afe04141bc806d0fbd007600e804f00aa014c2ca403b8082015c23d8011007e0144027800f001a00ec01e81f7012e4b9c079808f0085010602b847b002200fc007800d0286025c05380410b29029e01f801100ae11ec007800d0286025c0278013007600f402a851d01220ddc082868f02921dbc361846d1195025e02880550af2041426a815506e24eca021c6c30ede010c240925680af00fc02b803b002200f404b82af0af215ec027800d0026015428c851d01220ddc082876f0d860b6c021893105ee23c204bc03f003a013c02a923b09da014c04b40578a02015c04b8011020a05b204bc011007e0074027800d2476151c48889532342024447b841f08f1015e00e804f00aa014e8d08440808300fc2bf8053003a013c020803d00aa110443186890e7e32c42ab4053802200fc007800d007600f445c85490a9605140fb824700a60abc28580971259014e01f854b11720044006800f0a9205140fb8053014a007402b4097807e152c45c8011001a003c2a4814503ee014c0528247003a013c02a85010a1616542208371121e24e4421863c80a700744a981fd1241004601f857d0b060044053800d001e05140278051003a014c02a80031c4e1a84067809710da019c9104097807e15f42c18011014e389c001801d012e0c1a053c105001a003c0a2804f003a004c01d803d00a6015400194e301c20de42f5808f079e029c28a9241032e22ec4c1834b11f5004601f85830afa16042a48105003a013c00680110026014c02a800329c6075c1bc85eb011e08dc05380e10a2a1024319865113060b7c44040e1803a24f44a3872b1281029e00e890312161cac4834097807e160400e814d124100fe020803d012e127c00e8051009e015401f81c1088a029c0708205129903862a0852b122d029e0278055003a00fc22280510382010401e8097093e09540db894d014e245a01fc051009e003c00691a10122038c0fd91a100aa0074027844101c603840538097007e00ec01e8125049605846de8f2104de22420b0c097008200ec0d08232824b013c07080e3001a46840488097008200ec01e840f024a057468c819519dd049607080e3009e0d2c0098011001a003c00e805523421104053891f024a050c7db86571f0104960d9801300220034007801d123e0cf419f88b1113206ac49440a7812e0104007800d007600f40538125090203f4715809b032a06847d8824b02860cf444540e181c6015400e804f23421104020803d012e127c01d88f71222254c20f80e11c61038e020803d012e127c12b8c9701c614dc2a0891481c7244429d894a81c3026c44b40cf827204dc4674097812e033c028805509b20fd426840cf81c2025c3e6805500a20dc426a4097803a0144027800f001a00ec01e805300aa051415681b30382162c2c380cf117250d4206809704ce07d409b823926b61a840828067069221b42138160819f00340278051007a00ec0078145055a07042c380cf21a624a429d8968819f04140278051001a003c0a2805300aa033ca718c6e81c30144027800d0122098c07081c10b16161c1398245001a003c0a2803b0082041406790d3128e24a44b4850901c50916006800f04e605140708051009e07042c381b31172103404b824503eb007405281f484e70384028804f237e0702070c051001e03cc070800d007a00ec156923b009e024428c860481c300f401d82ad2476000c028805501c1098e0018051007600f402a890704c60ab491d827301c3135c2bb80e084e700f401d8003120e098c156923b0a3200f401d8003120e098c007800d009e) (q (ReplayFast.packedGroup 6 0x2a6a074c0eb0e721fe45dd87e90bfe0452066c0cd0bfe03a43fc810517760456226850b28d5041607480cd044e2a6c075c7f9289503a6066822b045a17c414c802b0d4620343ad878b020a16a446a92cd06da0dac4a2850d02760c8416182bd01d603a4105873502f61cda066c0cd089a002409d87e902031ea439e8101068503360668105021b41643b387e8820b1e2c14c8bbb0642530a066c7390fd102ce1148637016627dc3ba8b48816708a431b873b0452278c01586370a121c040598003149102ce30f85c70b9e172c5238a430c8e25244db8a050836089c08a402b89b602cc5dd80ef005627dc46d807b169100ae05980cd0c32165c26d8a8300562d242108baa816702cc081c4db0a1a04e403d8b69028e0c847cd851f03523e74080c53b17f5033606680090c3e0f2462984db00f618dc5b4829902760c840ab8c4f29822a6a066c0b317d603bc001822917da2d249cb88db0d5a27dc0ab8be6816711341b785091c0620543f08476813703ec171407b800608a402d863500f6041404d85970c3202cc8d0802b00121a8c1e4872b1422075429e80cd101a169c4218101228a2bfc19e918f0d9e4dd48969377153206a419d9034820308a429e91a1001221648d68190819b08a437f80032216040c41240b380b6022e001808a813708a403d805b00061cac623407b80b608a4001807b119a4684015809b016632045ef80310a7a1e143ff877716da2aca059c09b0452000c03d88cd234200ac02d89970b2e0fbc1148635000602cc284836f0a7a1e14a0e87ff0e7a1f0c415885f044208f48a2918d139502ce8d0800313ea2a0413e8229000646844fa859707de2a0419d82230d7e2ea204dc9a900b501ee114872f00b708a4001805b2342094402d822900060ecc8d093490452000c71391d30d0a1a24345802f0b7e01ec066809b020203bc0db8e7502fe3cc48dc84a11dbe49ac1c2856f05cd026e2df802f094a03bc0848da11dbe224c04d80b282134eac9d08168819b16fc082872d17f22a6419d81b70272026c0cb81e080b704247138173035206b4015934903b6016c11480030342474c34593590372041400480cd011214f46838d6d05723512066c0cd142227e44d5813906161aac0d9810c8373474c345807b0d0a255411480ef037200c40e3853d03a1071e7678da106de16ba0dcc32529ea3aec67d80890a7a2f1a0d0c307034203bc0dc803118fe14f41928eba837303bca7a8a27046a27ca0d0ca0f188a438c19281d5206105ce015934903b608a4a6e912d0f360cf49ef80c1038e05cc004899f141d05ce285853d02e504261148003071a0ecc294405b8056016c713814a80b74d24001805b29ba18948e9838d035a06a434286890d164d641858587037a01ac0b181a1132e06ac192803113ea042450841ab9d7627046b641a1861606ac4e486e10dba42040d090c0835706ac683815d0dc21b7472f8ead03423b9a0d5c15902de349c37086dd1ac2363c0d0d40106921f940f341639b0e267476f405b80060c1c114805b00060c1c34f81b90c1252b49a481db035608a406081a10f3604d49ef81c721be058c00486830221058e0b188bc838f31fc5e59215144d068618380c10d561bfc28081a903420a540e38c5d18fe2f2c97880a2838f437c24141a18c124d6418d8315061604d40d9834b034106e69a481db0356000c18382290fc61c2438681a90d164d643a981ad060a0c2c2c383490696218417e85c70062289c4f9865b141d06b654493ab004906ae1148003060e1aac9a4833d25a60a848c684b3234604d430481db0e0a1f8c896868503520c2c3f281b3297e068617e8a01021a26ca0cbc76b035906561ae85bc832304e41a141558b9617345c5414d8a2614542868045192e028a0a0c18114ce0554531852b0282053453786af0362292c07e87db14c106060c0819114c21464a718a69134a468439d8a5c8323297c532852102aa298c0a083cd02724d9c3fe87dd14c2142c948418183020554531854114bd06060c085191f7e4c9ca718a6127424f7c52e8809134906060aa8a63028229940a38a61027203bc8a1816b9512397a0aac14d14de1b240aa8a67192e152c5328a6114be14ec0808147027203bc72f4155829a29bc0a086d30ab205540b0c6c9030105563988a6a829b297c0a0814d0e5a299a0a6c14d29ba0504530851d0a322974532853928fe29a20a6c1410e5629aa0a0c00314d900f60a0803c829305647f8414381de113409c83651cbe0c9c89f93ab02d5049e001852c81bf1a1406f410b828e3952071c22706420a6400540e1a552138c1e48008816b1a24342838b0939002600480031772038405f8229167229cc5dd80e3016a2e7404d8c97117e4d1c0518ad50efe2ed2071ca73017e08a459c800317721abc23d8bbb01c60d0456a829f021601c464b80a30a6e114c34f888e8217000c5dc87310011038e05f8003177647ac5dc8009176a17344438c9701c102fe004872b00062ee2004c00317722edc0048bb5017e2eec1148649297a2ce456a832b05de29cc0c8883b063e279a05fc0bf067629ca05fc0bf15aa038c59c829900122ed40018bb90d5a20445ce40e3867a07fc8c68bb313ce071c68740bf80062ee40048bb506720a5c1778bb310e229ca004cbb7017e2eec0048a7326be2ee4355847b0d3e) (ReplayFast.packedGroup 6 0x360406f91bf060203960a380e1826e349206fc02f0ac60112064d2d50196032479885b1203e07746af8d05056e350a064c1bd25aa162c6c280011aaa03246c694dd0041032699d806d1a8603dc6af82b71a0901de1ec94dd00ee032496a80011aaa000c32986571b1a36040368d5f288e12ec2c585831b0a01246c586e109f203dc4048b66819334d42da936d0cae4022031c06300c2032c064815281af16d4a028095296e19bc0318061023901de06b807700f5037609c8a2680ef035c1ec80dd1a6a4be49ef80950126017c03b849881bb004c96a939d1a0a03740778a0e81bb0c946b540d793be0ac45c540d59ffe4b546bc40b1836e044a055c0b101560352058cdf90162339a066c7a90e7a038205ac13b020100f684981608023004401e40af863e02ba04ed4a700f5020e34f87ae807316140664019869e00041a8400d8c4e0ff2000c00300320004145800d01920d341a591d3045209449d5872d1d8a02d406f836280330004006834b2656006401bc25111b1006600093ab051649cc1a5800d01920d3401b872d0032474c99581c106fa048c06f403780024eac14591d306964cac00680c9069a02d42018ec501bd00061a5800d000200dc01792a6806f0d2c1a6800123d6020c09883b68003000c000800d013a0034064834d06960704798845f203e048ca23803701be0b8493c912122e2201c02280390e62227c046409d813a2c7c183872d1665027629682d0806f4dd401b401b86660cec0a04001800204a40414001869600049ba82c522de006a02cc2290e5a011200dc00100b20274001834b058a006c1a6825b056a3cbc1a5800d01920d34228802f0229006e06d801a8003027402c800d01920d341a580030002070422f804501ae511c05086fb060d035e1a6834b051602d6939801880030d2c9538003001a000204ec2cf01370cac19a814080b301640918083801a48aa02cc34b069a020c02c834b069a45c400c405986960d3404182c5069601649ba916e80b30d2c8a991eb03c500361a58059035244b4006408384da020c74882cb1c8d020e16482c71c850036006834b010601640d4834b2442027404d80590b0206a41a681bd01ee468400194e329ba1c3438592d5113e181c3449415033502760de80f7069a0d2c00c876525e9026e02c85830b0206a40de80f7001a15641a6834b0136426c84f90771d6242741d4811908d61b8425f87f50f3e0adc0ad902b1f221e2406d825b27ca412a04dc00d0696020e0e281e280b30164024800d069a0d2c0de80f7038a078c00c4059842a003402c8083260622da041c34b0e520854024926b23261d940414059a24e0034957804906964bd43b281c500b1020e024800d069601660f18104809346fc03d401b862e0aa445b401985661df2006c00300b20124006828b23424b52006c0590006012400d80c9069a0d2c041829301360964129800d019246843868091239a16242c383f700320fc40f7837b0b760f0a04dc0c905264484342817c810706f403491a1121101660de834d06964bbc150831700b20394a5f809b0dd501668c6860906960a8418b9375037a0d34147806b0106532c1714049837a03dc024801d013a057402c91d30d0a0d2ca5e81a90b0e0d3440d81b923a61a2c14781bd003a0a8c06e80b505c607bc00b81cb01ad06e64e4894f142a1c64370827081af0d3440d828b03be468428c83d701ae1b7c49d40598c4a01620aec1a901f746fc0a3409da9ba0122041c0fb0d9e4fc2024c34d0696012438594e30d0a1a2ca5f82e280930d2c1a6801b038a46840de80f70352161c28c814710360574142942d00924484316809d07c61a14344868b01be020c17191650372052c0b185030dc20cc413841b9854a07ac24e415d81ca08740ae81b9113d0576046815c838b4a9c0d49220834708bc3f8401b869a0d2c10a801b039244843458c5080370d341a586850da21b3c0e282e1220a006c890866681d303a419b8281045d04f609e838302de35dc67481a31a21071e09c813716f506e60ef819d8e5600ae1908637171e00ac5be419b828e206c0ef872b0dc218dc9fa80a882bb17f4a7c877d26fe0ccc4f08b470e762e3205ed2f9074e057405e8497263d066609b87d082bb06643f8896502ba34120ccce5d1a4a05bc3f841978b1212ea0bdcd4b02e74684a79413da1423cd40d18e08822b421c0d18e00820b113c082819d033236c2082cdc703463bc2074ca3306aa1fc40cd8d2502de3972014d391051600a2066c589004902ce26d80cd01d208a4059850b0272000c082802f11b2051c22686a50b7e4aa47e087fd0fba045412486ef1ed210cc17587f308e904569d5817f1cbe1ef47de4105a3420332081c14b139103a600180e90166033426d850b01de08a45cc8b9b0376051c2e781030a3a39747e1944701ed040e4cd8b8681d30c0426d814701d104063fc87390fde0452074c13d060203348d0800311b2000429383211f3902ce06684db01662da40a383210276136c8d0855300e2149c7ce40cd8056040c004402b80560dbc06687fd0fba03aa066c7eb005700ac5a480b389b601ea015c02b019a168c07487d901662eec075c44d0a1611da059c0e90fb21efc01580cd0b4616840e680b301d61134284847681d704ec8f08085020218b43f4822104c903a60748739256e)))) (q (q (ReplayFast.packedGroup 6 0x142007c04f05fe50d4007803f273a0d2400085b1237212ec130801d26ea4634309912d00f64c9c277917d002100760a3801d006a0c1a007c04f007e0004010800f04ba011c3b2926a801f003c065803f273a00040118003003b007440789cc804700fc01181470042003c0df8033181a0c1ca1a8035a64e00d402240338046227c01f8021001e032c0df939d06920be4062909b060a15840c64023801e06fc011800300b20c1a011c00f037e022a00ec80f0039008600781bf000600ba007c04f00aa00fc9ce83490002070400781d9075e23d41cd83b100424f1c37c80a900a2098444f83ca804315649ce834900b6008400e80230006468413091bf03ba0682011c32504c2291a010c023069202ac4e6806d0066069c0d28e131c1a37e46d7802105f2036a019c023069238248aa909b214644d484e8eb104d200cc104804c80db02ac0b1906321423aec8608e110412046c08b405ba50e47ac3949429073101569b5803f807e013c02a40438ba20564436403f80862894000805b0cde1e4c01f92d5042e1c5202dc21f00ab010c51280c32342015440c8090809f018410b8f31009e0156000804323424b5451c8090809f0bd417d821f1e6200040278055139a034402480fa80ab3cc40b980010692084417a80db009e030402a82171e324e7417d821f00c201a433d898b26d6016c12080bd1365016e9b5939d01b64f1c06889cd0182262c78c8055048226cc2f68171209d015682b8f25059a411a027c2fb1e6201841a481b302e619ec027805180924f1c896404f828e227c0ef8519192e4684013805080870154000800300ea0bfc6068f31043e19ec8d080f700a6013c22086f7113e010c03d404f809e5372029c0010346014c027c197009d01561a4800105ea0be4969806d00fe016c130809f017206fc02a40b98692027c17a826103ba0be42d8802f101e4e444a7937313921bdc38c8c1a813f07140d8405b80da065c02d407f85ea01fc01f84ba80ff0004a5e806d05f20bd433787911432537431291d3275613ec2f387d70d0a1a248dc83b5282a15f424e810280db4b4c17c82f50692000403f94bd00da537431291d32756065c03187d70d0a1a243c8866f038204cc8d094150afa1274015814b0036140a036c7ed108a01b49e5407f85ea00041309391224e0d2403f819701d101fe969889f05f2077c1a4912700021bdc40785e1038206d48d080e90a320672039c0010366227c2f086f71276065c013820e80b74e440d14055a72207041a480010346270c4a78053032e05dc2be8055026627bc50a89c90172195c38c8b99148e04dc68f8f931f2a02242ae40538346270c0bb8a150042228a028c72b18f1011e023805100923cc2028c373018608c49ee930306e601cca7994a70289011e020807a803b17940b785d0801b0144023828b051e00040f6812d003a014c1dc83c10cd2016c006940480b70144000828b008e07b49ed83a680a3011c1458051000207b2028c0010006014401780470b2a10d414585b527420e9a028c04700060004028858f0ab600da028c067236d011e00180c9013e476c02380e70211011e04f805b09e20a2c2b880470002000c0648051008a06dc18584c90ac249cc4ff4051a3b6199432f83ed00fe0144095407f861e01fa02dc09f0c9a016c0a3409f8002000c0649193055a44fc00080030192464c0c2809f00ce011c14580d9280a529c2df409f82ca05a40a78148808f000400180c90522009404780d501ba011c15692f9013e0c6425e404785160a4489f93f9008e036206ec0d500ce0004012808f00060324145857127b60c2c8df814a81ab0004012800301920a2c06a857123b64f6c09540d5a3260612064c1a9005d02f609e801911f2047a057d2d527ee18ac41b407989be01e465f40ad8a16214a054c08519460022042d4e307b2009c0d9807780ee11bc1d34077a7be0e740b640719512165202ec225015e1d041274027a9ba000c013850d0a2a144c03880a3029a0174114912d0092004c193833d0a42151c09a935728b21c6c42e92fb0f021eb43958a1115321b5c5fc405d804e000c0a694dd0a2a18dc0258b6714220b94623404b8e56283c622818716c9009e013807700ba022404294dd0002000c05e80a9141e02b406580d11f7e03246e88f7f0ca63f0c99d94470bc23dbc02585ab1eea070c0f240d18b0600ba056ca0f0002000c3c79447101e070405680c9192e28443958a12819301ec0cc40ad9efe195c7da40a98002000c01883d906de4eac7d58e9b28fa0d7c99c948506c202a434684fd004203747e1405d80ee009c044805d00060004a6e807b04521c2c896870d05821a143448327067a0d24301860709ee148401785830a8e1ad438d885d23ea02b4508872b141d02b601883d91c06171c5f4878f015a065451f40ad86de422c8368f4721c101761ec814728520dec0018077273a009c04280010e16537438686890c0e13dc017858307b6034444f865700b901de0138077010a11ba03bc027010a0e9a013c3d900ee009c69a93df026e3d9a013c30125aa039496a80e10602000c96a80c91b02037c0808547192e03fc2c08d85075215643b2939d26d635d40ed8d05004e33b40878d4306f600cc05680d5000211b46aa86370cae08043a48747085e1e1c32082f10505040600192d50192) (ReplayFast.packedGroup 6 0x179a020c29f000e326c001800b010a14640178b0b008a00d411492a708ca0c9c0148427189621c40b340298e62001a009c00b010a00d402680130052000c0178b0b0452001c018cb611886011c54a4029800600bc5858045006a08a40038051193603b40a0873101360bbc14b8b8b230e00342e388408027002c0038c970026028c64d8085035250d40264013992e08a45ba400b8452002c0098031008246840148003005e2c2c0768141000e0bbc14b809b230e171c0aa800d108100a600380030082326c054851d0a3601140a381370052028a023c3210f3901068d081b100a100c60188b40806b06c40d494348063001c0048c9b00a20d0404f40138026002c5f04013a342002c0098007000600dc62494890a2e305a014c02f0a4e06dc7b4817f001e102a009d4a71905002e114800b00262d24a5380b316f9004e00980070052325c59e8031297a06d445f8b45166e03b408885cf0c7900c60098029192e2cf438080070d36165c3f38ac10d6200c439491eb022203b459b8453260e4532018cac105de1ac43f387010d36165c193818110e203b49a3811101fa114c94680988053004c0038003036200bc3f38ac11616026c17780ed10e20502009c007000600a48d0802f008a2c2c99380ed0bc2051c2e5873116f229042938fc4801708a400980310016468401a403b83a6289a01ac007000606c4017804516164c9c2f081470e62007658580c11482326c00e8c4b0b963f12005c0310016325c003803b006a152c08880090d5e0a64381844b272e1d344f54035a86a2c2c01a403b800e000ca718009038a06a40d68039193603bc0338341161627a4060400b800e000c02281b1001500d601a89bb0182025c526403586560bbc14c883913e627c484b89a68063000c01681888053000c8d08188802708a40038003002602cc8d0802f264e16fc09b814701465224077816b1f79004e09b8013001202cc0778bcf0f421464a7189f6802704dc1908bd9036e00244bd81830225002e0048c9b0e622b82003c003000e18ac04e800b23421c340438501005e071c0a38013005201040518c8d01de06c407180f08053149c01a80291f3a003c15a8f8e8053149c01a93ab1cbd004e0a381c70e220c747ce832116ce050c5bd400ba94e001e0058003000e012403d803b0352538c042801329ba02a40148077297203bc5ef93a1060e00042c194f526761be2003c00b000e000c5a3800316ce021428c8b7b038e50443fe87dd01de22ac5c6400b800e000c00584db00f6147c0428b468017000c0438007008200bc0058b67168e007c5c681b706f60dbc5a3808716ae107429790d904364002005c003001600bc890868b29c6001c020808704524b9c8dd8973001a11a402381f914424bfa005c007008200c40054041800601ec5bd403180060c94043800700622d9c5a3805b01de06dc972875f0f8644e45ab4031800600bc0438229226e010404993a10a6206aa005c0031452000c4fa8a11000e2784018836f0452021c298802f01de44dc020809327420c2c4ae8ece800f000c031805d0052002c00380868053000ca71808513e9002e18080030a32028c19080ef035a071c085400780061564014800b00122fb428881b115c60c84003400b8052156402e870300060214289851f001600c45088a490362272c14f806d261a287435e847080db1c0ca4386310bc63374501400b8ab200a4001800b18aa06c457f8a990f462fe2005c00301de0c8414c8559005e18b42898137036e002c0898179044217fc193875f254e49b4656402980520024288832100e900a62ac805d0006144c0368307005e0a64190807f02ae00a42988ebb01de311c6268bf91532187c09b932c80ff0c840018a1100eb04dc19980b080db1564093405d80da021428080890646089411d80630006265c14c8519010e02ec191805d188d01b6001800917be03bc495406380c60c84036850b0276113426d800301060a6407780b50eb61f640bc80eb08ea06cc2548075088627d203ac62d29c600943f1406d844a018c22680030eea04345ef406386420c0400180a909b6147c0d493ad028e3e7429d8bf880b72d9c2878b4680b303d427f4055826e044a027c139026e2dd2026c0511656013c593804d1636000c3968b2880a30144583804f164e000c01e40518006013c593805500a22cac2ac818880ab2ca439680519636013c593804d1656189464b8af9162201543aa91c316162ca434286a9164a12b4383850100a101560278b27009a2cac64b8b110a6e2be40d494b327de2bb434c8b29079a12b4056405182a22bb2027caed00062ca43988b1b009e468456e404f809e000c5948731163608a40278b2b192e2c44564813b010a051c01c81a92819013e395804e809b0134027c003165101362e08aed16222be422686ab0a1631a4199807b159100d609c8164801f04bc00740338a320212013c51f0109008e64580b319550076051853b17ed003e01f817b001e00740cb94dc803b000c007801d01e600ba00ec001001e04941a4801d22ee0be401f8147004318948df80630b61007600780010cde087c008c00305fd003e001804f007e4e741a480010366003c0178581037e0984028802f0352051ca1485492342009c1bd80a90796227c0ef872b06422d22007c00f007e03ec00781bf0692)) (q (ReplayFast.packedGroup 6 0x1aac00084db00f6003c00687b50c6214f409c801b0e3621648d68191172a02fa007c00109b601ec01c94e3000a002c008800f0d3200e40008701000e1aac00a91a1002e2d040048b45089a10e421d8b37130e142c077874d0a721e543f381390dc2015ca1f40178072021200ac9df086a02144e74011800e00540258011000d005601c94dc80231aac9cb8000801f00e438540038a7a03343fd4001801e000400e8003002a01ec42a4003800e0004002872b0022468403b800f00f6000c008801d0a3a009404a94050146018400c86250fad00560d680708003003c0038011003a00042c38079010a02bc03d800507fe0052000c007002e0044007801f0692000200fc07b16ea275c8d080a30e762cf2000c00f002e00441808137028e0c9c00091a101464b540d993ab1036007c3708242803f27ac19085150225005e008800f00f6001c00281bd028e00fc00b89d70666007a00bc00f0006004400b801b0009005e0de8147007e000400380a12676005c00580211f0e415452082410c4a083406b8d5c8043051c00586e11f4627f4520820d25a9005e050933b002e1b84819401f826e431a00bd02726760282008c0032342003c00e94e3003e06b40d4807d028e004442a81bd037e0004130825d00d2086402986f700410046051814725f2004400080ef02d1004697c8007028e18b4008809107f6005c8cc87f724d64e2c034835703e20234021802186422de2008c06100be030c1ab835300220b64156401f8c5a00749e5828b0e2a1fb433787f70432005c4d78152803b00e4007800700f60014a718085002a10d4051800b003331fc5bc8a41007500565e389eb030e2cf2007c5c1125e080c28c8007010a00740df801f026a4e8400480ef001e16040248018801f03bc00784ad0222115c2a380150da212748b4858c801f003c005810713e62f7499d927e803f1464042935305d200249d581110b0203bc2568e5b1dba057c49f401d8a3201da00cc00b168a27cc3d08bdc802b151c00a801d0032207c399401d8a8e14648b640158a8e0124260854708ae007c00e8b0b109e0e4c8c285df002900762a3801f0982115c00e8021011e033c00c84a707260084262862500d500863e684c3001620b4183803305ad00763e684c300161a1435486cd003a0304037882d060e208416b80ed053618ec010889b0e350086076830710ba47d414e8b8a803b13142608457011e00748bf8587070d0076303860d0f2231d40408431043e47fa00cc0db230a034a00ac54b07e5004e003826b0009002e003872b000b004c3268015000a002c04280250a3200e41148003035a051c12f83c1014d004e00a8005001602140128519002600e4001801d0032008c006866f077a055c0c5401d802a00140058085004a12a428c80130452001c5b48b7d0d3a0f245ac853b0159006600a80050016021401284a90a32004c1ec8019191604ec4c94019800a002c0428519002600e428083d90452001c312800d0cda0c8431886470376006451580a3090a05d200cc19f1486268c5094015801608a404280050a32051c2be8014800b00140098003006d005600c800b010a000400983d90452001c28c80390b0e06ec00a8a19001e06b4898801c802b08a4009800b010a14640dd85870072006400083d9000e003c0d68015003b206c01586e11f310056009826104ba086400a401980160214000800500260f64114800329e64b541fb80c3280e18b489083fb002e466434480370fee13fc01c81bb0cde00564368022800b002c1ec80030ab20054006802f010a001400e80190f22008410294f309fe1a248e94021a7aa129497f845700b1006665a81f905d6031c090801700d249aa002c015001a18942ac80130452001c001800500320084798835306ae0bd41a2402184c2077431b8321291208fc4f140198006156400a8625001a001400583d90fc602140178513002608a40138089005206cc0108f3100320984193863700aa278a014c35727220c2c2af883e800b43c43eb817f05e60012013cd6d0ac215942af8d671a5a1c9c6b440158ab2004c00583d90452001c001801500522e64523862d0fc600bc5988cab18a6007c190836f291204dc1bd8f93214a4f6c7594015800e1cc400580890a26004c1148b99064608946298137027d004e00a801309b6002c00ec3d9004d0056005801309b608a40038003002a07140338341028e02140d48b0b005a00e4028804f0bc200c44368a8c802b071401a800b010a06a458581ad0452004c26d81470682019c0038003007a46d401c85e1002a009412f84a9148200740d78b64802b180c00185e1001602140d483d90452001c0de8587001e0234384881f116e0054a0387ed00e500d6005808503522c2c114801309b6051c001814d0682019c0038035004a003c01685e110c2023405b818f0fd500d6585887b0952161405280650f8a2e5c00e8192802701040098003005e002c1ec80850006011401a804700520302009c0410016021401a80130c3e165c11480070006325c0d48ac501462c2c381856d01e20a74113880d278603e2020c0130082002c04283d90452001c28f80a30352326c58581410faa03b2020c00b010a00d41148007000614640178b0b0082050407687d50f660bbc04d8870808f2c2c0018649001a21043da83bf1446) (q (ReplayFast.packedGroup 1 0x468400084db00f6001c002853d0272003c004850d00162d941908002801f1aac28592a90ffa1f7439581e90d5603bc9cb88ab168900368d08005000e) (ReplayFast.packedGroup 0 0x13001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33687 : (runProg 6 (evenMask 217) (s33687,get4 s33687 0) p33687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h26 h64 h78 h79 h87 h94 h96 h103 h106 h114 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33687 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7465,(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z5144 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z5724 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z6983,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4176,(R Z7694 u94 94),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R Z5255 u87 87),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2198,(R Z5825 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z7087,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z523,Z4498,Z7846,Z523⟩,⟨Z1447,(R Z5472 u106 106),Z1447,Z1447⟩,⟨Z2348,Z6742,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4679 u114 114),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1782,Z5567,Z1782,Z1782⟩,⟨Z2487,Z6870,Z2487,Z2487⟩,⟨Z3540,Z7340,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,Z7507,(R u65 Z34 65)⟩,⟨Z1023,Z5165,Z1023,Z1023⟩,⟨Z2035,(R Z5753 u106 106),Z2035,Z2035⟩,⟨(R u53 Z2760 53),Z7010,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4236 u87 87),(R Z7738 u94 94),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1274 121),(R (R Z5286 u87 87) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2238,Z5851,Z2238,Z2238⟩,⟨(R u57 Z2954 57),(R Z7118 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4540 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u26 (R u14 Z1506 14) 26),Z5491,(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,⟨(R (R Z3258 u125 125) u128 128),Z7224,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4728,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),(R Z5655 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2573,Z6898,Z2573,Z2573⟩,⟨Z3589,Z7364,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,Z7558,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z5184,Z1088,Z1088⟩,⟨(R Z2079 u103 103),(R Z5773 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2820 53),Z7038,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4366,(R Z7766 u94 94),(R u68 Z367 68)⟩,⟨(R u26 Z1312 26),Z5419,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2273,Z6133,Z2273,Z2273⟩,⟨(R u121 Z3027 121),Z7139,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z645,(R Z4580 u106 106),Z645,Z645⟩,⟨(R u96 Z1586 96),(R Z5526 u114 114),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2419 15),Z6801,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3341,Z7260,Z3341,Z3341⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5094,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1864 68),Z5676,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z6917,Z2662,Z2662⟩,⟨Z3674,Z7392,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R Z7648 u94 94),(R u68 Z169 68)⟩,⟨Z1125,(R (R Z5225 u87 87) u106 106),Z1125,Z1125⟩,⟨(R Z2131 u106 106),Z5795,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2897,Z7066,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),Z4408,Z7813,(R u65 Z430 65)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨Z2318,Z6666,Z2318,Z2318⟩,⟨(R u64 Z3071 64),Z7165,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u14 Z662 14),Z4634,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u65 Z1694 65),(R (R Z5545 u106 106) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),Z6836,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3456,Z7300,Z3456,Z3456⟩⟩,⟨⟨Z924,Z5112,Z924,Z924⟩,⟨Z1942,(R Z5697 u114 114),Z1942,Z1942⟩,⟨(R Z2713 u114 114),Z6939,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3713,Z7438,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7475,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z5149 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1982,(R Z5729 u103 103),Z1982,Z1982⟩,⟨(R u117 Z2741 117),(R Z6992 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z248 14),Z4188,Z7703,(R u14 Z248 14)⟩,⟨(R u96 Z1222 96),(R (R Z5264 u87 87) u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2212,Z5832,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7092,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4510,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1470,Z5476,Z1470,Z1470⟩,⟨Z2353,Z6746,Z2353,Z2353⟩,⟨(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),Z7194,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4692 u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1790,(R Z5572 u114 114),Z1790,Z1790⟩,⟨Z2495,Z6876,Z2495,Z2495⟩,⟨Z3550,Z7347,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3805,Z7516,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z5169,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2044,(R Z5758 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z7018,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4244 u87 87),(R Z7745 u94 94),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z5292 u87 87) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z5857 u114 114),Z2242,Z2242⟩,⟨Z2999,Z7123,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R Z4552 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1564,(R Z5496 u114 114),Z1564,Z1564⟩,⟨Z2406,Z6777,Z2406,Z2406⟩,⟨(R Z3263 u125 125),Z7235,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5062 u87 87) u103 103),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u4 Z1836 4),(R Z5660 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z6904,Z2585,Z2585⟩,⟨Z3595,Z7368,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R Z7578 u94 94),(R u4 Z156 4)⟩,⟨Z1097,Z5191,Z1097,Z1097⟩,⟨Z2083,(R (R Z5778 u106 106) u114 114),Z2083,Z2083⟩,⟨(R u117 Z2834 117),Z7047,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4382 u106 106),Z7779,(R u68 Z377 68)⟩,⟨Z1347,(R Z5425 u114 114),Z1347,Z1347⟩,⟨Z2278,(R Z6254 u94 94),Z2278,Z2278⟩,⟨(R u121 Z3037 121),Z7146,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4590,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1638 96),Z5531,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2430,(R Z6808 u94 94),Z2430,Z2430⟩,⟨Z3355,Z7274,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z5098,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),Z5682,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2667,Z6924,Z2667,Z2667⟩,⟨Z3682,(R Z7401 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4132,Z7658,(R u68 Z173 68)⟩,⟨Z1134,(R (R Z5229 u87 87) u114 114),Z1134,Z1134⟩,⟨Z2147,Z5801,Z2147,Z2147⟩,⟨(R Z2906 u128 128),Z7073,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4470 u103 103),Z7821,(R u26 (R u14 Z446 14) 26)⟩,⟨Z1392,(R Z5456 u103 103),Z1392,Z1392⟩,⟨Z2322,Z6722,Z2322,Z2322⟩,⟨Z3087,Z7173,Z3087,Z3087⟩⟩,⟨⟨(R u14 Z666 14),Z4648,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨(R u64 Z2468 64),(R Z6843 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3464,Z7304,Z3464,Z3464⟩⟩,⟨⟨Z952,Z5129,Z952,Z952⟩,⟨Z1949,Z5702,Z1949,Z1949⟩,⟨Z2717,Z6943,Z2717,Z2717⟩,⟨Z3722,(R Z7445 u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3778,Z7480,(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z5154 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1995,(R Z5735 u103 103),Z1995,Z1995⟩,⟨(R u117 Z2748 117),(R Z6998 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4212 u87 87) u103 103),Z7718,(R Z276 u78 78)⟩,⟨(R u96 Z1228 96),(R (R Z5269 u87 87) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z5839 u114 114),Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z7098,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4520 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R Z5482 u114 114),Z1485,Z1485⟩,⟨(R u14 Z2361 14),Z6755,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z714 15),Z4700,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1813 u103 103),Z5577,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2504 u128 128),Z6884,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3569,(R Z7353 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R Z7528 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5174,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2056,(R Z5763 u106 106),Z2056,Z2056⟩,⟨Z2806,Z7024,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),(R Z4328 u103 103),(R Z7754 u94 94),(R u4 Z346 4)⟩,⟨(R u26 Z1296 26),(R (R Z5299 u87 87) u114 114),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2254,Z5865,Z2254,Z2254⟩,⟨(R u57 Z3003 57),(R Z7128 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4560 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,Z5503,Z1568,Z1568⟩,⟨(R u15 Z2411 15),Z6787,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 Z3281 64),Z7241,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5067 u87 87) u114 114),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u68 Z1851 68),(R Z5665 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,Z6908,Z2635,Z2635⟩,⟨Z3632,Z7380,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,Z7609,(R u68 Z161 68)⟩,⟨Z1102,(R Z5214 u87 87),Z1102,Z1102⟩,⟨(R u57 Z2093 57),(R Z5783 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z2876 64),Z7056,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z387,Z4393,Z7797,Z387⟩,⟨Z1364,Z5430,Z1364,Z1364⟩,⟨(R Z2290 u106 106),(R Z6454 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),Z7150,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4606,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5536 u103 103) u114 114),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2450 u79 79),Z6823,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3422,Z7281,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z875 26),(R Z5104 u103 103),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u117 Z1905 117),(R Z5687 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,Z6928,Z2678,Z2678⟩,⟨Z3689,Z7421,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4150 u106 106),Z7680,(R u65 Z202 65)⟩,⟨Z1151,(R (R Z5247 u87 87) u103 103),Z1151,Z1151⟩,⟨Z2157,Z5813,Z2157,Z2157⟩,⟨(R Z2911 u128 128),Z7077,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4476 u106 106),Z7830,(R (R Z487 u78 78) u90 90)⟩,⟨(R u26 Z1410 26),(R Z5461 u103 103),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,⟨Z3094,Z7179,Z3094,Z3094⟩⟩,⟨⟨(R u14 Z670 14),Z4659,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1734,Z5555,Z1734,Z1734⟩,⟨Z2472,Z6850,Z2472,Z2472⟩,⟨Z3505,Z7317,Z3505,Z3505⟩⟩,⟨⟨Z967,Z5133,Z967,Z967⟩,⟨Z1959,(R (R Z5709 u103 103) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z6960,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R Z7450 u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3786,Z7486,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5159 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2003,(R Z5744 u103 103),Z2003,Z2003⟩,⟨(R u53 Z2754 53),Z7005,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4222 u87 87),(R Z7733 u94 94),(R u15 Z289 15)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5274 u87 87) u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2228,Z5844,Z2228,Z2228⟩,⟨Z2946,Z7112,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4530 u103 103) u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5487,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6761,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u64 Z3221 64),(R Z7205 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4712,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1817 u103 103),Z5583,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6891 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,(R Z7357 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,Z7543,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5179 u114 114),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2073,(R (R Z5768 u106 106) u114 114),Z2073,Z2073⟩,⟨(R u53 Z2810 53),Z7029,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4354,(R Z7759 u94 94),(R u4 Z353 4)⟩,⟨(R u26 Z1305 26),(R Z5304 u87 87),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2265,Z6089,Z2265,Z2265⟩,⟨(R u57 Z3013 57),(R Z7133 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4572 u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u15 Z1572 15),(R Z5522 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2415,Z6791,Z2415,Z2415⟩,⟨Z3331,(R Z7251 u94 94),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z765 15),Z5088,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1859 68),(R Z5669 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6912,Z2649,Z2649⟩,⟨Z3644,Z7386,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R Z7644 u94 94),(R u68 Z165 68)⟩,⟨Z1118,(R Z5219 u87 87),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z5790 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2882,Z7062,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),(R Z4400 u114 114),Z7805,(R u65 Z422 65)⟩,⟨Z1373,Z5446,Z1373,Z1373⟩,⟨(R Z2294 u106 106),Z6581,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3062,Z7160,Z3062,Z3062⟩⟩,⟨⟨(R u14 Z658 14),Z4620,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u1 Z1663 1),(R Z5541 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6827,Z2454,Z2454⟩,⟨Z3430,Z7296,Z3430,Z3430⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5108,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1924,Z5692,Z1924,Z1924⟩,⟨Z2697,Z6935,Z2697,Z2697⟩,⟨Z3707,Z7431,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4166 u114 114),(R Z7689 u94 94),(R u65 Z212 65)⟩,⟨Z1182,(R Z5251 u87 87),Z1182,Z1182⟩,⟨Z2162,Z5820,Z2162,Z2162⟩,⟨(R u57 Z2921 57),Z7083,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4482,Z7837,Z493⟩,⟨(R u96 Z1427 96),(R (R Z5467 u106 106) u114 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2344 u125 125),Z6737,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3101 u128 128),Z7183,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z675 14),Z4670,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5562,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2481,Z6859,Z2481,Z2481⟩,⟨Z3534,(R Z7333 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5138 u103 103) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R (R Z5714 u103 103) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2729 53),(R Z6972 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3733,Z7457,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7470,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R Z5145 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,(R Z5725 u103 103),Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6985,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,Z4178,(R Z7695 u94 94),Z225⟩,⟨(R Z1208 u32 32),(R Z5257 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2204,(R Z5827 u114 114),Z2204,Z2204⟩,⟨(R u57 Z2929 57),Z7089,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z535,Z4500,Z535,Z535⟩,⟨Z1448,Z5473,Z1448,Z1448⟩,⟨Z2349,Z6743,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4680 u114 114),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1787,Z5568,Z1787,Z1787⟩,⟨Z2489,Z6872,Z2489,Z2489⟩,⟨Z3542,Z7341,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3799,Z7509,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5166 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2036,(R Z5754 u106 106),Z2036,Z2036⟩,⟨(R u53 Z2763 53),Z7013,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4238 u87 87),(R Z7739 u94 94),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1276 121),(R Z5288 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,(R Z5853 u114 114),Z2239,Z2239⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7119,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4542 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u14 Z1508 14),Z5493,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2403,Z6774,Z2403,Z2403⟩,⟨(R (R Z3259 u125 125) u128 128),Z7225,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5058 u87 87),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1831 4),(R Z5656 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2576,Z6899,Z2576,Z2576⟩,⟨Z3591,Z7365,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,Z7559,(R u4 Z152 4)⟩,⟨Z1090,Z5186,Z1090,Z1090⟩,⟨(R Z2080 u103 103),(R (R Z5774 u106 106) u114 114),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2821 53),Z7040,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4374,Z7772,(R u68 Z371 68)⟩,⟨(R u26 Z1313 26),(R Z5421 u106 106),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2274,Z6138,Z2274,Z2274⟩,⟨(R u121 Z3028 121),Z7140,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4586 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1592,Z5527,Z1592,Z1592⟩,⟨(R u15 Z2420 15),Z6802,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z5095,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1865,Z5677,Z1865,Z1865⟩,⟨Z2663,Z6920,Z2663,Z2663⟩,⟨Z3675,Z7393,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3889,(R Z7649 u94 94),(R u68 Z170 68)⟩,⟨(R Z1126 u94 94),(R Z5226 u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2137,(R Z5796 u114 114),Z2137,Z2137⟩,⟨Z2898,Z7068,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z431 65),Z4410,Z7815,(R u65 Z431 65)⟩,⟨Z1389,Z5451,Z1389,Z1389⟩,⟨Z2319,Z6715,Z2319,Z2319⟩,⟨Z3072,Z7167,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z663 14),Z4636,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),(R Z5546 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z6839 u94 94),Z2463,Z2463⟩,⟨Z3458,Z7301,Z3458,Z3458⟩⟩,⟨⟨Z935,Z5114,Z935,Z935⟩,⟨Z1945,Z5698,Z1945,Z1945⟩,⟨(R Z2714 u114 114),Z6940,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3718,Z7439,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7476,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z5150 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z5731 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2742 117),(R Z6995 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z264,(R Z4196 u87 87),Z7708,Z264⟩,⟨(R u96 Z1223 96),(R (R Z5265 u87 87) u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2214,Z5834,Z2214,Z2214⟩,⟨(R u121 Z2934 121),Z7093,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4512,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1471,Z5477,Z1471,Z1471⟩,⟨(R u14 Z2355 14),Z6748,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),Z7195,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4694,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1793,(R Z5573 u114 114),Z1793,Z1793⟩,⟨Z2498,Z6878,Z2498,Z2498⟩,⟨Z3563,Z7348,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R Z7522 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5171,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2052,(R Z5760 u106 106),Z2052,Z2052⟩,⟨(R u126 (R u117 Z2787 117) 126),Z7019,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4250 u87 87),(R Z7746 u94 94),(R u4 Z340 4)⟩,⟨(R Z1282 u90 90),(R Z5294 u87 87),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R Z5859 u114 114),Z2243,Z2243⟩,⟨(R u57 Z3000 57),Z7124,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4554 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1565 15),(R Z5498 u114 114),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2408 15),Z6782,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u64 Z3269 64),Z7236,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5063 u87 87) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1837 4),(R Z5662 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,⟨Z3596,Z7373,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3862,(R Z7588 u94 94),(R u4 Z157 4)⟩,⟨Z1098,(R Z5208 u87 87),Z1098,Z1098⟩,⟨(R u57 Z2086 57),(R Z5779 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z7048,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4384 u106 106),Z7785,(R u68 Z378 68)⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨Z2285,Z6269,Z2285,Z2285⟩,⟨(R u121 Z3038 121),Z7147,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4592,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1640 96),(R (R Z5532 u103 103) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2433,Z6815,Z2433,Z2433⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z5099,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1881 53),Z5683,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2668,Z6925,Z2668,Z2668⟩,⟨Z3683,Z7405,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4136,Z7661,(R u68 Z174 68)⟩,⟨Z1135,(R Z5231 u87 87),Z1135,Z1135⟩,⟨Z2149,(R Z5803 u114 114),Z2149,Z2149⟩,⟨(R Z2907 u128 128),Z7074,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4473 u106 106),Z7824,(R u26 (R u14 Z452 14) 26)⟩,⟨Z1393,(R Z5457 u103 103),Z1393,Z1393⟩,⟨Z2323,Z6725,Z2323,Z2323⟩,⟨Z3088,Z7174,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z667 14),(R Z4650 u114 114),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1718,Z5551,Z1718,Z1718⟩,⟨Z2469,(R Z6844 u94 94),Z2469,Z2469⟩,⟨Z3465,Z7305,Z3465,Z3465⟩⟩,⟨⟨Z958,Z5130,Z958,Z958⟩,⟨Z1950,Z5704,Z1950,Z1950⟩,⟨(R Z2718 u114 114),Z6944,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3724,(R Z7447 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,Z7481,(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R Z5156 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1998,(R Z5737 u103 103),Z1998,Z1998⟩,⟨(R u117 Z2751 117),(R Z6999 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4214 u87 87) u106 106),Z7724,(R Z279 u78 78)⟩,⟨(R Z1231 u87 87),(R (R Z5270 u87 87) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2221,(R Z5840 u114 114),Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z7104,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4522 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,Z5483,Z1487,Z1487⟩,⟨(R u14 Z2363 14),Z6758,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u64 Z3218 64),Z7199,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4706,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),Z5578,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2505 u128 128),Z6885,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3570,(R Z7354 u94 94),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,Z7534,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),Z5175,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2068,(R Z5764 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2807 53),Z7025,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4330 u106 106),(R Z7755 u94 94),(R u4 Z347 4)⟩,⟨(R u26 Z1299 26),(R (R Z5300 u87 87) u114 114),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2258,Z5867,Z2258,Z2258⟩,⟨(R u57 Z3010 57),(R Z7129 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4562 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1569 15),Z5505,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2412,Z6788,Z2412,Z2412⟩,⟨(R u64 (R Z3289 u32 32) 64),Z7245,(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨Z758,(R Z5069 u87 87),Z758,Z758⟩,⟨(R u68 Z1853 68),(R (R Z5666 u106 106) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6909,Z2639,Z2639⟩,⟨Z3633,Z7383,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R Z7633 u94 94),(R u68 Z162 68)⟩,⟨Z1105,(R Z5215 u87 87),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z5785 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2877 64),Z7057,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4395,Z7800,(R u65 Z415 65)⟩,⟨Z1367,(R Z5443 u103 103),Z1367,Z1367⟩,⟨(R Z2291 u106 106),Z6477,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,Z7155,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z655 14),Z4608,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5537 u103 103),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6824,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩,⟨⟨(R u26 Z879 26),(R Z5105 u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 Z1914 117),Z5688,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2680,Z6929,Z2680,Z2680⟩,⟨Z3691,(R Z7424 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4158,Z7683,(R u65 Z206 65)⟩,⟨Z1153,(R (R Z5248 u87 87) u106 106),Z1153,Z1153⟩,⟨Z2158,(R Z5817 u114 114),Z2158,Z2158⟩,⟨(R u57 Z2916 57),Z7078,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4477,Z7833,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1419 u32 32),(R Z5463 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,⟨Z3098,Z7180,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z671 14),Z4661,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1736,Z5559,Z1736,Z1736⟩,⟨(R u64 Z2473 64),Z6851,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3527,Z7321,Z3527,Z3527⟩⟩,⟨⟨(R Z968 u87 87),Z5134,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1961,(R (R Z5710 u103 103) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2726 53),(R Z6961 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,(R Z7451 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7491 u94 94),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5161,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z5747 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z7006,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4226 u87 87),(R Z7735 u94 94),(R u15 Z301 15)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5276 u87 87) u106 106),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2233,Z5846,Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z7114,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4534 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5488 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6764,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3237,Z7212,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z719 15),Z4718,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1818,Z5585,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6892,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,(R Z7358 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7544,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,(R Z5180 u114 114),Z1076,Z1076⟩,⟨Z2076,(R Z5769 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2817 53),Z7031,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4355,(R Z7760 u94 94),(R u68 Z361 68)⟩,⟨(R u26 Z1308 26),(R Z5307 u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2266,Z6114,Z2266,Z2266⟩,⟨(R u57 Z3014 57),(R Z7134 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4574 u106 106),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u15 Z1573 15),Z5523,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2416 15),Z6794,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3333,(R Z7252 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z771 14),Z5090,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1860 68),(R Z5671 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z6913,Z2658,Z2658⟩,⟨Z3645,Z7388,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R Z7645 u94 94),(R u68 Z166 68)⟩,⟨Z1121,(R Z5221 u87 87),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z5791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2891,Z7063,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),Z4401,Z7806,(R u65 Z424 65)⟩,⟨Z1374,Z5447,Z1374,Z1374⟩,⟨Z2295,Z6589,Z2295,Z2295⟩,⟨(R u64 Z3064 64),Z7161,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4626 u114 114),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u1 Z1674 1),(R Z5542 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u64 Z2457 64),(R Z6829 u94 94),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3451,(R Z7297 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5109 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1935,(R Z5693 u114 114),Z1935,Z1935⟩,⟨Z2698,(R Z6936 u94 94),Z2698,Z2698⟩,⟨Z3708,Z7432,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4168 u114 114),(R Z7691 u94 94),(R u65 Z213 65)⟩,⟨Z1183,(R (R Z5252 u87 87) u114 114),Z1183,Z1183⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7084,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4488,Z7838,(R u15 Z500 15)⟩,⟨(R u96 Z1438 96),(R Z5468 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2345 u125 125),(R Z6738 u94 94),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3103 u128 128),Z7184,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z676 14),Z4672,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5563,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2482,Z6860,Z2482,Z2482⟩,⟨Z3536,Z7337,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z976 4),(R Z5140 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,(R (R Z5716 u103 103) u106 106),Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6976,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3735,Z7458,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7471,(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z5147 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,(R (R Z5726 u103 103) u114 114),Z1975,Z1975⟩,⟨(R u117 Z2738 117),Z6989,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z228,Z4180,Z7700,Z228⟩,⟨(R u96 Z1219 96),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2207,Z5829,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z7090,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4502,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1450,Z5474,Z1450,Z1450⟩,⟨Z2350,Z6744,Z2350,Z2350⟩,⟨(R u126 Z3201 126),(R Z7192 u94 94),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4682 u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1788,Z5569,Z1788,Z1788⟩,⟨Z2491,Z6874,Z2491,Z2491⟩,⟨Z3543,(R Z7343 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R Z7512 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z5167,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,(R (R Z5755 u106 106) u114 114),Z2038,Z2038⟩,⟨(R u126 (R u117 Z2781 117) 126),Z7016,(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨Z334,(R Z4240 u87 87),(R Z7743 u94 94),Z334⟩,⟨(R u121 Z1277 121),(R Z5289 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R Z5854 u114 114),Z2240,Z2240⟩,⟨(R u57 (R u26 Z2956 26) 57),Z7120,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4544 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u26 (R u14 Z1517 14) 26),(R Z5494 u114 114),(R u26 (R u14 Z1517 14) 26),(R u26 (R u14 Z1517 14) 26)⟩,⟨Z2404,Z6775,Z2404,Z2404⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7228 u94 94),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z5059 u87 87),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1833 4),(R (R Z5657 u103 103) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,⟨Z3593,Z7366,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,Z7564,(R u4 Z153 4)⟩,⟨Z1093,Z5187,Z1093,Z1093⟩,⟨(R Z2081 u103 103),(R (R Z5775 u106 106) u114 114),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2822 53),Z7042,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4376,Z7776,(R u68 Z372 68)⟩,⟨Z1341,Z5423,Z1341,Z1341⟩,⟨Z2275,Z6157,Z2275,Z2275⟩,⟨(R u121 Z3029 121),Z7141,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4587 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5528,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u15 Z2421 15),Z6803,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3352,Z7262,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R Z5096 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨Z2665,(R Z6922 u94 94),Z2665,Z2665⟩,⟨Z3677,Z7395,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4122 u87 87),(R Z7650 u94 94),(R u68 Z171 68)⟩,⟨(R Z1127 u94 94),(R Z5227 u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2138,Z5798,Z2138,Z2138⟩,⟨Z2901,Z7070,Z2901,Z2901⟩⟩,⟨⟨Z436,Z4412,Z7819,Z436⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨Z2320,Z6716,Z2320,Z2320⟩,⟨Z3076,Z7168,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z664 14),Z4638,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1700 65),(R Z5547 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2464 64),(R Z6840 u94 94),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3462,Z7302,Z3462,Z3462⟩⟩,⟨⟨Z940,(R Z5127 u103 103),Z940,Z940⟩,⟨Z1946,Z5699,Z1946,Z1946⟩,⟨(R Z2715 u114 114),Z6941,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3719,Z7441,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3775,Z7477,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z5151 u106 106) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1985,(R (R Z5732 u103 103) u114 114),Z1985,Z1985⟩,⟨(R u117 Z2744 117),(R Z6996 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,(R Z4200 u87 87),Z7713,Z270⟩,⟨Z1224,(R (R Z5267 u87 87) u103 103),Z1224,Z1224⟩,⟨Z2215,Z5836,Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z7096,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R Z4514 u103 103) u106 106),Z546,Z546⟩,⟨Z1472,Z5478,Z1472,Z1472⟩,⟨(R u14 Z2357 14),Z6749,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),Z7196,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4696,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1799,(R Z5574 u114 114),Z1799,Z1799⟩,⟨(R Z2501 u128 128),Z6879,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3566,Z7349,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3808,(R Z7525 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5172 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2053,(R Z5761 u106 106),Z2053,Z2053⟩,⟨(R u126 (R u117 Z2788 117) 126),Z7020,(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4252 u87 87),(R Z7749 u94 94),(R u4 Z341 4)⟩,⟨(R u26 Z1291 26),(R Z5295 u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R Z5861 u114 114),Z2245,Z2245⟩,⟨(R u57 Z3001 57),Z7125,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4556 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,Z5499,Z1566,Z1566⟩,⟨Z2409,(R Z6783 u94 94),Z2409,Z2409⟩,⟨(R u64 Z3270 64),(R Z7238 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z729 15),(R Z5065 u87 87),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1838 4),(R Z5663 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6906,Z2623,Z2623⟩,⟨Z3613,Z7374,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3864,(R Z7592 u94 94),(R u4 Z158 4)⟩,⟨Z1100,(R Z5210 u87 87),Z1100,Z1100⟩,⟨(R u57 Z2089 57),(R Z5780 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z7049,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),Z4388,Z7788,(R u68 Z379 68)⟩,⟨Z1358,Z5427,Z1358,Z1358⟩,⟨Z2287,Z6273,Z2287,Z2287⟩,⟨(R u121 Z3039 121),Z7148,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4596,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1649 96),(R Z5534 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2439,(R Z6819 u94 94),Z2439,Z2439⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨Z864,Z5101,Z864,Z864⟩,⟨(R u53 Z1885 53),Z5684,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6926,Z2671,Z2671⟩,⟨Z3684,Z7408,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4142,Z7663,(R u1 Z186 1)⟩,⟨Z1137,(R Z5232 u87 87),Z1137,Z1137⟩,⟨Z2151,(R Z5806 u114 114),Z2151,Z2151⟩,⟨(R Z2909 u128 128),Z7075,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4474 u106 106),Z7825,(R u14 Z453 14)⟩,⟨Z1394,(R (R Z5458 u103 103) u114 114),Z1394,Z1394⟩,⟨Z2325,Z6727,Z2325,Z2325⟩,⟨Z3092,Z7176,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z668 14),(R Z4652 u114 114),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1724,Z5552,Z1724,Z1724⟩,⟨(R u64 Z2470 64),(R Z6845 u94 94),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3467,(R Z7310 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z964 u87 87),Z5131,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1952,Z5706,Z1952,Z1952⟩,⟨(R u53 Z2721 53),Z6946,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R Z7448 u94 94),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,Z7483,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5157,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2001,(R (R Z5739 u103 103) u114 114),Z2001,Z2001⟩,⟨(R (R u117 Z2752 117) u125 125),Z7003,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4218 u87 87),Z7725,(R Z280 u78 78)⟩,⟨Z1235,(R (R (R Z5271 u87 87) u106 106) u114 114),Z1235,Z1235⟩,⟨Z2222,(R Z5842 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R Z7108 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4524 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5484,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u14 Z2366 14),Z6759,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3219 64),Z7200,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4708,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R Z2506 u128 128),Z6886,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3572,(R Z7355 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,Z7536,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z5177,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2070,(R Z5765 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2808 53),Z7027,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4346 u114 114),(R Z7756 u94 94),(R u4 Z351 4)⟩,⟨(R u26 Z1300 26),(R (R Z5302 u87 87) u114 114),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2261,Z5870,Z2261,Z2261⟩,⟨(R u57 Z3011 57),(R Z7131 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,(R (R Z4566 u106 106) u114 114),Z599,Z599⟩,⟨(R u15 Z1570 15),Z5507,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2413,Z6789,Z2413,Z2413⟩,⟨Z3317,(R Z7248 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z5070 u87 87),(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u68 Z1854 68),(R Z5667 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,Z6910,Z2646,Z2646⟩,⟨Z3641,Z7384,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,Z7634,(R u68 Z163 68)⟩,⟨Z1108,(R (R Z5216 u87 87) u114 114),Z1108,Z1108⟩,⟨(R u57 Z2102 57),(R Z5787 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2878,(R Z7058 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4396,Z7803,(R u65 Z418 65)⟩,⟨Z1368,(R Z5444 u106 106),Z1368,Z1368⟩,⟨(R Z2292 u106 106),(R Z6493 u94 94),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u64 Z3058 64),Z7158,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4610,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5538 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6825,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3427,Z7290,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z882 26),Z5106,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1917 117),Z5689,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2681,Z6930,Z2681,Z2681⟩,⟨Z3692,Z7428,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4159,Z7685,(R u65 Z207 65)⟩,⟨Z1154,(R Z5249 u87 87),Z1154,Z1154⟩,⟨Z2159,Z5818,Z2159,Z2159⟩,⟨(R u57 Z2917 57),Z7079,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4478,Z7834,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1425 96),(R Z5465 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2336,Z6734,Z2336,Z2336⟩,⟨(R Z3099 u128 128),Z7181,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z672 14),Z4662,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1738,(R Z5560 u114 114),Z1738,Z1738⟩,⟨(R u64 Z2474 64),Z6852,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3530,Z7328,Z3530,Z3530⟩⟩,⟨⟨(R Z969 u87 87),Z5135,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1963,(R (R Z5712 u103 103) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2727 53),Z6964,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3730,Z7455,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,Z7499,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z5162,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,(R Z5749 u103 103),Z2032,Z2032⟩,⟨(R u53 Z2757 53),Z7007,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4230 u87 87) u114 114),(R Z7736 u94 94),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5277 u87 87),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2236,Z5847,Z2236,Z2236⟩,⟨(R u57 Z2949 57),Z7115,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4536 u103 103),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1499 u125 125),Z5489,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6768,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3256,Z7216,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z720 15),Z4720,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1822 4),(R (R Z5653 u103 103) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6895,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3579,(R Z7359 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,Z7554,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z5182 u114 114),Z1082,Z1082⟩,⟨(R Z2077 u103 103),(R Z5770 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2818 53),Z7034,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4356,(R Z7761 u94 94),(R u68 Z365 68)⟩,⟨(R u26 Z1310 26),(R Z5309 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2267,(R Z6129 u94 94),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R Z7135 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4576 u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1580 96),Z5524,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u15 Z2417 15),Z6795,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,(R Z7254 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z803 96),(R Z5092 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1862 68),Z5672,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z6914,Z2660,Z2660⟩,⟨Z3647,Z7389,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R Z7646 u94 94),(R u68 Z167 68)⟩,⟨(R Z1123 u94 94),(R Z5223 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z5792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2892,Z7064,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z427 65),Z4403,Z7810,(R u65 Z427 65)⟩,⟨Z1375,(R Z5448 u114 114),Z1375,Z1375⟩,⟨Z2299,Z6611,Z2299,Z2299⟩,⟨(R u64 Z3069 64),Z7163,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4630,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1689 65),(R Z5543 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6830,Z2459,Z2459⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z5110,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1937,(R Z5694 u114 114),Z1937,Z1937⟩,⟨Z2699,Z6937,Z2699,Z2699⟩,⟨Z3710,(R Z7434 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4172,(R Z7692 u94 94),(R u65 Z214 65)⟩,⟨Z1186,(R Z5253 u87 87),Z1186,Z1186⟩,⟨Z2194,(R Z5823 u114 114),Z2194,Z2194⟩,⟨(R u57 Z2926 57),(R Z7085 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4490 u114 114),Z7843,(R u15 Z512 15)⟩,⟨(R u96 Z1439 96),(R Z5469 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2346 u125 125),Z6739,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3104 u128 128),Z7185,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4674 u114 114),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5565,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2484,Z6861,Z2484,Z2484⟩,⟨Z3538,Z7338,Z3538,Z3538⟩⟩,⟨⟨(R u4 Z978 4),(R Z5141 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,(R Z5717 u103 103),Z1971,Z1971⟩,⟨(R u53 Z2732 53),Z6979,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3737,Z7459,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7474,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z5148 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,(R Z5728 u103 103),Z1976,Z1976⟩,⟨(R u117 Z2740 117),Z6990,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z243 14),Z4186,Z7702,(R u14 Z243 14)⟩,⟨Z1221,(R (R Z5261 u87 87) u103 103),Z1221,Z1221⟩,⟨Z2210,Z5831,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z7091,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4504,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R Z5475 u114 114),Z1469,Z1469⟩,⟨(R u14 Z2352 14),Z6745,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7193,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4690 u114 114),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨Z2493,Z6875,Z2493,Z2493⟩,⟨Z3547,Z7344,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,Z7513,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z5168,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2040,(R Z5757 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2782 117),Z7017,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4242 u87 87),(R Z7744 u94 94),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R Z5291 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,(R Z5856 u114 114),Z2241,Z2241⟩,⟨(R u126 (R u121 Z2973 121) 126),Z7122,(R u126 (R u121 Z2973 121) 126),(R u126 (R u121 Z2973 121) 126)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4550 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R Z5495 u114 114),Z1553,Z1553⟩,⟨(R u15 Z2405 15),Z6776,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7232,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z5061 u87 87),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1834 4),(R Z5659 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,⟨Z3594,Z7367,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3860,(R Z7568 u94 94),(R u4 Z155 4)⟩,⟨Z1095,Z5189,Z1095,Z1095⟩,⟨Z2082,(R (R Z5776 u106 106) u114 114),Z2082,Z2082⟩,⟨(R u117 Z2833 117),Z7044,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4380 u103 103),Z7777,(R u68 Z373 68)⟩,⟨Z1346,Z5424,Z1346,Z1346⟩,⟨Z2276,(R Z6253 u94 94),Z2276,Z2276⟩,⟨(R u121 Z3036 121),Z7142,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4588 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1637 96),Z5529,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2428,Z6804,Z2428,Z2428⟩,⟨Z3353,Z7266,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z5097,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),(R Z5681 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z6923,Z2666,Z2666⟩,⟨Z3680,Z7398,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4124 u87 87),Z7655,(R u68 Z172 68)⟩,⟨(R Z1128 u94 94),(R Z5228 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z5799,Z2140,Z2140⟩,⟨Z2904,(R Z7072 u94 94),Z2904,Z2904⟩⟩,⟨⟨Z440,Z4420,Z7820,Z440⟩,⟨Z1391,(R (R Z5454 u103 103) u106 106),Z1391,Z1391⟩,⟨Z2321,(R Z6721 u94 94),Z2321,Z2321⟩,⟨Z3086,Z7170,Z3086,Z3086⟩⟩,⟨⟨(R u14 Z665 14),Z4646,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1706,(R Z5548 u106 106),Z1706,Z1706⟩,⟨(R u64 Z2466 64),(R Z6842 u94 94),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3463,Z7303,Z3463,Z3463⟩⟩,⟨⟨Z941,(R Z5128 u106 106),Z941,Z941⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨(R Z2716 u114 114),Z6942,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3721,(R Z7444 u94 94),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,Z7479,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z5153 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R Z5734 u103 103),Z1986,Z1986⟩,⟨(R u117 Z2745 117),(R Z6997 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4206 u87 87),Z7716,(R Z275 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z5268 u87 87) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2216,(R Z5838 u114 114),Z2216,Z2216⟩,⟨(R u121 Z2937 121),(R Z7097 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4516 u103 103) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5481,Z1473,Z1473⟩,⟨Z2359,(R Z6754 u94 94),Z2359,Z2359⟩,⟨(R u126 (R (R Z3209 u94 94) u125 125) 126),Z7197,(R u126 (R (R Z3209 u94 94) u125 125) 126),(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u15 Z713 15),Z4698,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1805,(R Z5576 u114 114),Z1805,Z1805⟩,⟨(R Z2503 u128 128),Z6881,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3568,Z7350,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3809,(R Z7526 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5173,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2055,(R (R Z5762 u106 106) u114 114),Z2055,Z2055⟩,⟨(R u117 Z2789 117),Z7023,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4316,(R Z7751 u94 94),(R u4 Z345 4)⟩,⟨(R u26 Z1293 26),(R Z5297 u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2248,Z5863,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z7126,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4558 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1567 15),Z5500,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u15 Z2410 15),Z6784,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u64 Z3272 64),Z7239,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5066 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u68 Z1848 68),(R Z5664 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,(R Z6907 u94 94),Z2634,Z2634⟩,⟨Z3620,Z7378,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R Z7593 u94 94),(R u68 Z160 68)⟩,⟨Z1101,(R (R Z5212 u87 87) u106 106),Z1101,Z1101⟩,⟨(R u57 Z2091 57),(R Z5782 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,Z7053,Z2869,Z2869⟩⟩,⟨⟨Z384,Z4392,Z7789,Z384⟩,⟨Z1363,Z5428,Z1363,Z1363⟩,⟨(R Z2289 u106 106),(R Z6362 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3040 121),Z7149,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4598 u114 114),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5535 u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6821,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3370,Z7280,Z3370,Z3370⟩⟩,⟨⟨(R u26 Z873 26),Z5103,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u117 Z1903 117),Z5686,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z6927,Z2677,Z2677⟩,⟨Z3686,Z7412,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z199,(R Z4148 u103 103),Z7674,Z199⟩,⟨Z1146,(R Z5234 u87 87),Z1146,Z1146⟩,⟨Z2154,Z5811,Z2154,Z2154⟩,⟨(R Z2910 u128 128),Z7076,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4475 u106 106),Z7827,(R u26 (R u14 Z459 14) 26)⟩,⟨(R u26 Z1398 26),(R Z5460 u103 103),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2328,Z6728,Z2328,Z2328⟩,⟨Z3093,(R Z7178 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z669 14),Z4657,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u64 Z2471 64),(R Z6846 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3501,Z7316,Z3501,Z3501⟩⟩,⟨⟨(R Z966 u87 87),(R Z5132 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1954,(R (R Z5708 u103 103) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z6956,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,(R Z7449 u94 94),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3783,Z7484,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5158,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2002,(R (R Z5742 u103 103) u114 114),Z2002,Z2002⟩,⟨Z2753,Z7004,Z2753,Z2753⟩⟩,⟨⟨Z281,(R Z4220 u87 87),Z7730,Z281⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5273 u87 87) u106 106),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2225,Z5843,Z2225,Z2225⟩,⟨(R (R u121 Z2945 121) u125 125),Z7110,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4528 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5485,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2376,Z6760,Z2376,Z2376⟩,⟨(R u64 Z3220 64),Z7202,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4710,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1816 u103 103),Z5581,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6888,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,(R Z7356 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7540,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5178 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2072,(R Z5767 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2809 53),Z7028,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4353,(R Z7757 u94 94),(R u4 Z352 4)⟩,⟨(R u26 Z1302 26),(R Z5303 u87 87),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2264,Z5965,Z2264,Z2264⟩,⟨(R u57 Z3012 57),(R Z7132 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z4570 u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1571,(R Z5521 u103 103),Z1571,Z1571⟩,⟨(R u15 Z2414 15),Z6790,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3319,(R Z7250 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5072 u87 87),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1857 68),(R Z5668 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z6911,Z2648,Z2648⟩,⟨Z3642,Z7385,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R Z7643 u94 94),(R u68 Z164 68)⟩,⟨Z1114,(R Z5218 u87 87),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5789,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2879 64),Z7060,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4398 u114 114),Z7804,(R u65 Z421 65)⟩,⟨Z1372,Z5445,Z1372,Z1372⟩,⟨Z2293,Z6517,Z2293,Z2293⟩,⟨(R u64 Z3059 64),Z7159,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4618,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5539 u103 103),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6826,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3428,Z7295,Z3428,Z3428⟩⟩,⟨⟨(R Z911 u90 90),Z5107,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1919 u103 103),Z5690,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2691,Z6934,Z2691,Z2691⟩,⟨Z3696,Z7430,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4162,(R Z7688 u94 94),(R u65 Z208 65)⟩,⟨Z1155,(R Z5250 u87 87),Z1155,Z1155⟩,⟨Z2161,Z5819,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7080,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4480,Z7835,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u96 Z1426 96),(R Z5466 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2342 u125 125),Z6736,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3100 u128 128),Z7182,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z674 14),Z4663,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R Z1760 u106 106),Z5561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2476,Z6853,Z2476,Z2476⟩,⟨Z3531,Z7330,Z3531,Z3531⟩⟩,⟨⟨Z970,Z5137,Z970,Z970⟩,⟨Z1965,(R (R Z5713 u103 103) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2728 53),Z6968,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3732,Z7456,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3791,(R Z7502 u94 94),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z5164,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R Z5751 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2759 53),Z7009,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4234 u87 87),(R Z7737 u94 94),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R Z5282 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5849,Z2237,Z2237⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7116,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4538 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u26 Z1505 26),Z5490,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6769 u94 94),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3257,(R Z7217 u94 94),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z721 15),Z4726,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1825 4),(R Z5654 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6897,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,(R Z7360 u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,Z7555,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z5183,Z1087,Z1087⟩,⟨(R Z2078 u103 103),(R Z5771 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2819 53),Z7037,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4358,(R Z7764 u94 94),(R u68 Z366 68)⟩,⟨(R u26 Z1311 26),(R Z5311 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2268,(R Z6130 u94 94),Z2268,Z2268⟩,⟨(R u121 Z3026 121),Z7137,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z644,(R Z4578 u106 106),Z644,Z644⟩,⟨(R u96 Z1583 96),Z5525,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2418,(R Z6796 u94 94),Z2418,Z2418⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩,⟨⟨(R u96 Z804 96),Z5093,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1863 68),Z5673,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z6915,Z2661,Z2661⟩,⟨Z3671,Z7390,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R Z7647 u94 94),(R u68 Z168 68)⟩,⟨(R Z1124 u94 94),(R (R Z5224 u87 87) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z5793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,Z7065,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),Z4406,Z7812,(R u65 Z428 65)⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨Z2316,Z6623,Z2316,Z2316⟩,⟨(R u64 Z3070 64),Z7164,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u14 Z661 14),Z4632,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1692 65),(R Z5544 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2460 64),Z6835,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3455,Z7299,Z3455,Z3455⟩⟩,⟨⟨Z917,Z5111,Z917,Z917⟩,⟨Z1939,(R Z5695 u114 114),Z1939,Z1939⟩,⟨Z2700,Z6938,Z2700,Z2700⟩,⟨Z3712,Z7437,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4174,(R Z7693 u94 94),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R Z5254 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,(R Z5824 u114 114),Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z7086,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4494,Z7844,Z517⟩,⟨(R Z1444 u90 90),(R Z5470 u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R Z2347 u125 125),Z6740,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7186,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4678 u114 114),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1765,(R Z5566 u114 114),Z1765,Z1765⟩,⟨Z2485,Z6869,Z2485,Z2485⟩,⟨Z3539,Z7339,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5142 u103 103) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z5722 u103 103),Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z6980,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3738,Z7464,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33687 ok33687)
